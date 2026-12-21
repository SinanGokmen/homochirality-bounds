import itertools
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.frank import solve  # noqa: E402
from chiral_bound.mech import analyze, frank, score_mc, threshold  # noqa: E402
from chiral_bound.open_kn import (KNParams, final_G, lna, solve_me,  # noqa: E402
                                  stationary_slope)
from chiral_bound.urn import (q_coop, q_linear, q_threshold, q_voter, solve_urn,  # noqa: E402
                              yule_slope)


@pytest.mark.parametrize("k0,k1,k2", [(0.05, 1.0, 1.0), (0.2, 3.0, 0.0), (1e-3, 1.0, 10.0)])
def test_general_solver_matches_frank(k0, k1, k2):
    N = 35
    for eps in (0.0, 0.11):
        a = analyze(N, frank(N, k0, k1, k2), eps=eps)
        b = solve(N, k0, k1, k2, eps)
        assert a.G == pytest.approx(b.G, abs=1e-13)
        assert a.S == pytest.approx(b.S, abs=1e-12)
        assert a.F == pytest.approx(b.F, abs=1e-11)


@pytest.mark.parametrize("which", ["lin", "coop", "thr", "voter"])
def test_urn_matches_general_solver(which):
    N = 60
    q, p = {"lin": (q_linear(N, 1e-2), frank(N, 1e-2, 1, 0)),
            "coop": (q_coop(N, 1e-3), frank(N, 1e-3, 1, 0, order=2)),
            "thr": (q_threshold(4), threshold(N, 4)),
            "voter": (q_voter(), frank(N, 1, 0, 0))}[which]
    u, m = solve_urn(N, q, eps=0.07), analyze(N, p, eps=0.07)
    assert u.G == pytest.approx(m.G, abs=1e-8)
    u0, m0 = solve_urn(N, q), analyze(N, p)
    assert u0.S == pytest.approx(m0.S, abs=1e-7)
    assert u0.F == pytest.approx(m0.F, abs=1e-5)
    assert u0.Y == pytest.approx(m0.Y, abs=1e-8)


@pytest.mark.parametrize("q", [q_voter(), q_threshold(6), q_linear(200, 1e-2), q_coop(200, 1e-3)])
def test_profile_sums(q):
    # sum p_n = S, sum f_n = F, sum v_n = Var(w) = C0 (Doob martingale)
    r = solve_urn(200, q)
    assert r.p.sum() == pytest.approx(r.S, rel=1e-10)
    assert r.f.sum() == pytest.approx(r.F, rel=1e-10)
    assert r.v.sum() == pytest.approx(r.C0, rel=1e-9)
    assert r.S <= np.sqrt(r.F * r.C0) + 1e-12          # Kunita-Watanabe


def test_mech_profile_sums_with_annihilation():
    r = analyze(60, frank(60, 1e-2, 1, 1))
    assert r.prof_S.sum() == pytest.approx(r.S, abs=1e-12)
    assert r.prof_F.sum() == pytest.approx(r.F, abs=1e-11)


@pytest.mark.parametrize("c", [3, 5, 8])
def test_threshold_attains_fisher_bound(c):
    r = solve_urn(800, q_threshold(c), profile=False)
    assert r.S == pytest.approx(c, rel=1e-6)
    assert r.S == pytest.approx(np.sqrt(r.F), rel=1e-6)


def test_voter_is_binomial_mean_abs():
    from scipy.stats import binom
    N = 41
    k = np.arange(N + 1)
    assert solve_urn(N, q_voter()).S == pytest.approx(
        float(np.sum(binom.pmf(k, N, 0.5) * np.abs(2 * k - N))), rel=1e-12)


def test_large_n_laws():
    N = 10000
    assert solve_urn(N, q_linear(N, 1e-2), profile=False).S == pytest.approx(
        yule_slope(N, 1e-2), rel=0.02)
    assert solve_urn(N, q_coop(N, 1e-4), profile=False).S == pytest.approx(
        2 * 1e-4 ** 0.25 * np.sqrt(N), rel=0.02)


def test_score_mc_neyman_pearson():
    N = 40
    p = frank(N, 1e-2, 1, 1)
    mc = score_mc(N, p, n_runs=30000, seed=3)
    S = analyze(N, p, profile=False).S
    assert abs(mc["EwZ"] - S) < 4 * mc["se_wZ"]
    assert S <= mc["EabsZ"] + 4 * mc["se_absZ"]    # |S| <= E0|Z|


def _paths(N, k0, k1, k2, eps):
    """All paths of the closed Frank chain: (P0, Peps, winner)."""
    from chiral_bound.frank import _probs
    out = []

    def rec(a, l, d, p0, pe):
        if a == 0:
            out.append((p0, pe, np.sign(l - d)))
            return
        qL, qD, qP = _probs(a, l, d, N, k0, k1, k2)
        m = qL - qD
        den = 1 + m * eps
        for q, r, nxt in ((qL, (1 + eps) / den, (a - 1, l + 1, d)),
                          (qD, (1 - eps) / den, (a - 1, l, d + 1)),
                          (qP, 1 / den, (a, l - 1, d - 1))):
            if q > 0:
                rec(*nxt, p0 * q, pe * q * r)
    rec(N, 0, 0, 1.0, 1.0)
    return out


@pytest.mark.parametrize("N,k0,k1,k2,eps", [(5, 0.1, 1, 1, 0.2), (6, 1.0, 0, 0, 0.3),
                                            (6, 0.05, 2, 0, 0.1), (4, 0.3, 1, 5, 0.6)])
def test_tv_chain_numerically(N, k0, k1, k2, eps):
    # Lean: tv_bound, tv_le_chi2.  |G| <= E0|Lambda - 1| <= sqrt(E0 Lambda^2 - 1)
    paths = _paths(N, k0, k1, k2, eps)
    G = sum(pe * w for _, pe, w in paths)
    tv = sum(abs(pe - p0) for p0, pe, _ in paths)
    chi = np.sqrt(sum(pe * pe / p0 for p0, pe, _ in paths) - 1)
    assert abs(G) <= tv + 1e-12
    assert tv <= chi + 1e-12
    assert G == pytest.approx(solve(N, k0, k1, k2, eps).G, abs=1e-12)


def test_open_reactor_tangent_and_bound():
    P = KNParams(V=8, Xmax=32, gamma=0.2)
    r = solve_me(P, n_steps=60, profile=True)
    h = 1e-4
    fd = (final_G(P, h, 60) - final_G(P, -h, 60)) / (2 * h)
    assert r.S == pytest.approx(fd, rel=1e-5)
    assert r.prof.sum() * (r.t[1] - r.t[0]) == pytest.approx(r.S, rel=2e-2)
    assert r.S <= np.sqrt(r.F)
    assert r.edge_mass < 1e-3


def test_open_reactor_kernel_large_volume_scaling():
    # kernel S is exactly proportional to sqrt(V)
    a = lna(KNParams(V=1.0, gamma=0.1))["S"]
    b = lna(KNParams(V=100.0, gamma=0.1))["S"]
    assert b == pytest.approx(10 * a, rel=1e-9)


def test_stationary_solution_normalised():
    r1 = stationary_slope(KNParams(V=5, Xmax=30), 2.5)
    r2 = stationary_slope(KNParams(V=10, Xmax=40), 2.5)
    assert 0 < r1["C0"] <= 1 and 0 < r2["C0"] <= 1
    assert r2["S"] / r1["S"] == pytest.approx(2.0, rel=0.1)   # S_stat ~ V
