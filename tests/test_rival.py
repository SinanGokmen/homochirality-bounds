import sys
from math import pi, sqrt
from pathlib import Path

import numpy as np
import pytest
from scipy.special import ndtri

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.rival import (  # noqa: E402
    catalogue_table, gauss_ceiling, gauss_selection, global_vote, mc_domain, patches_listening,
    tie_selection,
)

X = np.linspace(-4, 4, 400_001)


def shift(g, f, eps):
    """E[g(eta + eps)] - E[g(eta)] on a fine grid (rival density f)."""
    fx = f(X)
    return np.trapezoid((g(X + eps) - g(X)) * fx, X)


def gauss(s):
    return lambda x: np.exp(-0.5 * (x / s) ** 2) / (s * sqrt(2 * pi))


RIVALS = {
    "uniform": (lambda x: np.where(np.abs(x) <= 1, 0.5, 0.0), 0.5),
    "gauss": (gauss(0.3), 1 / (0.3 * sqrt(2 * pi))),
    "laplace": (lambda x: np.exp(-np.abs(x) / 0.2) / 0.4, 1 / 0.4),
    "bimodal": (lambda x: 0.5 * gauss(0.1)(x - 0.5) + 0.5 * gauss(0.1)(x + 0.5),
                0.5 / (0.1 * sqrt(2 * pi))),
}
RULES = {
    "tanh1": lambda u: np.tanh(u),
    "tanh100": lambda u: np.tanh(100 * u),
    "step0": lambda u: np.where(u >= 0, 1.0, -1.0),
    "step_off": lambda u: np.where(u >= 0.47, 1.0, -1.0),
    "clip": lambda u: np.clip(3 * u - 0.2, -1, 1),
}


@pytest.mark.parametrize("rival", list(RIVALS))
def test_masking_bound_any_monotone_rule(rival):
    f, M = RIVALS[rival]
    for eps in (1e-3, 1e-2):
        for g in RULES.values():
            d = shift(g, f, eps)
            assert -1e-9 <= d <= 2 * eps * M * (1 + 1e-3) + 1e-9


def test_masking_tight_uniform_threshold():
    f, M = RIVALS["uniform"]
    eps = 0.01
    d = shift(lambda u: np.where(u >= 0.3, 1.0, -1.0), f, eps)
    assert d == pytest.approx(2 * eps * M, rel=1e-3)


@pytest.mark.parametrize("eps,s,n", [(0.02, 0.0, 400), (0.02, 0.02, 400), (0.02, 0.05, 2000),
                                     (0.01, 0.1, 10_000)])
def test_gauss_closed_form_matches_monte_carlo(eps, s, n):
    rng = np.random.default_rng(int(1e6 * s) + n)
    assert mc_domain(rng, eps, s, n, 200_000) == pytest.approx(gauss_selection(eps, s, n), abs=0.006)


def test_listening_saturates_below_lean_ceiling():
    eps = 1.0
    for s in (0.3, 3.0, 30.0):
        vals = [gauss_selection(eps, s, n) for n in np.logspace(-3, 6, 40)]
        assert all(b >= a - 1e-15 for a, b in zip(vals, vals[1:]))
        lim = gauss_selection(eps, s)
        assert vals[-1] == pytest.approx(lim, rel=1e-3)
        assert lim <= gauss_ceiling(eps, s) + 1e-15
        # saturation near n = 1/s^2: half the gap in signal-to-noise is gone there
        assert gauss_selection(eps, s, 1 / s ** 2) >= 0.7 * lim


def test_common_rival_caps_global_vote():
    eps, s_loc = 1.0, 10.0
    for sc in (3.0, 10.0, 100.0):
        lim = gauss_selection(eps, sc)
        vals = [global_vote(eps, sc, s_loc, np.inf, K) for K in (1, 11, 101, 1001, 10_001)]
        assert all(v <= gauss_ceiling(eps, sc) + 1e-12 for v in vals)
        assert vals[-1] == pytest.approx(lim, rel=0.02)
    # without a common rival the vote aggregates
    assert global_vote(eps, 0.0, s_loc, np.inf, 10_001) > 0.99


def test_rival_patches_average_with_their_own_listening_number():
    rng = np.random.default_rng(3)
    w = rng.lognormal(0, 1, 50)
    s = 2.0
    eta = rng.normal(0, s, (200_000, w.size)) @ w / w.sum()
    assert eta.std() == pytest.approx(s / sqrt(patches_listening(w)), rel=0.01)


def test_exact_ties_need_a_density():
    # equal-strength patches: PV decides the exact ties, selection = P(tie) ~ sqrt(2/(pi M)),
    # independent of eps; the Lean bound assumes a rival density to exclude this coincidence
    for M in (100, 10_000):
        assert tie_selection(M) == pytest.approx(sqrt(2 / (pi * M)), rel=0.01)
    assert tie_selection(101) == 0.0


def test_catalogue_requirements():
    z = float(ndtri(0.98))
    for r in catalogue_table(1e-13, 0.96):
        assert r["phi_max"] * z * r["x"] == pytest.approx(r["eps"])
        assert r["M_needed"] == pytest.approx((z * r["x"] / r["eps"]) ** 2)
        assert r["gap"] > 1e11
