import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.frank import brute_force, gillespie_jump_chain, solve  # noqa: E402

PARAMS = [(1.0, 1.0, 1.0), (0.05, 1.0, 1.0), (0.2, 3.0, 0.0), (2.0, 1.0, 5.0)]


@pytest.mark.parametrize("k0,k1,k2", PARAMS)
@pytest.mark.parametrize("N", [1, 2, 3, 5, 6])
def test_dp_matches_path_enumeration(N, k0, k1, k2):
    eps = 0.13
    r = solve(N, k0, k1, k2, eps)
    b = brute_force(N, k0, k1, k2, eps)
    assert r.G == pytest.approx(b["G"], abs=1e-12)
    assert r.W == pytest.approx(b["W"], abs=1e-12)
    assert r.C0 == pytest.approx(b["C0"], abs=1e-12)


@pytest.mark.parametrize("k0,k1,k2", PARAMS)
@pytest.mark.parametrize("N", [4, 17, 40])
def test_curie_exact_symmetry(N, k0, k1, k2):
    # Lean: curie. Without bias P(L) = P(D) exactly.
    assert abs(solve(N, k0, k1, k2, 0.0).G) < 1e-13


@pytest.mark.parametrize("k0,k1,k2", PARAMS)
def test_slope_matches_finite_difference(k0, k1, k2):
    N, h = 30, 1e-5
    s = solve(N, k0, k1, k2, 0.0).S
    fd = (solve(N, k0, k1, k2, h).G - solve(N, k0, k1, k2, -h).G) / (2 * h)
    assert s == pytest.approx(fd, rel=1e-6, abs=1e-9)


@pytest.mark.parametrize("k0,k1,k2", PARAMS)
@pytest.mark.parametrize("eps", [1e-3, 0.05, 0.3, 0.8])
@pytest.mark.parametrize("N", [5, 25, 60])
def test_bounds_hold(N, k0, k1, k2, eps):
    r = solve(N, k0, k1, k2, eps)
    assert abs(r.G) <= r.cs_bound + 1e-12
    assert r.cs_bound <= r.lean_bound + 1e-12
    assert r.eta <= eps ** 2 / (1 - eps) ** 2 + 1e-15  # Lean: pvRatio_chi2
    r0 = solve(N, k0, k1, k2, 0.0)
    assert abs(r0.S) <= r0.fisher_bound + 1e-12
    assert r0.F <= N + 1e-9  # one biased event per A molecule


def test_dp_matches_gillespie():
    N, k0, k1, k2, eps = 12, 0.1, 1.0, 1.0, 0.2
    g, se = gillespie_jump_chain(N, k0, k1, k2, eps, n_runs=20000, seed=1)
    assert abs(solve(N, k0, k1, k2, eps).G - g) < 4 * se


def test_mirror_antisymmetry_in_eps():
    r1 = solve(20, 0.1, 1.0, 1.0, 0.07)
    r2 = solve(20, 0.1, 1.0, 1.0, -0.07)
    assert r1.G == pytest.approx(-r2.G, abs=1e-13)
    assert r1.W == pytest.approx(r2.W, rel=1e-12)


def test_no_amplification_limit_is_binomial():
    # k1 = k2 = 0: L/D are independent coin flips with p = (1+eps)/2.
    from scipy.stats import binom
    N, eps = 21, 0.1
    r = solve(N, 1.0, 0.0, 0.0, eps)
    p = (1 + eps) / 2
    exact = binom.sf(N // 2, N, p) - binom.cdf(N // 2, N, p)  # P(l > N/2) - P(l < N/2)
    assert r.G == pytest.approx(exact, abs=1e-12)
    assert np.isfinite(r.S)
