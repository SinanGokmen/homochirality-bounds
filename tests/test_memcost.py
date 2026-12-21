import sys
from math import cosh, log, sinh
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.memcost import (  # noqa: E402
    analyse, conjecture_ratio, counter_model, generator, lean_bound, random_network,
    rigorous_bound, sens, stationary, static_response, vscore,
)

TS = np.concatenate([[0.0], np.logspace(-3, 4, 50)])


def test_detailed_balance_has_no_memory():
    rng = np.random.default_rng(1)
    for _ in range(100):
        n = int(rng.integers(3, 9))
        K = random_network(rng, n, drive=0.0)
        c = rng.uniform(-1, 1, n)
        r = analyse(K, c, TS)
        assert r["chi"] < 1e-20 and r["sigma"] < 1e-12
        # reversible: (I - P_t*) is a contraction, so the slope never exceeds sqrt(Var)
        assert np.all(r["s"] <= np.sqrt(r["var"]) * (1 + 1e-8))


def test_static_response_solves_adjoint_equation():
    # L* h = L_s c, h = dpi/pi (derivation behind the Gibbs/residual split)
    rng = np.random.default_rng(2)
    for _ in range(50):
        n = int(rng.integers(3, 8))
        K = random_network(rng, n, drive=3.0)
        c = rng.uniform(-1, 1, n)
        L = generator(K)
        pi = stationary(L)
        h = static_response(K, c, pi) / pi
        Lstar = (pi[None, :] * L.T) / pi[:, None]
        Ls = (L + Lstar) / 2
        assert np.allclose(Lstar @ h, Ls @ c, atol=1e-9)
        assert abs(pi @ h) < 1e-10


@pytest.mark.parametrize("drive", [0.3, 1.0, 3.0, 8.0])
def test_rigorous_bound_random_networks(drive):
    rng = np.random.default_rng(int(10 * drive))
    for _ in range(150):
        n = int(rng.integers(3, 9))
        K = random_network(rng, n, drive)
        c = rng.uniform(-1, 1, n)
        r = analyse(K, c, TS)
        assert np.all(r["s"] <= rigorous_bound(r) * (1 + 1e-9) + 1e-12)
        # chi <= ||c - a||^2 cosh(A_max)/2 * sigma  (edge_dissipation_le, a = midrange)
        half_range = (c.max() - c.min()) / 2
        assert r["chi"] <= half_range ** 2 * cosh(r["A_max"]) / 2 * r["sigma"] * (1 + 1e-9) + 1e-15


def test_edge_identity_and_bound():
    rng = np.random.default_rng(3)
    for f, g in rng.uniform(1e-3, 5, (200, 2)):
        J = (f - g) / 2
        A = log(f / g)
        lhs = J * J * (1 / f + 1 / g)
        assert lhs == pytest.approx((f - g) * sinh(A) / 2, rel=1e-10)
        assert lhs <= cosh(A) / 2 * (f - g) * A * (1 + 1e-12)
        assert lhs >= (f - g) * A / 2 * (1 - 1e-12)  # never below sigma_e/2


def test_lean_discrete_statement():
    """Slope of a lazy chain under P(1 + eps vscore), from pi, against memory_cost_bound."""
    rng = np.random.default_rng(4)
    for _ in range(100):
        n = int(rng.integers(3, 8))
        K = random_network(rng, n, drive=float(rng.choice([0.0, 1.0, 4.0])))
        L = generator(K)
        Lam = 1.5 * np.abs(np.diag(L)).max()
        P = np.eye(n) + L / Lam
        pi = stationary(L)
        assert np.allclose(pi @ P, pi)
        c = rng.uniform(-1, 1, n)
        xi = vscore(P, c)
        assert np.allclose((P * xi).sum(axis=1), 0, atol=1e-12)          # vscore_mean
        F = pi[:, None] * P
        T = (F + F.T) / 2
        assert np.allclose((F * xi).sum(axis=0),
                           (T * (c[None, :] - c[:, None])).sum(axis=0), atol=1e-12)  # vertex
        w = rng.uniform(-1, 1, n)
        for steps in (1, 5, 40):
            slope = pi @ sens(P, xi, w, steps)
            h = 1e-6
            Pp, Pm = P * (1 + h * xi), P * (1 - h * xi)
            fd = (pi @ np.linalg.matrix_power(Pp, steps) @ w
                  - pi @ np.linalg.matrix_power(Pm, steps) @ w) / (2 * h)
            assert slope == pytest.approx(fd, abs=1e-6)                   # lin_hasDerivAt
            for a in (0.0, float(pi @ c)):
                assert abs(slope) <= lean_bound(P, pi, c, steps, a, float(pi @ c)) + 1e-12


@pytest.mark.parametrize("M,dmu", [(10, 0.3), (10, 3.0), (40, 1.0), (40, 10.0)])
def test_counter_model_bounds(M, dmu):
    K, c = counter_model(M, dmu)
    r = analyse(K, c, np.logspace(-2, 6, 80))
    assert np.all(r["s"] <= rigorous_bound(r) * (1 + 1e-9))
    assert conjecture_ratio(r) < 1.0
    assert r["s"][-1] > 2 * np.sqrt(r["var"]) or dmu < 1  # driven counter beats equilibrium


def test_conjecture_on_random_networks():
    rng = np.random.default_rng(5)
    worst = 0.0
    for _ in range(300):
        n = int(rng.integers(3, 9))
        K = random_network(rng, n, drive=float(rng.choice([0.3, 1.0, 3.0, 8.0])))
        r = analyse(K, rng.uniform(-1, 1, n), TS)
        worst = max(worst, conjecture_ratio(r))
    assert worst < 1.0
