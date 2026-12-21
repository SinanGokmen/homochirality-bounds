import sys
from math import atanh, comb, log1p
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.entropic import (  # noqa: E402
    equilibrium, events_to_fraction, gap, gibbs, log_pi0, n_min, physical_requirements, rates,
    relaxation, two_state_rate,
)

EPS = 0.01


@pytest.mark.parametrize("m,J", [(9, 0.0), (17, 0.7), (33, 1.3), (65, 1.5)])
def test_detailed_balance_gives_gibbs_tilt(m, J):
    up, down = rates(m, J, EPS)
    pe = gibbs(m, J, EPS)
    # pi_eps(j) up(j) = pi_eps(j+1) down(j+1): the PV-biased dynamics is reversible w.r.t. the tilt
    assert np.allclose(pe[:-1] * up[:-1], pe[1:] * down[1:], rtol=1e-10)


def test_independent_pool_is_binomial_majority():
    m = 21
    p0 = np.exp(log_pi0(m, 0.0))
    assert np.allclose(p0, [comb(m, k) / 2 ** m for k in range(m + 1)])
    eq = equilibrium(m, 0.0, EPS)
    assert eq["var0"] == pytest.approx(m)
    p = (1 + EPS) / 2  # tanh(artanh eps) = eps
    pl = sum(comb(m, k) * p ** k * (1 - p) ** (m - k) for k in range(m // 2 + 1, m + 1))
    assert eq["delta_eq"] == pytest.approx(2 * pl - 1, rel=1e-10)
    # Lean blocks_selection_bound with K = m, block size 1: chi2 = (1 + tanh^2 eps')^m - 1
    assert eq["chi2"] == pytest.approx((1 + EPS ** 2) ** m - 1, rel=1e-10)


@pytest.mark.parametrize("m", [17, 65, 129])
@pytest.mark.parametrize("J", [0.0, 0.5, 0.9, 1.2, 1.5])
def test_lean_equilibrium_bounds_hold(m, J):
    eq = equilibrium(m, J, EPS)
    assert eq["delta_eq"] ** 2 <= eq["chi2"] * (1 + 1e-12)          # eq_selection_bound
    assert eq["slope"] ** 2 <= eq["var0"] * (1 + 1e-12)             # eq_slope_bound
    assert eq["sigma_relax"] >= eq["sigma_lb"] * (1 - 1e-9)         # data processing


def test_cooperativity_raises_listening_count():
    m = 65
    v = [equilibrium(m, J, EPS)["var0_per_m"] for J in (0.0, 0.5, 0.9, 1.2, 1.5)]
    assert v[0] == pytest.approx(1.0)
    assert all(b > a for a, b in zip(v, v[1:]))
    assert v[-1] > 0.6 * m  # bistable aggregate: var0 ~ m^2 M^2


def test_relaxation_limits_and_ctmc_bound():
    m, J = 33, 1.1
    eq = equilibrium(m, J, EPS)
    ts = np.concatenate([[0.0], np.logspace(-3, 4, 60)])
    rel = relaxation(m, J, EPS, ts)
    assert rel["delta"][0] == pytest.approx(0.0, abs=1e-12)
    assert rel["sigma"][0] == pytest.approx(0.0, abs=1e-12)
    assert rel["delta"][-1] == pytest.approx(eq["delta_eq"], rel=1e-6)
    assert rel["sigma"][-1] == pytest.approx(eq["sigma_relax"], rel=1e-6)
    assert np.all(np.diff(rel["events"]) > 0)
    # Lean cme_selection_bound with c = max total chiral rate (chi^2 = 1 for every flip)
    bound = np.expm1(EPS ** 2 * rel["rmax"] * ts)
    assert np.all(rel["delta"] ** 2 <= bound * (1 + 1e-9) + 1e-15)


def test_two_state_rate_matches_spectral_gap():
    for m in (65, 129):
        assert two_state_rate(m, 1.5, EPS) == pytest.approx(gap(m, 1.5, EPS), rel=0.02)


@pytest.mark.parametrize("m,J", [(17, 0.0), (65, 0.0), (257, 0.0), (65, 0.9), (65, 1.2),
                                 (33, 1.5), (129, 1.5)])
def test_events_used_never_below_lean_floor(m, J):
    eq = equilibrium(m, J, EPS)
    n90, _ = events_to_fraction(m, J, EPS)
    assert n90 >= n_min(0.9 * eq["delta_eq"], EPS)


def test_aggregate_trades_events_for_molecules():
    agg = equilibrium(65, 1.5, EPS)            # delta ~ 0.50 with 65 molecules
    pool = equilibrium(257, 0.0, EPS)          # delta ~ 0.13 with 257 molecules
    assert agg["delta_eq"] > 3 * pool["delta_eq"]
    n_agg, _ = events_to_fraction(65, 1.5, EPS)
    n_pool, _ = events_to_fraction(257, 0.0, EPS)
    assert n_agg > 100 * n_min(0.9 * agg["delta_eq"], EPS)
    assert n_pool < 3 * n_min(0.9 * pool["delta_eq"], EPS)


def test_physical_requirements_scale():
    r = physical_requirements(2.0e-17)
    assert r["pool_sigma"] == pytest.approx(0.5 * 2.0537 ** 2, rel=1e-3)
    assert r["aggregate_sigma"] == pytest.approx(r["sigma_lb"], rel=1e-12)
    assert r["lean_events"] < r["sprt_events"] < r["pool_molecules"]
    assert r["sigma_lb"] == pytest.approx(-0.5 * log1p(-0.96 ** 2))
