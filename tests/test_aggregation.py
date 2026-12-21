import sys
from math import pi, tanh
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.aggregation import (  # noqa: E402
    cone_events, gaussian_listening_volume, majority_selection, mc_blind_winner, mc_race,
    race_selection, required_window,
)


@pytest.mark.parametrize("K", [1, 5, 50])
def test_sign_blind_winner_equals_single_domain(K):
    rng = np.random.default_rng(K)
    d1 = 0.2
    for rule in ("first", "largest"):
        assert mc_blind_winner(rng, K, d1, rule) == pytest.approx(d1, abs=0.01)


def test_vote_grows_with_number_of_domains():
    d1 = 0.05
    v = [majority_selection(K, d1) for K in (1, 11, 101, 1001)]
    assert v[0] == pytest.approx(d1)
    assert all(b > a for a, b in zip(v, v[1:]))
    # Gaussian law: majority ~ erf-type growth, sqrt(2K/pi) d1 for small d1 sqrt(K)
    assert majority_selection(11, 0.01) == pytest.approx(np.sqrt(2 * 11 / pi) * 0.01, rel=0.1)


def test_poisson_race_formula_and_bound():
    rng = np.random.default_rng(7)
    lam = rng.uniform(0.1, 2, 6)
    x = rng.uniform(-0.3, 0.5, 6)
    exact = race_selection(lam, x)
    assert mc_race(rng, lam, x) == pytest.approx(exact, abs=0.006)
    assert abs(exact) <= tanh(np.abs(x).max()) + 1e-12
    # identical sites: tanh(x) whatever the number of sites
    for K in (1, 10, 1000):
        assert race_selection(np.ones(K), np.full(K, 0.3)) == pytest.approx(tanh(0.3))


def test_cone_listening_volume():
    for d in (1, 2, 3):
        v = gaussian_listening_volume(1e-9, 1e7, d)
        assert v == pytest.approx((8 * pi * 1e-9 * 1e7) ** (d / 2), rel=1e-6)


def test_required_window_inverts_cone_events():
    for d in (2, 3):
        tau, xi = required_window(1.6e33, 6e17, 1e-9, d)
        assert cone_events(6e17, 1e-9, tau, d) == pytest.approx(1.6e33, rel=1e-9)
        assert xi == pytest.approx(np.sqrt(8 * pi * 1e-9 * tau))
