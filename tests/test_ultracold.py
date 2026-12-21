import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from chiral_bound.ultracold import det_ee, gillespie_pwin, me_select  # noqa: E402


def test_deterministic_reproduces_paper_and_sign_reading():
    # self-reinforcing sign: complete ee for HSOH at Lambda = 200 Hz, ~racemic at Lambda = 0
    assert det_ee(1.2e-2, 6e7, 200) > 0.999
    assert abs(det_ee(1.2e-2, 6e7, 0)) < 1e-2
    # their Fig. 3 claim in the deterministic model: tiny eps still gives ee = 1
    assert det_ee(1e-4, 10, 300, tf=3) > 0.999
    # Eqs. (27)-(28) as printed: restoring feedback, no amplification
    assert abs(det_ee(1.2e-2, 6e7, 200, sign=-1)) < 1e-2


def test_master_equation_symmetric_without_bias():
    pw, ee, aee = me_select(300, 0.0, 30, 100, dt=2e-5)
    assert pw == pytest.approx(0.5, abs=1e-12)
    assert ee == pytest.approx(0.0, abs=1e-12)
    assert aee > 0.9          # each run is nearly homochiral


def test_master_equation_monotone_in_bias():
    p = [me_select(300, e, 30, 100, dt=2e-5)[0] for e in (0.25, 1.0, 4.0)]
    assert p[0] < p[1] < p[2]


def test_master_equation_matches_gillespie():
    N0, eps, delta, lam = 40, 4.0, 30, 100
    pm = me_select(N0, eps, delta, lam, dt=1e-5)[0]
    runs = 2000
    pg = gillespie_pwin(N0, eps, delta, lam, runs, seed=3)
    se = np.sqrt(pg * (1 - pg) / runs)
    assert abs(pg - pm) < 4 * se + 0.01


def test_noise_breaks_n0_independence():
    # deterministic model says P = 1 for every N0; with counting noise it grows with N0
    p_small = me_select(300, 1.2e-2, 6e7, 200)[0]
    p_large = me_select(3000, 1.2e-2, 6e7, 200)[0]
    assert 0.5 < p_small < p_large < 0.9
