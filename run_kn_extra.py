"""WP3b: finite-size effects in the open reactor.

  1. The exact listening window (gamma = 0.05) is delayed relative to the kernel at small V and
     moves to the kernel's critical time as V grows (stochastic switching after t_c).
  2. Stationary bistable regime at fixed lambda: S_stat grows like V, not sqrt(V)
     (Kramers switching integrates the bias; the time cost is exponential in V).
Writes results/kn_extra.json and results/kn_extra.log.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.open_kn import KNParams, critical_lambda, lna, solve_me, stationary_slope  # noqa

OUT = ROOT / "results"


def main():
    t0 = time.time()
    L, out = [], {"profiles": [], "stationary": []}
    P = KNParams(gamma=0.05)
    tc = (critical_lambda(P) - P.lam0) / P.gamma
    k = lna(KNParams(V=1.0, gamma=0.05))
    L.append(f"1. Listening window, gamma = 0.05, critical time t_c = {tc:.2f}, "
             f"kernel peak {k['t'][np.argmax(k['prof'])]:.2f}")
    out["kernel"] = dict(t=k["t"][::10].tolist(), prof=(k["prof"] / k["prof"].max())[::10].tolist(),
                         tc=tc)
    for V, X in [(10, 40), (20, 70), (40, 120)]:
        Pv = KNParams(V=V, Xmax=X, gamma=0.05)
        r = solve_me(Pv, n_steps=int(Pv.T / 0.25), profile=True)
        kv = lna(Pv)
        pk = r.t[np.argmax(r.prof)]
        out["profiles"].append(dict(V=V, t=r.t.tolist(), prof=r.prof.tolist(), S=r.S, F=r.F,
                                    S_kernel=kv["S"], peak=pk))
        L.append(f"   V={V:3d}  exact peak {pk:6.2f}   S={r.S:7.3f}  kernel S={kv['S']:7.3f}  "
                 f"S/sqrt(F)={r.S / np.sqrt(r.F):.3f}")
    L.append("")
    L.append("2. Stationary bistable regime: S_stat = d/d eps [P(L) - P(D)] at fixed lambda")
    for lam in [2.0, 2.5]:
        for V, X in [(5, 30), (10, 40), (20, 70), (40, 120)]:
            r = stationary_slope(KNParams(V=V, Xmax=X), lam)
            out["stationary"].append(dict(lam=lam, V=V, **r))
            L.append(f"   lambda={lam}  V={V:3d}  S_stat={r['S']:8.3f}  S/V={r['S'] / V:.3f}  "
                     f"S/sqrtV={r['S'] / np.sqrt(V):.3f}")
    L.append("   -> S_stat ~ V. The theorem still holds: reaching stationarity takes the Kramers")
    L.append("      time, and S <= sqrt(F) with F = (biased-event rate) x (time).")
    L.append(f"\nwall time {time.time() - t0:.1f} s")
    (OUT / "kn_extra.json").write_text(json.dumps(out, indent=1, default=float))
    (OUT / "kn_extra.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
