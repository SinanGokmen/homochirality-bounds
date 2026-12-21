"""Scan: how strongly a chiral rate bias eps can decide the winner in the closed Frank model.

S = d(P_L - P_D)/d eps at eps = 0 (exact), compared with the Fisher bound sqrt(F)
and the event-count bound sqrt(N). Also exact finite-eps values against the Lean bounds.
Writes results/scan.json and results/scan.log.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.frank import solve  # noqa: E402

OUT = ROOT / "results"
OUT.mkdir(exist_ok=True)

NS = [10, 20, 40, 80, 160, 320]
KAPPAS = [1e-4, 1e-3, 1e-2, 1e-1, 1.0, 10.0]   # k0/k1, k1 = 1
K2 = 1.0


def main():
    t0 = time.time()
    lines, out = [], {"slope": [], "finite_eps": [], "no_amp": []}
    lines.append("Closed Frank model, k1 = 1, k2 = 1. S = d(P_L - P_D)/d eps at eps = 0.")
    lines.append(f"{'kappa':>8} {'N':>5} {'S':>9} {'sqrtF':>9} {'sqrtN':>7} "
                 f"{'S/sqrtN':>8} {'S/sqrtF':>8} {'P(tie)':>8} {'steps':>8}")
    for kappa in KAPPAS:
        for N in NS:
            r = solve(N, kappa, 1.0, K2, 0.0)
            row = dict(kappa=kappa, N=N, S=r.S, sqrtF=r.F ** 0.5, sqrtN=N ** 0.5,
                       C0=r.C0, steps=r.steps)
            out["slope"].append(row)
            lines.append(f"{kappa:8.0e} {N:5d} {r.S:9.4f} {r.F ** .5:9.4f} {N ** .5:7.3f} "
                         f"{r.S / N ** .5:8.4f} {r.S / r.F ** .5:8.4f} {1 - r.C0:8.4f} "
                         f"{r.steps:8.1f}")
        lines.append("")
    # no amplification at all (k1 = k2 = 0): independent coin flips
    lines.append("No amplification (k1 = k2 = 0, independent coin flips):")
    for N in NS:
        r = solve(N, 1.0, 0.0, 0.0, 0.0)
        out["no_amp"].append(dict(N=N, S=r.S, sqrtF=r.F ** 0.5, C0=r.C0))
        lines.append(f"  N={N:4d}  S={r.S:8.4f}  sqrtF={r.F ** .5:8.4f}  "
                     f"S/sqrtN={r.S / N ** .5:.4f}  P(tie)={1 - r.C0:.4f}")
    lines.append("")
    # scaling exponent of S with N for each kappa (last three N)
    lines.append("Local exponent dlnS/dlnN over N = 80..320:")
    for kappa in KAPPAS:
        rows = [x for x in out["slope"] if x["kappa"] == kappa and x["N"] >= 80]
        p = np.polyfit(np.log([x["N"] for x in rows]), np.log([x["S"] for x in rows]), 1)[0]
        lines.append(f"  kappa={kappa:7.0e}  exponent={p:.3f}")
        out.setdefault("exponent", {})[str(kappa)] = p
    lines.append("")
    # finite eps against the bounds
    lines.append("Finite eps, N = 80, kappa = 1e-2: exact G vs bounds")
    lines.append(f"{'eps':>8} {'G exact':>10} {'S*eps':>10} {'CS bound':>10} {'Lean bound':>11}")
    for eps in [1e-4, 1e-3, 1e-2, 0.03, 0.1, 0.3]:
        r = solve(80, 1e-2, 1.0, K2, eps)
        r0 = solve(80, 1e-2, 1.0, K2, 0.0)
        out["finite_eps"].append(dict(eps=eps, G=r.G, lin=r0.S * eps, cs=r.cs_bound,
                                      lean=r.lean_bound, eta=r.eta))
        lines.append(f"{eps:8.0e} {r.G:10.4e} {r0.S * eps:10.4e} {r.cs_bound:10.4e} "
                     f"{r.lean_bound:11.4e}")
    lines.append(f"\nwall time {time.time() - t0:.1f} s")
    (OUT / "scan.json").write_text(json.dumps(out, indent=1))
    (OUT / "scan.log").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
