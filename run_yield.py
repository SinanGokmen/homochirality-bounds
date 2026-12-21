"""WP2b: sensitivity at fixed macroscopic homochiral yield.

In a closed vessel the deterministic amplification factor is finite (1 + 1/(2 kappa) for
linear autocatalysis), so at fixed kappa the yield Y = E|l - d|/N -> 0 as N grows. For each
N we therefore tune the seeding ratio kappa (or the threshold c) so that Y = Y_target, and
measure how S grows with N. Prediction from the listening kernel:

    order-h autocatalysis:  S ~ N^beta,  beta = (h - 1)/(2h - 1)
        h = 1  beta = 0    (S ~ ln N)
        h = 2  beta = 1/3
        h = 3  beta = 2/5
        threshold switch    beta = 1/2

Writes results/yield.json and results/yield.log.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.urn import q_coop, q_linear, q_threshold, solve_urn  # noqa: E402

OUT = ROOT / "results"
Y_TARGET = 0.5
NS = [1000, 2000, 4000, 8000, 16000]


def tune_kappa(N, make_q, lo=-14.0, hi=0.0, iters=22):
    """Bisection on log10(kappa): Y decreases as kappa increases."""
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        r = solve_urn(N, make_q(N, 10 ** mid), profile=False)
        if r.Y > Y_TARGET:
            lo = mid
        else:
            hi = mid
    kap = 10 ** (0.5 * (lo + hi))
    return kap, solve_urn(N, make_q(N, kap), profile=False)


def tune_threshold(N):
    best = None
    for c in range(1, int(2 * np.sqrt(N)) + 2):
        r = solve_urn(N, q_threshold(c), profile=False)
        if best is None or abs(r.Y - Y_TARGET) < abs(best[1].Y - Y_TARGET):
            best = (c, r)
        if r.Y < Y_TARGET - 0.1:
            break
    return best


def main():
    t0 = time.time()
    L = [f"Fixed homochiral yield Y = {Y_TARGET}: S vs N",
         f"{'mechanism':12s} {'N':>6} {'kappa or c':>12} {'Y':>7} {'S':>9} {'S/sqrtN':>8}"]
    out = {"Y_target": Y_TARGET, "rows": [], "beta": {}}
    mechs = [("linear h=1", lambda N, k: q_linear(N, k)),
             ("coop h=2", lambda N, k: q_coop(N, k, 2)),
             ("coop h=3", lambda N, k: q_coop(N, k, 3))]
    for name, mq in mechs:
        for N in NS:
            kap, r = tune_kappa(N, mq)
            out["rows"].append(dict(mech=name, N=N, param=kap, Y=r.Y, S=r.S, F=r.F))
            L.append(f"{name:12s} {N:6d} {kap:12.4e} {r.Y:7.4f} {r.S:9.4f} {r.S / np.sqrt(N):8.4f}")
        L.append("")
    for N in NS:
        c, r = tune_threshold(N)
        out["rows"].append(dict(mech="threshold", N=N, param=c, Y=r.Y, S=r.S, F=r.F))
        L.append(f"{'threshold':12s} {N:6d} {c:12d} {r.Y:7.4f} {r.S:9.4f} {r.S / np.sqrt(N):8.4f}")
    L.append("")
    L.append("Local exponents d ln S / d ln N (last 3 points) vs prediction (h-1)/(2h-1):")
    pred = {"linear h=1": 0.0, "coop h=2": 1 / 3, "coop h=3": 2 / 5, "threshold": 0.5}
    for name in pred:
        rows = [x for x in out["rows"] if x["mech"] == name]
        Ns = np.array([x["N"] for x in rows], float)
        Ss = np.array([x["S"] for x in rows])
        b_all = np.polyfit(np.log(Ns), np.log(Ss), 1)[0]
        b_last = np.polyfit(np.log(Ns[-3:]), np.log(Ss[-3:]), 1)[0]
        out["beta"][name] = dict(all=b_all, last3=b_last, pred=pred[name])
        L.append(f"  {name:12s} beta(all)={b_all:.3f}  beta(last3)={b_last:.3f}  "
                 f"predicted={pred[name]:.3f}")
    # linear: S vs ln N at fixed alpha
    rows = [x for x in out["rows"] if x["mech"] == "linear h=1"]
    L.append("  linear: kappa*N = " + ", ".join(f"{x['param'] * x['N']:.3f}" for x in rows)
             + "  (constant seeds alpha -> S grows like ln N)")
    L.append(f"\nwall time {time.time() - t0:.1f} s")
    (OUT / "yield.json").write_text(json.dumps(out, indent=1))
    (OUT / "yield.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
