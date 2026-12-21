"""WP1-WP2: which closed mechanism listens best to the chiral bias?

Writes results/mech.json and results/mech.log.
  1. Fisher bound is attained: threshold (SPRT) mechanism, S = sqrt(F).
  2. Large-N laws checked against exact DP (urn, O(N^2)):
       voter        S = E|l - d|            -> sqrt(2N/pi)
       linear       S ~ 4 f_X(0) ln(1 + 1/(2 kappa))      (Yule embedding)
       cooperative  S ~ 2 kappa^(1/4) sqrt(N)             (listening kernel)
  3. Listening profile p_n against the kernel prediction sqrt(2/pi) w(n)/sqrt(int w^2).
  4. Mechanisms with annihilation L + D -> P (exact (a,l,d) DP): sensitivity vs yield.
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.mech import analyze, frank, threshold  # noqa: E402
from chiral_bound.urn import (q_coop, q_linear, q_threshold, q_voter, solve_urn,  # noqa: E402
                              yule_slope)

OUT = ROOT / "results"
OUT.mkdir(exist_ok=True)


def kernel(name, N, kappa):
    n = np.arange(N) + 0.5
    if name == "linear":
        return 1.0 / (1.0 + n / (2 * kappa * N))
    if name == "coop":
        return 1.0 / (1.0 + n ** 2 / (4 * kappa * N * N))
    return np.ones(N)


def kernel_S(w):
    return np.sqrt(2 / np.pi) * w.sum() / np.sqrt((w * w).sum())


def main():
    t0 = time.time()
    L, out = [], {}

    # 1. threshold mechanism attains the Fisher bound
    L.append("1. Threshold (SPRT) mechanism: fair coins until |l-d| = c, then copy leader")
    L.append(f"{'N':>6} {'c':>4} {'S':>10} {'sqrt(F)':>10} {'S/sqrt(F C0)':>13}")
    out["threshold"] = []
    for N, c in [(400, 5), (400, 10), (2000, 20), (2000, 30)]:
        r = solve_urn(N, q_threshold(c), profile=False)
        out["threshold"].append(dict(N=N, c=c, S=r.S, F=r.F, C0=r.C0))
        L.append(f"{N:6d} {c:4d} {r.S:10.5f} {np.sqrt(r.F):10.5f} {r.coupling:13.6f}")
    L.append("")

    # 2. large-N laws
    L.append("2. Large-N laws, S/sqrt(N) (exact DP) vs asymptotic formula")
    Ns = [300, 1000, 3000, 10000, 30000]
    out["laws"] = []
    L.append("   voter: sqrt(2/pi) = %.4f" % np.sqrt(2 / np.pi))
    for N in Ns:
        r = solve_urn(N, q_voter(), profile=False)
        out["laws"].append(dict(mech="voter", kappa=None, N=N, S=r.S, F=r.F, Y=r.Y, C0=r.C0))
        L.append(f"   N={N:6d}  S/sqrtN={r.S / np.sqrt(N):.4f}")
    for kappa in [1e-1, 1e-2, 1e-3, 1e-4, 1e-5]:
        L.append(f"   kappa={kappa:.0e}")
        for N in Ns:
            rl = solve_urn(N, q_linear(N, kappa), profile=False)
            rc = solve_urn(N, q_coop(N, kappa), profile=False)
            yl = yule_slope(N, kappa)
            out["laws"].append(dict(mech="linear", kappa=kappa, N=N, S=rl.S, F=rl.F, Y=rl.Y,
                                    C0=rl.C0, pred=yl))
            out["laws"].append(dict(mech="coop", kappa=kappa, N=N, S=rc.S, F=rc.F, Y=rc.Y,
                                    C0=rc.C0, pred=2 * kappa ** 0.25 * np.sqrt(N)))
            L.append(f"     N={N:6d}  linear {rl.S / np.sqrt(N):.4f} (Yule {yl / np.sqrt(N):.4f})"
                     f"   coop {rc.S / np.sqrt(N):.4f} (2k^1/4 {2 * kappa ** .25:.4f})"
                     f"  Y_lin={rl.Y:.3f} Y_coop={rc.Y:.3f}")
    L.append("")

    # 3. listening profiles vs kernel
    L.append("3. Listening profile p_n vs kernel prediction (N = 4000)")
    N = 4000
    out["profiles"] = {}
    for name, q, kap in [("voter", q_voter(), None), ("threshold", q_threshold(30), None),
                         ("linear", q_linear(N, 1e-2), 1e-2), ("coop", q_coop(N, 1e-3), 1e-3)]:
        r = solve_urn(N, q)
        w = kernel(name, N, kap) if name in ("linear", "coop", "voter") else None
        pred = None
        if w is not None:
            pred = np.sqrt(2 / np.pi) * w / np.sqrt((w * w).sum())
            rel = float(np.max(np.abs(r.p - pred)) / np.max(pred))
            L.append(f"   {name:9s} S={r.S:8.4f}  kernel S={kernel_S(w):8.4f}  "
                     f"max|p - pred|/max(pred) = {rel:.3f}  coupling={r.coupling:.4f}")
        else:
            L.append(f"   {name:9s} S={r.S:8.4f}  sqrt(F)={np.sqrt(r.F):8.4f}  "
                     f"coupling={r.coupling:.4f}")
        idx = np.unique(np.round(np.geomspace(1, N, 300)).astype(int)) - 1
        out["profiles"][name] = dict(n=(idx + 1).tolist(), p=r.p[idx].tolist(),
                                     f=r.f[idx].tolist(), v=r.v[idx].tolist(),
                                     pred=None if pred is None else pred[idx].tolist(),
                                     S=r.S, F=r.F, C0=r.C0, N=N, kappa=kap)
    L.append("")

    # 4. with annihilation: sensitivity vs yield, (a,l,d) DP
    L.append("4. With annihilation L+D->P, N = 160 (exact): S/sqrtN vs homochiral yield Y")
    L.append(f"{'mechanism':30s} {'S/sqrtN':>8} {'Y':>7} {'intake':>7} {'use':>7}")
    N = 160
    out["yield"] = []
    rows = [("voter+annih k2=1", frank(N, 1.0, 0.0, 1.0), "voter")]
    for k2 in [0.0, 1.0, 100.0]:
        for k0 in [1e-1, 1e-2, 1e-3, 1e-4]:
            rows.append((f"linear k0={k0:g} k2={k2:g}", frank(N, k0, 1.0, k2), "linear"))
            rows.append((f"coop   k0={k0:g} k2={k2:g}", frank(N, k0, 1.0, k2, order=2), "coop"))
    for c in [2, 4, 6, 8, 10, 12]:
        rows.append((f"threshold c={c}", threshold(N, c), "threshold"))
    for name, p, fam in rows:
        r = analyze(N, p, profile=False)
        out["yield"].append(dict(name=name, family=fam, S=r.S, F=r.F, Y=r.Y, N=N))
        L.append(f"{name:30s} {r.S / np.sqrt(N):8.4f} {r.Y:7.4f} {r.intake:7.4f} {r.use:7.4f}")

    L.append(f"\nwall time {time.time() - t0:.1f} s")
    (OUT / "mech.json").write_text(json.dumps(out, indent=1))
    (OUT / "mech.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
