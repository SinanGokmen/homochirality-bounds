"""WP3: slow passage through the chiral pitchfork in an open reactor (Kondepudi-Nelson type).

Writes results/kn.json and results/kn.log.
  1. Exact master equation (small V) vs chemical Langevin (large V) vs linear-noise kernel.
  2. Kernel scan over the sweep rate gamma: S, F, effective window events n_eff, efficiency.
  3. Listening profile in time (exact, adjoint) vs kernel.
  (Requirements for a given PV energy: run_requirements.py.)
"""
import json
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.open_kn import KNParams, cle_slope, critical_lambda, lna, solve_me  # noqa: E402

OUT = ROOT / "results"


def main():
    t0 = time.time()
    L, out = [], {}
    P = KNParams()
    lc = critical_lambda(P)
    L.append(f"Model: k0={P.k0} k1={P.k1} kr={P.kr} k2={P.k2} phi={P.phi}; "
             f"lambda swept {P.lam0} -> {P.lam1}; lambda_c = {lc:.4f}")
    L.append("")

    # 1. exact / Langevin / kernel
    L.append("1. S/sqrt(V) at gamma = 0.1: exact master equation, Langevin, kernel")
    out["conv"] = []
    for V, X in [(10, 40), (20, 70), (40, 120)]:
        Pv = KNParams(V=V, Xmax=X, gamma=0.1)
        r = solve_me(Pv, n_steps=int(Pv.T / 0.25), profile=False)
        k = lna(Pv)
        out["conv"].append(dict(V=V, method="ME", S=r.S, F=r.F, edge=r.edge_mass,
                                lna=k["S"]))
        L.append(f"   V={V:6d}  ME   {r.S / np.sqrt(V):.3f}   kernel {k['S'] / np.sqrt(V):.3f}"
                 f"   S/sqrt(F)={r.S / np.sqrt(r.F):.3f}  edge mass {r.edge_mass:.1e}")
    for V in [40, 1000, 30000]:
        Pv = KNParams(V=V, gamma=0.1)
        S, se = cle_slope(Pv, n_paths=40000, dt=0.004)
        k = lna(Pv)
        out["conv"].append(dict(V=V, method="CLE", S=S, se=se, lna=k["S"]))
        L.append(f"   V={V:6d}  CLE  {S / np.sqrt(V):.3f} +- {se / np.sqrt(V):.3f}"
                 f"   kernel {k['S'] / np.sqrt(V):.3f}")
    L.append("   -> the kernel is exact for V -> infinity; small V gives a positive finite-size")
    L.append("      correction that grows for slower sweeps (nonlinear regime, V*gamma not large).")
    L.append("")
    L.append("   slower sweep at V = 20 (exact) and V = 3000 (Langevin):")
    for g in [0.2, 0.05, 0.025]:
        Pv = KNParams(V=20, Xmax=70, gamma=g)
        r = solve_me(Pv, n_steps=int(Pv.T / 0.25), profile=False)
        k = lna(Pv)
        out["conv"].append(dict(V=20, gamma=g, method="ME", S=r.S, F=r.F, lna=k["S"]))
        L.append(f"   gamma={g:5.3f} V=20   ME/kernel = {r.S / k['S']:.3f}")
    Pv = KNParams(V=3000, gamma=0.025)
    S, se = cle_slope(Pv, n_paths=20000, dt=0.005)
    k = lna(Pv)
    out["conv"].append(dict(V=3000, gamma=0.025, method="CLE", S=S, se=se, lna=k["S"]))
    L.append(f"   gamma=0.025 V=3000 CLE/kernel = {S / k['S']:.3f} +- {se / k['S']:.3f}")
    L.append("")

    # 2. kernel scan over gamma (per unit volume)
    L.append("2. Kernel scan, V = 1 (everything scales with V): S^2, F, n_eff, rho, efficiency")
    L.append(f"{'gamma':>9} {'T':>9} {'S^2/V':>9} {'F/V':>9} {'n_eff/V':>9} {'rho':>6} "
             f"{'S/sqrtF':>8} {'window/T':>9}")
    out["scan"] = []
    for g in [1.0, 0.3, 0.1, 0.03, 0.01, 3e-3, 1e-3, 3e-4, 1e-4]:
        Pg = KNParams(V=1.0, gamma=g)
        k = lna(Pg, n_grid=20000)
        # window duration: n_eff / R_b at the critical point
        ic = np.argmin(np.abs(k["r"]))
        win = k["n_eff"] / k["Rb"][ic]
        row = dict(gamma=g, T=Pg.T, S2=k["S"] ** 2, F=k["F"], n_eff=k["n_eff"], rho=k["rho"],
                   eff=k["S"] / np.sqrt(k["F"]), window=win)
        out["scan"].append(row)
        L.append(f"{g:9.0e} {Pg.T:9.1f} {row['S2']:9.3f} {row['F']:9.2f} {row['n_eff']:9.3f} "
                 f"{row['rho']:6.3f} {row['eff']:8.4f} {win / Pg.T:9.4f}")
    g_arr = np.array([r["gamma"] for r in out["scan"]])
    for key in ["S2", "F", "n_eff", "eff"]:
        y = np.array([r[key] for r in out["scan"]])
        sl = np.polyfit(np.log(g_arr[-5:]), np.log(y[-5:]), 1)[0]
        out.setdefault("exponents", {})[key] = sl
    L.append("   slow-sweep exponents (last 5): " + ", ".join(
        f"{k} ~ gamma^{v:.3f}" for k, v in out["exponents"].items()))
    L.append("   prediction: S^2 ~ n_eff ~ gamma^-1/2, F ~ gamma^-1, S/sqrt(F) ~ gamma^+1/4")
    L.append("")

    # 3. listening profile in time
    L.append("3. Listening profile in time, V = 20, gamma = 0.05 (exact adjoint vs kernel)")
    Pv = KNParams(V=20, Xmax=70, gamma=0.05)
    r = solve_me(Pv, n_steps=int(Pv.T / 0.2), profile=True)
    k = lna(Pv)
    tc = (lc - Pv.lam0) / Pv.gamma
    dt = r.t[1] - r.t[0]
    peak_me = r.t[np.argmax(r.prof)]
    peak_k = k["t"][np.argmax(k["prof"])]
    fw = lambda t, y: (lambda m: t[y > m / 2][[0, -1]])(y.max())  # noqa: E731
    L.append(f"   sum(profile) dt = {r.prof.sum() * dt:.3f} (tangent S = {r.S:.3f})")
    L.append(f"   critical time t_c = {tc:.2f}; profile peak: exact {peak_me:.2f}, "
             f"kernel {peak_k:.2f}")
    L.append(f"   half-maximum window: exact {fw(r.t, r.prof)}, kernel {fw(k['t'], k['prof'])}")
    out["profile"] = dict(t=r.t.tolist(), prof=r.prof.tolist(), fdot=r.fdot.tolist(),
                          t_k=k["t"][::10].tolist(), prof_k=k["prof"][::10].tolist(),
                          tc=tc, S=r.S, F=r.F, V=Pv.V, gamma=Pv.gamma)
    L.append("")

    # 4. requirements on a scenario: see run_requirements.py (eps = dE / (2RT) convention)
    out["rho_slow"] = out["scan"][-1]["rho"]
    L.append(f"\nwall time {time.time() - t0:.1f} s")
    (OUT / "kn.json").write_text(json.dumps(out, indent=1, default=float))
    (OUT / "kn.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
