"""WP5: what each scenario needs to let parity violation pick the hand (P_favoured = 0.98).

Convention. A rate ratio k_L/k_D = exp(dE/RT) is a bias (1 +- eps) with eps = tanh(dE/2RT),
so eps = dE / (2RT) (T = 298.15 K). dE is the parity-violating difference that reaches the
relevant barriers; that it is of the order of the ground-state PVED is an assumption.

Event counts needed (Delta = P_L - P_D = 0.96):
  any mechanism (Wald-Wolfowitz / SPRT, random horizon):  E[n] = artanh(Delta)^2 / eps^2
  fixed number of events (voter = Lente's binomial):      n = (Phi^-1(0.98) / eps)^2
  slow passage (kernel, this work):                        n_window = (Phi^-1(0.98)/eps)^2 / rho
Closed one-batch mechanisms at macroscopic homochiral yield Y = 0.5 (run_yield.py fits):
  S = C_h N^beta_h; Gaussian regime: Delta = 2 Phi(eps S sqrt(pi/2)) - 1.
Writes results/requirements.log and .json.
"""
import json
from pathlib import Path

import numpy as np
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"
RT = 8.314462618 * 298.15
NA = 6.02214076e23
OCEAN_MOL = 1.335e21 * 1e3 / 18.015 * 1.0          # ~7.4e22 mol of ocean water (scale only)

P_FAV = 0.98
DELTA = 2 * P_FAV - 1
X = norm.ppf(P_FAV)


def main():
    y = json.loads((OUT / "yield.json").read_text())
    kn = json.loads((OUT / "kn.json").read_text())
    rho = kn["scan"][-1]["rho"]
    fits = {}
    for name in ["coop h=2", "coop h=3", "threshold"]:
        rows = [r for r in y["rows"] if r["mech"] == name]
        Ns = np.array([r["N"] for r in rows], float)
        Ss = np.array([r["S"] for r in rows])
        beta = {"coop h=2": 1 / 3, "coop h=3": 2 / 5, "threshold": 1 / 2}[name]
        fits[name] = (float(np.mean(Ss[-3:] / Ns[-3:] ** beta)), beta)
    lin = [r for r in y["rows"] if r["mech"] == "linear h=1"]

    cases = [("Lente 2006 PVED, 1e-13 J/mol", 1e-13 / (2 * RT)),
             ("Kondepudi-Nelson g = 1e-17", 1e-17),
             ("Quack 2022 PVED, 1e-11 J/mol", 1e-11 / (2 * RT)),
             ("Quack 2022 PVED, 1e-10 J/mol", 1e-10 / (2 * RT)),
             ("Hawbaker-Blackmond threshold, 1.5e-5 J/mol", 1.5e-5 / (2 * RT))]
    L = [f"Events needed for P(favoured hand) = {P_FAV} (Delta = {DELTA:.2f}); "
         f"eps = dE/(2RT); rho = {rho:.3f}",
         "Columns: optimal = any mechanism (SPRT); voter = fixed n (Lente's binomial);",
         "slow = slow-passage window; coop2/coop3/switch = closed batch at yield 0.5 (total N).",
         ""]
    hdr = f"{'case':44s} {'eps':>9} {'optimal':>9} {'voter':>9} {'slow':>9} " \
          f"{'coop2':>9} {'coop3':>9} {'switch':>9}"
    L.append(hdr)
    out = {"P_fav": P_FAV, "rho": rho, "fits": fits, "cases": []}
    for label, eps in cases:
        n_opt = (np.arctanh(DELTA) / eps) ** 2
        n_voter = (X / eps) ** 2
        n_slow = n_voter / rho
        S_need = X / (eps * np.sqrt(np.pi / 2))
        C2, b2 = fits["coop h=2"]
        C3, b3 = fits["coop h=3"]
        Ct, _ = fits["threshold"]
        n_c2 = (S_need / C2) ** (1 / b2)
        n_c3 = (S_need / C3) ** (1 / b3)
        n_sw = (np.arctanh(DELTA) / (eps * Ct)) ** 2     # threshold: Delta = tanh(eps c), c = Ct sqrt(N)
        row = dict(label=label, eps=eps, optimal=n_opt, voter=n_voter, slow=n_slow,
                   coop2=n_c2, coop3=n_c3, switch=n_sw)
        out["cases"].append(row)
        L.append(f"{label:44s} {eps:9.2e} {n_opt:9.2e} {n_voter:9.2e} {n_slow:9.2e} "
                 f"{n_c2:9.2e} {n_c3:9.2e} {n_sw:9.2e}")
    L.append("")
    L.append("In moles (divide by N_A = 6.022e23); ocean water ~ %.1e mol for scale:" % OCEAN_MOL)
    for r in out["cases"]:
        L.append(f"  {r['label']:44s} optimal {r['optimal'] / NA:9.2e} mol   "
                 f"coop2 {r['coop2'] / NA:9.2e} mol   coop3 {r['coop3'] / NA:9.2e} mol")
    L.append("")
    L.append("Linear (h = 1) autocatalysis at yield 0.5 needs alpha = kappa N = 1 seed per hand,")
    L.append("and then S ~ ln(1 + N/2): Delta = 0.96 would need ln N ~ 1/eps, i.e. never.")
    L.append("  (exact: " + ", ".join(f"N={r['N']} S={r['S']:.2f}" for r in lin) + ")")
    L.append("")
    L.append("Fitted prefactors S = C N^beta at Y = 0.5: " + ", ".join(
        f"{k}: C={v[0]:.3f}, beta={v[1]:.3f}" for k, v in fits.items()))
    (OUT / "requirements.json").write_text(json.dumps(out, indent=1))
    (OUT / "requirements.log").write_text("\n".join(L) + "\n")
    print("\n".join(L))


if __name__ == "__main__":
    main()
