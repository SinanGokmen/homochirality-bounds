"""Equilibrium vs kinetic listening: selection, events and dissipation (results/entropic.*).

Scan of the Curie-Weiss aggregate model (chiral_bound/entropic.py) at eps = 0.01, plus the
closed-form requirements at physical PVED values. Runs in a few seconds.
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

from chiral_bound.figlang import translate  # noqa: E402

from chiral_bound.entropic import (  # noqa: E402
    equilibrium, n_min, n_relax, physical_requirements, mf_barrier, mf_magnetisation,
    events_to_fraction,
)

OUT = Path(__file__).resolve().parent / "results"
EPS = 0.01
JS = [0.0, 0.9, 1.2, 1.5]
MS = [17, 33, 65, 129, 257]
R, T = 8.314462618, 298.15


def main():
    rows = []
    for J in JS:
        for m in MS:
            eq = equilibrium(m, J, EPS)
            n90, how = events_to_fraction(m, J, EPS)
            nfloor = n_min(0.9 * eq["delta_eq"], EPS)
            rows.append(dict(eq, n_relax=n_relax(m, J, EPS), n90=n90, n90_method=how,
                             n_floor90=nfloor,
                             event_eff=nfloor / n90, diss_eff=eq["sigma_lb"] / eq["sigma_relax"]))

    phys = []
    for dE in (1e-13, 1e-10):
        eps = dE / (2 * R * T)
        phys.append(dict(dE_J_per_mol=dE, **physical_requirements(eps)))

    lines = [f"eps = {EPS}, readout sign(c), start = racemic reference equilibrium", ""]
    hdr = (f"{'J':>4} {'m':>4} {'Var0/m':>7} {'delta_eq':>8} {'Sigma':>8} {'Sig_lb':>8} "
           f"{'diss_eff':>8} {'n90':>10} {'floor90':>9} {'ev_eff':>8}")
    lines.append(hdr)
    for r in rows:
        lines.append(f"{r['J']:4.1f} {r['m']:4d} {r['var0_per_m']:7.2f} {r['delta_eq']:8.4f} "
                     f"{r['sigma_relax']:8.4f} {r['sigma_lb']:8.4f} {r['diss_eff']:8.3f} "
                     f"{r['n90']:10.3g} {r['n_floor90']:9.3g} {r['event_eff']:8.3g}"
                     + ("  (two-state MFPT)" if r["n90_method"] != "exact" else ""))
    lines += ["", "Mean-field aggregate J = 1.5: M = %.4f, barrier = %.4f kT per molecule"
              % (mf_magnetisation(1.5), mf_barrier(1.5)), ""]
    lines.append("Physical PVED, target P(PV hand) = 0.98 (delta = 0.96), T = 298.15 K")
    for p in phys:
        lines.append(f"  dE = {p['dE_J_per_mol']:.0e} J/mol, eps = {p['eps']:.3e}")
        lines.append(f"    Lean event floor        n >= {p['lean_events']:.3g} events")
        lines.append(f"    threshold (SPRT)        {p['sprt_events']:.3g} events (each irreversible)")
        lines.append(f"    independent pool        N = {p['pool_molecules']:.3g} molecules = "
                     f"{p['pool_molecules'] / 6.02214076e23:.3g} mol, "
                     f"Sigma = {p['pool_sigma']:.3f} k_B")
        lines.append(f"    bistable aggregate      m = {p['aggregate_molecules']:.3g} molecules, "
                     f"Sigma = {p['aggregate_sigma']:.3f} k_B, barrier = "
                     f"{p['aggregate_barrier_kT']:.3g} kT")
        lines.append(f"    dissipation floor       {p['sigma_lb']:.3f} k_B")
    text = "\n".join(lines)
    print(text)
    OUT.mkdir(exist_ok=True)
    (OUT / "entropic.log").write_text(text + "\n")
    (OUT / "entropic.json").write_text(json.dumps(dict(scan=rows, physical=phys), indent=1))
    figure(rows)
    figure(rows, "en")


def figure(rows, lang="tr"):
    colors = {0.0: "#86b6ef", 0.9: "#5598e7", 1.2: "#256abf", 1.5: "#104281"}
    labels = {0.0: "J = 0 (bağımsız)", 0.9: "J = 0.9", 1.2: "J = 1.2", 1.5: "J = 1.5 (iki kararlı)"}
    ink, muted, grid = "#151a2c", "#5d6480", "#e3e6ee"
    plt.rcParams.update({"font.size": 9.5, "axes.edgecolor": muted, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": muted, "axes.titleweight": "bold",
                         "axes.titlesize": 10.5})
    fig, axs = plt.subplots(1, 3, figsize=(12.6, 4.0), constrained_layout=True)
    for J in JS:
        rs = [r for r in rows if r["J"] == J]
        m = [r["m"] for r in rs]
        kw = dict(color=colors[J], lw=1.8, marker="o", ms=4.5, label=labels[J])
        axs[0].plot(m, [r["delta_eq"] for r in rs], **kw)
        axs[1].plot(m, [r["event_eff"] for r in rs], **kw)
        axs[2].plot(m, [r["diss_eff"] for r in rs], **kw)
    axs[0].set_title("Dengede seçim")
    axs[0].set_ylabel("δ = P(L) − P(D)  (ε = 0.01)")
    axs[1].set_title("Olay verimi")
    axs[1].set_ylabel("Lean olay tabanı / harcanan olay")
    axs[1].set_yscale("log")
    axs[1].axhline(1, color=ink, lw=1, ls="--")
    axs[1].text(17, 1.25, "Lean tabanı", color=ink, fontsize=8.5)
    axs[2].set_title("Entropi verimi")
    axs[2].set_ylabel("−½ ln(1−δ²) / Σ")
    axs[2].axhline(1, color=ink, lw=1, ls="--")
    axs[2].axhline(2 / np.pi, color=muted, lw=1, ls=":")
    axs[2].text(17, 2 / np.pi - 0.06, "2/π", color=muted, fontsize=8.5)
    axs[2].set_ylim(0.5, 1.05)
    for ax in axs:
        ax.set_xscale("log", base=2)
        ax.set_xticks(MS, [str(x) for x in MS])
        ax.set_xlabel("kümedeki molekül sayısı m")
        ax.grid(True, color=grid, lw=0.6)
        ax.set_axisbelow(True)
        for s in ("top", "right"):
            ax.spines[s].set_visible(False)
    axs[0].legend(frameon=False, loc="upper left")
    suffix = ""
    if lang == "en":
        translate(fig)
        suffix = "_en"
    for ext in ("png", "pdf"):
        fig.savefig(OUT / f"fig_entropic{suffix}.{ext}", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    main()
