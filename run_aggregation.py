"""Decision domains: combination rules and the causal-cone requirement (results/aggregation.*).

Runs in a few seconds.
"""
from __future__ import annotations

import json
from math import log, tanh
from pathlib import Path

import numpy as np
import matplotlib
from scipy.stats import binom

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

from chiral_bound.figlang import translate  # noqa: E402

from chiral_bound.aggregation import (  # noqa: E402
    NA, YEAR, cone_events, eps_from_pved, lean_floor, required_window,
)

OUT = Path(__file__).resolve().parent / "results"
DELTA = 0.96                       # P(PV hand) = 0.98
KN_EVENTS, KN_VOL, KN_WIN = 3.0e35, 4e9 * 1e-3, 3972 * YEAR   # BULGULAR Tur 3
SCEN = {
    "KN 1985 kimyası (sürekli üretim)": KN_EVENTS / (KN_VOL * KN_WIN),
    "rasemleşme, 0.1 M, t½ = 10³ yıl": 0.1 * 1e3 * NA * log(2) / (1e3 * YEAR),
    "rasemleşme, 1 mM, t½ = 10⁵ yıl": 1e-3 * 1e3 * NA * log(2) / (1e5 * YEAR),
}
DS = {"moleküler difüzyon": 1e-9, "zayıf konveksiyon": 1e-5, "türbülanslı göl": 1e-2}


def vote(K, d1):
    p = (1 + d1) / 2
    return 2 * binom.sf(K // 2, K, p) - 1


def main():
    lines = ["Decision domains", ""]
    # 1. combination rules
    d1 = 0.05
    Ks = [1, 11, 101, 1001, 10001, 100001]
    lines.append(f"1. Combining K independent domains, each with selection d1 = {d1}")
    lines.append(f"{'K':>7} {'vote (majority)':>16} {'race (sign-blind)':>18}")
    comb_rows = []
    for K in Ks:
        v = float(vote(K, d1))
        comb_rows.append(dict(K=K, vote=v, race=d1))
        lines.append(f"{K:7d} {v:16.4f} {d1:18.4f}")
    lines.append("")
    lines.append("   Poisson nucleation race (first critical nucleus of m molecules wins): "
                 "selection = tanh(m eps), any number of sites")
    nuc = []
    for dE in (1e-13, 1e-10):
        eps = eps_from_pved(dE)
        for m in (1e2, 1e4, 1e6):
            nuc.append(dict(dE=dE, m=m, sel=tanh(m * eps)))
            lines.append(f"   PVED {dE:.0e} J/mol, m = {m:.0e}: selection {tanh(m * eps):.2e}")
    lines.append("")
    # 2. causal cone requirement
    lines.append(f"2. Causal cone, d = 3: listening window and domain size for the Lean event floor "
                 f"(delta = {DELTA})")
    cone_rows = []
    for dE in (1e-13, 1e-10):
        eps = eps_from_pved(dE)
        n = lean_floor(DELTA, eps)
        lines.append(f"   PVED {dE:.0e} J/mol: n >= {n:.3g} chiral events in one domain")
        for sname, q in SCEN.items():
            for dname, D in DS.items():
                tau, xi = required_window(n, q, D, 3)
                cone_rows.append(dict(dE=dE, scenario=sname, q=q, transport=dname, D=D,
                                      tau_yr=tau / YEAR, xi_m=xi))
                lines.append(f"     {sname:36s} q = {q:8.2e} m⁻³s⁻¹  {dname:20s} "
                             f"tau = {tau / YEAR:9.3g} yr   xi = {xi:9.3g} m")
    lines.append("")
    # 3. KN 1985 lake
    vol_cone = (8 * np.pi * 1e-9 * KN_WIN) ** 1.5
    D_need = KN_VOL ** (2 / 3) / (8 * np.pi * KN_WIN)
    n_cone_mol = cone_events(SCEN["KN 1985 kimyası (sürekli üretim)"], 1e-9, KN_WIN, 3)
    lines.append("3. KN 1985 lake: 4e9 L listening for 3972 yr as one domain")
    lines.append(f"   molecular diffusion cone volume in the window: {vol_cone:.3g} m³ "
                 f"(lake {KN_VOL:.3g} m³)")
    lines.append(f"   transport needed to make the whole lake one cone: D >= {D_need:.2g} m²/s "
                 f"(molecular 1e-9; any real lake mixing exceeds it)")
    lines.append(f"   events in a molecular-diffusion cone over the window: {n_cone_mol:.3g} "
                 f"(KN window total {KN_EVENTS:.2g})")
    text = "\n".join(lines)
    print(text)
    OUT.mkdir(exist_ok=True)
    (OUT / "aggregation.log").write_text(text + "\n")
    (OUT / "aggregation.json").write_text(json.dumps(dict(
        combination=comb_rows, nucleation=nuc, cone=cone_rows,
        kn=dict(cone_volume_m3=vol_cone, D_needed=D_need, n_cone_molecular=n_cone_mol)),
        indent=1, ensure_ascii=False))
    figure(d1)
    figure(d1, "en")


def figure(d1, lang="tr"):
    ink, muted, grid = "#151a2c", "#5d6480", "#e3e6ee"
    blues = ["#86b6ef", "#5598e7", "#256abf", "#104281"]
    plt.rcParams.update({"font.size": 9.5, "axes.edgecolor": muted, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": muted, "axes.titleweight": "bold",
                         "axes.titlesize": 10.5})
    fig, axs = plt.subplots(1, 3, figsize=(13.2, 4.1), constrained_layout=True)

    ax = axs[0]
    K = np.unique(np.round(np.logspace(0, 6, 60)).astype(int) // 2 * 2 + 1)
    ax.plot(K, [vote(k, d1) for k in K], color=blues[3], lw=2, label="oylama (çoğunluk, karışma)")
    ax.plot(K, np.full(len(K), d1), color=blues[1], lw=2, label="yarış (işarete kör kazanan)")
    ax.set_xscale("log")
    ax.set_ylim(0, 1.05)
    ax.set_xlabel("bağımsız karar alanı sayısı K")
    ax.set_ylabel("küresel seçim P(L) − P(D)")
    ax.set_title(f"Alanlar nasıl birleşiyor (alan başına {d1})")
    ax.legend(frameon=False, loc="center right", fontsize=8.5)

    Dgrid = np.logspace(-10, 0, 80)
    eps = eps_from_pved(1e-13)
    n = lean_floor(DELTA, eps)
    for col, (sname, q) in zip(blues[1:], SCEN.items()):
        taus, xis = zip(*[required_window(n, q, D, 3) for D in Dgrid])
        axs[1].plot(Dgrid, np.array(taus) / YEAR, color=col, lw=2, label=sname)
        axs[2].plot(Dgrid, xis, color=col, lw=2, label=sname)
    axs[1].set_ylabel("gereken dinleme süresi τ (yıl)")
    axs[1].set_title("Karar donmadan ne kadar beklemeli")
    axs[2].set_ylabel("karar alanının boyu ξ (m)")
    axs[2].set_title("Karar alanı ne kadar büyük olmalı")
    axs[1].legend(frameon=False, loc="upper right", fontsize=8)
    for a in axs[1:]:
        a.set_xscale("log")
        a.set_yscale("log")
        a.set_xlabel("etkin taşınım katsayısı D (m²/s)")
        a.axvline(1e-9, color=muted, lw=1, ls=":")
    axs[1].text(1.3e-9, 3e-1, "moleküler\ndifüzyon", color=muted, fontsize=8)
    axs[2].text(0.03, 0.97, "PVED 10⁻¹³ J/mol, δ = 0.96 (Lean olay tabanı), d = 3\n"
                "renkler ortadaki panelle aynı", transform=axs[2].transAxes, color=muted,
                fontsize=8, va="top")
    for a in axs:
        a.grid(True, color=grid, lw=0.6)
        a.set_axisbelow(True)
        for s in ("top", "right"):
            a.spines[s].set_visible(False)
    suffix = ""
    if lang == "en":
        translate(fig)
        suffix = "_en"
    for ext in ("png", "pdf"):
        fig.savefig(OUT / f"fig_aggregation{suffix}.{ext}", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    main()
