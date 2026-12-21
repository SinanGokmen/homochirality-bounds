"""Rival chiral biases: the masking ceiling and what it demands (results/rival.*).

Runs in a few seconds.
"""
from __future__ import annotations

import json
from math import sqrt
from pathlib import Path

import numpy as np
import matplotlib
from scipy.special import ndtri

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

from chiral_bound.figlang import translate  # noqa: E402

from chiral_bound.aggregation import NA, YEAR, eps_from_pved  # noqa: E402
from chiral_bound.rival import (  # noqa: E402
    catalogue_table, gauss_ceiling, gauss_selection, global_vote, tie_selection,
)

OUT = Path(__file__).resolve().parent / "results"
DELTA = 0.96
Z = float(ndtri((1 + DELTA) / 2))
KN_EVENTS, KN_WIN = 3.0e35, 3972 * YEAR          # BULGULAR Tur 3
SRATIOS = [0.0, 0.3, 1.0, 3.0, 10.0, 100.0]
KS = [1, 11, 101, 1001, 10001, 100001]
SCOMMON = [0.0, 3.0, 10.0, 100.0]
S_LOCAL = 10.0


def main():
    lines = ["Rival chiral biases", ""]
    # 1. one domain: listening saturates
    lines.append("1. One domain, Gaussian persistent rival of spread s (units of eps); "
                 "selection 2 Phi(eps / sqrt(1/n + s^2)) - 1")
    lines.append("   n eps^2 :" + "".join(f"{x:>10.0e}" for x in (1e-1, 1e0, 1e1, 1e2, 1e4, 1e8))
                 + "   limit    Lean ceiling")
    sat = []
    for s in SRATIOS:
        vals = [gauss_selection(1.0, s, ne) for ne in (1e-1, 1e0, 1e1, 1e2, 1e4, 1e8)]
        lim = gauss_selection(1.0, s)
        ceil = gauss_ceiling(1.0, s) if s > 0 else float("inf")
        sat.append(dict(s_over_eps=s, values=vals, limit=lim, ceiling=ceil))
        lines.append(f"   s = {s:5.1f} eps" + "".join(f"{v:10.4f}" for v in vals)
                     + f"   {lim:.4f}   {ceil:.4f}")
    lines.append("   Listening saturates at n ~ 1/s^2: beyond that the rival, not counting noise, decides.")
    lines.append("")
    # 2. what this means for PVED
    rows = []
    for dE in (1e-13, 1e-10):
        eps = eps_from_pved(dE)
        lines.append(f"2. PVED {dE:.0e} J/mol: eps = {eps:.2e}. For selection {DELTA} even with infinite "
                     f"listening, every persistent rival in the domain must have s <= eps/z = "
                     f"{eps / Z:.1e} (z = {Z:.3f}).")
        for r in catalogue_table(dE, DELTA):
            rows.append(dict(r, dE=dE))
    lines.append("")
    lines.append("3. Rival catalogue (PVED 1e-13 J/mol). x = per-event bias on the events the rival touches.")
    lines.append(f"   {'rival':36s} {'x':>9s} {'x/eps':>9s}  requirement for PV to reach {DELTA}")
    for r in (r for r in rows if r["dE"] == 1e-13):
        if r["kind"] == "local":
            req = (f"independent patches in the domain M >= {r['M_needed']:.1e} (phi = 1), "
                   f"or touched share phi <= {r['phi_max']:.1e} for one patch")
        elif r["kind"] == "common":
            req = f"touched share phi <= {r['phi_max']:.1e} (shared sign: no averaging, any K)"
        elif r["kind"] == "fluctuating":
            req = (f"alternates dawn/dusk: cancels up to a persistent residual a*phi; "
                   f"need a*phi <= {r['phi_max']:.1e}")
        else:
            req = (f"not a rival: PV's own sign via beta electrons; overtakes PVED once "
                   f"phi >= {r['eps'] / r['x']:.1e}")
        lines.append(f"   {r['name']:36s} {r['x']:9.2e} {r['gap']:9.1e}  {req}")
    lines.append("")
    # 4. global vote with a common rival
    lines.append(f"4. Majority of K domains, local rival {S_LOCAL:g} eps in each, common rival s_c "
                 "shared by all (infinite listening)")
    lines.append("   K        :" + "".join(f"{k:>9d}" for k in KS) + "   ceiling")
    glob = []
    for sc in SCOMMON:
        vals = [global_vote(1.0, sc, S_LOCAL, np.inf, k) for k in KS]
        ceil = gauss_ceiling(1.0, sc) if sc > 0 else float("inf")
        glob.append(dict(s_common=sc, values=vals, ceiling=ceil))
        lines.append(f"   s_c = {sc:5.1f}" + "".join(f"{v:9.4f}" for v in vals) + f"   {ceil:.4f}")
    lines.append("   With a shared rival the vote stops at 2 Phi(eps/s_c) - 1: K never enters (Lean "
                 "common_rival_bound).")
    lines.append("")
    # 5. ties
    lines.append("5. Why the Lean bound needs a rival density: M patches of exactly equal strength and random "
                 "sign leave exact ties, which PV decides:")
    lines.append(f"   selection = P(tie) = {tie_selection(100):.3f} (M = 100), {tie_selection(10**6):.1e} "
                 "(M = 1e6), whatever eps. A spread of strengths at the 1e-17 level removes it.")
    lines.append("")
    # 6. KN scale
    eps13 = eps_from_pved(1e-13)
    drift = KN_EVENTS * eps13
    lines.append(f"6. Scale: PV's whole drift in the KN 1985 window is n eps = {drift:.1e} excess molecules "
                 f"({drift / NA:.1e} mol) over {KN_WIN / YEAR:.0f} yr. A persistent rival that moves the same")
    lines.append("   chemistry by that many molecules at the decisive moment matches it.")
    text = "\n".join(lines)
    print(text)
    OUT.mkdir(exist_ok=True)
    (OUT / "rival.log").write_text(text + "\n")
    (OUT / "rival.json").write_text(json.dumps(dict(
        saturation=sat, catalogue=rows, vote=glob, ks=KS, z=Z, delta=DELTA,
        tie=dict(M100=tie_selection(100), M1e6=tie_selection(10**6)), kn_drift=drift),
        indent=1, ensure_ascii=False, default=float))
    figure(rows)
    figure(rows, "en")


SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")


def gap_label(g):
    e = int(np.floor(np.log10(g)))
    return f"{g / 10 ** e:.0f}·10{str(e).translate(SUP)} ε"


def figure(rows, lang="tr"):
    ink, muted, grid = "#151a2c", "#5d6480", "#e3e6ee"
    blues = ["#0a2a55", "#104281", "#256abf", "#3f86dc", "#6fa6ea", "#9cc3f2"]
    cat = {"ortalanır (yerel / zamanla değişen işaret)": "#2a78d6",
           "ortalanmaz (ortak işaret)": "#eb6834",
           "PV'nin kendi işareti": "#1baf7a"}
    kind2cat = {"local": 0, "fluctuating": 0, "common": 1, "pv": 2}
    plt.rcParams.update({"font.size": 9.5, "axes.edgecolor": muted, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": muted, "axes.titleweight": "bold",
                         "axes.titlesize": 10.5})
    fig, axs = plt.subplots(1, 3, figsize=(14.2, 4.4), constrained_layout=True,
                            gridspec_kw=dict(width_ratios=[1, 1, 1.25]))

    ax = axs[0]
    ne = np.logspace(-2, 8, 200)
    for col, s in zip(blues, [0.0, 1.0, 3.0, 10.0, 30.0, 100.0]):
        ax.plot(ne, [gauss_selection(1.0, s, x) for x in ne], color=col, lw=2,
                label="rakip yok" if s == 0 else f"s = {s:g} ε")
    ax.set_xscale("log")
    ax.set_ylim(0, 1.05)
    ax.set_xlabel("dinlenen olay sayısı × ε²")
    ax.set_ylabel("alan içi seçim P(L) − P(D)")
    ax.set_title("Kalıcı rakip dinlemeyi doyuruyor")
    ax.legend(frameon=False, loc="upper right", bbox_to_anchor=(1.0, 0.6), fontsize=8.3)

    ax = axs[1]
    K = np.unique(np.round(np.logspace(0, 5, 40)).astype(int) // 2 * 2 + 1)
    for col, sc in zip(blues[:4], SCOMMON):
        v = [global_vote(1.0, sc, S_LOCAL, np.inf, int(k)) for k in K]
        ax.plot(K, v, color=col, lw=2, label="ortak rakip yok" if sc == 0 else f"ortak rakip s_c = {sc:g} ε")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_ylim(3e-3, 1.5)
    ax.set_xlabel("oylayan karar alanı sayısı K")
    ax.set_ylabel("küresel seçim")
    ax.set_title("Ortak rakip oylamayı da durduruyor")
    ax.legend(frameon=False, loc="lower right", fontsize=8.3)
    ax.text(0.03, 0.97, f"her alanda yerel rakip {S_LOCAL:g} ε", transform=ax.transAxes,
            color=muted, fontsize=8, va="top")

    ax = axs[2]
    r13 = [r for r in rows if r["dE"] == 1e-13]
    r13 = sorted(r13, key=lambda r: r["x"])
    eps = r13[0]["eps"]
    ys = np.arange(len(r13))
    for y, r in zip(ys, r13):
        c = list(cat.values())[kind2cat[r["kind"]]]
        ax.plot([eps, r["x"]], [y, y], color=grid, lw=3, solid_capstyle="round", zorder=1)
        ax.scatter([r["x"]], [y], s=70, color=c, edgecolor="white", linewidth=2, zorder=3)
        ax.text(r["x"] / 3, y + 0.28, gap_label(r["gap"]), color=muted, fontsize=7.5, ha="right")
    ax.axvline(eps, color=ink, lw=1.2)
    ax.text(eps * 1.6, len(r13) - 0.45, "PVED 10⁻¹³ J/mol\nε = 2·10⁻¹⁷", color=ink, fontsize=8, va="top")
    ax.set_yticks(ys, [r["name"] for r in r13])
    ax.set_xscale("log")
    ax.set_xlim(5e-19, 3)
    ax.set_ylim(-2.4, len(r13) - 0.2)
    ax.set_xlabel("etkilediği olay başına yanlılık x")
    ax.set_title("Bilinen kiral etkiler PV'den kaç kat büyük")
    for lab, c in cat.items():
        ax.scatter([], [], s=50, color=c, label=lab)
    ax.legend(frameon=False, loc="lower right", fontsize=7.8)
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
        fig.savefig(OUT / f"fig_rival{suffix}.{ext}", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    main()
