"""Overview figure: the three conditions under which parity violation can pick the hand of life.

Writes results/overview_en.png and results/overview_tr.png (2400 x 1600, for sharing) and
paper/figures/fig_overview.pdf (English, Fig. 1 of the paper). Runs in a few seconds.

Top band: what the question is (mirror-image alanine, life uses one hand, the weak force tilts
chiral reactions by ~2 parts in 1e17, shown as a balance whose tilt cannot be seen). The sign of the
PVED for amino acids is disputed, so the figure gives only its size.
"""
from __future__ import annotations

from math import expm1, log1p
from pathlib import Path

import numpy as np
import matplotlib
from scipy.stats import binom

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle, FancyBboxPatch, Polygon  # noqa: E402
from matplotlib.transforms import Bbox  # noqa: E402

from chiral_bound.aggregation import eps_from_pved  # noqa: E402
from chiral_bound.rival import catalogue_table  # noqa: E402

ROOT = Path(__file__).resolve().parent
INK, MUTED, GRID, CARD, BG = "#151a2c", "#5d6480", "#e3e6ee", "#f3f5f9", "#ffffff"
BLUE, ORANGE, AQUA = "#2a78d6", "#eb6834", "#1baf7a"
ATOM = {"C": "#3d4250", "N": "#2a78d6", "O": "#e34948", "Me": "#7c8293", "H": "#ffffff"}
EPS = eps_from_pved(1e-13)

TXT = {
    "en": dict(
        title="Can parity violation choose the hand of life?",
        intro=["Many molecules of life come in two mirror-image\nforms, L and D, like left and right hands.",
               "Life uses only one form: L amino acids, D sugars.",
               "The weak nuclear force (parity violation) tilts every\n"
               "chiral reaction, but only by about 2 parts in 10¹⁷."],
        mol=["L-alanine", "D-alanine"], mirror="mirror", life="used by life",
        tilt="0.000 000 000 000 000 02", tilt2="tilt: invisible at any scale",
        lead="So small a tilt can pick the hand only if three conditions hold at once:",
        h=["LISTEN", "LOCK IN SLOWLY", "STAY CLEAN"],
        claim=["One decision must hear\n≳ 10³³ chiral events",
               "If the first crystal or replicator wins,\nPV's share is ~10⁻¹³ on any planet",
               "Any lasting chiral rival caps PV;\nlistening longer cannot help"],
        x1="chiral events heard by one decision", y1="max. selection",
        forbid="forbidden for\nevery mechanism",
        flask="Soai flask (10¹⁶\nevents): ≤ 10⁻⁹", kn="Kondepudi–Nelson\nlake, 4000 years",
        x2="number of decision domains", y2="global selection", per="per domain: 0.05",
        vote="vote (mixing):\nadds up", race="race (first nucleus\nwins): stays flat",
        x3="× PV's bias per event", pv="PV",
        rivals={"CPL, alacakaranlık gökyüzü": "twilight light", "CPL, yıldız oluşum bölgesi": "nebula light",
                "Kiral kalsit yüzü (adsorpsiyon)": "mineral faces", "Meteoritik izovalin": "meteorites",
                "Manyetit CISS (kristallenme)": "magnetite"},
        shared="shared sign: never averages out", local="local sign: averages, slowly",
        lean="✓ proven in Lean 4",
        cost="The price: near equilibrium, storing the evidence costs ≥ 2kT per effective event (Lean).",
        foot="96 machine-checked theorems in Lean 4 · 183 numerical tests · Sinan Gökmen (İTÜ), 2026",
    ),
    "tr": dict(
        title="Parite ihlali yaşamın elini seçebilir mi?",
        intro=["Yaşamın birçok molekülü iki ayna görüntüsü\nbiçimde bulunur: L ve D, sol ve sağ el gibi.",
               "Yaşam yalnızca birini kullanır:\nL amino asitler, D şekerler.",
               "Zayıf nükleer kuvvet (parite ihlali) her kiral\n"
               "tepkimeyi eğer, ama yalnızca 10¹⁷'de 2 kadar."],
        mol=["L-alanin", "D-alanin"], mirror="ayna", life="yaşamın kullandığı",
        tilt="0,000 000 000 000 000 02", tilt2="eğim: hiçbir ölçekte görünmez",
        lead="Bu kadar küçük bir eğim eli ancak üç şart birden sağlanırsa seçebilir:",
        h=["DİNLE", "YAVAŞ KİLİTLEN", "TEMİZ KAL"],
        claim=["Tek bir karar ≳ 10³³ kiral\nolayı duymalı",
               "İlk kristal ya da replikatör kazanırsa\nPV'nin payı her gezegende ~10⁻¹³",
               "Kalıcı her kiral rakip PV'nin payını\ntavanlar; uzun dinlemek çözmez"],
        x1="tek kararın duyduğu kiral olay", y1="en büyük seçim",
        forbid="hiçbir mekanizma\nburaya giremez",
        flask="Soai şişesi (10¹⁶\nolay): ≤ 10⁻⁹", kn="Kondepudi–Nelson\ngölü, 4000 yıl",
        x2="karar alanı sayısı", y2="küresel seçim", per="alan başına: 0.05",
        vote="oylama:\ntoplanır", race="yarış (ilk çekirdek\nkazanır): artmaz",
        x3="PV'nin katı (olay başına)", pv="PV",
        rivals={"CPL, alacakaranlık gökyüzü": "alacakaranlık ışığı", "CPL, yıldız oluşum bölgesi": "nebula ışığı",
                "Kiral kalsit yüzü (adsorpsiyon)": "mineral yüzleri", "Meteoritik izovalin": "meteoritler",
                "Manyetit CISS (kristallenme)": "manyetit"},
        shared="ortak işaret: hiç ortalanmaz", local="yerel işaret: yavaşça ortalanır",
        lean="✓ Lean 4'te kanıtlandı",
        cost="Bedeli: dengeye yakın, kanıtı saklamak etkin olay başına ≥ 2kT (Lean).",
        foot="Lean 4'te makineyle doğrulanmış 96 teorem · 183 sayısal test · Sinan Gökmen (İTÜ), 2026",
    ),
}


def lean_bound(n):
    eta = EPS * EPS / (1 - EPS) ** 2
    return np.minimum(1.0, np.sqrt(np.array([expm1(min(k * log1p(eta), 50.0)) for k in n])))


def style(ax):
    ax.set_zorder(5)
    ax.set_facecolor(CARD)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(MUTED)
    ax.tick_params(colors=MUTED, labelsize=11)
    ax.grid(True, color=GRID, lw=0.8)
    ax.set_axisbelow(True)


def ball(ax, x, y, r, color, label="", z=3, fs=10):
    ax.add_patch(Circle((x, y), r, facecolor=color, edgecolor=INK if color == "#ffffff" else "white",
                        lw=1.6, zorder=z))
    ax.add_patch(Circle((x - 0.32 * r, y + 0.32 * r), 0.28 * r, facecolor="white", alpha=0.35,
                        edgecolor="none", zorder=z + 0.01))
    if label:
        ax.text(x, y, label, ha="center", va="center", fontsize=fs, weight="bold", zorder=z + 0.02,
                color=INK if color == "#ffffff" else "white")


def alanine(ax, cx, cy, s=1.0, mirror=False):
    """Ball-and-stick alanine: COOH up, NH2 lower right, CH3 toward the viewer (lower left), H away
    from it (left). With H away, NH2 -> COOH -> CH3 runs anticlockwise: (S), i.e. L-alanine.
    mirror=True draws D-alanine."""
    m = 1 if mirror else -1
    groups = [  # (dx, dy, radius, colour, label, z): back first, front last
        (0.82, 0.18, 0.26, ATOM["H"], "H", 1),
        (0.0, 1.0, 0.46, ATOM["O"], "COOH", 3),
        (-0.92, -0.48, 0.36, ATOM["N"], "NH₂", 3),
        (0.45, -0.78, 0.46, ATOM["Me"], "CH₃", 5),
    ]
    for dx, dy, r, col, lab, z in groups:
        lw = 7 if z == 5 else (3.5 if z == 1 else 5.5)
        ax.plot([cx, cx + m * dx * s], [cy, cy + dy * s], color="#9aa0ae", lw=lw, solid_capstyle="round",
                zorder=z - 0.5 if z != 5 else 4.4)
    ball(ax, cx, cy, 0.30 * s, ATOM["C"], "C", z=4.6)
    for dx, dy, r, col, lab, z in groups:
        ball(ax, cx + m * dx * s, cy + dy * s, r * s, col, lab, z=z, fs=8 if len(lab) > 3 else (9 if len(lab) > 2 else 10))


def balance(ax, T):
    ax.add_patch(Polygon([[-0.32, -0.95], [0.32, -0.95], [0, -0.05]], closed=True, facecolor=INK,
                         edgecolor="none", zorder=2))
    ax.plot([-1.9, 1.9], [0, 0], color=INK, lw=4, solid_capstyle="round", zorder=3)
    ax.add_patch(Circle((0, 0), 0.07, facecolor="white", edgecolor=INK, lw=2, zorder=4))
    for x, lab in ((-1.6, "L"), (1.6, "D")):
        ax.plot([x - 0.45, x, x + 0.45], [-0.75, 0, -0.75], color=MUTED, lw=1.2, zorder=2)
        ax.add_patch(FancyBboxPatch((x - 0.6, -0.95), 1.2, 0.2, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=MUTED, edgecolor="none", zorder=3))
        ax.text(x, -0.48, lab, ha="center", va="center", fontsize=15, weight="bold", color=INK, zorder=4)
    ax.text(0, 0.62, T["tilt"], ha="center", va="center", fontsize=12, color=ORANGE, weight="bold")
    ax.text(0, 0.3, T["tilt2"], ha="center", va="center", fontsize=10.5, color=MUTED)


def draw(lang: str):
    T = TXT[lang]
    plt.rcParams.update({"font.family": "DejaVu Sans", "axes.labelcolor": INK, "axes.labelsize": 12})
    fig = plt.figure(figsize=(12, 8), dpi=200, facecolor=BG)
    fig.text(0.035, 0.952, T["title"], fontsize=27, weight="bold", color=INK, va="center")

    # --- intro band: what the question is ---
    b0, b1 = 0.665, 0.905
    fig.patches.append(FancyBboxPatch((0.035, b0), 0.93, b1 - b0, boxstyle="round,pad=0,rounding_size=0.012",
                                      transform=fig.transFigure, facecolor=CARD, edgecolor="none", zorder=-10))
    ax = fig.add_axes([0.04, b0 + 0.005, 0.30, b1 - b0 - 0.01])
    ax.set_xlim(-3.1, 3.1)
    ax.set_ylim(-2.05, 1.75)
    ax.set_aspect("equal")
    ax.axis("off")
    alanine(ax, -1.55, 0.05, 0.95)
    alanine(ax, 1.55, 0.05, 0.95, mirror=True)
    ax.plot([0, 0], [-1.35, 1.35], color=MUTED, lw=1.5, ls=(0, (4, 3)))
    ax.text(0, 1.55, T["mirror"], ha="center", va="center", fontsize=10.5, color=MUTED)
    ax.text(-1.55, -1.5, T["mol"][0], ha="center", va="center", fontsize=11.5, weight="bold", color=INK)
    ax.text(1.55, -1.5, T["mol"][1], ha="center", va="center", fontsize=11.5, weight="bold", color=INK)
    ax.text(-1.55, -1.85, "✓ " + T["life"], ha="center", va="center", fontsize=10.5, color=AQUA, weight="bold")
    nlines = sum(s.count("\n") + 1 for s in T["intro"])
    gap = (b1 - b0 - 0.05 - 0.0285 * nlines) / (len(T["intro"]) - 1)
    y = b1 - 0.025
    for line in T["intro"]:
        fig.text(0.355, y, line, fontsize=12.5, color=INK, va="top", linespacing=1.3)
        fig.text(0.343, y - 0.002, "•", fontsize=13, color=BLUE, va="top", weight="bold")
        y -= 0.0285 * (line.count("\n") + 1) + gap
    ax = fig.add_axes([0.735, b0 + 0.01, 0.22, b1 - b0 - 0.02])
    ax.set_xlim(-2.3, 2.3)
    ax.set_ylim(-1.15, 1.0)
    ax.set_aspect("equal")
    ax.axis("off")
    balance(ax, T)

    fig.text(0.035, 0.632, T["lead"], fontsize=14, color=INK, weight="bold", va="center")

    # --- three cards ---
    left, gap, top, bot = 0.035, 0.022, 0.60, 0.105
    w = (1 - 2 * left - 2 * gap) / 3
    xs = [left + i * (w + gap) for i in range(3)]
    for i, x in enumerate(xs):
        fig.patches.append(FancyBboxPatch((x, bot), w, top - bot, boxstyle="round,pad=0,rounding_size=0.012",
                                          transform=fig.transFigure, facecolor=CARD, edgecolor="none",
                                          zorder=-10))
        fig.text(x + 0.027, top - 0.04, f" {i + 1} ", fontsize=14, weight="bold", color="white",
                 ha="center", va="center", bbox=dict(boxstyle="circle,pad=0.25", fc=INK, ec="none"))
        fig.text(x + 0.056, top - 0.04, T["h"][i], fontsize=17, weight="bold", color=INK, va="center")
        fig.text(x + 0.018, top - 0.078, T["claim"][i], fontsize=12.5, color=INK, va="top", linespacing=1.35)
        fig.text(x + w - 0.014, bot + 0.017, T["lean"], fontsize=10.5, color=AQUA, weight="bold",
                 ha="right", va="center")

    ah, ab = 0.185, 0.252          # axes height and bottom
    # 1. listen
    ax = fig.add_axes([xs[0] + 0.058, ab, w - 0.074, ah])
    style(ax)
    n = np.logspace(10, 40, 400)
    b = lean_bound(n)
    ax.fill_between(n, b, 1.08, color=ORANGE, alpha=0.13, lw=0)
    ax.plot(n, b, color=INK, lw=2.4)
    ax.text(3e11, 0.55, T["forbid"], color=ORANGE, fontsize=11.5, weight="bold", va="center")
    ax.scatter([1e16], [lean_bound([1e16])[0]], s=70, color=BLUE, zorder=3, edgecolor="white", lw=1.5)
    ax.annotate(T["flask"], (1e16, 0.0), (3e11, 0.2), color=INK, fontsize=10.5, va="center",
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=1, shrinkB=4))
    ax.scatter([3e35], [0.96], s=70, color=BLUE, zorder=3, edgecolor="white", lw=1.5)
    ax.annotate(T["kn"], (3e35, 0.96), (3e11, 0.85), color=INK, fontsize=10.5, va="center",
                arrowprops=dict(arrowstyle="-", color=MUTED, lw=1, shrinkB=4))
    ax.axvline(1.6e33, color=MUTED, lw=1, ls=(0, (3, 3)))
    ax.set_xscale("log")
    ax.set_xlim(1e10, 1e40)
    ax.set_ylim(0, 1.08)
    ax.set_xticks([1e10, 1e20, 1e30, 1e40])
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel(T["x1"])
    ax.set_ylabel(T["y1"])

    # 2. lock in slowly
    ax = fig.add_axes([xs[1] + 0.058, ab, w - 0.074, ah])
    style(ax)
    K = np.unique(np.round(np.logspace(0, 5, 60)).astype(int) // 2 * 2 + 1)
    d1 = 0.05
    vote = 2 * binom.sf(K // 2, K, (1 + d1) / 2) - 1
    ax.plot(K, vote, color=BLUE, lw=2.6)
    ax.plot(K, np.full(len(K), d1), color=ORANGE, lw=2.6)
    ax.text(9e4, 0.52, T["vote"], color=BLUE, fontsize=11.5, weight="bold", va="center", ha="right")
    ax.text(1.4, 0.93, T["per"], color=MUTED, fontsize=9.5, va="center")
    ax.text(9e4, 0.2, T["race"], color=ORANGE, fontsize=11.5, weight="bold", va="center", ha="right")
    ax.set_xscale("log")
    ax.set_xlim(1, 1e5)
    ax.set_ylim(0, 1.08)
    ax.set_xticks([1, 1e1, 1e2, 1e3, 1e4, 1e5])
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel(T["x2"])
    ax.set_ylabel(T["y2"])

    # 3. stay clean
    ax = fig.add_axes([xs[2] + 0.125, ab, w - 0.141, ah])
    style(ax)
    rows = [r for r in catalogue_table(1e-13, 0.96) if r["name"] in T["rivals"]]
    rows.sort(key=lambda r: r["gap"])
    for y, r in enumerate(rows):
        c = ORANGE if r["kind"] == "common" else BLUE
        ax.plot([1, r["gap"]], [y, y], color=GRID, lw=4, solid_capstyle="round", zorder=1)
        ax.scatter([r["gap"]], [y], s=80, color=c, edgecolor="white", lw=1.5, zorder=3)
    ax.axvline(1, color=INK, lw=2)
    ax.text(2.5, len(rows) - 0.35, T["pv"], color=INK, fontsize=11.5, weight="bold", va="center")
    ax.set_yticks(range(len(rows)), [T["rivals"][r["name"]] for r in rows], fontsize=11, color=INK)
    ax.set_xscale("log")
    ax.set_xlim(0.3, 1e18)
    ax.set_xticks([1, 1e6, 1e12, 1e18])
    ax.set_ylim(-0.6, len(rows) - 0.3)
    ax.grid(False, axis="y")
    ax.set_xlabel(T["x3"])
    fig.text(xs[2] + 0.018, bot + 0.074, "●", color=ORANGE, fontsize=12, va="center")
    fig.text(xs[2] + 0.036, bot + 0.074, T["shared"], color=INK, fontsize=10.5, va="center")
    fig.text(xs[2] + 0.018, bot + 0.05, "●", color=BLUE, fontsize=12, va="center")
    fig.text(xs[2] + 0.036, bot + 0.05, T["local"], color=INK, fontsize=10.5, va="center")

    fig.text(0.035, 0.068, T["cost"], fontsize=13, color=INK, va="center")
    fig.text(0.035, 0.03, T["foot"], fontsize=11, color=MUTED, va="center")
    return fig


def main():
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "paper" / "figures").mkdir(parents=True, exist_ok=True)
    for lang in ("en", "tr"):
        fig = draw(lang)
        fig.savefig(ROOT / "results" / f"overview_{lang}.png", dpi=200, facecolor=BG)
        if lang == "en":   # paper version: without the title line and the author footer
            W, H = fig.get_size_inches()
            fig.savefig(ROOT / "paper" / "figures" / "fig_overview.pdf", facecolor=BG,
                        bbox_inches=Bbox([[0.15, 0.048 * H], [W - 0.15, 0.915 * H]]))
        plt.close(fig)


if __name__ == "__main__":
    main()
