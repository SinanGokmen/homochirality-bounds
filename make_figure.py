"""Figure from results/scan.json -> results/fig_selection.{png,pdf}."""
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent
R = json.loads((ROOT / "results" / "scan.json").read_text())

INK, MUTED, GRID = "#1f1f1f", "#6b6b6b", "#e6e6e6"
RAMP = ["#f3b08f", "#eb6834", "#c04a1c", "#83300f"]  # weak -> strong seeding (kappa)
plt.rcParams.update({"font.size": 9, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.linewidth": 0.8})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0), constrained_layout=True)

# (a) slope vs N
Ns = np.array(sorted({r["N"] for r in R["slope"]}), dtype=float)
ax1.plot(Ns, np.sqrt(Ns), color=INK, lw=1.2, ls="--", label=r"bound $\sqrt{N}$ (Lean)")
ax1.plot(Ns, np.sqrt(2 / np.pi * Ns), color=MUTED, lw=1.0, ls=":",
         label=r"$\sqrt{2N/\pi}$")
na = R["no_amp"]
ax1.plot([r["N"] for r in na], [r["S"] for r in na], color=INK, lw=2, marker="o", ms=4,
         label="no autocatalysis")
for kappa, col in zip([1e-1, 1e-2, 1e-3, 1e-4], RAMP):
    rows = [r for r in R["slope"] if r["kappa"] == kappa]
    ax1.plot([r["N"] for r in rows], [r["S"] for r in rows], color=col, lw=2, marker="o",
             ms=4, label=rf"$k_0/k_1=10^{{{int(np.log10(kappa))}}}$")
ax1.set_xscale("log")
ax1.set_yscale("log")
ax1.set_xlabel("molecules N (= chiral reaction events)")
ax1.set_ylabel(r"$S = \partial(P_L-P_D)/\partial\varepsilon$")
ax1.set_title("(a) sensitivity to the bias", loc="left", fontsize=9, color=INK)
ax1.grid(True, which="major", color=GRID, lw=0.6)
ax1.legend(frameon=False, fontsize=7, loc="upper left")
ax1.set_ylim(0.8, 90)

# (b) S/sqrt(N) at N = 320 vs seeding ratio
rows = sorted([r for r in R["slope"] if r["N"] == 320], key=lambda r: r["kappa"])
k = np.array([r["kappa"] for r in rows])
ratio = np.array([r["S"] / np.sqrt(r["N"]) for r in rows])
ax2.axhline(1.0, color=INK, lw=1.2, ls="--")
ax2.axhline(np.sqrt(2 / np.pi), color=MUTED, lw=1.0, ls=":")
ax2.plot(k, ratio, color=RAMP[2], lw=2, marker="o", ms=5)
ax2.text(1.5e-4, 1.03, "theorem: no mechanism above this line", fontsize=7, color=INK,
         va="bottom")
ax2.text(1.5e-4, np.sqrt(2 / np.pi) + 0.02, "coin flips, no amplification", fontsize=7,
         color=MUTED, va="bottom")
ax2.annotate("strong autocatalysis:\nfirst seed decides", xy=(1e-4, ratio[0]),
             xytext=(2.2e-4, 0.25), fontsize=7, color=INK,
             arrowprops=dict(arrowstyle="-", color=MUTED, lw=0.7))
ax2.set_xscale("log")
ax2.set_xlabel(r"uncatalysed / autocatalytic rate $k_0/k_1$")
ax2.set_ylabel(r"$S/\sqrt{N}$  at N = 320")
ax2.set_ylim(0, 1.15)
ax2.set_title("(b) amplification wastes the bias", loc="left", fontsize=9, color=INK)
ax2.grid(True, which="major", color=GRID, lw=0.6)

for ext in ("png", "pdf"):
    fig.savefig(ROOT / "results" / f"fig_selection.{ext}", dpi=200)
print("ok")
