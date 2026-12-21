"""The listening diagram: per-event bias eps vs informative events heard (rho * n_listen).

Every mechanism selects the favoured hand with P = Phi(eps sqrt(rho n_listen)), and the Lean
slope bound gives rho n_listen <= E[# chiral events]. Kondepudi-Nelson 1985 and the
Hawbaker-Blackmond 2019 threshold are points on the same lines.
Writes results/fig_unified.{png,pdf}.
"""
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
ra = json.loads((R / "reanalysis.json").read_text())

INK, MUTED, GRID = "#1f1f1f", "#6b6b6b", "#e6e6e6"
plt.rcParams.update({"font.size": 8.5, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.linewidth": 0.8})
NA = 6.02214076e23
RT298 = 8.314462618 * 298.15

fig, ax = plt.subplots(figsize=(7.0, 4.4), constrained_layout=True)
eps = np.geomspace(1e-19, 1e-6, 300)
for p, ls, lw, lab in [(0.98, "-", 1.4, "P = 0.98"), (norm.cdf(1.0), "--", 0.9, "P = 0.84 (signal = noise)"),
                      (0.6, ":", 0.9, "P = 0.60")]:
    z = norm.ppf(p)
    ax.plot(eps, (z / eps) ** 2, color=INK, ls=ls, lw=lw, label=lab)
ax.legend(loc="center right", bbox_to_anchor=(1.0, 0.36), fontsize=7, frameon=False)
ax.fill_between(eps, (norm.ppf(0.98) / eps) ** 2, 1e46, color="#009E73", alpha=0.07, lw=0)
ax.text(2e-12, 1e41, "selection (P > 0.98)", fontsize=7.5, color="#007a5a")
ax.text(1.2e-17, 2e12, "chance (P ≈ 1/2)", fontsize=7.5, color=MUTED)

# PVED band, eps = dE / (2RT), 1e-13 ... 1e-10 J/mol at 25 C
lo, hi = 1e-13 / (2 * RT298), 1e-10 / (2 * RT298)
ax.axvspan(lo, hi, color="#0072B2", alpha=0.10, lw=0)
ax.text(lo * 1.15, 3e43, "parity violation\n(Lente 2006 →\nQuack 2022)", fontsize=6.8,
        color="#0072B2", va="top")

# Kondepudi-Nelson 1985
kn = ra["KN"]
e_kn = 1e-17 / 2
ax.plot([e_kn], [kn["rho"] * kn["n_window"]], marker="o", ms=7, color="#D55E00", zorder=5)
ax.plot([e_kn], [kn["F_total"]], marker="o", ms=7, mfc="white", mec="#D55E00", zorder=5)
ax.annotate("Kondepudi–Nelson 1985:\n4×10⁹ L lake, 3970-yr window\n(N = 2.01, P = 0.978)",
            xy=(e_kn, kn["rho"] * kn["n_window"]), xytext=(1.2e-15, 4e36), fontsize=6.8,
            color="#D55E00", arrowprops=dict(arrowstyle="-", color="#D55E00", lw=0.7))
ax.annotate("all events of the\n10⁴-yr sweep (bound)", xy=(e_kn, kn["F_total"]),
            xytext=(1.5e-19, 8e38), fontsize=6.5, color="#D55E00",
            arrowprops=dict(arrowstyle="-", color="#D55E00", lw=0.6))

# Hawbaker-Blackmond 2019 threshold: SNR = 1 line, ee* from the stated energies
hb = ra["HB"]
ee = np.array(hb["ee_from_E"])
ax.plot(ee, 1 / ee ** 2, color="#CC79A7", lw=4, solid_capstyle="round", zorder=5)
ax.annotate("Hawbaker–Blackmond 2019:\nSoai threshold, n ≈ 10¹⁵–10¹⁷\n(coherent volume ≈ 1–8 µL)",
            xy=(ee[0], 1 / ee[0] ** 2), xytext=(2e-13, 3e12), fontsize=6.8, color="#a0508a",
            arrowprops=dict(arrowstyle="-", color="#a0508a", lw=0.7))

# Soai-like listening density -> volumes
dens = np.array(hb["c_commit"]) * NA        # listening molecules per litre (range)
for V, lab in [(1e-5, "Soai, 10 µL"), (2.5e6, "Soai, Olympic pool"), (1e12, "Soai, 1 km³")]:
    y = V * np.sqrt(dens[0] * dens[1])
    ax.axhline(y, color="#a0508a", lw=0.6, ls=(0, (1, 2)))
    ax.text(3.5e-7, y * 1.6, lab, fontsize=6.5, color="#a0508a", ha="right")

ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(1e-19, 1e-6); ax.set_ylim(1e10, 1e45)
ax.set_xlabel(r"bias per chiral event  $\varepsilon$  ($\approx\Delta E/2RT$)")
ax.set_ylabel(r"informative events heard  $\rho\, n_{\rm listen}$  ($\leq E[\#\,$chiral events$]$)")
ax.set_title(r"One law for all mechanisms:  $P_{\rm favoured}=\Phi\!\left(\varepsilon\sqrt{\rho\,n_{\rm listen}}\right)$",
             loc="left", fontsize=9, color=INK)
ax.grid(True, which="major", color=GRID, lw=0.6)
for ext in ("png", "pdf"):
    fig.savefig(R / f"fig_unified.{ext}", dpi=220)
print("ok")
