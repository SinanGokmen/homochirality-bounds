"""Figures for the listening analysis.

results/fig_mechanisms.{png,pdf}   listening profiles, fixed-yield exponents, asymptotic laws
results/fig_open.{png,pdf}         slow passage: window shift, gamma scaling, efficiency
results/fig_requirements.{png,pdf} events needed vs bias, per mechanism
"""
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
mech = json.loads((R / "mech.json").read_text())
yld = json.loads((R / "yield.json").read_text())
kn = json.loads((R / "kn.json").read_text())
kx = json.loads((R / "kn_extra.json").read_text())
req = json.loads((R / "requirements.json").read_text())

INK, MUTED, GRID = "#1f1f1f", "#6b6b6b", "#e6e6e6"
# Okabe-Ito categorical order (colour-blind safe), fixed per mechanism
C = {"voter": "#0072B2", "threshold": "#009E73", "linear": "#D55E00", "coop": "#CC79A7",
     "coop3": "#E69F00"}
plt.rcParams.update({"font.size": 8.5, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.linewidth": 0.8,
                     "legend.frameon": False})


def style(ax, title):
    ax.set_title(title, loc="left", fontsize=8.5, color=INK)
    ax.grid(True, which="major", color=GRID, lw=0.6)


# ------------------------------------------------------------------ mechanisms
fig, axs = plt.subplots(1, 3, figsize=(10.5, 3.1), constrained_layout=True)
ax = axs[0]
labels = {"voter": "voter", "threshold": "threshold (c = 30)",
          "linear": r"linear, $\kappa=10^{-2}$", "coop": r"cooperative, $\kappa=10^{-3}$"}
for name in ["voter", "threshold", "linear", "coop"]:
    p = mech["profiles"][name]
    n = np.array(p["n"]); N = p["N"]
    y = np.array(p["p"]) * N / p["S"]
    ax.plot(n / N, y, color=C[name], lw=2, label=labels[name])
    if p["pred"] is not None:
        ax.plot(n / N, np.array(p["pred"]) * N / p["S"], color=INK, lw=0.8, ls="--")
ax.plot([], [], color=INK, lw=0.8, ls="--", label="kernel prediction")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_ylim(1e-2, 60)
ax.set_xlabel("chiral event n / N")
ax.set_ylabel(r"listening profile  $p_n\,N/S$")
ax.legend(fontsize=6.8, loc="lower left")
style(ax, "(a) when is the bias heard? (N = 4000)")

ax = axs[1]
names = [("linear h=1", "linear", "linear (h = 1)"), ("coop h=2", "coop", "cooperative h = 2"),
         ("coop h=3", "coop3", "cooperative h = 3"), ("threshold", "threshold", "threshold")]
for key, col, lab in names:
    rows = [r for r in yld["rows"] if r["mech"] == key]
    Ns = np.array([r["N"] for r in rows]); Ss = np.array([r["S"] for r in rows])
    b = yld["beta"][key]["last3"]
    ax.plot(Ns, Ss, color=C[col], marker="o", ms=4, lw=2,
            label=f"{lab}: slope {b:.2f}")
Ns = np.array([1000, 16000])
ax.plot(Ns, np.sqrt(Ns), color=INK, lw=1.2, ls="--", label=r"theorem $\sqrt{N}$")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlabel("molecules N (one batch)")
ax.set_ylabel(r"$S=\partial(P_L-P_D)/\partial\varepsilon$")
ax.legend(fontsize=6.8, loc="upper left")
style(ax, "(b) at fixed homochiral yield Y = 0.5")
ax.text(0.98, 0.04, r"predicted slope $(h-1)/(2h-1)$", transform=ax.transAxes, ha="right",
        fontsize=6.8, color=MUTED)

ax = axs[2]
ramp = {1e-2: "#f3b08f", 1e-3: "#eb6834", 1e-4: "#c04a1c", 1e-5: "#83300f"}
for kappa, col in ramp.items():
    # Yule needs many seeds per hand: plot only alpha = kappa N >= 3
    rl = [r for r in mech["laws"] if r["mech"] == "linear" and r["kappa"] == kappa
          and r["kappa"] * r["N"] >= 3]
    rc = [r for r in mech["laws"] if r["mech"] == "coop" and r["kappa"] == kappa]
    ax.plot([r["N"] for r in rc], [r["S"] / r["pred"] for r in rc], color=col, lw=2, marker="o",
            ms=3.5, label=rf"cooperative / $2\kappa^{{1/4}}\sqrt{{N}}$, $\kappa=10^{{{int(np.log10(kappa))}}}$")
    ax.plot([r["N"] for r in rl], [r["S"] / r["pred"] for r in rl], color=col, lw=1.2, ls=":",
            marker="s", ms=3)
ax.plot([], [], color=MUTED, lw=1.2, ls=":", marker="s", ms=3,
        label=r"linear / Yule formula ($\kappa N\geq 3$)")
ax.axhline(1, color=INK, lw=0.8)
ax.set_xscale("log")
ax.set_ylim(0.85, 1.3)
ax.set_xlabel("N")
ax.set_ylabel("exact / asymptotic law")
ax.legend(fontsize=6.5, loc="upper right")
style(ax, "(c) asymptotic laws vs exact DP")
for ext in ("png", "pdf"):
    fig.savefig(R / f"fig_mechanisms.{ext}", dpi=200)
plt.close(fig)

# ------------------------------------------------------------------ open reactor
fig, axs = plt.subplots(1, 3, figsize=(10.5, 3.1), constrained_layout=True)
ax = axs[0]
vcol = {10: "#f3b08f", 20: "#eb6834", 40: "#83300f"}
for pr in kx["profiles"]:
    t = np.array(pr["t"]); y = np.array(pr["prof"])
    ax.plot(t, y / y.max(), color=vcol[pr["V"]], lw=2, label=f"exact, V = {pr['V']}")
tk = np.array(kx["kernel"]["t"]); yk = np.array(kx["kernel"]["prof"])
ax.plot(tk, yk, color=INK, lw=1.2, ls="--", label=r"kernel (V $\to\infty$)")
ax.axvline(kx["kernel"]["tc"], color=MUTED, lw=0.8, ls=":")
ax.text(kx["kernel"]["tc"] + 0.5, 1.02, r"$t_c$", color=MUTED, fontsize=7.5)
ax.set_xlim(0, 34)
ax.set_ylim(0, 1.12)
ax.set_xlabel(r"time ($\lambda$ swept at $\gamma = 0.05$)")
ax.set_ylabel("listening profile dS/dt (normalised)")
ax.legend(fontsize=6.8, loc="upper left")
style(ax, "(a) small systems keep listening after $t_c$")

ax = axs[1]
sc = kn["scan"]
g = np.array([r["gamma"] for r in sc])
ax.plot(g, [r["F"] for r in sc], color=INK, lw=2, marker="o", ms=3.5,
        label=r"F: all biased events ($\gamma^{-1}$)")
ax.plot(g, [r["n_eff"] for r in sc], color=C["voter"], lw=2, marker="o", ms=3.5,
        label=r"$n_{\rm eff}$: events in the window ($\gamma^{-1/2}$)")
ax.plot(g, [r["S2"] for r in sc], color=C["linear"], lw=2, marker="o", ms=3.5,
        label=r"$S^2$ ($\gamma^{-1/2}$)")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlabel(r"sweep rate $\gamma = d\lambda/dt$")
ax.set_ylabel("per unit volume")
ax.legend(fontsize=6.8, loc="upper right")
style(ax, "(b) slow passage: kernel scan")

ax = axs[2]
ax.plot(g, [r["eff"] for r in sc], color=C["coop"], lw=2, marker="o", ms=3.5,
        label=r"kernel, $\propto\gamma^{1/4}$")
me = [c for c in kn["conv"] if c["method"] == "ME" and "F" in c]
ax.plot([c.get("gamma", 0.1) for c in me if c["V"] == 20],
        [c["S"] / np.sqrt(c["F"]) for c in me if c["V"] == 20], ls="none", marker="D", ms=4.5,
        color=INK, label="exact master equation, V = 20")
ax.axhline(np.sqrt(2 / np.pi), color=MUTED, lw=0.8, ls=":")
ax.text(1.2e-4, np.sqrt(2 / np.pi) + 0.02, r"perfect voter $\sqrt{2/\pi}$", fontsize=6.8,
        color=MUTED)
ax.set_xscale("log")
ax.set_ylim(0, 0.9)
ax.set_xlabel(r"sweep rate $\gamma$")
ax.set_ylabel(r"efficiency  $S/\sqrt{F}$")
ax.legend(fontsize=6.8, loc="lower right")
style(ax, "(c) slower sweeps waste more events")
for ext in ("png", "pdf"):
    fig.savefig(R / f"fig_open.{ext}", dpi=200)
plt.close(fig)

# ------------------------------------------------------------------ requirements
fig, ax = plt.subplots(figsize=(5.6, 3.6), constrained_layout=True)
eps = np.geomspace(1e-18, 1e-7, 200)
D = 2 * req["P_fav"] - 1
X = norm.ppf(req["P_fav"])
S_need = X / (eps * np.sqrt(np.pi / 2))
NA = 6.02214076e23
lines = [("any mechanism (theorem, SPRT optimum)", (np.arctanh(D) / eps) ** 2, INK, "-"),
         ("threshold switch, closed batch", (np.arctanh(D) / (eps * req["fits"]["threshold"][0])) ** 2,
          C["threshold"], "--"),
         ("cooperative h = 3, closed batch", (S_need / req["fits"]["coop h=3"][0]) ** 2.5,
          C["coop3"], "-"),
         ("cooperative h = 2 (Soai-like), closed batch", (S_need / req["fits"]["coop h=2"][0]) ** 3,
          C["coop"], "-")]
for lab, n, col, ls in lines:
    ax.plot(eps, n / NA, color=col, lw=2, ls=ls, label=lab)
RT2 = 2 * 8.314462618 * 298.15
ax.axvspan(1e-13 / RT2, 1e-10 / RT2, color="#0072B2", alpha=0.12, lw=0)
ax.text(1.3e-13 / RT2, 1e39, "PVED estimates\n(Lente 2006 →\nQuack 2022)", fontsize=6.5,
        color="#0072B2")
ax.axvline(1.5e-5 / RT2, color=MUTED, lw=0.8, ls=":")
ax.text(1.5e-5 / RT2 * 1.3, 1e40, "Hawbaker–Blackmond\nthreshold", fontsize=6.5, color=MUTED)
ax.axhline(7.4e22, color=MUTED, lw=0.8, ls="--")
ax.text(2e-18, 1.2e23 * 3, "all ocean water", fontsize=6.5, color=MUTED)
ax.axhline(1.0, color=MUTED, lw=0.6, ls=":")
ax.text(2e-18, 1.6, "1 mol", fontsize=6.5, color=MUTED)
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_ylim(1e-8, 1e45)
ax.set_xlabel(r"rate bias $\varepsilon = \Delta E/2RT$")
ax.set_ylabel("chiral events needed (mol)")
ax.legend(fontsize=6.5, loc="upper right", bbox_to_anchor=(1.0, 0.86))
style(ax, "Events needed for 98% selection of the favoured hand")
for ext in ("png", "pdf"):
    fig.savefig(R / f"fig_requirements.{ext}", dpi=200)
plt.close(fig)
print("ok")
