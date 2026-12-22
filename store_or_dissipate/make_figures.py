"""Figures of the paper 'Store or dissipate'. Deterministic. Run from the repository root: python store_or_dissipate/make_figures.py"""
import math, re, sys
import numpy as np
from pathlib import Path
from scipy.special import erf
import logging; logging.disable(logging.WARNING)
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
H = Path(__file__).resolve().parent; sys.path.insert(0, str(H.parent / "conj1"))
from falsify_conj1 import setup, slope, big_ring
plt.rcParams.update({"font.size": 8, "font.family": "serif", "mathtext.fontset": "cm", "axes.spines.top": False,
    "axes.spines.right": False, "axes.linewidth": .6, "axes.edgecolor": "#52514e", "xtick.color": "#52514e",
    "ytick.color": "#52514e", "pdf.fonttype": 42})
B, O, G, INK, MUT = "#2a78d6", "#eb6834", "#1baf7a", "#0b0b0b", "#52514e"
fig, ax = plt.subplots(2, 2, figsize=(7.0, 4.9)); a, b, c, d = ax.ravel()
# (a) counterexamples
def curve(K, C, ts):
    L, dL, pi, V, sig, m = setup(K, C); assert m < 1e-9 + abs(pi @ C); return np.array([slope(L, dL, pi, t) for t in ts]) / math.sqrt(V)
def four(back, fast=400., fwd=2.5, rev=False):
    K = np.zeros((4, 4))
    for x, y, f, g in ((0,2,fwd,back),(2,1,fast,fast),(1,3,fwd,back),(3,0,fwd,back)): K[x,y], K[y,x] = f, (f if rev else g)
    return K
C4 = np.array([1., 1, -1, -1]); ts = np.linspace(0, 5, 251)[1:]
def six():
    p = [1544508,12200,1549570]*2; f = [1675260,2249192,1591831]*2; g = [130418,704350,46989]*2; K = np.zeros((6,6))
    for x in range(6): K[x,(x+1)%6] = f[x]/p[x]; K[(x+1)%6,x] = g[x]/p[(x+1)%6]
    return K
K6, C6 = six(), np.array([1.,-1]*3); Kb, Cb = big_ring(64, 1e-3, 12.)
c4, c6 = curve(four(.001), C4, ts), curve(K6, C6, ts); tb = ts*64; cb = curve(Kb, Cb, tb); r4 = curve(four(0, 2.5, rev=True), C4, ts)
print(f"max S/sqrtVar: reversible {r4.max():.4f}, four {c4.max():.4f}, six {c6.max():.4f}, 254-state {cb.max():.4f}")
a.axhline(1, color=MUT, lw=.8, ls=(0,(4,3))); a.axhline(2, color=MUT, lw=.8, ls=(0,(1,2)))
a.plot(ts, r4, color=MUT, lw=1.3, label="4 states, reversible"); a.plot(ts, c4, color=O, lw=1.6, label="4 states, driven")
a.plot(ts, c6, color=G, lw=1.6, label="6 states, driven"); a.plot(tb/64, cb, color=B, lw=1.6, label="254 states, driven")
a.set(xlim=(0, 5), ylim=(0, 2.75), yticks=[0,.5,1,1.5,2], xlabel=r"time (rescaled by 64 for 254 states)", ylabel=r"$S_t/\sqrt{\mathrm{Var}\,c}$")
a.text(4.95, 2.05, "Theorem 1", color=MUT, fontsize=7, ha="right"); a.text(4.95, .06, "dashed: naive guess, Eq. (5)", color=MUT, fontsize=7, ha="right", bbox=dict(fc="white", ec="none", pad=1, alpha=.85))
a.legend(frameon=False, fontsize=6.6, loc="upper left", ncol=2, handlelength=1.2, columnspacing=1, borderaxespad=0)
# (b) KN passage, exact Gaussian solution in universal units
t = np.linspace(-3, 1.6, 300); sp = math.sqrt(math.pi)
v = np.exp(t*t)*sp/2*(1+erf(t)); u = .5*np.exp(t*t/2)*math.sqrt(math.pi/2)*(1+erf(t/math.sqrt(2))); A = math.sqrt(2/math.pi)
Ec, S = A*np.sqrt(v), A*u/np.sqrt(v)
b.plot(t, Ec, color=B, lw=1.6); b.plot(t, S, color=O, lw=1.6); b.axvline(0, color=MUT, lw=.6, ls=(0,(4,3)))
i0 = np.argmin(abs(t)); b.plot([0,0], [A*math.sqrt(sp/2), A*u[i0]/np.sqrt(v[i0])], "o", ms=0)
b.text(.12, 1.45, "stored\n$E|c|$", color=INK, fontsize=7.5); b.text(1.0, .76, r"slope $S$", color=INK, fontsize=7.5)
b.text(-.08, 1.95, "critical point", color=MUT, fontsize=7, ha="right"); b.text(-2.9, 1.2, r"$S/E|c|=1$ at equilibrium,"+"\n"+r"$1/\sqrt{2}$ at criticality", fontsize=7.5, color=INK)
b.set(xlim=(-3, 1.6), ylim=(0, 2.1), xlabel=r"passage time $\tau$", ylabel=r"units of $(R/\sqrt{B\gamma})^{1/2}$")
# (c) threshold memory
al = np.linspace(.001, 2, 200); c.plot(al, np.sqrt(np.tanh(al)/al), color=MUT, lw=1.3)
P = [tuple(map(float, re.search(r"L=\s*(\d+) alpha=([\d.]+).*ratio=([\d.]+)", l).groups())) for l in (H.parent/"conj1/saturation.log").read_text().splitlines()]
for L, x, y in P:
    c.plot(x, y, "o", ms=5, color=B, mec="white", mew=.6); c.annotate(f"{int(L)}", (x, y), xytext=(0, -10 if L != 400 else 6), textcoords="offset points", fontsize=6.5, color=INK, ha="center")
c.axhline(1, color=MUT, lw=.8, ls=(0,(1,2))); c.text(1.15, .925, r"$L\to\infty$: $\sqrt{\tanh\alpha/\alpha}$", fontsize=7.5)
c.text(.12, .72, "points: linear solves,\nlabelled by $L$", fontsize=7, color=MUT)
c.set(xlim=(0, 2), ylim=(.68, 1.03), xlabel=r"affinity per edge $\alpha$ ($k_BT$)", ylabel=r"$S/(m\sqrt{\Sigma/2})$")
# (d) N molecules
R = [tuple(map(float, re.search(r"N=(\d+): S=([\d.]+).*gauged m=[\d.]+ -> ([\d.]+), naive m=[\d.]+ -> ([\d.]+)", l).groups())) for l in (H.parent/"conj1/check_driven.log").read_text().splitlines() if "gauged" in l]
N, s, g, n = np.array(R).T
for y, col, lab in ((n, O, "one reference"), (g, B, "one reference per channel")):
    d.plot(N, y, "-o", color=col, lw=1.6, ms=4.5, mec="white", mew=.6, label=lab)
d.plot(N, s, "s", color=INK, ms=4, label=r"actual slope $S$")
d.set(xlim=(.8, 5.2), ylim=(0, 12.5), xticks=[1,2,3,4,5], xlabel=r"molecules $N$", ylabel=r"memory term $m\sqrt{\Sigma/2}$"); d.legend(frameon=False, fontsize=7, loc="upper left")
for x, l in zip((a,b,c,d), "abcd"): x.text(-.16, 1.02, f"({l})", transform=x.transAxes, fontsize=9, weight="bold")
fig.tight_layout(w_pad=2); fig.savefig(H/"figures/fig_results.pdf"); fig.savefig(H/"figures/fig_results.png", dpi=170)
