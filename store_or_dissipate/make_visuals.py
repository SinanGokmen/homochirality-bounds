"""Explanatory figures of 'Store or dissipate'. Deterministic.
Run from the folder that holds make_overview.py: python paper2/make_visuals.py"""
import sys, logging
from pathlib import Path
import numpy as np
logging.disable(logging.WARNING)
H = Path(__file__).resolve().parent; sys.path.insert(0, str(H.parent))
from make_overview import alanine
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Wedge, Circle, Polygon, FancyArrowPatch
INK, MUT, CARD, LIN = "#151a2c", "#5d6480", "#f3f5f9", "#c9cede"
B, O, G = "#2a78d6", "#eb6834", "#1baf7a"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 11, "pdf.fonttype": 42, "axes.linewidth": .8,
                     "axes.edgecolor": MUT, "xtick.color": MUT, "ytick.color": MUT, "mathtext.fontset": "dejavusans"})
def save(fig, name):
    fig.savefig(H/f"figures/{name}.pdf"); fig.savefig(H/f"figures/{name}.png", dpi=200); plt.close(fig)
def blank(fig, r, xl, yl, eq=True):
    a = fig.add_axes(r); a.set_xlim(*xl); a.set_ylim(*yl); a.axis("off")
    if eq: a.set_aspect("equal")
    return a

def overview():
    rng = np.random.default_rng(3); fig = plt.figure(figsize=(11, 7.4))
    bg = blank(fig, [0, 0, 1, 1], (0, 11), (0, 7.4))
    # top band: the question
    a = blank(fig, [.02, .66, .33, .33], (-3.2, 3.2), (-2.0, 1.9))
    alanine(a, -1.6, .15, 1.0); alanine(a, 1.6, .15, 1.0, mirror=True); a.plot([0, 0], [-1.3, 1.6], color=MUT, lw=1.3, ls=(0, (5, 4)))
    a.text(-1.6, -1.75, "L-alanine", ha="center", color=B, weight="bold", fontsize=13); a.text(1.6, -1.75, "D-alanine", ha="center", color=O, weight="bold", fontsize=13)
    a.text(0, 1.72, "mirror", ha="center", color=MUT, fontsize=10)
    bg.text(4.15, 6.95, "Parity violation whispers.", fontsize=19, weight="bold", color=INK, va="center")
    bg.text(4.15, 6.42, "The two hands differ in energy by about $10^{-17}\\,k_BT$. One event says almost\nnothing: a decision must remember some $10^{33}$ of them.", fontsize=12, color=INK, va="center", linespacing=1.4)
    bg.text(4.15, 5.55, "Where can that memory be kept?", fontsize=15, weight="bold", color=G, va="center")
    for x, col, ttl, sub in ((.2, B, "STORE", "in the chirality of the flask itself"), (5.6, O, "DISSIPATE", "in a separate record, paid with entropy")):
        bg.add_patch(FancyBboxPatch((x, .15), 5.2, 4.85, boxstyle="round,pad=0,rounding_size=.12", fc=CARD, ec=col, lw=1.4))
        bg.text(x+.25, 4.65, ttl, fontsize=16, weight="bold", color=col, va="center"); bg.text(x+.25, 4.27, sub, fontsize=11.5, color=INK, va="center")
    # flask with an excess of L
    f = blank(fig, [.035, .23, .15, .33], (-1.5, 1.5), (-1.6, 2.2))
    f.add_patch(Polygon([(-.32, 2.0), (-.32, .9), (-1.3, -1.1), (-1.1, -1.4), (1.1, -1.4), (1.3, -1.1), (.32, .9), (.32, 2.0)], closed=False, fill=False, ec=INK, lw=1.8, joinstyle="round"))
    f.plot([-.42, .42], [2.0, 2.0], color=INK, lw=1.8); P = []
    while len(P) < 46:
        q = np.array([rng.uniform(-1.15, 1.15), rng.uniform(-1.27, .35)])
        if abs(q[0]) < .32+(.9-q[1])*.49-.14 and all(np.hypot(*(q-p)) > .205 for p in P): P.append(q)
    for i, p in enumerate(P): f.add_patch(Circle(p, .092, fc=B if i < 27 else O, ec="white", lw=.4))
    # wide excursions of c near criticality
    t = np.linspace(-3, .9, 600); dt = t[1]-t[0]; c = np.zeros((9, 600)); c[:, 0] = rng.normal(0, .4, 9)
    for i in range(599): c[:, i+1] = c[:, i]+t[i]*c[:, i]*dt+np.sqrt(dt)*rng.normal(size=9)
    a = fig.add_axes([.235, .255, .235, .265], facecolor=CARD); k = int(np.argmax(c[:, -1]))
    for j in range(9): a.plot(t, c[j], color=B if j == k else LIN, lw=1.7 if j == k else .9, zorder=3 if j == k else 2)
    a.axhline(0, color=MUT, lw=.7); a.axvline(0, color=MUT, lw=.8, ls=(0, (4, 3))); m = np.abs(c).max()*1.08; a.set(xlim=(-3, .9), ylim=(-m, m), xticks=[], yticks=[])
    a.set_title("excess #L − #D", fontsize=10.5, color=INK, loc="left", pad=4); a.set_xlabel("time", fontsize=10, color=MUT, labelpad=3)
    a.text(-.08, -m*.93, "critical\npoint", ha="right", fontsize=9, color=MUT)
    bg.text(.45, 1.2, "price", fontsize=11, weight="bold", color=B); bg.text(1.35, 1.2, "a large, slowly relaxing excess", fontsize=11, color=INK)
    bg.text(.45, .82, "limit", fontsize=11, weight="bold", color=B); bg.text(1.35, .82, r"slope $\leq 2\,\sqrt{\mathrm{Var}\,c}$  with  $c$ = #L − #D", fontsize=11, color=INK)
    bg.text(.45, .44, "example", fontsize=11, weight="bold", color=B); bg.text(1.45, .44, "Kondepudi–Nelson slow passage", fontsize=11, color=INK)
    # counter: up through L, down through D
    d = blank(fig, [.525, .23, .2, .33], (-1.9, 1.9), (-1.75, 1.75)); ys = [-1.3, 0, 1.3]
    for y in ys: d.add_patch(FancyBboxPatch((-.38, y-.17), .76, .34, boxstyle="round,pad=0,rounding_size=.08", fc="white", ec=INK, lw=1.3, zorder=4))
    for y, s in zip(ys, ("n−1", "n", "n+1")): d.text(0, y, s, ha="center", va="center", fontsize=10, zorder=5, color=INK)
    for y in ys[:2]:
        for sx, col, s, (y0, y1) in ((-1, B, "L", (y+.1, y+1.2)), (1, O, "D", (y+1.2, y+.1))):
            mid = (sx*1.05, y+.65)
            for p, q in (((sx*.42, y0), mid), (mid, (sx*.42, y1))):
                d.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=11, lw=1.5, color=col, shrinkA=0 if p != mid else 9, shrinkB=0 if q != mid else 9))
            d.add_patch(Circle(mid, .23, fc=col, ec="white", zorder=4)); d.text(*mid, s, ha="center", va="center", color="white", fontsize=10, weight="bold", zorder=5)
    # threshold trajectory
    r2 = np.random.default_rng(11); w = [0]
    while abs(w[-1]) < 14: w.append(w[-1]+r2.choice([-1, 1]))
    w = np.array(w); w = w if w[-1] > 0 else -w
    a = fig.add_axes([.735, .255, .235, .265], facecolor=CARD); a.step(range(len(w)), w, color=INK, lw=1.2)
    a.axhline(14, color=B, lw=1.6); a.axhline(-14, color=O, lw=1.6); a.axhline(0, color=MUT, lw=.7)
    a.text(len(w)*.02, 11, "decide L", color=B, fontsize=10, va="center"); a.text(len(w)*.98, -11.6, "decide D", color=O, fontsize=10, va="center", ha="right"); a.plot(len(w)-1, 14, "o", color=B, ms=7, mec="white")
    a.set(xlim=(0, len(w)*1.04), ylim=(-16.5, 16.5), xticks=[], yticks=[]); a.set_title("counter reading", fontsize=10.5, color=INK, loc="left", pad=4); a.set_xlabel("time", fontsize=10, color=MUT, labelpad=3)
    bg.text(5.85, 1.2, "price", fontsize=11, weight="bold", color=O); bg.text(6.75, 1.2, "currents that keep producing entropy Σ", fontsize=11, color=INK)
    bg.text(5.85, .82, "limit", fontsize=11, weight="bold", color=O); bg.text(6.75, .82, r"slope $\leq m\sqrt{\Sigma/2}$", fontsize=11, color=INK)
    bg.text(5.85, .44, "example", fontsize=11, weight="bold", color=O); bg.text(6.85, .44, "threshold counter (saturates the limit)", fontsize=11, color=INK)
    save(fig, "fig_overview")

def clock():
    rng = np.random.default_rng(5); fig = plt.figure(figsize=(11, 3.3))
    a = blank(fig, [.005, .02, .25, .9], (-.35, 3.3), (-1.75, 1.75), eq=False)
    for y, s, col in ((1, "L  +1", B), (0, "achiral  0", MUT), (-1, "D  −1", O)):
        a.plot([.95, 3.2], [y, y], color=LIN, lw=1); a.text(.86, y, s, ha="right", va="center", color=col, fontsize=10.5, weight="bold")
    def step(x, y0, y1, c0, c1, lab):
        a.add_patch(FancyArrowPatch((x, y0), (x, y1), arrowstyle="-|>", mutation_scale=13, lw=1.8, color=INK, shrinkA=8, shrinkB=8))
        a.plot([x], [y0], "o", ms=11, color=c0, zorder=4); a.plot([x], [y1], "o", ms=11, color=c1, zorder=4)
        a.plot([x], [(y0+y1)/2], "D", ms=8, color=G, mec="white", zorder=5); a.text(x+.13, (y0+y1)/2, lab, color=G, fontsize=10.5, weight="bold", va="center" if lab != "0" else "bottom")
    step(1.25, 1, -1, B, O, "0"); step(2.0, 0, 1, "#9aa1b5", B, "+½"); step(2.75, 0, -1, "#9aa1b5", O, "−½")
    a.text(1.1, -1.42, "no evidence", ha="center", fontsize=9.5, color=INK); a.text(2.5, -1.42, "evidence", ha="center", fontsize=9.5, color=INK)
    fig.text(.012, .93, "(a) midpoints decide", fontsize=12, weight="bold", color=INK)
    n = 64; N = 420; start = rng.integers(0, n, N)+rng.random(N)     # all start on the L half
    fig.text(.27, .93, "(b) one-way clock: the past is inverted", fontsize=12, weight="bold", color=INK); fig.text(.79, .93, "(c) reversible", fontsize=12, weight="bold", color=INK)
    for j, (x0, T, lab, s) in enumerate(((.262, 0, "start", "slope 0"), (.43, .5, "quarter turn", "slope 1"), (.598, 1, "half turn", r"slope $\to$ 2"), (.80, None, "long time", "slope 1"))):
        d = blank(fig, [x0, .02, .17, .88], (-1.4, 1.4), (-1.75, 1.45))
        d.add_patch(Wedge((0, 0), 1.3, 0, 180, width=.2, fc=B, ec="white")); d.add_patch(Wedge((0, 0), 1.3, 180, 360, width=.2, fc=O, ec="white"))
        d.text(0, 1.195, "L", color="white", ha="center", va="center", weight="bold", fontsize=10); d.text(0, -1.205, "D", color="white", ha="center", va="center", weight="bold", fontsize=10)
        pos = rng.uniform(0, 2*n, N) if T is None else start+(rng.poisson(n*T, N) if T else 0)
        th = np.pi*(1-pos/n); r = rng.uniform(.5, 1.0, N); d.plot(r*np.cos(th), r*np.sin(th), "o", ms=2.6, color=INK, alpha=.6, mew=0)
        d.text(0, 0, lab.replace(" ", "\n"), ha="center", va="center", fontsize=9.5, color=MUT); d.text(0, -1.62, s, ha="center", va="center", fontsize=12.5, weight="bold", color=G)
        if j in (1, 2): d.add_patch(FancyArrowPatch((.33*np.cos(2.4), .33*np.sin(2.4)), (.33*np.cos(.7), .33*np.sin(.7)), connectionstyle="arc3,rad=-.45", arrowstyle="-|>", mutation_scale=10, color=MUT, lw=1.2))
    fig.add_artist(plt.Line2D([.785, .785], [.08, .97], color=LIN, lw=1)); fig.add_artist(plt.Line2D([.258, .258], [.08, .97], color=LIN, lw=1))
    save(fig, "fig_clock")

def frontier():
    eps, dl = 2e-17, .5; T = dl/eps; fig, a = plt.subplots(figsize=(5.4, 4.3)); x = np.logspace(29, 35, 3000)
    y = np.maximum(T-np.sqrt(x/2), 1e13); xe = 2*T*T
    a.fill_between(x[x <= xe], 1e13, y[x <= xe], color="#e6e8ef", lw=0); s = x < xe; a.plot(np.r_[x[s], xe], np.r_[y[s], 1e13], color=INK, lw=2)
    a.set(xscale="log", yscale="log", xlim=(1e29, 1e35), ylim=(1e14, 1e18), xlabel=r"entropy spent on the record, $m^2\Sigma$  ($k_B$)", ylabel="stored and relaxing excess $B$ (molecules)")
    a.text(2.2e29, 1.15e15, "forbidden for\nevery mechanism", fontsize=13, color=INK, weight="bold", va="center"); a.text(2.2e29, 3.6e14, "the whisper is lost in noise", fontsize=10, color=MUT)
    a.annotate("", (3e30, 3e17), (3e30, 2.7e16), arrowprops=dict(arrowstyle="-|>", color=B, lw=2.2)); a.text(5e30, 1.3e17, "store", color=B, fontsize=14, weight="bold", va="center")
    a.annotate("", (3e34, 6e14), (1.35e33, 6e14), arrowprops=dict(arrowstyle="-|>", color=O, lw=2.2)); a.text(1.75e33, 8.6e14, "dissipate", color=O, fontsize=14, weight="bold")
    a.spines[["top", "right"]].set_visible(False); a.tick_params(which="minor", length=0); fig.tight_layout(); save(fig, "fig_frontier")
overview(); clock(); frontier()
