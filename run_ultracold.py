"""Audit of the ultracold PV-amplification proposal (arXiv:2606.08717) with intrinsic noise.

Writes results/ultracold.json, results/ultracold.log, results/fig_ultracold.{png,pdf}.
N0 = 1e6 points come from results/ultracold_N1e6.json (separate, slower run) if present.
"""
import json
import sys
import time
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from chiral_bound.ultracold import det_ee, gillespie_pwin, kT_hz, me_select  # noqa: E402

R = ROOT / "results"
log = []


def say(s):
    print(s, flush=True)
    log.append(s)


say(f"kT/h at 1 nK = {kT_hz(1e-9):.3f} Hz (E = h f)")

# 1. deterministic model: reproduce the paper, both sign readings
mol = {"H2Te2": (90.0, 9e2), "H2Se2": (6.0, 3e4), "HSOH": (1.2e-2, 6e7)}
det = {}
say("\n1. Deterministic rate equations, ee(0.1 s) for Lambda = 0/100/200 Hz")
for s, name in ((+1, "self-reinforcing sign (reproduces their figures)"),
                (-1, "Eqs. (27)-(28) as printed")):
    say(f"   {name}")
    for m, (e, d) in mol.items():
        v = [det_ee(e, d, L, sign=s) for L in (0, 100, 200)]
        det[f"{m}_sign{s}"] = v
        say(f"     {m:6s} " + "  ".join(f"{x:+.4f}" for x in v))
v = [det_ee(e, 10, 300, tf=3) for e in (1e-4, 1e-2)]
say(f"   their Fig. 3 claim (delta = 10 Hz, Lambda = 300 Hz, 3 s): eps = 1e-4 -> {v[0]:.4f}, 1e-2 -> {v[1]:.4f}")

# 2. validation of the master equation against exact Gillespie
say("\n2. Master equation vs exact Gillespie (N0 = 200, delta = 30 Hz, Lambda = 100 Hz)")
val = []
for eps in (0.5, 2.0):
    pm = me_select(200, eps, 30, 100, dt=1e-5)[0]
    runs = 3000
    pg = gillespie_pwin(200, eps, 30, 100, runs, seed=1)
    se = np.sqrt(pg * (1 - pg) / runs)
    val.append(dict(eps=eps, me=pm, gillespie=pg, se=se))
    say(f"   eps = {eps}: ME {pm:.4f}   Gillespie {pg:.4f} +- {se:.4f}")

# 3. selection probability vs N0
series = {
    "fast": dict(eps=1.2e-2, delta=6e7, lam=200, tf=0.1, label="HSOH: ε = 0.012 Hz, δ = 6×10⁷ Hz"),
    "slow2": dict(eps=1e-2, delta=10, lam=300, tf=3.0, label="ε = 10⁻² Hz, δ = 10 Hz (their Fig. 3)"),
    "slow4": dict(eps=1e-4, delta=10, lam=300, tf=3.0, label="ε = 10⁻⁴ Hz, δ = 10 Hz (their Fig. 3)"),
}
Ns = {"fast": (1e3, 3e3, 1e4, 3e4, 1e5), "slow2": (1e3, 1e4, 3e4, 1e5), "slow4": (1e3, 1e4, 1e5)}
res = {}
cache = R / "ultracold.json"
cached = json.loads(cache.read_text())["series"] if cache.exists() and "--recompute" not in sys.argv else {}
say("\n3. P(favoured hand wins) with intrinsic noise; deterministic model gives 1 in every case")
for key, p in series.items():
    say(f"   {p['label']}")
    if key in cached:
        res[key] = cached[key]
        for r in res[key]:
            say(f"     N0 = {r['N0']:8.0f}  P_win = {r['Pwin']:.4f}  <ee> = {r['ee']:+.4f}  "
                f"<|ee|> = {r['absee']:.4f}  det = {r['det']:.4f}  (cached)")
        continue
    rows = []
    for N0 in Ns[key]:
        t0 = time.time()
        kw = {} if p["tf"] <= 0.1 else dict(t_switch=0.12, dt_late=1e-3)
        pw, ee, aee = me_select(int(N0), p["eps"], p["delta"], p["lam"], tf=p["tf"], **kw)
        d = det_ee(p["eps"], p["delta"], p["lam"], tf=p["tf"])
        rows.append(dict(N0=N0, Pwin=pw, ee=ee, absee=aee, det=d))
        say(f"     N0 = {N0:8.0f}  P_win = {pw:.4f}  <ee> = {ee:+.4f}  <|ee|> = {aee:.4f}  "
            f"det = {d:.4f}  ({time.time() - t0:.0f} s)")
    res[key] = rows
big = R / "ultracold_N1e6.json"
if big.exists():
    res["N1e6"] = json.loads(big.read_text())
    say("   N0 = 1e6, delta = 6e7 Hz, Lambda = 200 Hz:")
    for d in res["N1e6"]:
        say(f"     eps = {d['eps']:g} Hz  P_win = {d['Pwin']:.4f}  <ee> = {d['ee']:+.4f}  det = {d['det']:.4f}")

# scaling: logit(P) ~ c eps N0^a
say("\n4. Scaling logit(P_win) = c * eps * N0^a")
fits = {}
for key in ("fast", "slow2"):
    rows = res[key]
    N = np.array([r["N0"] for r in rows])
    z = np.array([np.log(r["Pwin"] / (1 - r["Pwin"])) for r in rows])
    a, b = np.polyfit(np.log(N), np.log(z), 1)
    fits[key] = dict(a=a, logc=b - np.log(series[key]["eps"]))
    say(f"   {key}: exponent a = {a:.3f}")
z98 = np.log(49.0)
if "N1e6" in res:
    # direct N0 = 1e6 runs (linear in eps): eps for P = 0.98
    for d in res["N1e6"]:
        say(f"   fast, N0 = 1e6 direct: logit/eps = {np.log(d['Pwin'] / (1 - d['Pwin'])) / d['eps']:.1f} per Hz")
    d = max(res["N1e6"], key=lambda r: r["eps"])
    e98 = z98 * d["eps"] / np.log(d["Pwin"] / (1 - d["Pwin"]))
    z5 = np.log(res["fast"][-1]["Pwin"] / (1 - res["fast"][-1]["Pwin"])) / series["fast"]["eps"]
    a_hi = np.log((z98 / e98) / z5) / np.log(10)
    fits["fast"].update(eps98_1e6=e98, a_1e5_1e6=a_hi, eps98_1e7=e98 / 10 ** a_hi)
    say(f"   fast: exponent between N0 = 1e5 and 1e6: a = {a_hi:.3f} (falls toward 1/2)")
    say(f"   fast: eps for P = 0.98 at N0 = 1e6: {e98:.2e} Hz (direct);  at 1e7: ~{e98 / 10 ** a_hi:.1e} Hz")
f = fits["slow2"]
for N0 in (1e6, 1e7):
    say(f"   slow (delta = 10 Hz): eps for P = 0.98 at N0 = {N0:.0e}: "
        f"{z98 / (np.exp(f['logc']) * N0 ** f['a']):.2e} Hz")
fits["slow2"]["eps98_1e6"] = z98 / (np.exp(f["logc"]) * 1e6 ** f["a"])


# 5. listening count: P = Phi(h sqrt(rho n_listen)), h = eps/kT the per-conversion bias
from scipy.stats import norm  # noqa: E402

say("\n5. Listening count rho*n_listen = (Phi^-1(P_win) / h)^2, h = eps/kT")
listen = {}
for key, p in series.items():
    h = p["eps"] / kT_hz(1e-9)
    listen[key] = []
    for r in res[key]:
        nl = (norm.ppf(r["Pwin"]) / h) ** 2
        listen[key].append(dict(N0=r["N0"], n_listen=nl))
        say(f"   {key:5s} N0 = {r['N0']:8.0f}  rho*n_listen = {nl:9.3g}  (= {nl / r['N0']:.3g} per molecule)")

json.dump(dict(det=det, validation=val, series=res, fits=fits, listen=listen),
          open(R / "ultracold.json", "w"), indent=1, default=float)
(R / "ultracold.log").write_text("\n".join(log) + "\n")

# figure
INK, MUTED, GRID = "#1f1f1f", "#6b6b6b", "#e6e6e6"
plt.rcParams.update({"font.size": 8.5, "axes.edgecolor": MUTED, "axes.labelcolor": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.linewidth": 0.8})
fig, ax = plt.subplots(figsize=(6.2, 3.8), constrained_layout=True)
cols = {"fast": "#0072B2", "slow2": "#D55E00", "slow4": "#CC79A7"}
ax.axhline(1.0, color=INK, lw=1.2, ls="--")
ax.text(1.1e3, 1.015, "deterministic model (paper): favoured hand always wins", fontsize=7.5, color=INK)
ax.axhline(0.5, color=MUTED, lw=0.7, ls=":")
ax.text(1.1e3, 0.515, "coin flip", fontsize=7, color=MUTED)
for key, p in series.items():
    rows = res[key]
    ax.plot([r["N0"] for r in rows], [r["Pwin"] for r in rows], "-o", color=cols[key], lw=1.6, ms=5,
            label=p["label"])
if "N1e6" in res:
    for d in res["N1e6"]:
        ax.plot([1e6], [d["Pwin"]], "s", color="#009E73", ms=6, zorder=5)
        ax.annotate(f"ε = {d['eps']:g} Hz", (1e6, d["Pwin"]), xytext=(-6, 6), textcoords="offset points",
                    fontsize=6.8, color="#007a5a", ha="right")
    ax.plot([], [], "s", color="#009E73", label="δ = 6×10⁷ Hz, N₀ = 10⁶ (their N₀)")
ax.set_xscale("log")
ax.set_xlim(7e2, 1.6e6)
ax.set_ylim(0.45, 1.06)
ax.set_xlabel("molecules formed  N₀")
ax.set_ylabel("P(PV-favoured hand wins)")
ax.set_title("Ultracold PV amplifier with counting noise: the outcome depends on N₀ and ε",
             loc="left", fontsize=9, color=INK)
ax.legend(loc="upper left", bbox_to_anchor=(0.0, 0.88), fontsize=7, frameon=False)
ax.grid(True, which="major", color=GRID, lw=0.6)
for ext in ("png", "pdf"):
    fig.savefig(R / f"fig_ultracold.{ext}", dpi=220)
say("\nwrote results/ultracold.json, ultracold.log, fig_ultracold.{png,pdf}")
