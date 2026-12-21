"""Memory cost of chiral selection: Lean bound, conjecture tests, figure (results/memcost.*).

Random networks, a molecule + counter memory and a small adversarial search for counterexamples.
Runs in a few minutes on one core.
"""
from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

from chiral_bound.figlang import translate  # noqa: E402

from chiral_bound.memcost import (  # noqa: E402
    adversarial_search, analyse, conjecture_ratio, counter_model, random_network, rigorous_bound,
)

OUT = Path(__file__).resolve().parent / "results"
TS = np.concatenate([[0.0], np.logspace(-3, 4, 60)])
R, T = 8.314462618, 298.15


def scan_random(rng, n_nets=2000):
    pts, worst_rig, worst_conj = [], 0.0, 0.0
    for _ in range(n_nets):
        n = int(rng.integers(3, 10))
        drive = float(rng.choice([0.3, 1.0, 3.0, 8.0]))
        r = analyse(random_network(rng, n, drive), rng.uniform(-1, 1, n), TS)
        worst_rig = max(worst_rig, float(np.max(r["s"] / rigorous_bound(r)[: len(r["s"])].clip(1e-300))))
        cr = conjecture_ratio(r)
        worst_conj = max(worst_conj, cr)
        den = r["m_max"] ** 2 * r["sigma"] * r["t"] / 2
        ex = np.maximum(r["s"] - np.sqrt(r["var"]), 0) ** 2
        ok = (den > 0) & (ex > 0)
        if ok.any():
            i = np.argmax(np.where(ok, ex / np.where(ok, den, 1), -1))
            pts.append((den[i], ex[i]))
    return np.array(pts), worst_rig, worst_conj


def main():
    rng = np.random.default_rng(2026)
    pts, worst_rig, worst_conj = scan_random(rng)

    counter = []
    for M in (10, 40, 80):
        for dmu in (0.3, 1.0, 3.0, 10.0):
            K, c = counter_model(M, dmu)
            r = analyse(K, c, np.logspace(-2, 7, 120))
            counter.append(dict(M=M, dmu=dmu, var=r["var"], sigma=r["sigma"], chi=r["chi"],
                                s_inf=float(r["s"][-1]), conj=conjecture_ratio(r),
                                rig=float(np.max(r["s"] / rigorous_bound(r)))))

    adv = {n: adversarial_search(np.random.default_rng(100 + n), n, restarts=10) for n in (4, 5, 6, 7)}

    # physical reading (near equilibrium, single-molecule chirality |c - a| <= 1):
    # Sigma >= 2 (|s| - 2 sqrt Var)^2 / cosh(A_max); linear extrapolation s ~ delta/eps
    phys = []
    for dE in (1e-13, 1e-10):
        eps = dE / (2 * R * T)
        s_need = 0.96 / eps
        phys.append(dict(dE=dE, eps=eps, slope=s_need, sigma_min_near_eq=2 * s_need ** 2))

    lines = ["Memory cost of chiral selection (vertex perturbation along chirality c)", ""]
    lines.append(f"Random networks (2000, n = 3..9): max s / Lean bound = {worst_rig:.3f}, "
                 f"max conjecture ratio = {worst_conj:.3f}")
    lines.append("Adversarial search, max conjecture ratio (must stay < 1): "
                 + ", ".join(f"n={n}: {v:.3f}" for n, v in adv.items()))
    lines += ["", "Molecule + counter memory (one chiral molecule, counter of M states)",
              f"{'M':>3} {'dmu':>5} {'Var0':>6} {'sigma':>8} {'chi':>8} {'s_inf':>7} "
              f"{'2sqrtVar':>8} {'s/Lean':>7} {'conj':>6}"]
    for r in counter:
        lines.append(f"{r['M']:3d} {r['dmu']:5.1f} {r['var']:6.3f} {r['sigma']:8.3g} {r['chi']:8.3g} "
                     f"{r['s_inf']:7.3f} {2 * np.sqrt(r['var']):8.3f} {r['rig']:7.3f} {r['conj']:6.3f}")
    lines += ["", "Physical reading, target delta = 0.96, slope ~ delta/eps, near-equilibrium "
              "mechanism (A_max -> 0):"]
    for p in phys:
        lines.append(f"  dE = {p['dE']:.0e} J/mol: slope {p['slope']:.3g}, entropy beyond equilibrium "
                     f">= 2 slope^2 = {p['sigma_min_near_eq']:.3g} k_B")
    text = "\n".join(lines)
    print(text)
    OUT.mkdir(exist_ok=True)
    (OUT / "memcost.log").write_text(text + "\n")
    (OUT / "memcost.json").write_text(json.dumps(dict(
        random=dict(max_rigorous_ratio=worst_rig, max_conjecture_ratio=worst_conj),
        adversarial={str(k): v for k, v in adv.items()}, counter=counter, physical=phys), indent=1))
    figure(pts, adv)
    figure(pts, adv, "en")


def figure(pts, adv, lang="tr"):
    ink, muted, grid = "#151a2c", "#5d6480", "#e3e6ee"
    blues = ["#86b6ef", "#5598e7", "#256abf", "#104281"]
    plt.rcParams.update({"font.size": 9.5, "axes.edgecolor": muted, "axes.labelcolor": ink,
                         "xtick.color": muted, "ytick.color": muted, "axes.titleweight": "bold",
                         "axes.titlesize": 10.5})
    fig, axs = plt.subplots(1, 2, figsize=(11.2, 4.2), constrained_layout=True)

    ax = axs[0]
    for col, dmu in zip(blues[1:], (0.3, 1.0, 3.0)):
        K, c = counter_model(80, dmu)
        r = analyse(K, c, np.logspace(-2, 7, 200))
        Sig = r["sigma"] * r["t"]
        ax.plot(Sig, r["s"], color=col, lw=2, label=f"sayaç, Δμ = {dmu:g} kT")
        ax.plot(Sig, np.sqrt(r["var"]) + r["m_max"] * np.sqrt(Sig / 2), color=col, lw=1, ls=":")
    ax.axhline(2 * np.sqrt(r["var"]), color=muted, lw=1, ls="--")
    ax.text(2e-2, 2 * np.sqrt(r["var"]) * 1.12, "denge sınırı 2√Var₀(c)", color=muted, fontsize=8.5)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1e-2, 1e4)
    ax.set_ylim(1e-2, 1e2)
    ax.set_xlabel("üretilen entropi Σ_t  (k_B)")
    ax.set_ylabel("seçim eğimi |dδ/dε|")
    ax.set_title("Hafıza dissipasyonla büyüyor (M = 80)")
    ax.legend(frameon=False, loc="upper left", fontsize=8.5)
    ax.text(30, 0.03, "noktalı: varsayım √Var₀ + m√(Σ/2)", color=muted, fontsize=8)

    ax = axs[1]
    ax.scatter(pts[:, 0], pts[:, 1], s=10, color=blues[0], alpha=0.7, lw=0,
               label="rastgele ağlar (her biri en kötü t)")
    cpts = []
    for M in (10, 40, 80):
        for dmu in (0.3, 1.0, 3.0, 10.0):
            K, c = counter_model(M, dmu)
            r = analyse(K, c, np.logspace(-2, 7, 120))
            den = r["m_max"] ** 2 * r["sigma"] * r["t"] / 2
            ex = np.maximum(r["s"] - np.sqrt(r["var"]), 0) ** 2
            ok = (den > 0) & (ex > 0)
            if ok.any():
                i = np.argmax(np.where(ok, ex / np.where(ok, den, 1), -1))
                cpts.append((den[i], ex[i]))
    cpts = np.array(cpts)
    ax.scatter(cpts[:, 0], cpts[:, 1], s=26, color=blues[3], lw=0, marker="D",
               label="molekül + sayaç hafızası")
    lo, hi = 1e-6, 1e4
    xs = np.logspace(np.log10(lo), np.log10(hi), 10)
    ax.plot(xs, xs, color=ink, lw=1.2, ls="--", label="varsayım sınırı (oran = 1)")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(lo, hi)
    ax.set_ylim(lo, hi)
    ax.set_xlabel("m² Σ_t / 2")
    ax.set_ylabel("(|s_t| − √Var₀)²  (dengenin ötesi)")
    ax.set_title("Dengenin ötesindeki seçim ≤ dissipasyon")
    ax.legend(frameon=False, loc="upper left", fontsize=8.5)
    ax.text(0.97, 0.04, "karşı örnek araması, en kötü oran\n"
            + ", ".join(f"n={n}: {v:.2f}" for n, v in adv.items()),
            transform=ax.transAxes, ha="right", va="bottom", color=muted, fontsize=8)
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
        fig.savefig(OUT / f"fig_memcost{suffix}.{ext}", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    main()
