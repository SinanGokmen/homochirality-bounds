# Can parity violation choose the hand of life?

[![lean](https://github.com/SinanGokmen/homochirality-bounds/actions/workflows/lean.yml/badge.svg)](https://github.com/SinanGokmen/homochirality-bounds/actions/workflows/lean.yml)
[![tests](https://github.com/SinanGokmen/homochirality-bounds/actions/workflows/tests.yml/badge.svg)](https://github.com/SinanGokmen/homochirality-bounds/actions/workflows/tests.yml)

Machine-checked limits on whether the parity-violating energy difference (PVED) between enantiomers can
select the hand of biological homochirality. Code, Lean 4 proofs and data for the preprint

> S. Gökmen, *Can parity violation choose the hand of life? Machine-checked limits from listening,
> commitment and rival biases* (2026). Manuscript: [`paper/main.pdf`](paper/main.pdf).

![Overview](docs/overview_en.png)

(Turkish version: [`docs/overview_tr.png`](docs/overview_tr.png).)

## The question in three sentences

Many molecules of life come in two mirror-image forms, L and D, and life uses only one of them. The weak
nuclear force (parity violation) makes the two forms differ very slightly: it tilts every chiral reaction by
about 2 parts in 10¹⁷ (PVED 10⁻¹³ J mol⁻¹). Could such a small tilt have chosen the hand?

## Answer

Only if three conditions hold at once, and each comes with a theorem that does not depend on the
mechanism:

1. **Listen.** For every mirror-symmetric stochastic reaction network and its chemical master equation,
   `(P_L − P_D)² ≤ exp(ε² c t) − 1`, and the sensitivity `∂ε(P_L − P_D)` is at most the square root of the
   expected number of chiral events. A threshold mechanism attains the bound. A 98% selection needs at
   least 1.6 × 10³³ chiral events heard by one decision. Kondepudi–Nelson (1985), Hawbaker–Blackmond (2019)
   and a recent ultracold amplifier proposal become points on one line (the *listening count*).
2. **Lock in slowly.** When independent domains race (the first crystal or replicator takes over), the
   global selection never exceeds that of one domain, and a nucleation race caps PV at `tanh(mε) ≈ 10⁻¹³`
   on any planet. Domains that vote add up.
3. **Stay clean.** A persistent chiral rival bias with density `≤ M` caps PV's selection at `2εM` for every
   monotone decision rule and every listening count; a rival shared by all domains caps the global outcome
   whatever their number. Known chiral influences (circularly polarized light, mineral faces, magnetite,
   meteoritic excess) exceed PV by 10¹²–10¹⁷ per affected event.

The price: near equilibrium, storing the evidence costs at least `2kT` per effective event, whereas
listening at equilibrium costs about `1 k_B` in total.

## What is machine-checked

[`lean/`](lean/) contains a Lean 4 + Mathlib development with **96 theorems in 16 files**. Every one of them
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and none uses `sorry`. The CI
workflow [`lean.yml`](.github/workflows/lean.yml) builds the library from scratch and runs the axiom audit
[`lean/Audit.lean`](lean/Audit.lean) on every push.

| File | Content |
|---|---|
| `Basic`, `TV`, `Fisher`, `Info` | selection, total-variation, χ², slope and information bounds |
| `Tight`, `SPRT`, `Binarize` | the bound is sharp; threshold switch `tanh(c artanh ε)`; Wald; the 2/π cost of a binary decision |
| `Listen`, `KN` | listening count `Φ(ε√(ρ n_listen))`; Kondepudi–Nelson Eq. (7) as event counting |
| `CRN`, `MassAction`, `CTMC` | reaction networks, mass action (Frank model), chemical master equation |
| `Equilibrium`, `MemoryCost` | equilibrium listening `S² ≤ Var₀(c)`; no memory without probability currents |
| `Aggregation` | sign-blind winner, nucleation race, causal cone |
| `Rival` | masking ceiling `2εM`, Gaussian rival, shared rival |

Not machine-checked (stated as such in the paper): the central-limit step behind the listening count, the
asymptotic laws for specific mechanisms, the far-from-equilibrium constant of the memory-cost bound
(Conjecture 1, open), the causal-cone scaling, the Gaussian rival model and all numerical reanalyses.

## Reproduce

**Lean** (needs [elan](https://github.com/leanprover/elan); toolchain pinned in `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get        # prebuilt Mathlib
lake build                # builds ChiralBound
lake env lean Audit.lean  # prints the axioms of all 96 theorems
```

**Python** (3.11; numpy, scipy, matplotlib, sympy, pytest):

```bash
pip install -r requirements.txt
python -m pytest -q tests         # 183 tests, about 15 s
python verify_formulas.py         # symbolic checks (sympy), a few minutes
```

Each `run_*.py` script writes `results/<name>.{log,json}` and its figure; most take seconds,
`run_memcost.py` and `run_kn.py` about two minutes, `run_yield.py` about six. `make_overview.py` draws the overview
figure. The paper builds with `cd paper && latexmk -pdf main.tex`.

| Script | Paper section |
|---|---|
| `run_mech.py`, `run_yield.py`, `run_scan.py`, `run_hier.py`, `run_requirements.py` | listening count, closed vessels, requirements |
| `run_kn.py`, `run_kn_extra.py` | Kondepudi–Nelson 1985, open reactor |
| `run_ultracold.py` | ultracold amplifier |
| `run_entropic.py`, `run_memcost.py` | thermodynamics of listening |
| `run_aggregation.py` | decision domains |
| `run_rival.py` | rival chiral biases |

## Repository layout

```
lean/          Lean 4 proofs (ChiralBound/*.lean) and the axiom audit
chiral_bound/  Python package: models, exact dynamic programming, master equations, Monte Carlo
tests/         183 tests (closed forms against numerics; Lean statements in discrete form)
results/       logs, JSON and figures written by the run scripts
paper/         manuscript source, figures and PDF
docs/          overview figure (English and Turkish)
```

## Citation

See [`CITATION.cff`](CITATION.cff). The preprint DOI will be added here once it is available.

## Use of AI

Code development, data analysis and drafting of the manuscript were assisted by an AI system (Claude,
Anthropic); the author is responsible for the content.

## License

MIT, see [`LICENSE`](LICENSE).
