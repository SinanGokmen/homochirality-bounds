import ChiralBound.CRN

/-!
# Mass-action kinetics satisfies the hypotheses

A concrete instance of `CRN.lean`. Species `Sp` (finite), a mirror `π : Sp ≃ Sp` that swaps each
L species with its D partner (achiral species are fixed). A state is a vector of molecule counts,
each in `0..M` (a closed vessel; take `M` at least the conserved total, then the box never binds).

A reaction `Σ inp_i X_i → Σ out_i X_i` with rate constant `k ≥ 0` has the stochastic mass-action
propensity `k Π_i C(x_i, inp_i)` (Gillespie 1976; the volume factors are absorbed in `k`).

* `maProp_mirror`, `maNext_mirror`: the mirror image of a reaction, in the mirror state, fires
  with the same propensity and leads to the mirror state.
* `massAction_selection_bound`, `massAction_slope_bound`: if the reaction list is closed under
  the mirror with equal rate constants (`rxn (τ r) = (rxn r).mirror π`), the bounds of
  `CRN.lean` hold. Nothing is assumed about the mechanism: autocatalysis, mutual inhibition,
  any order, any number of species.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ChiralBound

/-- A reaction `Σ inp_i X_i → Σ out_i X_i` with rate constant `k`. -/
structure Reaction (Sp : Type*) where
  inp : Sp → ℕ
  out : Sp → ℕ
  k : ℝ

/-- Mirror image of a reaction: every species replaced by its mirror partner. -/
def Reaction.mirror {Sp : Type*} (π : Sp ≃ Sp) (ρ : Reaction Sp) : Reaction Sp :=
  ⟨ρ.inp ∘ π.symm, ρ.out ∘ π.symm, ρ.k⟩

variable {Sp R : Type*} [Fintype Sp] [DecidableEq Sp] [Fintype R] (M : ℕ)

/-- States: molecule counts `0..M` per species. -/
abbrev Counts (Sp : Type*) (M : ℕ) := Sp → Fin (M + 1)

/-- The reaction has its reactants and its products fit in the box. -/
def feasible (ρ : Reaction Sp) (x : Counts Sp M) : Prop :=
  ∀ i, ρ.inp i ≤ (x i).val ∧ (x i).val - ρ.inp i + ρ.out i ≤ M

instance (ρ : Reaction Sp) (x : Counts Sp M) : Decidable (feasible M ρ x) := by
  unfold feasible; infer_instance

/-- Stochastic mass-action propensity `k Π_i C(x_i, inp_i)`. -/
noncomputable def maProp (ρ : Reaction Sp) (x : Counts Sp M) : ℝ :=
  if feasible M ρ x then ρ.k * ∏ i, ((x i).val.choose (ρ.inp i) : ℝ) else 0

/-- State after the reaction fires. -/
def maNext (ρ : Reaction Sp) (x : Counts Sp M) : Counts Sp M :=
  fun i => ⟨min ((x i).val - ρ.inp i + ρ.out i) M, by omega⟩

/-- Mirror of a state: the count of species `i` becomes the count of its partner. -/
def mirrorState (π : Sp ≃ Sp) : Counts Sp M ≃ Counts Sp M :=
  Equiv.arrowCongr π (Equiv.refl _)

lemma mirrorState_apply (π : Sp ≃ Sp) (x : Counts Sp M) (i : Sp) :
    mirrorState M π x i = x (π.symm i) := rfl

lemma maProp_nonneg (ρ : Reaction Sp) (hk : 0 ≤ ρ.k) (x : Counts Sp M) : 0 ≤ maProp M ρ x := by
  unfold maProp
  split_ifs
  · exact mul_nonneg hk (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
  · exact le_rfl

lemma feasible_mirror (π : Sp ≃ Sp) (ρ : Reaction Sp) (x : Counts Sp M) :
    feasible M (ρ.mirror π) (mirrorState M π x) ↔ feasible M ρ x := by
  unfold feasible
  simp only [Reaction.mirror, Function.comp, mirrorState_apply]
  constructor
  · intro h i
    have := h (π i)
    rwa [π.symm_apply_apply] at this
  · intro h i
    exact h (π.symm i)

/-- **Mass action is mirror covariant.** -/
theorem maProp_mirror (π : Sp ≃ Sp) (ρ : Reaction Sp) (x : Counts Sp M) :
    maProp M (ρ.mirror π) (mirrorState M π x) = maProp M ρ x := by
  unfold maProp
  rw [if_congr (feasible_mirror M π ρ x) rfl rfl]
  split_ifs
  · congr 1
    simp only [Reaction.mirror, Function.comp, mirrorState_apply]
    exact Equiv.prod_comp π.symm (fun j => ((x j).val.choose (ρ.inp j) : ℝ))
  · rfl

theorem maNext_mirror (π : Sp ≃ Sp) (ρ : Reaction Sp) (x : Counts Sp M) :
    maNext M (ρ.mirror π) (mirrorState M π x) = mirrorState M π (maNext M ρ x) := by
  funext i
  rfl

variable (rxn : R → Reaction Sp) (π : Sp ≃ Sp) (τ : R ≃ R) (χ : R → Counts Sp M → ℝ)
  (w : Counts Sp M → ℝ) (x₀ : Counts Sp M)

/-- **Selection bound, mass action.** A mirror-closed list of mass-action reactions
(`rxn (τ r) = (rxn r).mirror π`, rate constants `≥ 0`), racemic start, a parity-violating bias
`1 + χ ε` on each propensity: `(P(L) - P(D))² ≤ (1 + ε²/(1-|ε|)²)^n - 1` after `n` firings. -/
theorem massAction_selection_bound (hk : ∀ r, 0 ≤ (rxn r).k)
    (hτ : ∀ r, rxn (τ r) = (rxn r).mirror π) (hχ : ∀ r x, |χ r x| ≤ 1)
    (hw : ∀ x, w (mirrorState M π x) = -w x) (hw1 : ∀ x, w x ^ 2 ≤ 1)
    (hx₀ : mirrorState M π x₀ = x₀) {ε : ℝ} (hε : |ε| < 1) (n : ℕ) :
    (expect (jump (fun r => maProp M (rxn r)) (fun r => maNext M (rxn r)) χ ε) w n x₀) ^ 2
      ≤ (1 + ε ^ 2 / (1 - |ε|) ^ 2) ^ n - 1 :=
  crn_selection_bound _ χ (mirrorState M π) τ w x₀
    (fun r x => maProp_nonneg M _ (hk r) x) hχ
    (fun r x => by rw [hτ]; exact maProp_mirror M π _ x)
    (fun r x => by rw [hτ]; exact maNext_mirror M π _ x) hw hw1 hx₀ hε n

/-- **Slope bound, mass action:** `slope² ≤ E⁰[number of chiral firings]`. -/
theorem massAction_slope_bound (hk : ∀ r, 0 ≤ (rxn r).k)
    (hτ : ∀ r, rxn (τ r) = (rxn r).mirror π)
    (hw : ∀ x, w (mirrorState M π x) = -w x) (hw1 : ∀ x, w x ^ 2 ≤ 1)
    (hx₀ : mirrorState M π x₀ = x₀) (n : ℕ) :
    ∃ slope : ℝ,
      expect (jump (fun r => maProp M (rxn r)) (fun r => maNext M (rxn r)) χ 0) w n x₀ = 0 ∧
      HasDerivAt (fun ε => expect (jump (fun r => maProp M (rxn r))
        (fun r => maNext M (rxn r)) χ ε) w n x₀) slope 0 ∧
      slope ^ 2 ≤ firings (fun r => maProp M (rxn r)) (fun r => maNext M (rxn r)) χ n x₀ :=
  crn_slope_bound _ χ (mirrorState M π) τ w x₀
    (fun r x => maProp_nonneg M _ (hk r) x)
    (fun r x => by rw [hτ]; exact maProp_mirror M π _ x)
    (fun r x => by rw [hτ]; exact maNext_mirror M π _ x) hw hw1 hx₀ n

/-! ### Example: Frank's model is covered (the hypotheses are not vacuous) -/

namespace Frank

/-- Species `0 = A` (achiral), `1 = L`, `2 = D`; the mirror swaps `L` and `D`. -/
def lr : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

/-- Frank (1953): `A + L → 2L`, `A + D → 2D` (rate `k₁`), `L + D → ∅` (rate `k₂`). -/
noncomputable def rxns (k₁ k₂ : ℝ) : Fin 3 → Reaction (Fin 3)
  | 0 => ⟨![1, 1, 0], ![0, 2, 0], k₁⟩
  | 1 => ⟨![1, 0, 1], ![0, 0, 2], k₁⟩
  | 2 => ⟨![0, 1, 1], ![0, 0, 0], k₂⟩

/-- The reaction mirror swaps the two autocatalytic steps and fixes the annihilation. -/
def rmir : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

theorem mirror_closed (k₁ k₂ : ℝ) :
    ∀ r : Fin 3, rxns k₁ k₂ (rmir r) = (rxns k₁ k₂ r).mirror lr
  | 0 => by
    rw [show rmir 0 = 1 by decide]
    show Reaction.mk ![1, 0, 1] ![0, 0, 2] k₁ = ⟨![1, 1, 0] ∘ lr.symm, ![0, 2, 0] ∘ lr.symm, k₁⟩
    congr 1 <;> decide
  | 1 => by
    rw [show rmir 1 = 0 by decide]
    show Reaction.mk ![1, 1, 0] ![0, 2, 0] k₁ = ⟨![1, 0, 1] ∘ lr.symm, ![0, 0, 2] ∘ lr.symm, k₁⟩
    congr 1 <;> decide
  | 2 => by
    rw [show rmir 2 = 2 by decide]
    show Reaction.mk ![0, 1, 1] ![0, 0, 0] k₂ = ⟨![0, 1, 1] ∘ lr.symm, ![0, 0, 0] ∘ lr.symm, k₂⟩
    congr 1 <;> decide

/-- Outcome: `sign(N_L - N_D)`. -/
noncomputable def winner {M : ℕ} (x : Counts (Fin 3) M) : ℝ :=
  Real.sign (((x 1).val : ℝ) - (x 2).val)

lemma winner_odd {M : ℕ} (x : Counts (Fin 3) M) :
    winner (mirrorState M lr x) = -winner x := by
  have h1 : lr.symm 1 = 2 := by decide
  have h2 : lr.symm 2 = 1 := by decide
  simp only [winner, mirrorState_apply, h1, h2]
  rw [← Real.sign_neg, neg_sub]

lemma winner_sq_le {M : ℕ} (x : Counts (Fin 3) M) : winner x ^ 2 ≤ 1 := by
  unfold winner
  rcases Real.sign_apply_eq (((x 1).val : ℝ) - (x 2).val) with h | h | h <;> rw [h] <;> norm_num

/-- **Frank's model.** Any box size `M`, rate constants `k₁, k₂ ≥ 0`, any chirality signs `χ`,
a racemic start (`N_L = N_D`): `slope² ≤ E⁰[number of chiral firings]` for
`P(N_L > N_D) - P(N_D > N_L)` after `n` firings. -/
theorem frank_slope_bound (M : ℕ) (k₁ k₂ : ℝ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (χ : Fin 3 → Counts (Fin 3) M → ℝ) (x₀ : Counts (Fin 3) M) (hx₀ : x₀ 1 = x₀ 2) (n : ℕ) :
    ∃ slope : ℝ,
      expect (jump (fun r => maProp M (rxns k₁ k₂ r)) (fun r => maNext M (rxns k₁ k₂ r)) χ 0)
        winner n x₀ = 0 ∧
      HasDerivAt (fun ε => expect (jump (fun r => maProp M (rxns k₁ k₂ r))
        (fun r => maNext M (rxns k₁ k₂ r)) χ ε) winner n x₀) slope 0 ∧
      slope ^ 2 ≤ firings (fun r => maProp M (rxns k₁ k₂ r)) (fun r => maNext M (rxns k₁ k₂ r))
        χ n x₀ := by
  refine massAction_slope_bound M (rxns k₁ k₂) lr rmir χ winner x₀ ?_ (mirror_closed k₁ k₂)
    winner_odd winner_sq_le ?_ n
  · intro r; fin_cases r <;> simp [rxns, hk₁, hk₂]
  · funext i
    fin_cases i
    · rfl
    · show x₀ (lr.symm 1) = x₀ 1
      rw [show lr.symm 1 = 2 by decide, hx₀]
    · show x₀ (lr.symm 2) = x₀ 2
      rw [show lr.symm 2 = 1 by decide, hx₀]

end Frank

end ChiralBound
