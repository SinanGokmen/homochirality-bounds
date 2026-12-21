import ChiralBound.CRN
import ChiralBound.SPRT
import ChiralBound.Info
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous time: the chemical master equation

`CRN.lean` counts reaction events. Chemistry runs in time: the law of a reaction network at time
`t` is `exp (t Q)`, `Q` the generator (rate matrix) of the chemical master equation. Here we
prove the selection bound at a fixed time `t`.

* `hasSum_exp_mulVec` (uniformisation, Jensen 1953): if `Q = Λ (K - 1)` with `K` a stochastic
  kernel, then `E_x[w(X_t)] = Σₙ e^{-Λt} (Λt)ⁿ/n! · E_x^K[w(Xₙ)]`.
* `gen_eq_unif`: the biased generator is `Λ (K_ε - 1)` with `K_ε` the event chain of the network
  augmented by a *null event* of propensity `Λ - Σ a`. Its total propensity is `Λ` for every `ε`,
  so the bias enters as `pvRatio` with mean zero.
* `cme_selection_bound`: for a mirror-symmetric network from a racemic start, at every `t ≥ 0`,
  `(P_t(L) - P_t(D))² ≤ exp(ε² c t) - 1`, where `c ≥ Σ_r a_r(x) χ_r(x)²` for every state, i.e.
  `c t` bounds the expected number of chiral firings up to `t`. To leading order
  `|P_t(L) - P_t(D)| ≤ ε √(c t)`. There is no `(1-|ε|)` correction.
-/

open Finset Filter Topology
open scoped Nat Matrix

set_option linter.unusedSectionVars false

namespace ChiralBound

section Uniformization

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma pow_mulVec_eq_expect (K : S → S → ℝ) (w : S → ℝ) :
    ∀ n x, ((Matrix.of K) ^ n *ᵥ w) x = expect K w n x := by
  intro n
  induction n with
  | zero => intro x; simp [expect]
  | succ n ih =>
    intro x
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, expect] at ih ⊢
    exact Finset.sum_congr rfl fun y _ => by rw [ih y]

lemma pow_apply_eq_expect (K : S → S → ℝ) (n : ℕ) (x y : S) :
    ((Matrix.of K) ^ n) x y = expect K (fun z => if z = y then 1 else 0) n x := by
  rw [← pow_mulVec_eq_expect]
  simp [Matrix.mulVec, dotProduct]

lemma abs_pow_apply_le (K : S → S → ℝ) (hK : ∀ x y, 0 ≤ K x y) (h1 : ∀ x, ∑ y, K x y = 1)
    (n : ℕ) (x y : S) : |((Matrix.of K) ^ n) x y| ≤ 1 := by
  rw [pow_apply_eq_expect, abs_le]
  have h0 : ∀ z : S, 0 ≤ (if z = y then (1 : ℝ) else 0) := fun z => by split_ifs <;> norm_num
  have h1' : ∀ z : S, (if z = y then (1 : ℝ) else 0) ≤ 1 := fun z => by split_ifs <;> norm_num
  constructor
  · linarith [expect_nonneg K _ hK h0 n x]
  · exact expect_le_one K _ hK h1 h1' n x

/-- **Uniformisation.** For `Q = Λ (K - 1)` with `K` stochastic,
`(exp(tQ) w)(x) = Σₙ e^{-tΛ} (tΛ)ⁿ/n! · E^K_x[w(Xₙ)]`. -/
theorem hasSum_exp_mulVec (K : S → S → ℝ) (hK : ∀ x y, 0 ≤ K x y) (h1 : ∀ x, ∑ y, K x y = 1)
    (Λ t : ℝ) (w : S → ℝ) (x : S) :
    HasSum (fun n : ℕ => Real.exp (-(t * Λ)) * ((t * Λ) ^ n / n !) * expect K w n x)
      ((NormedSpace.exp (t • (Λ • (Matrix.of K - 1))) *ᵥ w) x) := by
  set A : Matrix S S ℝ := Matrix.of K with hA
  set c := t * Λ with hc
  have hsplit : t • (Λ • (A - 1)) = c • A + (-c) • (1 : Matrix S S ℝ) := by
    rw [hc]; module
  have hcomm : Commute (c • A) ((-c) • (1 : Matrix S S ℝ)) :=
    ((Commute.one_right A).smul_right (-c)).smul_left c
  have hexp1 : NormedSpace.exp ((-c) • (1 : Matrix S S ℝ)) = Real.exp (-c) • (1 : Matrix S S ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def,
      Matrix.smul_one_eq_diagonal, Real.exp_eq_exp_ℝ]
  have hentry_bd : ∀ (n : ℕ) (x y : S),
      ‖((n !⁻¹ : ℝ) • (c • A) ^ n) x y‖ ≤ |c| ^ n / n ! := by
    intro n x y
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_inv, Nat.abs_cast]
    have hb := abs_pow_apply_le K hK h1 n x y
    have : |c| ^ n * |(A ^ n) x y| ≤ |c| ^ n := mul_le_of_le_one_right (by positivity) hb
    calc (n ! : ℝ)⁻¹ * (|c| ^ n * |(A ^ n) x y|) ≤ (n ! : ℝ)⁻¹ * |c| ^ n :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = |c| ^ n / n ! := by ring
  have hentry : ∀ y, HasSum (fun n : ℕ => ((n !⁻¹ : ℝ) • (c • A) ^ n) x y)
      (NormedSpace.exp (c • A) x y) := by
    have hsum : Summable (fun n : ℕ => (n !⁻¹ : ℝ) • (c • A) ^ n) :=
      Pi.summable.mpr fun x' => Pi.summable.mpr fun y' =>
        Summable.of_norm_bounded (Real.summable_pow_div_factorial |c|)
          fun n => hentry_bd n x' y'
    have hhas : HasSum (fun n : ℕ => (n !⁻¹ : ℝ) • (c • A) ^ n) (NormedSpace.exp (c • A)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact hsum.hasSum
    intro y
    exact Pi.hasSum.mp (Pi.hasSum.mp hhas x) y
  have hmv : HasSum (fun n : ℕ => ∑ y, ((n !⁻¹ : ℝ) • (c • A) ^ n) x y * w y)
      ((NormedSpace.exp (c • A) *ᵥ w) x) := by
    have := hasSum_sum (s := Finset.univ) fun y _ => (hentry y).mul_right (w y)
    simpa [Matrix.mulVec, dotProduct] using this
  have hfinal : (NormedSpace.exp (t • (Λ • (A - 1))) *ᵥ w) x
      = Real.exp (-c) * (NormedSpace.exp (c • A) *ᵥ w) x := by
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.mul_smul, mul_one,
      Matrix.smul_mulVec]
    rfl
  rw [hfinal]
  convert hmv.mul_left (Real.exp (-c)) using 1
  funext n
  have e : ∑ y, ((n !⁻¹ : ℝ) • (c • A) ^ n) x y * w y = c ^ n / n ! * (A ^ n *ᵥ w) x := by
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, pow_mulVec_eq_expect]
  ring

end Uniformization

section Mixture

/-- Jensen for a probability series: `(Σ pₙ eₙ)² ≤ Σ pₙ bₙ` whenever `eₙ² ≤ bₙ`. -/
lemma hasSum_sq_le {p e b : ℕ → ℝ} {u V : ℝ} (hp : ∀ n, 0 ≤ p n) (hp1 : HasSum p 1)
    (he : ∀ n, |e n| ≤ 1) (hu : HasSum (fun n => p n * e n) u)
    (hb : ∀ n, e n ^ 2 ≤ b n) (hV : HasSum (fun n => p n * b n) V) : u ^ 2 ≤ V := by
  have hs2 : Summable (fun n => p n * e n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (sq_nonneg _))
      (fun n => mul_le_of_le_one_right (hp n) ((sq_le_one_iff_abs_le_one _).mpr (he n)))
      hp1.summable
  have hE2 := hs2.hasSum
  have hvar : HasSum (fun n => p n * (e n - u) ^ 2)
      ((∑' n, p n * e n ^ 2) - 2 * u * u + u ^ 2 * 1) := by
    have := (hE2.sub (hu.mul_left (2 * u))).add (hp1.mul_left (u ^ 2))
    convert this using 1
    funext n; ring
  have h0 := hvar.nonneg fun n => mul_nonneg (hp n) (sq_nonneg _)
  have hle := hasSum_le (fun n => mul_le_mul_of_nonneg_left (hb n) (hp n)) hE2 hV
  nlinarith

lemma hasSum_poisson (c : ℝ) : HasSum (fun n : ℕ => Real.exp (-c) * (c ^ n / n !)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp c).mul_left (Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma hasSum_poisson_pow (c q : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-c) * (c ^ n / n !) * q ^ n) (Real.exp (c * (q - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (c * q)).mul_left (Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext n; rw [mul_pow]; ring
  · congr 1; ring

end Mixture

section CME

variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
variable (a : R → S → ℝ) (next : R → S → S) (χ : R → S → ℝ)

/-- Generator of the biased chemical master equation: rate of `x → y` minus `δ_xy` × total. -/
noncomputable def gen (ε : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => agg (fun r => aε a χ ε r x) (fun r => next r x) y
    - if x = y then ∑ r, aε a χ ε r x else 0

/-- `E_x[w(X_t)]` under the chemical master equation with bias `ε`: `(exp(tQ) w)(x)`. -/
noncomputable def cme (ε t : ℝ) (w : S → ℝ) (x : S) : ℝ :=
  (NormedSpace.exp (t • gen a next χ ε) *ᵥ w) x

/-- Net chirality flux `Σ_r a χ`. -/
def flux (x : S) : ℝ := ∑ r, a r x * χ r x

/-- Propensities of the uniformised network (total rate `Λ`, scaled to `1`): a null event and the
reactions. -/
noncomputable def uA (Λ : ℝ) : Option R → S → ℝ
  | none, x => 1 - a0 a x / Λ
  | some r, x => a r x / Λ

/-- The null event leaves the state unchanged. -/
def uNext : Option R → S → S
  | none, x => x
  | some r, x => next r x

/-- Chirality of the uniformised events: the null event carries the compensating sign. -/
noncomputable def uχ (Λ : ℝ) : Option R → S → ℝ
  | none, x => -flux a χ x / (Λ - a0 a x)
  | some r, x => χ r x

/-- The uniformised event chain `K_ε`. -/
noncomputable abbrev uK (Λ ε : ℝ) : S → S → ℝ := jump (uA a Λ) (uNext next) (uχ a χ Λ) ε

variable {a}

lemma uA_a0 {Λ : ℝ} (hΛ : Λ ≠ 0) (x : S) : a0 (uA a Λ) x = 1 := by
  simp only [a0, uA, Fintype.sum_option, ← Finset.sum_div]
  field_simp
  ring

lemma sum_aε_div {Λ : ℝ} (hΛ : Λ ≠ 0) (ε : ℝ) (x : S) :
    ∑ r, a r x / Λ * (1 + χ r x * ε) = (a0 a x + flux a χ x * ε) / Λ := by
  rw [eq_div_iff hΛ, Finset.sum_mul]
  unfold a0 flux
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by field_simp

lemma uA_tot {Λ : ℝ} (hΛ : Λ ≠ 0) (ε : ℝ) (x : S) (hx : Λ ≠ a0 a x) :
    ∑ e, aε (uA a Λ) (uχ a χ Λ) ε e x = 1 := by
  have hx' : Λ - a0 a x ≠ 0 := sub_ne_zero.mpr hx
  simp only [aε, uA, uχ, Fintype.sum_option]
  rw [sum_aε_div χ hΛ ε x]
  field_simp
  ring

lemma uK_apply {Λ : ℝ} (hΛ : Λ ≠ 0) (ε : ℝ) (x y : S) (hx : Λ ≠ a0 a x) :
    uK a next χ Λ ε x y = (if x = y then 1 else 0) + gen a next χ ε x y / Λ := by
  have hx' : Λ - a0 a x ≠ 0 := sub_ne_zero.mpr hx
  have h1 : a0 (uA a Λ) x ≠ 0 := by rw [uA_a0 hΛ]; norm_num
  simp only [uK, jump, h1, ↓reduceIte, uA_tot χ hΛ ε x hx, div_one]
  have htot : ∑ r, aε a χ ε r x = a0 a x + flux a χ x * ε := by
    unfold aε a0 flux
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hagg : agg (fun e => aε (uA a Λ) (uχ a χ Λ) ε e x) (fun e => uNext next e x) y
      = (if x = y then 1 - (a0 a x + flux a χ x * ε) / Λ else 0)
        + agg (fun r => aε a χ ε r x) (fun r => next r x) y / Λ := by
    unfold agg
    rw [Fintype.sum_option, Finset.sum_div]
    congr 1
    · simp only [uNext, aε, uA, uχ]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        field_simp
        ring
      · simp only [hxy, ↓reduceIte]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [uNext, aε, uA, uχ]
      by_cases hr : next r x = y
      · simp only [hr, ↓reduceIte]; ring
      · simp only [hr, ↓reduceIte]; ring
  rw [hagg]
  simp only [gen, Matrix.of_apply, htot]
  by_cases hxy : x = y
  · simp only [hxy, ↓reduceIte]
    field_simp
    ring
  · simp only [hxy, ↓reduceIte]
    ring

/-- **The master-equation generator is a uniformised event chain:** `Q_ε = Λ (K_ε - 1)`. -/
theorem gen_eq_unif {Λ : ℝ} (hΛ : Λ ≠ 0) (hx : ∀ x, Λ ≠ a0 a x) (ε : ℝ) :
    gen a next χ ε = Λ • (Matrix.of (uK a next χ Λ ε) - 1) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [uK_apply next χ hΛ ε x y (hx x)]
  field_simp
  ring

lemma a0_mirror (σ : S ≃ S) (τ : R ≃ R) (haσ : ∀ r x, a (τ r) (σ x) = a r x) (x : S) :
    a0 a (σ x) = a0 a x := by
  unfold a0
  rw [← Equiv.sum_comp τ (fun r => a r (σ x))]
  exact Finset.sum_congr rfl fun r _ => haσ r x

lemma abs_flux_le (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1) (x : S) :
    |flux a χ x| ≤ a0 a x := by
  unfold flux a0
  calc |∑ r, a r x * χ r x| ≤ ∑ r, |a r x * χ r x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, a r x := Finset.sum_le_sum fun r _ => by
        rw [abs_mul, abs_of_nonneg (ha r x)]
        exact mul_le_of_le_one_right (ha r x) (hχ r x)

lemma flux_sq_le (ha : ∀ r x, 0 ≤ a r x) (x : S) :
    flux a χ x ^ 2 ≤ a0 a x * ∑ r, a r x * χ r x ^ 2 := by
  have h := wcs (fun r => χ r x) (fun r => a r x) (fun r => ha r x)
  unfold flux a0
  have e1 : ∑ r, a r x * χ r x = ∑ r, χ r x * a r x :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  have e2 : ∑ r, a r x * χ r x ^ 2 = ∑ r, χ r x ^ 2 * a r x :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [e1, e2]
  linarith

/-- Standing assumptions on the uniformisation rate: `2 Σ a ≤ Λ` in every state. -/
structure UnifRate (a : R → S → ℝ) (Λ : ℝ) : Prop where
  pos : 0 < Λ
  big : ∀ x, 2 * a0 a x < Λ

variable {Λ : ℝ}

lemma UnifRate.ne_a0 (hU : UnifRate a Λ) (ha : ∀ r x, 0 ≤ a r x) (x : S) : Λ ≠ a0 a x := by
  have h0 : 0 ≤ a0 a x := Finset.sum_nonneg fun r _ => ha r x
  have := hU.big x
  intro h; linarith

lemma uA_nonneg (hU : UnifRate a Λ) (ha : ∀ r x, 0 ≤ a r x) (e : Option R) (x : S) :
    0 ≤ uA a Λ e x := by
  have h0 : 0 ≤ a0 a x := Finset.sum_nonneg fun r _ => ha r x
  cases e with
  | none =>
    simp only [uA, sub_nonneg]
    rw [div_le_one hU.pos]
    linarith [hU.big x]
  | some r => exact div_nonneg (ha r x) hU.pos.le

lemma abs_uχ_le (hU : UnifRate a Λ) (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (e : Option R) (x : S) : |uχ a χ Λ e x| ≤ 1 := by
  cases e with
  | none =>
    have h0 : 0 ≤ a0 a x := Finset.sum_nonneg fun r _ => ha r x
    have hpos : 0 < Λ - a0 a x := by linarith [hU.big x]
    simp only [uχ, abs_div, abs_neg, abs_of_pos hpos]
    rw [div_le_one hpos]
    linarith [abs_flux_le χ ha hχ x, hU.big x]
  | some r => exact hχ r x

lemma uA_mirror (σ : S ≃ S) (τ : R ≃ R) (haσ : ∀ r x, a (τ r) (σ x) = a r x)
    (e : Option R) (x : S) : uA a Λ (Equiv.optionCongr τ e) (σ x) = uA a Λ e x := by
  cases e with
  | none => simp [uA, a0_mirror σ τ haσ]
  | some r => simp [uA, haσ]

lemma uNext_mirror (σ : S ≃ S) (τ : R ≃ R) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (e : Option R) (x : S) :
    uNext next (Equiv.optionCongr τ e) (σ x) = σ (uNext next e x) := by
  cases e with
  | none => rfl
  | some r => simp [uNext, hnσ]

/-- The compensating null event makes the mean chirality of a uniformised step zero. -/
lemma uFlux_zero (hU : UnifRate a Λ) (ha : ∀ r x, 0 ≤ a r x) (x : S) :
    ∑ e, uA a Λ e x * uχ a χ Λ e x = 0 := by
  have hx' : Λ - a0 a x ≠ 0 := sub_ne_zero.mpr (hU.ne_a0 ha x)
  have hΛ : Λ ≠ 0 := hU.pos.ne'
  simp only [uA, uχ, Fintype.sum_option]
  have : ∑ r, a r x / Λ * χ r x = flux a χ x / Λ := by
    rw [eq_div_iff hΛ, Finset.sum_mul]
    unfold flux
    exact Finset.sum_congr rfl fun r _ => by field_simp
  rw [this]
  field_simp
  ring

/-- Chiral weight of a uniformised step: at most `c / (Λ - A)`. -/
lemma uChiral_le (hU : UnifRate a Λ) (ha : ∀ r x, 0 ≤ a r x) {A c : ℝ} (hA : ∀ x, a0 a x ≤ A)
    (hAΛ : A < Λ) (hc : ∀ x, ∑ r, a r x * χ r x ^ 2 ≤ c) (x : S) :
    ∑ e, uA a Λ e x * uχ a χ Λ e x ^ 2 ≤ c / (Λ - A) := by
  have h0 : 0 ≤ a0 a x := Finset.sum_nonneg fun r _ => ha r x
  have hΛ : 0 < Λ := hU.pos
  have hd : 0 < Λ - a0 a x := by linarith [hU.big x]
  have hdA : 0 < Λ - A := by linarith
  set B := ∑ r, a r x * χ r x ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun r _ => mul_nonneg (ha r x) (sq_nonneg _)
  have hF := flux_sq_le χ ha x
  simp only [uA, uχ, Fintype.sum_option]
  have hsum : ∑ r, a r x / Λ * χ r x ^ 2 = B / Λ := by
    rw [eq_div_iff hΛ.ne', Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by field_simp
  rw [hsum]
  have e : (1 - a0 a x / Λ) * (-flux a χ x / (Λ - a0 a x)) ^ 2
      = flux a χ x ^ 2 / (Λ * (Λ - a0 a x)) := by
    field_simp
  rw [e]
  have step1 : flux a χ x ^ 2 / (Λ * (Λ - a0 a x)) + B / Λ ≤ B / (Λ - a0 a x) := by
    rw [div_add_div _ _ (by positivity) hΛ.ne', div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_le_mul_of_nonneg_right hF (le_of_lt hd), mul_pos hΛ hd]
  have step2 : B / (Λ - a0 a x) ≤ c / (Λ - A) := by
    have hBc : B ≤ c := hc x
    calc B / (Λ - a0 a x) ≤ B / (Λ - A) :=
          div_le_div_of_nonneg_left hB0 hdA (by linarith [hA x])
      _ ≤ c / (Λ - A) := div_le_div_of_nonneg_right hBc hdA.le
  linarith

/-- **Selection bound for the chemical master equation.** A mirror-symmetric stochastic reaction
network (`a ≥ 0`, mirror `σ` on states, `τ` on reactions), racemic start `x₀`, a parity-violating
bias `1 + χ ε` on every propensity (`|χ| ≤ 1`, `|ε| < 1`), an odd outcome `w` (`|w| ≤ 1`). If
`Σ_r a_r(x) χ_r(x)² ≤ c` in every state (`c` = the largest chiral firing rate), then at every time
`t ≥ 0`: `(E[w(X_t)])² ≤ exp(ε² c t) - 1`. -/
theorem cme_selection_bound (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (σ : S ≃ S) (τ : R ≃ R)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (w : S → ℝ) (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, |w x| ≤ 1)
    (x₀ : S) (hx₀ : σ x₀ = x₀) (c : ℝ) (hc : ∀ x, ∑ r, a r x * χ r x ^ 2 ≤ c)
    {ε : ℝ} (hε : |ε| < 1) {t : ℝ} (ht : 0 ≤ t) :
    cme a next χ ε t w x₀ ^ 2 ≤ Real.exp (ε ^ 2 * c * t) - 1 := by
  set A := ∑ x, a0 a x with hAdef
  have ha0 : ∀ x, 0 ≤ a0 a x := fun x => Finset.sum_nonneg fun r _ => ha r x
  have hA : ∀ x, a0 a x ≤ A := fun x =>
    Finset.single_le_sum (fun y _ => ha0 y) (Finset.mem_univ x)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => ha0 x
  have hc0 : 0 ≤ c :=
    le_trans (Finset.sum_nonneg fun r _ => mul_nonneg (ha r x₀) (sq_nonneg _)) (hc x₀)
  have hw2 : ∀ x, w x ^ 2 ≤ 1 := fun x => (sq_le_one_iff_abs_le_one _).mpr (hw1 x)
  -- the bound for every admissible uniformisation rate `Λ`
  have key : ∀ Λ, 2 * A + 1 ≤ Λ →
      cme a next χ ε t w x₀ ^ 2 ≤ Real.exp (t * Λ * (ε ^ 2 * c / (Λ - A))) - 1 := by
    intro Λ hΛ
    have hU : UnifRate a Λ := ⟨by linarith, fun x => by linarith [hA x]⟩
    have hΛ0 : Λ ≠ 0 := hU.pos.ne'
    have hAΛ : A < Λ := by linarith
    have huA := uA_nonneg hU ha
    set K0 := uK a next χ Λ 0 with hK0def
    set s := csign (uA a Λ) (uNext next) (uχ a χ Λ) with hsdef
    have hK0 : ∀ x y, 0 ≤ K0 x y := jump_nonneg (uNext next) (uχ a χ Λ) huA
    have hK1 : ∀ x, ∑ y, K0 x y = 1 := jump_sum (uNext next) (uχ a χ Λ)
    have hs : ∀ x y, |s x y| ≤ 1 :=
      abs_csign_le (uNext next) (uχ a χ Λ) huA (abs_uχ_le χ hU ha hχ)
    have hpv : uK a next χ Λ ε = fun x y => K0 x y * pvRatio K0 s ε x y :=
      jump_pv (uNext next) (uχ a χ Λ) huA ε
    have hmirror : ∀ x y, K0 (σ x) (σ y) = K0 x y :=
      jump_mirror (uNext next) (uχ a χ Λ) σ (Equiv.optionCongr τ) (uA_mirror σ τ haσ)
        (uNext_mirror next σ τ hnσ)
    have hm0 : ∀ x, ∑ z, K0 x z * s x z = 0 := by
      intro x
      rw [sum_jump_mul_csign (uNext next) (uχ a χ Λ) huA x (by rw [uA_a0 hΛ0]; norm_num),
        uFlux_zero χ hU ha x, zero_div]
    have hη : ∀ x, ∑ y, K0 x y * (pvRatio K0 s ε x y - 1) ^ 2 ≤ ε ^ 2 * c / (Λ - A) := by
      intro x
      have e : ∀ y, K0 x y * (pvRatio K0 s ε x y - 1) ^ 2 = ε ^ 2 * (K0 x y * s x y ^ 2) := by
        intro y; unfold pvRatio; rw [hm0 x]; ring
      rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.mul_sum, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
      calc ∑ y, K0 x y * s x y ^ 2 ≤ chiralProb (uA a Λ) (uχ a χ Λ) x :=
            jump_count (uNext next) (uχ a χ Λ) huA x
        _ = ∑ e, uA a Λ e x * uχ a χ Λ e x ^ 2 := by
            unfold chiralProb; rw [uA_a0 hΛ0, div_one]
        _ ≤ c / (Λ - A) := uChiral_le χ hU ha hA hAΛ hc x
    have hb : ∀ n, (expect (uK a next χ Λ ε) w n x₀) ^ 2
        ≤ (1 + ε ^ 2 * c / (Λ - A)) ^ n - 1 := by
      intro n
      rw [hpv]
      exact selection_bound K0 (pvRatio K0 s ε) σ w _ x₀ hK0 hK1
        (pvRatio_sum K0 s hK0 hK1 hs ε hε) hη hmirror hw hw2 hx₀ n
    have hKε0 : ∀ x y, 0 ≤ uK a next χ Λ ε x y := by
      intro x y; rw [hpv]
      exact mul_nonneg (hK0 x y) (pvRatio_nonneg K0 s hK0 hK1 hs ε hε x y)
    have hKε1 : ∀ x, ∑ y, uK a next χ Λ ε x y = 1 := by
      intro x; rw [hpv]; exact pvRatio_sum K0 s hK0 hK1 hs ε hε x
    have hu : HasSum (fun n : ℕ => Real.exp (-(t * Λ)) * ((t * Λ) ^ n / n !)
        * expect (uK a next χ Λ ε) w n x₀) (cme a next χ ε t w x₀) := by
      unfold cme
      rw [gen_eq_unif next χ hΛ0 (fun x => hU.ne_a0 ha x) ε]
      exact hasSum_exp_mulVec _ hKε0 hKε1 Λ t w x₀
    have hp : ∀ n : ℕ, 0 ≤ Real.exp (-(t * Λ)) * ((t * Λ) ^ n / n !) := fun n => by
      have : 0 ≤ t * Λ := mul_nonneg ht hU.pos.le
      positivity
    have hV : HasSum (fun n : ℕ => Real.exp (-(t * Λ)) * ((t * Λ) ^ n / n !)
        * ((1 + ε ^ 2 * c / (Λ - A)) ^ n - 1))
        (Real.exp (t * Λ * (ε ^ 2 * c / (Λ - A))) - 1) := by
      have h := (hasSum_poisson_pow (t * Λ) (1 + ε ^ 2 * c / (Λ - A))).sub
        (hasSum_poisson (t * Λ))
      convert h using 1
      · funext n; ring
      · rw [add_sub_cancel_left]
    exact hasSum_sq_le hp (hasSum_poisson (t * Λ))
      (fun n => abs_expect_le_bound _ hKε0 hKε1 w 1 hw1 n x₀) hu hb hV
  -- let `Λ → ∞`
  have hlim : Tendsto (fun Λ : ℝ => Real.exp (t * Λ * (ε ^ 2 * c / (Λ - A))) - 1) atTop
      (𝓝 (Real.exp (ε ^ 2 * c * t) - 1)) := by
    have h0 : Tendsto (fun Λ : ℝ => Λ - A) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-A) tendsto_id).congr fun Λ => by
        simp [sub_eq_add_neg]
    have h1 : Tendsto (fun Λ : ℝ => A / (Λ - A)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h0
    have h2 : Tendsto (fun Λ : ℝ => ε ^ 2 * c * t * (1 + A / (Λ - A))) atTop
        (𝓝 (ε ^ 2 * c * t * (1 + 0))) :=
      (tendsto_const_nhds.add h1).const_mul _
    rw [add_zero, mul_one] at h2
    have h3 := ((Real.continuous_exp.tendsto _).comp h2).sub_const 1
    apply h3.congr'
    filter_upwards [eventually_gt_atTop A] with Λ hΛ
    have : Λ - A ≠ 0 := sub_ne_zero.mpr hΛ.ne'
    simp only [Function.comp]
    congr 2
    field_simp
    ring
  exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨2 * A + 1, key⟩)

/-- **Curie principle for the master equation**: without bias, `P_t(L) = P_t(D)` at every `t`. -/
theorem cme_curie (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (σ : S ≃ S) (τ : R ≃ R)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (w : S → ℝ) (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, |w x| ≤ 1)
    (x₀ : S) (hx₀ : σ x₀ = x₀) {t : ℝ} (ht : 0 ≤ t) :
    cme a next χ 0 t w x₀ = 0 := by
  have h := cme_selection_bound next χ ha hχ σ τ haσ hnσ w hw hw1 x₀ hx₀
    (∑ x, ∑ r, a r x * χ r x ^ 2)
    (fun x => Finset.single_le_sum (f := fun x => ∑ r, a r x * χ r x ^ 2)
      (fun y _ => Finset.sum_nonneg fun r _ => mul_nonneg (ha r y) (sq_nonneg _))
      (Finset.mem_univ x)) (ε := 0) (by simp) ht
  have h' : cme a next χ 0 t w x₀ ^ 2 ≤ 0 := by simpa using h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h' (sq_nonneg _))

lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos x).le]

/-- **Difference quotient bound.** For `0 < |ε| < 1`: `(E[w(X_t)] / ε)² ≤ c t · exp(ε² c t)`. -/
theorem cme_quotient_bound (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (σ : S ≃ S) (τ : R ≃ R)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (w : S → ℝ) (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, |w x| ≤ 1)
    (x₀ : S) (hx₀ : σ x₀ = x₀) (c : ℝ) (hc : ∀ x, ∑ r, a r x * χ r x ^ 2 ≤ c)
    {ε : ℝ} (hε : |ε| < 1) (hε0 : ε ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (cme a next χ ε t w x₀ / ε) ^ 2 ≤ c * t * Real.exp (ε ^ 2 * c * t) := by
  have hc0 : 0 ≤ c :=
    le_trans (Finset.sum_nonneg fun r _ => mul_nonneg (ha r x₀) (sq_nonneg _)) (hc x₀)
  have hb := cme_selection_bound next χ ha hχ σ τ haσ hnσ w hw hw1 x₀ hx₀ c hc hε ht
  have hexp := exp_sub_one_le_mul_exp (ε ^ 2 * c * t)
  have hε2 : 0 < ε ^ 2 := lt_of_le_of_ne (sq_nonneg ε) (Ne.symm (pow_ne_zero 2 hε0))
  rw [div_pow, div_le_iff₀ hε2]
  nlinarith [hb, hexp]

/-- **Slope bound for the master equation.** If `ε ↦ P_t(L) - P_t(D)` has a derivative at `0`,
then `slope² ≤ c t`: at most the (maximal) expected number of chiral firings up to `t`. -/
theorem cme_slope_bound (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (σ : S ≃ S) (τ : R ≃ R)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (w : S → ℝ) (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, |w x| ≤ 1)
    (x₀ : S) (hx₀ : σ x₀ = x₀) (c : ℝ) (hc : ∀ x, ∑ r, a r x * χ r x ^ 2 ≤ c)
    {t : ℝ} (ht : 0 ≤ t) (slope : ℝ)
    (hd : HasDerivAt (fun ε => cme a next χ ε t w x₀) slope 0) :
    slope ^ 2 ≤ c * t := by
  have hf0 := cme_curie next χ ha hχ σ τ haσ hnσ w hw hw1 x₀ hx₀ ht
  have hT := (hd.tendsto_slope_zero).pow 2
  have hU : Tendsto (fun e : ℝ => c * t * Real.exp (e ^ 2 * c * t)) (𝓝[≠] 0) (𝓝 (c * t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hcont : Continuous fun e : ℝ => c * t * Real.exp (e ^ 2 * c * t) := by fun_prop
    simpa using hcont.tendsto 0
  apply le_of_tendsto_of_tendsto hT hU
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with e he0 he1
  have he1' : |e| < 1 := by simpa [Real.dist_eq] using he1
  have hq := cme_quotient_bound next χ ha hχ σ τ haσ hnσ w hw hw1 x₀ hx₀ c hc he1' he0 ht
  simp only [smul_eq_mul, zero_add, hf0, sub_zero]
  rw [inv_mul_eq_div]
  exact hq

end CME

end ChiralBound
