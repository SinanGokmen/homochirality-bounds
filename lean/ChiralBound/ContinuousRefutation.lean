import ChiralBound.Conjecture1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuous time: the refutation of Conjecture 1, existence of the variation, reversible chains

* `gibbs_of_no_memory`: if the midpoint current vanishes, the slope is `Σ π (c − k)(w − h_t)`.
* `exists_variation`: the backward equation and its first variation are always solvable.
* `reversible_bound`: in detailed balance `|S_t| ≤ √Var(c)` (constant 1, not 2).
* `conjecture1_refuted_continuous`: a six-state jump process with rational rates, `m = 0`, `Var = 1`,
  whose slope at `t = π` exceeds 1. The eigenvalue pair is `−21/20 ± i`.
* `kn_storage_ratio`: at the critical point of a slow passage, `S/E|c| = 1/√2`.
-/

open Finset

namespace ChiralBound

section General

variable {S : Type*} [Fintype S]

/-- If the current weighted by the edge midpoints of `c` vanishes edge by edge, only the Gibbs term
is left. -/
theorem gibbs_of_no_memory (Q : S → S → ℝ) (π c w : S → ℝ) (h u : ℝ → S → ℝ) (a k : ℝ)
    (hrow : ∀ x, ∑ y, Q x y = 0) (hπ : ∀ y, ∑ x, π x * Q x y = 0)
    (hJ : ∀ x y, (π x * Q x y - π y * Q y x) * ((c x + c y) / 2 - a) = 0)
    (h0 : ∀ x, h 0 x = w x) (u0 : ∀ x, u 0 x = 0)
    (hh : ∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t)
    (hu : ∀ t x, HasDerivAt (fun s => u s x)
      (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x))) t) (t : ℝ) :
    ∑ x, π x * u t x = ∑ x, π x * (c x - k) * (w x - h t x) := by
  set F : S → S → ℝ := fun x y => π x * Q x y with hF
  have hr : ∀ x, ∑ y, F x y = 0 := fun x => by simp only [hF, ← Finset.mul_sum, hrow, mul_zero]
  have dM : ∀ t, HasDerivAt
      (fun t => ∑ x, π x * u t x - ∑ x, π x * (c x - k) * (w x - h t x)) 0 t := by
    intro t
    have d1 : HasDerivAt (fun t => ∑ x, π x * u t x)
        (∑ x, π x * (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x)))) t :=
      HasDerivAt.fun_sum fun x _ => (hu t x).const_mul _
    have d2 : HasDerivAt (fun t => ∑ x, π x * (c x - k) * (w x - h t x))
        (∑ x, π x * (c x - k) * (-∑ y, Q x y * h t y)) t :=
      HasDerivAt.fun_sum fun x _ => ((hh t x).const_sub (w x)).const_mul _
    have z : ∑ x, ∑ y, (F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h t y - h t x) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        have := hJ x y
        simp only [hF]
        rw [div_mul_eq_mul_div, this]; simp
    have e : (0 : ℝ) = ∑ x, π x * (∑ y, Q x y * u t y
          + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x)))
        - ∑ x, π x * (c x - k) * (-∑ y, Q x y * h t y) := by
      rw [← z, ← midpoint_identity F hr hπ c (h t) a k]
      have l := flux_right F hπ (u t)
      rw [← zero_add (∑ x, ∑ y, F x y * ((c y - c x) / 2 * (h t y - h t x))), ← l]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hF, mul_add, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]; exact d1.sub d2
  have hc := is_const_of_deriv_eq_zero (fun t => (dM t).differentiableAt) (fun t => (dM t).deriv) t 0
  simp only [u0, h0, mul_zero, sub_self, Finset.sum_const_zero] at hc
  linarith

/-- `‖h_t‖²_π` decreases. -/
lemma norm_deriv (Q : S → S → ℝ) (π : S → ℝ) (h : ℝ → S → ℝ) (hrow : ∀ x, ∑ y, Q x y = 0)
    (hπ : ∀ y, ∑ x, π x * Q x y = 0)
    (hh : ∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t) (t : ℝ) :
    HasDerivAt (fun t => ∑ x, π x * h t x ^ 2)
      (-∑ x, ∑ y, (π x * Q x y + π y * Q y x) / 2 * (h t y - h t x) ^ 2) t := by
  have hr : ∀ x, ∑ y, π x * Q x y = 0 := fun x => by rw [← Finset.mul_sum, hrow, mul_zero]
  have e : -∑ x, ∑ y, (π x * Q x y + π y * Q y x) / 2 * (h t y - h t x) ^ 2
      = ∑ x, π x * (2 * h t x * ∑ y, Q x y * h t y) := by
    rw [← dirichlet_identity (fun x y => π x * Q x y) hr hπ (h t)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_
  simpa using (hh t x).fun_pow 2

lemma norm_antitone (Q : S → S → ℝ) (π : S → ℝ) (h : ℝ → S → ℝ) (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hπ0 : ∀ x, 0 ≤ π x) (hrow : ∀ x, ∑ y, Q x y = 0) (hπ : ∀ y, ∑ x, π x * Q x y = 0)
    (hh : ∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t) :
    Antitone fun t => ∑ x, π x * h t x ^ 2 :=
  antitone_of_deriv_nonpos (fun t => (norm_deriv Q π h hrow hπ hh t).differentiableAt) fun t => by
    rw [(norm_deriv Q π h hrow hπ hh t).deriv, neg_nonpos]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · have := mul_nonneg (hπ0 x) (hQ x y hxy)
      have := mul_nonneg (hπ0 y) (hQ y x (Ne.symm hxy))
      positivity

/-- **Detailed balance: constant 1.** -/
theorem reversible_bound (Q : S → S → ℝ) (π c w : S → ℝ) (h u : ℝ → S → ℝ) (k : ℝ)
    (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, ∑ y, Q x y = 0)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hdb : ∀ x y, π x * Q x y = π y * Q y x)
    (hw : ∀ x, |w x| ≤ 1) (h0 : ∀ x, h 0 x = w x) (u0 : ∀ x, u 0 x = 0)
    (hh : ∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t)
    (hu : ∀ t x, HasDerivAt (fun s => u s x)
      (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x))) t)
    (t : ℝ) (ht : 0 ≤ t) :
    |∑ x, π x * u t x| ≤ Real.sqrt (∑ x, π x * (c x - k) ^ 2) := by
  have hπ : ∀ y, ∑ x, π x * Q x y = 0 := fun y => by
    simp only [hdb _ y, ← Finset.mul_sum, hrow, mul_zero]
  rw [gibbs_of_no_memory Q π c w h u 0 k hrow hπ (fun x y => by rw [hdb x y]; ring) h0 u0 hh hu t]
  -- `⟨h_s, h_{t-s}⟩` does not depend on `s`
  have dC : ∀ s, HasDerivAt (fun s => ∑ x, π x * (h s x * h (t - s) x)) 0 s := by
    intro s
    have d : ∀ x, HasDerivAt (fun s => h (t - s) x) (-∑ y, Q x y * h (t - s) y) s := fun x => by
      have := HasDerivAt.comp_const_sub t s (hh (t - s) x)
      simpa using this
    have e : (0 : ℝ) = ∑ x, π x * ((∑ y, Q x y * h s y) * h (t - s) x
        + h s x * (-∑ y, Q x y * h (t - s) y)) := by
      have e1 : ∑ x, π x * ((∑ y, Q x y * h s y) * h (t - s) x)
          = ∑ x, ∑ y, π x * Q x y * (h s y * h (t - s) x) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have e2 : ∑ x, π x * (h s x * ∑ y, Q x y * h (t - s) y)
          = ∑ x, ∑ y, π x * Q x y * (h s y * h (t - s) x) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hdb y x]; ring
      simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, e1, e2]; ring
    rw [e]
    exact HasDerivAt.fun_sum fun x _ => ((hh s x).mul (d x)).const_mul _
  have hc := is_const_of_deriv_eq_zero (fun s => (dC s).differentiableAt) (fun s => (dC s).deriv)
    0 (t / 2)
  have hhalf : ∑ x, π x * (w x * h t x) = ∑ x, π x * h (t / 2) x ^ 2 := by
    simp only [h0, sub_zero] at hc
    rw [hc]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show t - t / 2 = t / 2 by ring]; ring
  have anti := norm_antitone Q π h hQ hπ0 hrow hπ hh
  have a1 : ∑ x, π x * h t x ^ 2 ≤ ∑ x, π x * h (t / 2) x ^ 2 := anti (by linarith)
  have a2 : 0 ≤ ∑ x, π x * h (t / 2) x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
  have a3 : ∑ x, π x * w x ^ 2 ≤ 1 := by
    rw [← hπ1]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hπ0 x) (by
      have := abs_le.mp (hw x); nlinarith)
  have a4 : ∑ x, π x * (w x - h t x) ^ 2 ≤ 1 := by
    have : ∑ x, π x * (w x - h t x) ^ 2 = ∑ x, π x * w x ^ 2 - 2 * ∑ x, π x * (w x * h t x)
        + ∑ x, π x * h t x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hhalf]; linarith
  have hv : 0 ≤ ∑ x, π x * (c x - k) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
  have hcs := gibbs_wcs hπ0 (fun x => c x - k) (fun x => w x - h t x)
  exact Real.abs_le_sqrt (hcs.trans (mul_le_of_le_one_right hv a4))

/-- **Existence**: the backward equation and its first variation always have a solution. -/
theorem exists_variation (Q : S → S → ℝ) (c w : S → ℝ) : ∃ h u : ℝ → S → ℝ,
    (∀ x, h 0 x = w x) ∧ (∀ x, u 0 x = 0) ∧
    (∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t) ∧
    (∀ t x, HasDerivAt (fun s => u s x)
      (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x))) t) := by
  let G₀ : ((S → ℝ) × (S → ℝ)) →ₗ[ℝ] ((S → ℝ) × (S → ℝ)) :=
    { toFun := fun v => (fun x => ∑ y, Q x y * v.1 y, fun x => ∑ y, Q x y * v.2 y
          + ∑ y, Q x y * ((c y - c x) / 2 * (v.1 y - v.1 x)))
      map_add' := fun v v' => by
        ext x
        · simp only [Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      map_smul' := fun a v => by
        ext x
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring }
  let G := LinearMap.toContinuousLinearMap G₀
  let v : (S → ℝ) × (S → ℝ) := (w, 0)
  have hG : ∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • G) v)
      (G (NormedSpace.exp (t • G) v)) t := fun t => by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) G t).clm_apply (hasDerivAt_const t v)
    simpa using this
  refine ⟨fun t => (NormedSpace.exp (t • G) v).1, fun t => (NormedSpace.exp (t • G) v).2,
    fun x => by simp [v], fun x => by simp [v], fun t x => ?_, fun t x => ?_⟩
  · exact (hasDerivAt_pi.mp (hG t).fst) x
  · exact (hasDerivAt_pi.mp (hG t).snd) x

end General

/-! ### The counterexample -/

def ccP : Fin 6 → ℚ := ![1544508, 12200, 1549570, 1544508, 12200, 1549570]
def ccF : Fin 6 → Fin 6 → ℚ :=
  ![![0, 1675260, 0, 0, 0, 46989], ![130418, 0, 2249192, 0, 0, 0], ![0, 704350, 0, 1591831, 0, 0],
    ![0, 0, 46989, 0, 1675260, 0], ![0, 0, 0, 130418, 0, 2249192], ![1591831, 0, 0, 0, 704350, 0]]
def ccQ (x y : Fin 6) : ℚ := (ccF x y - if x = y then ∑ z, ccF x z else 0) / ccP x
def ccC : Fin 6 → ℚ := ![1, -1, 1, -1, 1, -1]
def ccA : Fin 6 → ℚ := ![100 / 101, 1, 100 / 101, -100 / 101, -1, -100 / 101]
def ccB : Fin 6 → ℚ := ![100 / 101, -89 / 101, -100 / 101, -100 / 101, 89 / 101, 100 / 101]

lemma ccA_eq : ∀ x, ∑ y, ccQ x y * ccA y = -(21 / 20) * ccA x + ccB x := by decide +kernel
lemma ccB_eq : ∀ x, ∑ y, ccQ x y * ccB y = -(21 / 20) * ccB x - ccA x := by decide +kernel
lemma ccS_eq : ∑ x, ccP x / 6212556 * ccC x * ccA x = 1027252 / 1045780.26 := by decide +kernel

/-- Closed-form backward solution. -/
noncomputable def ccH (t : ℝ) (x : Fin 6) : ℝ :=
  Real.exp (-(21 / 20) * t) * (Real.cos t * ccA x + Real.sin t * ccB x)

lemma ccH_deriv (t : ℝ) (x : Fin 6) :
    HasDerivAt (fun s => ccH s x) (∑ y, (ccQ x y : ℝ) * ccH t y) t := by
  have eA : ∑ y, (ccQ x y : ℝ) * ccA y = -(21 / 20) * ccA x + ccB x := by
    have := congrArg (Rat.cast : ℚ → ℝ) (ccA_eq x)
    push_cast at this; exact this
  have eB : ∑ y, (ccQ x y : ℝ) * ccB y = -(21 / 20) * ccB x - ccA x := by
    have := congrArg (Rat.cast : ℚ → ℝ) (ccB_eq x)
    push_cast at this; exact this
  have e : ∑ y, (ccQ x y : ℝ) * ccH t y = Real.exp (-(21 / 20) * t)
      * (Real.cos t * (-(21 / 20) * ccA x + ccB x) + Real.sin t * (-(21 / 20) * ccB x - ccA x)) := by
    rw [← eA, ← eB]
    simp only [ccH, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  have d1 := ((hasDerivAt_id' t).const_mul (-(21 / 20) : ℝ)).exp
  have d2 := ((Real.hasDerivAt_cos t).mul_const (ccA x : ℝ)).add
    ((Real.hasDerivAt_sin t).mul_const (ccB x : ℝ))
  have d3 : HasDerivAt (fun s => ccH s x) (Real.exp (-(21 / 20) * t) * (-(21 / 20) * 1)
      * (Real.cos t * ccA x + Real.sin t * ccB x)
      + Real.exp (-(21 / 20) * t) * (-Real.sin t * ccA x + Real.cos t * ccB x)) t := d1.mul d2
  convert d3 using 1
  ring

/-- **Conjecture 1 fails in continuous time.** Rational rates, microscopic reversibility, `c = ±1`
with `Σ π c = 0`, every edge flips `c` (`m = 0`), `Var c = 1`; at `t = π` the slope exceeds 1 for the
(existing, see `exists_variation`) solution of the variation equation. -/
theorem conjecture1_refuted_continuous : ∃ (Q : Fin 6 → Fin 6 → ℝ) (π c w : Fin 6 → ℝ) (t : ℝ),
    0 < t ∧ (∀ x y, x ≠ y → 0 ≤ Q x y) ∧ (∀ x, ∑ y, Q x y = 0) ∧ (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧
    (∀ y, ∑ x, π x * Q x y = 0) ∧ (∀ x y, π x * Q x y = 0 → π y * Q y x = 0) ∧
    (∑ x, π x * c x = 0) ∧ (∑ x, π x * c x ^ 2 = 1) ∧
    (∀ x y, x ≠ y → π x * Q x y ≠ 0 → (c x + c y) / 2 = 0) ∧ (∀ x, |w x| ≤ 1) ∧
    ∀ h u : ℝ → Fin 6 → ℝ, (∀ x, h 0 x = w x) → (∀ x, u 0 x = 0) →
      (∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t) →
      (∀ t x, HasDerivAt (fun s => u s x)
        (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x))) t) →
      Real.sqrt (∑ x, π x * c x ^ 2) < |∑ x, π x * u t x| := by
  have hQ : ∀ x y, x ≠ y → (0 : ℝ) ≤ ccQ x y := by
    have : ∀ x y, x ≠ y → 0 ≤ ccQ x y := by decide +kernel
    exact fun x y h => by exact_mod_cast this x y h
  have hrow : ∀ x, ∑ y, (ccQ x y : ℝ) = 0 := by
    have : ∀ x, ∑ y, ccQ x y = 0 := by decide +kernel
    exact fun x => by exact_mod_cast this x
  have hP : ∀ x, (0 : ℝ) < ((ccP x / 6212556 : ℚ) : ℝ) := by
    have : ∀ x, 0 < ccP x / 6212556 := by decide +kernel
    exact fun x => by exact_mod_cast this x
  have hP1 : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) = 1 := by
    have : ∑ x, ccP x / 6212556 = 1 := by decide +kernel
    exact_mod_cast this
  have hst : ∀ y, ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * ccQ x y = 0 := by
    have : ∀ y, ∑ x, ccP x / 6212556 * ccQ x y = 0 := by decide +kernel
    exact fun y => by exact_mod_cast this y
  have hrev : ∀ x y, ((ccP x / 6212556 : ℚ) : ℝ) * ccQ x y = 0
      → ((ccP y / 6212556 : ℚ) : ℝ) * ccQ y x = 0 := by
    have : ∀ x y, ccP x / 6212556 * ccQ x y = 0 → ccP y / 6212556 * ccQ y x = 0 := by
      decide +kernel
    exact fun x y h => by exact_mod_cast this x y (by exact_mod_cast h)
  have hc0 : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * ccC x = 0 := by
    have : ∑ x, ccP x / 6212556 * ccC x = 0 := by decide +kernel
    exact_mod_cast this
  have hc2 : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * (ccC x : ℝ) ^ 2 = 1 := by
    have : ∑ x, ccP x / 6212556 * ccC x ^ 2 = 1 := by decide +kernel
    exact_mod_cast this
  have hflip : ∀ x y, x ≠ y → ((ccP x / 6212556 : ℚ) : ℝ) * ccQ x y ≠ 0
      → ((ccC x : ℝ) + ccC y) / 2 = 0 := by
    have : ∀ x y, x ≠ y → ccP x / 6212556 * ccQ x y ≠ 0 → (ccC x + ccC y) / 2 = 0 := by
      decide +kernel
    exact fun x y hxy h => by exact_mod_cast this x y hxy (by exact_mod_cast h)
  have hw : ∀ x, |(ccA x : ℝ)| ≤ 1 := by
    have : ∀ x, |ccA x| ≤ 1 := by decide +kernel
    exact fun x => by exact_mod_cast this x
  refine ⟨fun x y => ccQ x y, fun x => ((ccP x / 6212556 : ℚ) : ℝ), fun x => ccC x, fun x => ccA x,
    Real.pi, Real.pi_pos, hQ, hrow, hP, hP1, hst, hrev, hc0, hc2, hflip, hw, ?_⟩
  intro h u h0 u0 hh hu
  -- uniqueness: `h` is the closed form
  have hd : ∀ t x, HasDerivAt (fun s => h s x - ccH s x)
      (∑ y, (ccQ x y : ℝ) * (h t y - ccH t y)) t := fun t x => by
    have := (hh t x).sub (ccH_deriv t x)
    convert this using 1
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hz := norm_antitone (fun x y => (ccQ x y : ℝ)) (fun x => ((ccP x / 6212556 : ℚ) : ℝ))
    (fun s x => h s x - ccH s x) hQ (fun x => (hP x).le) hrow hst hd Real.pi_pos.le
  have hzero : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * (h 0 x - ccH 0 x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h0]; simp [ccH]
  simp only [hzero] at hz
  have hpi : ∀ x, h Real.pi x = -Real.exp (-(21 / 20) * Real.pi) * ccA x := fun x => by
    have hnn : ∀ x ∈ (Finset.univ : Finset (Fin 6)),
        0 ≤ ((ccP x / 6212556 : ℚ) : ℝ) * (h Real.pi x - ccH Real.pi x) ^ 2 :=
      fun x _ => mul_nonneg (hP x).le (sq_nonneg _)
    have e := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hz (Finset.sum_nonneg hnn)) x (Finset.mem_univ x)
    have e2 : h Real.pi x - ccH Real.pi x = 0 := by
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e (hP x).ne'
      · exact pow_eq_zero_iff two_ne_zero |>.mp e
    have : h Real.pi x = ccH Real.pi x := by linarith
    rw [this, ccH, Real.cos_pi, Real.sin_pi]; ring
  have hS := gibbs_of_no_memory (fun x y => (ccQ x y : ℝ)) (fun x => ((ccP x / 6212556 : ℚ) : ℝ))
    (fun x => (ccC x : ℝ)) (fun x => (ccA x : ℝ)) h u 0 0 hrow hst (fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hf : ((ccP x / 6212556 : ℚ) : ℝ) * ccQ x y = 0
        · rw [hf, hrev x y hf]; simp
        · rw [hflip x y hxy hf]; simp) h0 u0 hh hu Real.pi
  have hcw : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * ccC x * ccA x = 1027252 / 1045780.26 := by
    have := congrArg (Rat.cast : ℚ → ℝ) ccS_eq
    push_cast at this ⊢; rw [this]
  have hSv : ∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * u Real.pi x
      = (1 + Real.exp (-(21 / 20) * Real.pi)) * (1027252 / 1045780.26) := by
    rw [hS, ← hcw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hpi]; ring
  have hexp : (0.0183 : ℝ) < Real.exp (-(21 / 20) * Real.pi) := by
    have h1 : Real.exp (-4) ≤ Real.exp (-(21 / 20) * Real.pi) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2])
    have h2 : (0.0183 : ℝ) < Real.exp (-4) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        _ < 0.0183⁻¹ := by norm_num
    linarith
  change Real.sqrt (∑ x, ((ccP x / 6212556 : ℚ) : ℝ) * (ccC x : ℝ) ^ 2) < _
  rw [hc2, Real.sqrt_one, hSv]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have := mul_lt_mul_of_pos_right (add_lt_add_right hexp 1)
    (by norm_num : (0 : ℝ) < 1027252 / 1045780.26)
  refine lt_trans ?_ this
  norm_num

/-- **Kondepudi–Nelson storage ratio.** On a slow passage with rate `R` of chiral events and growth rate
`a t`, the response `u = (R/2) ∫ e^{−a s²/2}` and the variance `v = R ∫ e^{−a s²}` accumulated up to the
critical time satisfy `u/v = 1/√2`: a universal fraction of the equilibrium value 1. -/
theorem kn_storage_ratio (a R : ℝ) (ha : 0 < a) (hR : 0 < R) :
    (R / 2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(a / 2) * s ^ 2))
      / (R * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s ^ 2)) = 1 / Real.sqrt 2 := by
  rw [integral_gaussian_Ioi, integral_gaussian_Ioi]
  have e : Real.sqrt (Real.pi / (a / 2)) = Real.sqrt 2 * Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; congr 1; field_simp
  have h1 : 0 < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [e, div_eq_div_iff (by positivity) h2.ne']
  linear_combination (R / 4 * Real.sqrt (Real.pi / a)) * h3

end ChiralBound

