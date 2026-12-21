import ChiralBound.Fisher
import ChiralBound.Listen

/-!
# From a stochastic reaction network to the Markov chain of the bounds

The bounds of `Basic.lean` and `Fisher.lean` are stated for an abstract finite kernel `P` and a
tilt `pvRatio P s ε`. Here we prove that **every** stochastic reaction network produces exactly
that structure, so the bounds hold for any chemistry that is a reaction network.

A network on a finite state space `S` (molecule-count configurations) has a finite set of
reactions `R`. Reaction `r` fires in state `x` with propensity `a r x ≥ 0` and leads to
`next r x`. Its chirality sign is `χ r x` (`+1` makes L, `-1` makes D, `0` achiral); the
parity-violating bias multiplies the propensity by `1 + χ ε`.

The **event chain** (the Gillespie / jump chain: the sequence of states after each firing) is
`jump ε x y = Σ_{r : next r x = y} a r x (1 + χ ε) / Σ_r a r x (1 + χ ε)`
(and `jump ε x = δ_x` when nothing can fire).

* `jump_stochastic`, `jump_mirror`: the unbiased chain is a stochastic kernel; a mirror-symmetric
  network (`a (τ r) (σ x) = a r x`, `next (τ r) (σ x) = σ (next r x)`) gives a mirror-symmetric
  kernel.
* `jump_pv`: the biased chain is **exactly** `jump 0 · pvRatio (jump 0) csign ε`, for every `ε`,
  with `csign x y` the propensity-weighted chirality sign of the step `x → y`.
* `jump_count`: the per-step chiral weight of the kernel is at most the probability that the
  next firing is a chiral one (Cauchy–Schwarz over the reactions that lead to the same state).
* `crn_curie`, `crn_selection_bound`, `crn_slope_bound`: the main bounds in network language,
  with `firings n x₀ = E⁰[number of chiral firings among the first n events]`.

The step `chemistry → reaction network` (well-mixed, dilute: the chemical master equation)
is physics and is not proved here.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ChiralBound

section Agg

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

/-- Mass of the events `e` (weights `p e`) that lead to state `y`. -/
def agg (p : E → ℝ) (nxt : E → S) (y : S) : ℝ := ∑ e, if nxt e = y then p e else 0

lemma agg_sum (p : E → ℝ) (nxt : E → S) : ∑ y, agg p nxt y = ∑ e, p e := by
  unfold agg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by simp

lemma agg_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (nxt : E → S) (y : S) : 0 ≤ agg p nxt y :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hp e]

lemma agg_add (p q : E → ℝ) (nxt : E → S) (y : S) :
    agg (fun e => p e + q e) nxt y = agg p nxt y + agg q nxt y := by
  unfold agg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

lemma agg_mul (c : ℝ) (p : E → ℝ) (nxt : E → S) (y : S) :
    agg (fun e => c * p e) nxt y = c * agg p nxt y := by
  unfold agg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

/-- Events of zero mass carry nothing: `agg p = 0 → agg (p g) = 0`. -/
lemma agg_eq_zero {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (nxt : E → S) (g : E → ℝ) (y : S)
    (h : agg p nxt y = 0) : agg (fun e => p e * g e) nxt y = 0 := by
  unfold agg at *
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by split_ifs <;> simp [hp e])).mp h
  exact Finset.sum_eq_zero fun e he => by
    have := hz e he
    split_ifs at this ⊢ with h'
    · show p e * g e = 0
      rw [this, zero_mul]
    · rfl

/-- **Aggregation loses no Fisher information bound** (Titu / Cauchy–Schwarz):
`Σ_y (Σ_{e→y} p g)² / Σ_{e→y} p ≤ Σ_e p g²`. -/
lemma agg_titu {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (nxt : E → S) (g : E → ℝ) :
    ∑ y, agg (fun e => p e * g e) nxt y ^ 2 / agg p nxt y ≤ ∑ e, p e * g e ^ 2 := by
  rw [← agg_sum (fun e => p e * g e ^ 2) nxt]
  refine Finset.sum_le_sum fun y _ => ?_
  have hb : ∀ e, 0 ≤ (if nxt e = y then p e else 0) := fun e => by split_ifs <;> simp [hp e]
  have hcs := wcs g (fun e => if nxt e = y then p e else 0) hb
  have e1 : agg (fun e => p e * g e) nxt y = ∑ e, g e * (if nxt e = y then p e else 0) :=
    Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [mul_comm]
  have e2 : agg (fun e => p e * g e ^ 2) nxt y
      = ∑ e, g e ^ 2 * (if nxt e = y then p e else 0) :=
    Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [mul_comm]
  have e3 : agg p nxt y = ∑ e, (if nxt e = y then p e else 0) := rfl
  rw [e1, e2, e3]
  have hK : 0 ≤ ∑ e, (if nxt e = y then p e else 0) := Finset.sum_nonneg fun e _ => hb e
  have hN : 0 ≤ ∑ e, g e ^ 2 * (if nxt e = y then p e else 0) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (sq_nonneg _) (hb e)
  rcases eq_or_lt_of_le hK with h | h
  · rw [← h, div_zero]; exact hN
  · rw [div_le_iff₀ h]; exact hcs

end Agg

section Network

variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
variable (a : R → S → ℝ) (next : R → S → S) (χ : R → S → ℝ)

/-- Total propensity of the unbiased network. -/
def a0 (x : S) : ℝ := ∑ r, a r x

/-- Biased propensity `a (1 + χ ε)`. -/
def aε (ε : ℝ) (r : R) (x : S) : ℝ := a r x * (1 + χ r x * ε)

/-- Event (jump) chain of the biased network. -/
noncomputable def jump (ε : ℝ) (x y : S) : ℝ :=
  if a0 a x = 0 then (if y = x then 1 else 0)
  else agg (fun r => aε a χ ε r x) (fun r => next r x) y / ∑ r, aε a χ ε r x

/-- Propensity-weighted chirality sign of the step `x → y`. -/
noncomputable def csign (x y : S) : ℝ :=
  agg (fun r => a r x * χ r x) (fun r => next r x) y / agg (fun r => a r x) (fun r => next r x) y

/-- Probability, under the unbiased network, that the next firing is chiral (weight `χ²`). -/
noncomputable def chiralProb (x : S) : ℝ := (∑ r, a r x * χ r x ^ 2) / a0 a x

/-- `E⁰ₓ[Σ_{k<n} χ(R_k)²]`: expected number of chiral firings among the first `n` events. -/
noncomputable def firings : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, x => chiralProb a χ x + ∑ y, jump a next χ 0 x y * firings n y

variable {a}

lemma aε_zero (r : R) (x : S) : aε a χ 0 r x = a r x := by simp [aε]

lemma a_eq_zero_of_a0 (ha : ∀ r x, 0 ≤ a r x) {x : S} (h : a0 a x = 0) (r : R) : a r x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => ha r x)).mp h r (Finset.mem_univ r)

lemma jump_zero_eq (x y : S) (h : a0 a x ≠ 0) :
    jump a next χ 0 x y = agg (fun r => a r x) (fun r => next r x) y / a0 a x := by
  simp only [jump, h, ↓reduceIte, aε_zero]; rfl

lemma jump_nonneg (ha : ∀ r x, 0 ≤ a r x) (x y : S) : 0 ≤ jump a next χ 0 x y := by
  by_cases h : a0 a x = 0
  · simp only [jump, h, ↓reduceIte]; split_ifs <;> norm_num
  · rw [jump_zero_eq next χ x y h]
    exact div_nonneg (agg_nonneg (fun r => ha r x) _ _)
      (Finset.sum_nonneg fun r _ => ha r x)

lemma jump_sum (x : S) : ∑ y, jump a next χ 0 x y = 1 := by
  by_cases h : a0 a x = 0
  · simp [jump, h]
  · simp only [jump_zero_eq next χ x _ h]
    rw [← Finset.sum_div, agg_sum]
    exact div_self h

/-- The unbiased event chain is a stochastic kernel. -/
theorem jump_stochastic (ha : ∀ r x, 0 ≤ a r x) :
    (∀ x y, 0 ≤ jump a next χ 0 x y) ∧ ∀ x, ∑ y, jump a next χ 0 x y = 1 :=
  ⟨jump_nonneg next χ ha, jump_sum next χ⟩

/-- **A mirror-symmetric network gives a mirror-symmetric chain.** -/
theorem jump_mirror (σ : S ≃ S) (τ : R ≃ R)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (x y : S) : jump a next χ 0 (σ x) (σ y) = jump a next χ 0 x y := by
  have hA : a0 a (σ x) = a0 a x := by
    unfold a0
    rw [← Equiv.sum_comp τ (fun r => a r (σ x))]
    exact Finset.sum_congr rfl fun r _ => haσ r x
  have hG : agg (fun r => a r (σ x)) (fun r => next r (σ x)) (σ y)
      = agg (fun r => a r x) (fun r => next r x) y := by
    unfold agg
    rw [← Equiv.sum_comp τ (fun r => if next r (σ x) = σ y then a r (σ x) else 0)]
    exact Finset.sum_congr rfl fun r _ => by simp only [hnσ, haσ, σ.apply_eq_iff_eq]
  by_cases h : a0 a x = 0
  · have h' : a0 a (σ x) = 0 := hA ▸ h
    simp only [jump, h, h', ↓reduceIte, σ.apply_eq_iff_eq]
  · have h' : a0 a (σ x) ≠ 0 := hA ▸ h
    rw [jump_zero_eq next χ _ _ h', jump_zero_eq next χ _ _ h, hA, hG]

/-- `jump 0 · csign = Σ_{r→y} a χ / a0`. -/
lemma jump_mul_csign (ha : ∀ r x, 0 ≤ a r x) (x y : S) (h : a0 a x ≠ 0) :
    jump a next χ 0 x y * csign a next χ x y
      = agg (fun r => a r x * χ r x) (fun r => next r x) y / a0 a x := by
  rw [jump_zero_eq next χ x y h]
  unfold csign
  by_cases hK : agg (fun r => a r x) (fun r => next r x) y = 0
  · rw [agg_eq_zero (fun r => ha r x) (fun r => next r x) (fun r => χ r x) y hK]
    simp [hK]
  · field_simp

lemma sum_jump_mul_csign (ha : ∀ r x, 0 ≤ a r x) (x : S) (h : a0 a x ≠ 0) :
    ∑ y, jump a next χ 0 x y * csign a next χ x y = (∑ r, a r x * χ r x) / a0 a x := by
  simp only [jump_mul_csign next χ ha x _ h]
  rw [← Finset.sum_div, agg_sum]

lemma csign_of_a0 (ha : ∀ r x, 0 ≤ a r x) {x : S} (h : a0 a x = 0) (y : S) :
    csign a next χ x y = 0 := by
  unfold csign agg
  have hz := a_eq_zero_of_a0 ha h
  simp [hz]

/-- **The biased network is exactly the `pvRatio` tilt** of the unbiased event chain, for every
`ε`, with the propensity-weighted chirality sign `csign`. -/
theorem jump_pv (ha : ∀ r x, 0 ≤ a r x) (ε : ℝ) :
    jump a next χ ε = fun x y => jump a next χ 0 x y
      * pvRatio (jump a next χ 0) (csign a next χ) ε x y := by
  funext x y
  by_cases h : a0 a x = 0
  · simp only [jump, h, ↓reduceIte, pvRatio, csign_of_a0 next χ ha h]
    simp
  · have hm := sum_jump_mul_csign next χ ha x h
    have htot : ∑ r, aε a χ ε r x = a0 a x + (∑ r, a r x * χ r x) * ε := by
      unfold aε a0
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hnum : agg (fun r => aε a χ ε r x) (fun r => next r x) y
        = agg (fun r => a r x) (fun r => next r x) y
          + ε * agg (fun r => a r x * χ r x) (fun r => next r x) y := by
      rw [← agg_mul, ← agg_add]
      unfold aε
      congr 1
      funext r
      ring
    have hjc := jump_mul_csign next χ ha x y h
    have hj0 := jump_zero_eq next χ x y h
    have hL : jump a next χ ε x y
        = agg (fun r => aε a χ ε r x) (fun r => next r x) y / ∑ r, aε a χ ε r x := by
      simp only [jump, h, ↓reduceIte]
    rw [hL, hnum, htot]
    unfold pvRatio
    rw [hm]
    have e1 : jump a next χ 0 x y * ((1 + csign a next χ x y * ε)
        / (1 + (∑ r, a r x * χ r x) / a0 a x * ε))
        = (jump a next χ 0 x y + ε * (jump a next χ 0 x y * csign a next χ x y))
          / (1 + (∑ r, a r x * χ r x) / a0 a x * ε) := by ring
    rw [e1, hjc, hj0]
    by_cases hD : a0 a x + (∑ r, a r x * χ r x) * ε = 0
    · have hD' : 1 + (∑ r, a r x * χ r x) / a0 a x * ε = 0 := by
        field_simp; linarith
      rw [hD, hD', div_zero, div_zero]
    · have hD' : 1 + (∑ r, a r x * χ r x) / a0 a x * ε ≠ 0 := by
        intro h0; apply hD; field_simp at h0; linarith
      field_simp

lemma abs_csign_le (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1) (x y : S) :
    |csign a next χ x y| ≤ 1 := by
  unfold csign
  have hK := agg_nonneg (fun r => ha r x) (fun r => next r x) y
  rw [abs_div, abs_of_nonneg hK]
  apply div_le_one_of_le₀ _ hK
  unfold agg
  calc |∑ r, if next r x = y then a r x * χ r x else 0|
      ≤ ∑ r, |if next r x = y then a r x * χ r x else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, if next r x = y then a r x else 0 := Finset.sum_le_sum fun r _ => by
        split_ifs
        · rw [abs_mul, abs_of_nonneg (ha r x)]
          exact mul_le_of_le_one_right (ha r x) (hχ r x)
        · simp

/-- **Chiral weight of a step ≤ probability that the next firing is chiral.** -/
theorem jump_count (ha : ∀ r x, 0 ≤ a r x) (x : S) :
    ∑ y, jump a next χ 0 x y * csign a next χ x y ^ 2 ≤ chiralProb a χ x := by
  by_cases h : a0 a x = 0
  · simp [csign_of_a0 next χ ha h, chiralProb, h]
  · have hpos : 0 < a0 a x := lt_of_le_of_ne (Finset.sum_nonneg fun r _ => ha r x) (Ne.symm h)
    have e : ∀ y, jump a next χ 0 x y * csign a next χ x y ^ 2
        = (agg (fun r => a r x * χ r x) (fun r => next r x) y ^ 2
            / agg (fun r => a r x) (fun r => next r x) y) / a0 a x := by
      intro y
      rw [jump_zero_eq next χ x y h]
      unfold csign
      by_cases hK : agg (fun r => a r x) (fun r => next r x) y = 0
      · simp [hK]
      · field_simp
    rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.sum_div, chiralProb]
    exact div_le_div_of_nonneg_right
      (agg_titu (fun r => ha r x) (fun r => next r x) (fun r => χ r x)) hpos.le

lemma chiralCount_le_firings (ha : ∀ r x, 0 ≤ a r x) :
    ∀ n x, chiralCount (jump a next χ 0) (csign a next χ) n x ≤ firings a next χ n x := by
  intro n
  induction n with
  | zero => intro x; simp [chiralCount, firings]
  | succ n ih =>
    intro x
    simp only [chiralCount, firings]
    have e : ∑ y, jump a next χ 0 x y * (csign a next χ x y ^ 2
        + chiralCount (jump a next χ 0) (csign a next χ) n y)
        = ∑ y, jump a next χ 0 x y * csign a next χ x y ^ 2
          + ∑ y, jump a next χ 0 x y * chiralCount (jump a next χ 0) (csign a next χ) n y := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    have h2 : ∑ y, jump a next χ 0 x y * chiralCount (jump a next χ 0) (csign a next χ) n y
        ≤ ∑ y, jump a next χ 0 x y * firings a next χ n y :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (ih y) (jump_nonneg next χ ha x y)
    linarith [jump_count next χ ha x]

variable (σ : S ≃ S) (τ : R ≃ R) (w : S → ℝ) (x₀ : S)

/-- **Curie principle for reaction networks.** -/
theorem crn_curie
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (hw : ∀ x, w (σ x) = -w x) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    expect (jump a next χ 0) w n x₀ = 0 :=
  curie _ σ w (jump_mirror next χ σ τ haσ hnσ) hw x₀ hx₀ n

/-- **Selection bound for reaction networks.** Any mirror-symmetric stochastic reaction network,
racemic start, parity-violating bias `1 + χ ε` on each propensity (`|χ| ≤ 1`): after `n` firings,
`(P(L) - P(D))² ≤ (1 + ε²/(1-|ε|)²)^n - 1`. -/
theorem crn_selection_bound (ha : ∀ r x, 0 ≤ a r x) (hχ : ∀ r x, |χ r x| ≤ 1)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, w x ^ 2 ≤ 1) (hx₀ : σ x₀ = x₀)
    {ε : ℝ} (hε : |ε| < 1) (n : ℕ) :
    (expect (jump a next χ ε) w n x₀) ^ 2 ≤ (1 + ε ^ 2 / (1 - |ε|) ^ 2) ^ n - 1 := by
  rw [jump_pv next χ ha ε]
  exact pv_selection_bound _ _ σ w ε x₀ (jump_nonneg next χ ha) (jump_sum next χ)
    (abs_csign_le next χ ha hχ) hε (jump_mirror next χ σ τ haσ hnσ) hw hw1 hx₀ n

/-- **Slope bound for reaction networks.** For any mirror-symmetric stochastic reaction network
from a racemic start, `P_ε(L) - P_ε(D)` after `n` firings vanishes at `ε = 0`, is differentiable
there, and its slope satisfies `slope² ≤ E⁰[number of chiral firings among the n events]`
(`χ ∈ {-1, 0, 1}`; in general the `χ²`-weighted count). No condition on `χ` is needed. -/
theorem crn_slope_bound (ha : ∀ r x, 0 ≤ a r x)
    (haσ : ∀ r x, a (τ r) (σ x) = a r x) (hnσ : ∀ r x, next (τ r) (σ x) = σ (next r x))
    (hw : ∀ x, w (σ x) = -w x) (hw1 : ∀ x, w x ^ 2 ≤ 1) (hx₀ : σ x₀ = x₀) (n : ℕ) :
    ∃ slope : ℝ, expect (jump a next χ 0) w n x₀ = 0 ∧
      HasDerivAt (fun ε => expect (jump a next χ ε) w n x₀) slope 0 ∧
      slope ^ 2 ≤ firings a next χ n x₀ := by
  obtain ⟨h0, hd, hb⟩ := pv_slope_bound (jump a next χ 0) (csign a next χ) w σ x₀
    (jump_nonneg next χ ha) (jump_sum next χ) (jump_mirror next χ σ τ haσ hnσ) hw hw1 hx₀ n
  refine ⟨_, h0, ?_, hb.trans (chiralCount_le_firings next χ ha n x₀)⟩
  have e : (fun ε => expect (jump a next χ ε) w n x₀)
      = fun ε => expect (fun x y => jump a next χ 0 x y
          * pvRatio (jump a next χ 0) (csign a next χ) ε x y) w n x₀ := by
    funext ε; rw [jump_pv next χ ha ε]
  rw [e]; exact hd

end Network

end ChiralBound
