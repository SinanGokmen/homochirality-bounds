import Mathlib

/-!
# The listening count

A linear decision statistic weighs the chiral events of class `i` (there are `bᵢ ≥ 0` of them on
average) with weight `wᵢ`. Its listening count is
`nListen w b = (Σ wᵢ bᵢ)² / Σ wᵢ² bᵢ`.

* `nListen_le`: `nListen ≤ Σ bᵢ`, the number of chiral events (Cauchy–Schwarz). A statistic
  cannot listen to more events than happen.
* `nListen_const`: equal weights (the voter) listen to all of them.
* `posProb_standard`: for a Gaussian `N(μ, v)`, `P(X > 0)` depends only on `μ / √v`
  (it equals `P(N(μ/√v, 1) > 0) = Φ(μ/√v)`).
* `gaussian_linear_selection`: if the decision statistic is Gaussian with mean `ε Σ wᵢ bᵢ` and
  variance `Σ wᵢ² bᵢ / ρ` (`ρ` = share of the noise that is chiral counting noise), then
  `P(favoured hand wins) = Φ(ε √(ρ · nListen))`.

The Gaussian form itself (many small events → normal statistic) is the central limit theorem and
is an assumption here, not proved.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ChiralBound

variable {ι : Type*} [Fintype ι]

/-- Listening count of the linear statistic with weights `w` over event classes of size `b`. -/
noncomputable def nListen (w b : ι → ℝ) : ℝ := (∑ i, w i * b i) ^ 2 / ∑ i, w i ^ 2 * b i

/-- Weighted Cauchy–Schwarz, `(Σ w b)² ≤ (Σ w² b)(Σ b)`, through the discriminant. -/
lemma wcs (w b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, w i * b i) ^ 2 ≤ (∑ i, w i ^ 2 * b i) * ∑ i, b i := by
  have hq : ∀ t : ℝ, 0 ≤ (∑ i, w i ^ 2 * b i) * (t * t) + 2 * (∑ i, w i * b i) * t
      + ∑ i, b i := by
    intro t
    have h : 0 ≤ ∑ i, b i * (t * w i + 1) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg _)
    have e : ∑ i, b i * (t * w i + 1) ^ 2
        = (∑ i, w i ^ 2 * b i) * (t * t) + 2 * (∑ i, w i * b i) * t + ∑ i, b i := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-- **A statistic cannot listen to more events than happen.** -/
theorem nListen_le (w b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) : nListen w b ≤ ∑ i, b i := by
  unfold nListen
  have hB : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
  have hW : 0 ≤ ∑ i, w i ^ 2 * b i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hb i)
  rcases eq_or_lt_of_le hW with h | h
  · rw [← h, div_zero]; exact hB
  · rw [div_le_iff₀ h, mul_comm]; exact wcs w b hb

/-- **The voter listens to everything:** equal weights give `nListen = Σ b`. -/
theorem nListen_const (a : ℝ) (ha : a ≠ 0) (b : ι → ℝ) (hB : ∑ i, b i ≠ 0) :
    nListen (fun _ => a) b = ∑ i, b i := by
  unfold nListen
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

/-- `P(X > 0)` for `X ~ N(μ, v)`. -/
noncomputable def posProb (μ : ℝ) (v : ℝ≥0) : ℝ := (gaussianReal μ v (Set.Ioi 0)).toReal

/-- Rescaling by `c > 0` does not change the sign. -/
lemma posProb_map (μ : ℝ) (v : ℝ≥0) (c : ℝ) (hc : 0 < c) :
    posProb μ v = (((gaussianReal μ v).map (c * ·)) (Set.Ioi 0)).toReal := by
  unfold posProb
  rw [Measure.map_apply (measurable_const_mul c) measurableSet_Ioi]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  exact (mul_pos_iff_of_pos_left hc).symm

/-- **Standardisation:** `P(N(μ, v) > 0) = P(N(μ/√v, 1) > 0) = Φ(μ/√v)`. -/
theorem posProb_standard (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    posProb μ v = posProb (μ / Real.sqrt v) 1 := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'
  set c : ℝ := 1 / Real.sqrt v with hcdef
  have hc : 0 < c := by positivity
  rw [posProb_map μ v c hc, gaussianReal_map_const_mul c]
  unfold posProb
  congr 3
  · rw [hcdef]; ring
  · apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hcdef, div_pow,
      Real.sq_sqrt hv'.le]
    field_simp

/-- **Gaussian-linear selection law.** If the decision statistic is `N(ε Σ wb, Σ w²b / ρ)`, the
favoured hand wins with probability `Φ(ε √(ρ · nListen w b))`. -/
theorem gaussian_linear_selection (ε ρ : ℝ) (w b : ι → ℝ) (hρ : 0 < ρ)
    (hpos : 0 < ∑ i, w i ^ 2 * b i) (hwb : 0 ≤ ∑ i, w i * b i) :
    posProb (ε * ∑ i, w i * b i) ⟨(∑ i, w i ^ 2 * b i) / ρ, by positivity⟩
      = posProb (ε * Real.sqrt (ρ * nListen w b)) 1 := by
  have hq : 0 < (∑ i, w i ^ 2 * b i) / ρ := by positivity
  have hv : (⟨(∑ i, w i ^ 2 * b i) / ρ, hq.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have h2 : ((⟨(∑ i, w i ^ 2 * b i) / ρ, hq.le⟩ : ℝ≥0) : ℝ) = 0 := by
      rw [h]; simp
    exact (ne_of_gt hq) h2
  have key : ε * (∑ i, w i * b i) / Real.sqrt ((∑ i, w i ^ 2 * b i) / ρ)
      = ε * Real.sqrt (ρ * nListen w b) := by
    unfold nListen
    set A := ∑ i, w i * b i
    set B := ∑ i, w i ^ 2 * b i
    have hB : 0 < B := hpos
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
    have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    rw [Real.sqrt_div' _ hρ.le, Real.sqrt_mul hρ.le, Real.sqrt_div' _ hB.le, Real.sqrt_sq hwb]
    field_simp
  have e : posProb (ε * ∑ i, w i * b i) ⟨(∑ i, w i ^ 2 * b i) / ρ, by positivity⟩
      = posProb (ε * ∑ i, w i * b i) ⟨(∑ i, w i ^ 2 * b i) / ρ, hq.le⟩ := rfl
  rw [e, posProb_standard _ _ hv]
  exact congrArg (fun z => posProb z 1) key

end ChiralBound
