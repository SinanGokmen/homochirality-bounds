import Mathlib

/-!
# The binarisation tax: a hard decision keeps at most `2/π` of the information

In the Gaussian regime the score of the bias is `Z ~ N(0, F)` (`F` = Fisher information), and a
mechanism whose output is a function `w(Z)` has slope `E[w(Z) Z]`. A soft output (`w = Z/√F`
up to scale) reaches `slope² = F`. A *binary* output (`|w| ≤ 1`) cannot:

* `integral_abs_gaussian_sq`: `(E|Z|)² = (2/π) F`.
* `binary_slope_sq_le`: `E[w(Z) Z]² ≤ (2/π) F` for every measurable `w` with `|w| ≤ 1`;
* `sign_attains`: equality for `w = sign`.

This is the low-SNR hard-decision loss of communication theory (`2/π`, about 2 dB). In the
chemistry, every intermediate all-or-nothing commitment pays it once.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace ChiralBound

lemma integral_Ioi_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x * exp (-b * x ^ 2) = 1 / (2 * b) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(1 / (2 * b)) * exp (-b * x ^ 2)) (x * exp (-b * x ^ 2)) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (-b)).exp).const_mul (-(1 / (2 * b)))
    convert h using 1
    field_simp
    ring
  have hint : IntegrableOn (fun x : ℝ => x * exp (-b * x ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq hb).integrableOn
  have hlim : Tendsto (fun x : ℝ => -(1 / (2 * b)) * exp (-b * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => b * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hb
    have h2 : Tendsto (fun x : ℝ => exp (-b * x ^ 2)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      refine this.congr fun x => ?_
      simp [Function.comp, neg_mul]
    simpa using h2.const_mul (-(1 / (2 * b)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

lemma integral_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x, |x| * exp (-b * x ^ 2) = 1 / b := by
  have h := integral_comp_abs (f := fun t : ℝ => t * exp (-b * t ^ 2))
  simp only [sq_abs] at h
  rw [h, integral_Ioi_mul_exp_neg_mul_sq hb]
  field_simp

/-- **Absolute moment of a Gaussian.** `(E|Z|)² = (2/π) v` for `Z ~ N(0, v)`. -/
theorem integral_abs_gaussian_sq (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x, |x| ∂gaussianReal 0 v) ^ 2 = 2 / π * v := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb : 0 < 1 / (2 * (v : ℝ)) := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  have e : (fun x => gaussianPDFReal 0 v x • |x|)
      = fun x => (√(2 * π * v))⁻¹ * (|x| * exp (-(1 / (2 * (v : ℝ))) * x ^ 2)) := by
    funext x
    simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero]
    have h : -x ^ 2 / (2 * (v : ℝ)) = -(1 / (2 * (v : ℝ))) * x ^ 2 := by ring
    rw [h]
    ring
  rw [e, integral_const_mul, integral_abs_mul_exp_neg_mul_sq hb, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

lemma integrable_abs_gaussian (v : ℝ≥0) : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) := by
  have h : Integrable id (gaussianReal 0 v) :=
    memLp_one_iff_integrable.mp (by simpa using memLp_id_gaussianReal (μ := 0) (v := v) 1)
  simpa using h.abs

/-- **Binarisation tax.** For a Gaussian score `Z ~ N(0, F)`, any decision `w(Z)` with
`|w| ≤ 1` has `slope² = E[w(Z) Z]² ≤ (2/π) F`. -/
theorem binary_slope_sq_le (F : ℝ≥0) (hF : F ≠ 0) (w : ℝ → ℝ)
    (hw1 : ∀ x, |w x| ≤ 1) :
    (∫ x, w x * x ∂gaussianReal 0 F) ^ 2 ≤ 2 / π * F := by
  rw [← integral_abs_gaussian_sq F hF]
  have hint := integrable_abs_gaussian F
  have hle : |∫ x, w x * x ∂gaussianReal 0 F| ≤ ∫ x, |x| ∂gaussianReal 0 F := by
    calc |∫ x, w x * x ∂gaussianReal 0 F| ≤ ∫ x, |w x * x| ∂gaussianReal 0 F :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |x| ∂gaussianReal 0 F := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
          refine Eventually.of_forall fun x => ?_
          dsimp only
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hw1 x)
  have h0 : 0 ≤ ∫ x, |x| ∂gaussianReal 0 F := integral_nonneg fun x => abs_nonneg _
  calc (∫ x, w x * x ∂gaussianReal 0 F) ^ 2 = |∫ x, w x * x ∂gaussianReal 0 F| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∫ x, |x| ∂gaussianReal 0 F) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- The sign decision attains the tax: `E[sign(Z) Z]² = (2/π) F`. -/
theorem sign_attains (F : ℝ≥0) (hF : F ≠ 0) :
    (∫ x, Real.sign x * x ∂gaussianReal 0 F) ^ 2 = 2 / π * F := by
  have e : (fun x : ℝ => Real.sign x * x) = fun x => |x| := by
    funext x
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [e, integral_abs_gaussian_sq F hF]

end ChiralBound
