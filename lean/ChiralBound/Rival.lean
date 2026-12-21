import Mathlib

/-!
# Rival chiral biases: the masking ceiling

Parity violation (PV) biases every chiral event by a tiny `ε`. A decision domain may also feel a
*rival* chiral bias `η`: circularly polarized light, a chiral mineral face, a magnetized surface,
a delivered enantiomeric excess. Unlike thermal noise, a rival bias is truly chiral, and it may
keep its sign for the whole decision window (a *persistent* rival). Its sign is not known in
advance: across domains (or across histories) it is random, with a probability density `f`.

The domain sees only the total bias `ε + η`. Let `g(u) = P(L | u) − P(D | u)` be its response to
a total bias `u`. The only assumption on the decision is *monotonicity*: a larger L-bias never
makes L less likely. Nothing is assumed about how many events the domain listens to, how it
amplifies, or how long it takes.

* `masking_bound`: if the rival density is at most `M`, PV shifts the selection by at most
  `2 ε M`, for every monotone response. In particular no amount of listening helps: a domain
  that reads infinitely many events (a sharp threshold `g = sign`) is still capped.
* `masked_selection`: for a mirror-symmetric rival (`f` even) and a mirror-symmetric response
  (`g` odd), the selection itself is `P(L) − P(D) ∈ [0, 2 ε M]`.
* `masking_tight`: the bound is attained (uniform rival, threshold response).
* `gauss_masking`: a Gaussian rival of spread `s` (truncated at any `±c`) caps the selection at
  `2 ε / (s √(2π)) = √(2/π) ε / s`, uniformly in the cut-off `c`.
* `common_rival_bound`: a rival component shared by all domains (one planet-wide source) caps the
  *global* selection at `2 ε M_common`, whatever the number of domains, their local rivals and
  the (monotone) way they combine. The number of domains does not enter.
-/

open MeasureTheory Set

namespace ChiralBound

section Rival

/-- A bounded monotone response times an integrable density is integrable. -/
lemma rival_ii {g f : ℝ → ℝ} {a b : ℝ} (hg : Monotone g) (hg1 : ∀ x, |g x| ≤ 1)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => g x * f x) volume a b := by
  have hm : AEStronglyMeasurable g volume := hg.measurable.aestronglyMeasurable
  have hb : ∀ x, ‖g x‖ ≤ 1 := fun x => by rw [Real.norm_eq_abs]; exact hg1 x
  exact ⟨hf.1.bdd_mul hm.restrict (ae_of_all _ hb), hf.2.bdd_mul hm.restrict (ae_of_all _ hb)⟩

/-- Shifting a monotone function by `ε` changes its integral over `[a, b]` only through the two
end strips: `∫_a^b (g(x+ε) − g(x)) = ∫_b^{b+ε} g − ∫_a^{a+ε} g`. -/
lemma shift_integral (g : ℝ → ℝ) (hg : Monotone g) (a b ε : ℝ) :
    ∫ x in a..b, (g (x + ε) - g x) = (∫ x in b..b + ε, g x) - ∫ x in a..a + ε, g x := by
  have hi : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d => hg.intervalIntegrable
  have hs : IntervalIntegrable (fun x => g (x + ε)) volume a b :=
    (show Monotone (fun x => g (x + ε)) from fun x y h => hg (by linarith)).intervalIntegrable
  rw [intervalIntegral.integral_sub hs (hi a b), intervalIntegral.integral_comp_add_right (f := g)]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi a (a + ε)) (hi (a + ε) b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (a + ε) b) (hi b (b + ε))
  linarith

lemma strip_le (g : ℝ → ℝ) (hg1 : ∀ x, |g x| ≤ 1) (c ε : ℝ) (hε : 0 ≤ ε) :
    |∫ x in c..c + ε, g x| ≤ ε := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + ε) (C := 1)
    (f := g) (fun x _ => by rw [Real.norm_eq_abs]; exact hg1 x)
  rw [Real.norm_eq_abs] at h
  simpa [abs_of_nonneg hε] using h

/-- **Masking ceiling.** Rival bias with density `f ≤ M` on `[a, b]`; any monotone response `g`
with `|g| ≤ 1`. Adding the PV bias `ε` raises `E[g(η + ε)]` by at least `0` and at most `2 ε M`. -/
theorem masking_bound (g f : ℝ → ℝ) (hg : Monotone g) (hg1 : ∀ x, |g x| ≤ 1)
    (a b ε M : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hfM : ∀ x ∈ Icc a b, f x ≤ M)
    (hf : IntervalIntegrable f volume a b) :
    0 ≤ (∫ x in a..b, g (x + ε) * f x) - (∫ x in a..b, g x * f x) ∧
    (∫ x in a..b, g (x + ε) * f x) - (∫ x in a..b, g x * f x) ≤ 2 * ε * M := by
  have hgs : Monotone (fun x => g (x + ε)) := fun x y h => hg (by linarith)
  have i1 := rival_ii hgs (fun x => hg1 _) hf
  have i0 := rival_ii hg hg1 hf
  rw [← intervalIntegral.integral_sub i1 i0]
  have hfun : (fun x => g (x + ε) * f x - g x * f x) = fun x => (g (x + ε) - g x) * f x :=
    funext fun x => by ring
  have hint : IntervalIntegrable (fun x => (g (x + ε) - g x) * f x) volume a b := by
    rw [← hfun]; exact i1.sub i0
  rw [hfun]
  have hd : ∀ x, 0 ≤ g (x + ε) - g x := fun x => sub_nonneg.mpr (hg (by linarith))
  have hM : 0 ≤ M := le_trans (hf0 a ⟨le_rfl, hab⟩) (hfM a ⟨le_rfl, hab⟩)
  refine ⟨intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (hd x) (hf0 x hx)), ?_⟩
  have hdi : IntervalIntegrable (fun x => g (x + ε) - g x) volume a b :=
    hgs.intervalIntegrable.sub hg.intervalIntegrable
  have s1 := abs_le.mp (strip_le g hg1 b ε hε)
  have s2 := abs_le.mp (strip_le g hg1 a ε hε)
  calc ∫ x in a..b, (g (x + ε) - g x) * f x
      ≤ ∫ x in a..b, M * (g (x + ε) - g x) :=
        intervalIntegral.integral_mono_on hab hint (hdi.const_mul M)
          (fun x hx => by
            have := mul_le_mul_of_nonneg_left (hfM x hx) (hd x)
            linarith)
    _ = M * ((∫ x in b..b + ε, g x) - ∫ x in a..a + ε, g x) := by
        rw [intervalIntegral.integral_const_mul, shift_integral g hg a b ε]
    _ ≤ M * (ε + ε) := mul_le_mul_of_nonneg_left (by linarith) hM
    _ = 2 * ε * M := by ring

/-- An odd function integrates to zero over a symmetric interval. -/
lemma odd_integral_zero (h : ℝ → ℝ) (hodd : ∀ x, h (-x) = -h x) (c : ℝ) :
    ∫ x in -c..c, h x = 0 := by
  have e := intervalIntegral.integral_comp_neg (a := -c) (b := c) (f := h)
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at e
  linarith

/-- **Selection under a mirror-symmetric rival.** With `f` even and `g` odd (the mirror world
has the opposite rival with the same probability), the no-PV selection vanishes and
`P(L) − P(D) = E[g(η + ε)] ∈ [0, 2 ε M]`. -/
theorem masked_selection (g f : ℝ → ℝ) (hg : Monotone g) (hg1 : ∀ x, |g x| ≤ 1)
    (hgodd : ∀ x, g (-x) = -g x) (hfeven : ∀ x, f (-x) = f x)
    (c ε M : ℝ) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hf0 : ∀ x ∈ Icc (-c) c, 0 ≤ f x) (hfM : ∀ x ∈ Icc (-c) c, f x ≤ M)
    (hf : IntervalIntegrable f volume (-c) c) :
    0 ≤ ∫ x in -c..c, g (x + ε) * f x ∧ ∫ x in -c..c, g (x + ε) * f x ≤ 2 * ε * M := by
  have h0 : ∫ x in -c..c, g x * f x = 0 :=
    odd_integral_zero (fun x => g x * f x) (fun x => by simp only [hgodd, hfeven]; ring) c
  have h := masking_bound g f hg hg1 (-c) c ε M (by linarith) hε hf0 hfM hf
  rw [h0, sub_zero] at h
  exact h

/-- **The ceiling is attained.** Uniform rival density `M` on `[a, b]` and a sharp threshold
inside `[a + ε, b]` (the response is `−1` up to `a + ε` and `+1` from `b` on): the shift is
exactly `2 ε M`. -/
theorem masking_tight (g : ℝ → ℝ) (hg : Monotone g) (a b ε M : ℝ) (hε : 0 ≤ ε)
    (hhi : ∀ x, b ≤ x → g x = 1) (hlo : ∀ x, x ≤ a + ε → g x = -1) :
    (∫ x in a..b, g (x + ε) * M) - (∫ x in a..b, g x * M) = 2 * ε * M := by
  have hgs : Monotone (fun x => g (x + ε)) := fun x y h => hg (by linarith)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← sub_mul,
    ← intervalIntegral.integral_sub hgs.intervalIntegrable hg.intervalIntegrable,
    shift_integral g hg a b ε]
  have e1 : ∫ x in b..b + ε, g x = ∫ _ in b..b + ε, (1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hhi x hx.1
  have e2 : ∫ x in a..a + ε, g x = ∫ _ in a..a + ε, (-1 : ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact hlo x hx.2
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

lemma gauss_peak (s x : ℝ) (hs : 0 < s) :
    Real.exp (-(x ^ 2) / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi)) ≤
      1 / (s * Real.sqrt (2 * Real.pi)) := by
  have hd : 0 < s * Real.sqrt (2 * Real.pi) := mul_pos hs (Real.sqrt_pos.mpr (by positivity))
  apply div_le_div_of_nonneg_right _ hd.le
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg x]
  · positivity

/-- **Gaussian rival.** Spread `s`, truncated at any `±c`: the PV selection is at most
`2 ε / (s √(2π))`, uniformly in `c` (so also for the untruncated law, by `c → ∞`). -/
theorem gauss_masking (g : ℝ → ℝ) (hg : Monotone g) (hg1 : ∀ x, |g x| ≤ 1)
    (hgodd : ∀ x, g (-x) = -g x) (s c ε : ℝ) (hs : 0 < s) (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    0 ≤ ∫ x in -c..c, g (x + ε) *
        (Real.exp (-(x ^ 2) / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi))) ∧
    ∫ x in -c..c, g (x + ε) *
        (Real.exp (-(x ^ 2) / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi))) ≤
      2 * ε * (1 / (s * Real.sqrt (2 * Real.pi))) := by
  have hd : 0 < s * Real.sqrt (2 * Real.pi) := mul_pos hs (Real.sqrt_pos.mpr (by positivity))
  have hcont : Continuous fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi)) := by fun_prop
  exact masked_selection g _ hg hg1 hgodd (fun x => by simp only [neg_sq]) c ε _ hc hε
    (fun x _ => by positivity) (fun x _ => gauss_peak s x hs) (hcont.intervalIntegrable _ _)

/-- **A shared rival caps the planet.** Everything except the common rival component is summarized
by a finite set of configurations `i` with probabilities `w i` (local rivals of every domain,
listening noise, timings, the number of domains). `G i u` is the global response when the common
bias (PV plus shared rival) is `u`; it is monotone in `u` whenever each domain responds monotonically
to its bias and the domains combine monotonically (vote, race, ...). Then PV moves the global
selection by at most `2 ε M_common`: the number of domains never enters. -/
theorem common_rival_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (G : ι → ℝ → ℝ) (hG : ∀ i, Monotone (G i))
    (hG1 : ∀ i x, |G i x| ≤ 1)
    (f : ℝ → ℝ) (a b ε M : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hfM : ∀ x ∈ Icc a b, f x ≤ M)
    (hf : IntervalIntegrable f volume a b) :
    0 ≤ (∫ x in a..b, (∑ i, w i * G i (x + ε)) * f x) -
        (∫ x in a..b, (∑ i, w i * G i x) * f x) ∧
    (∫ x in a..b, (∑ i, w i * G i (x + ε)) * f x) -
        (∫ x in a..b, (∑ i, w i * G i x) * f x) ≤ 2 * ε * M := by
  have hmono : Monotone fun u => ∑ i, w i * G i u := fun u v huv =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hG i huv) (hw i)
  have hb : ∀ u, |∑ i, w i * G i u| ≤ 1 := fun u => by
    calc |∑ i, w i * G i u| ≤ ∑ i, |w i * G i u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hw i)]
          exact mul_le_of_le_one_right (hw i) (hG1 i u)
      _ = 1 := hw1
  exact masking_bound (fun u => ∑ i, w i * G i u) f hmono hb a b ε M hab hε hf0 hfM hf

end Rival

end ChiralBound
