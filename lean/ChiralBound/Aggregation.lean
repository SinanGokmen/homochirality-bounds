import ChiralBound.Basic

/-!
# Decision domains: how independent symmetry breakings combine

A *decision domain* is a set of molecules that ends up with one shared handedness. Several
domains can combine into a global outcome in two ways.

* **Vote** (mixing, coarsening, majority): the outcome depends on many domains' signs. The
  information adds up (`Listen.lean`: `P = Φ(ε √(ρ n))` with `n` summed over the domains).
* **Race** (the first nucleus or replicator takes over): one domain is picked and its sign wins.

Here:

* `sum_prod_sign`, `blind_winner_sel`, `blind_winner_le`, `blind_winner_iid`: domains break
  symmetry independently (any timing law `μ`, independent of the signs). The winner is chosen by
  any rule `J` that looks only at timings or sizes. Then the global selection is an average of
  single-domain selections: never larger than the best domain, and equal to it for identical
  domains. The number of domains does not help.
* `raceL_closed`, `race_sel`, `race_bound`: a memoryless (Poisson) nucleation race in which PV
  biases the rates themselves. Each step brings an L nucleus with probability `pL`, a D nucleus
  with probability `pD`, or nothing. Then `P(L first) − P(D first) = (pL − pD)/(pL + pD) · (1 − qⁿ)`,
  which is at most the rate asymmetry for every horizon `n`.
* `race_sites`, `tanh_rate_ratio`, `nucleation_race_bound`: with many sites of rates
  `λᵢ e^{±xᵢ}`, the asymmetry is a weighted average of `tanh xᵢ`. For a critical nucleus of `m`
  molecules, `x = m ε`: the global selection is at most `tanh(m ε)`, however large the planet
  and however long the race.
* `expect_prod_fst`, `outside_irrelevant`: suppose the system splits into a part that can
  influence the decision and a part that cannot. Then the second part's chiral events never
  enter: the bounds hold with the events of the first part alone (the "causal cone").
-/

open Finset

namespace ChiralBound

section Blind

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Θ]

/-- `±1` value of a handedness (`true` = L). -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- Selection `P(L) − P(D)` of one domain with sign law `σ`. -/
def dsel (σ : Bool → ℝ) : ℝ := ∑ b, σ b * sgnB b

/-- Averaging the sign of domain `j` over independent sign assignments. -/
lemma sum_prod_sign (σ : ι → Bool → ℝ) (hσ : ∀ i, ∑ b, σ i b = 1) (f : Bool → ℝ) (j : ι) :
    ∑ s : ι → Bool, (∏ i, σ i (s i)) * f (s j) = ∑ b, σ j b * f b := by
  have e : ∀ s : ι → Bool, (∏ i, σ i (s i)) * f (s j)
      = ∏ i, σ i (s i) * (if i = j then f (s i) else 1) := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j (fun i => f (s i))]
    simp
  simp only [e]
  rw [← Fintype.prod_sum (fun i b => σ i b * (if i = j then f b else 1))]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp only [hij, if_false, mul_one]
    exact hσ i
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **Sign-blind winner.** Independent domains with sign laws `σ i`; timings `T` with any law `μ`
(correlations allowed), independent of the signs. A rule `J` picks the winning domain from the
timings alone. The global selection is the `μ`-average of the winners' single-domain
selections. -/
theorem blind_winner_sel (μ : (ι → Θ) → ℝ) (σ : ι → Bool → ℝ) (hσ : ∀ i, ∑ b, σ i b = 1)
    (J : (ι → Θ) → ι) :
    ∑ T, ∑ s : ι → Bool, μ T * (∏ i, σ i (s i)) * sgnB (s (J T))
      = ∑ T, μ T * dsel (σ (J T)) := by
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_prod_sign σ hσ sgnB (J T)]
  rfl

/-- The global selection never exceeds the best single domain. -/
theorem blind_winner_le (μ : (ι → Θ) → ℝ) (hμ : ∀ T, 0 ≤ μ T) (hμ1 : ∑ T, μ T = 1)
    (σ : ι → Bool → ℝ) (hσ : ∀ i, ∑ b, σ i b = 1) (J : (ι → Θ) → ι) (M : ℝ)
    (hM : ∀ i, |dsel (σ i)| ≤ M) :
    |∑ T, ∑ s : ι → Bool, μ T * (∏ i, σ i (s i)) * sgnB (s (J T))| ≤ M := by
  rw [blind_winner_sel μ σ hσ J]
  calc |∑ T, μ T * dsel (σ (J T))| ≤ ∑ T, |μ T * dsel (σ (J T))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T, μ T * |dsel (σ (J T))| :=
        Finset.sum_congr rfl fun T _ => by rw [abs_mul, abs_of_nonneg (hμ T)]
    _ ≤ ∑ T, μ T * M := Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hM _) (hμ T)
    _ = M := by rw [← Finset.sum_mul, hμ1, one_mul]

/-- Identical domains: the global selection equals the single-domain selection, whatever the
number of domains. -/
theorem blind_winner_iid (μ : (ι → Θ) → ℝ) (hμ1 : ∑ T, μ T = 1) (σ₀ : Bool → ℝ)
    (hσ₀ : ∑ b, σ₀ b = 1) (J : (ι → Θ) → ι) :
    ∑ T, ∑ s : ι → Bool, μ T * (∏ i, σ₀ (s i)) * sgnB (s (J T)) = dsel σ₀ := by
  rw [blind_winner_sel μ (fun _ => σ₀) (fun _ => hσ₀) J, ← Finset.sum_mul, hμ1, one_mul]

end Blind

section Race

/-- Probability that the first nucleation within `n` steps is of the given hand: each step it
happens with probability `p`, nothing happens with probability `q`. -/
def raceL (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p + q * raceL p q n

lemma raceL_closed (p q : ℝ) : ∀ n, raceL p q n * (1 - q) = p * (1 - q ^ n) := by
  intro n
  induction n with
  | zero => simp [raceL]
  | succ n ih =>
    simp only [raceL]
    have : (p + q * raceL p q n) * (1 - q) = p * (1 - q) + q * (raceL p q n * (1 - q)) := by ring
    rw [this, ih]
    ring

/-- **Memoryless race.** `P(L first) − P(D first) = (pL − pD)/(pL + pD) · (1 − qⁿ)`. -/
theorem race_sel (pL pD : ℝ) (hpos : 0 < pL + pD) (n : ℕ) :
    raceL pL (1 - pL - pD) n - raceL pD (1 - pL - pD) n
      = (pL - pD) / (pL + pD) * (1 - (1 - pL - pD) ^ n) := by
  have hq : 1 - (1 - pL - pD) = pL + pD := by ring
  have h1 := raceL_closed pL (1 - pL - pD) n
  have h2 := raceL_closed pD (1 - pL - pD) n
  rw [hq] at h1 h2
  field_simp
  linear_combination h1 - h2

/-- The race never selects more than the rate asymmetry, for any horizon. -/
theorem race_bound (pL pD : ℝ) (hpos : 0 < pL + pD)
    (hle : pL + pD ≤ 1) (n : ℕ) :
    |raceL pL (1 - pL - pD) n - raceL pD (1 - pL - pD) n| ≤ |pL - pD| / (pL + pD) := by
  rw [race_sel pL pD hpos n, abs_mul, abs_div, abs_of_pos hpos]
  have hq0 : 0 ≤ 1 - pL - pD := by linarith
  have hq1 : 1 - pL - pD ≤ 1 := by linarith
  have hqn0 : 0 ≤ (1 - pL - pD) ^ n := pow_nonneg hq0 n
  have hqn1 : (1 - pL - pD) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  have habs : |1 - (1 - pL - pD) ^ n| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  calc |pL - pD| / (pL + pD) * |1 - (1 - pL - pD) ^ n|
      ≤ |pL - pD| / (pL + pD) * 1 :=
        mul_le_mul_of_nonneg_left habs (div_nonneg (abs_nonneg _) hpos.le)
    _ = |pL - pD| / (pL + pD) := mul_one _

variable {ι : Type*} [Fintype ι]

/-- Many nucleation sites with rates `λᵢ (1 ± aᵢ)`: the race asymmetry is the rate-weighted mean
of the `aᵢ`. -/
theorem race_sites (lam a : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i) (M : ℝ)
    (ha : ∀ i, |a i| ≤ M) :
    (∑ i, lam i * (1 + a i) - ∑ i, lam i * (1 - a i))
        / (∑ i, lam i * (1 + a i) + ∑ i, lam i * (1 - a i)) = (∑ i, lam i * a i) / ∑ i, lam i
      ∧ |(∑ i, lam i * a i) / ∑ i, lam i| ≤ M := by
  constructor
  · have e1 : ∑ i, lam i * (1 + a i) - ∑ i, lam i * (1 - a i) = 2 * ∑ i, lam i * a i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, lam i * (1 + a i) + ∑ i, lam i * (1 - a i) = 2 * ∑ i, lam i := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |∑ i, lam i * a i| ≤ ∑ i, |lam i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, lam i * |a i| :=
          Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hlam i)]
      _ ≤ ∑ i, lam i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hlam i)
      _ = M * ∑ i, lam i := by rw [← Finset.sum_mul, mul_comm]

/-- Rates in ratio `e^{2x}` (PV lowers the L nucleation barrier by `2x` in kT units relative
to D) give asymmetry `tanh x`. -/
lemma tanh_rate_ratio (x : ℝ) :
    (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  field_simp

lemma tanh_eq_one_sub (z : ℝ) : Real.tanh z = 1 - 2 / (Real.exp (2 * z) + 1) := by
  rw [← tanh_rate_ratio z]
  have e : Real.exp (2 * z) = Real.exp z * Real.exp z := by rw [← Real.exp_add]; ring_nf
  have hz : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  rw [e, Real.exp_neg]
  field_simp
  ring

/-- `tanh` is monotone. -/
lemma tanh_mono {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rw [tanh_eq_one_sub a, tanh_eq_one_sub b]
  have hab : Real.exp (2 * a) ≤ Real.exp (2 * b) := Real.exp_le_exp.mpr (by linarith)
  have : 2 / (Real.exp (2 * b) + 1) ≤ 2 / (Real.exp (2 * a) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

/-- **Nucleation race.** Sites `i` nucleate L at rate `λᵢ e^{xᵢ}` and D at rate `λᵢ e^{−xᵢ}`
(PV acting on a critical nucleus of `mᵢ` molecules: `xᵢ = mᵢ ε`). If `|xᵢ| ≤ X`, then for every
horizon the first nucleus is L minus D with probability at most `tanh X`. -/
theorem nucleation_race_bound (lam x : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i, lam i)
    (X : ℝ) (hx : ∀ i, |x i| ≤ X) (Λ : ℝ)
    (hΛ : ∑ i, lam i * (Real.exp (x i) + Real.exp (-x i)) ≤ Λ) (n : ℕ) :
    |raceL (∑ i, lam i * Real.exp (x i) / Λ)
          (1 - ∑ i, lam i * Real.exp (x i) / Λ - ∑ i, lam i * Real.exp (-x i) / Λ) n
      - raceL (∑ i, lam i * Real.exp (-x i) / Λ)
          (1 - ∑ i, lam i * Real.exp (x i) / Λ - ∑ i, lam i * Real.exp (-x i) / Λ) n|
      ≤ Real.tanh X := by
  set c : ι → ℝ := fun i => lam i * (Real.exp (x i) + Real.exp (-x i)) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg (hlam i) (by positivity)
  have hcpos : 0 < ∑ i, c i := by
    have : ∀ i, lam i * 2 ≤ c i := by
      intro i
      have h2 : 2 ≤ Real.exp (x i) + Real.exp (-x i) := by
        have := Real.cosh_eq (x i) ▸ Real.one_le_cosh (x i)
        linarith
      exact mul_le_mul_of_nonneg_left h2 (hlam i)
    calc 0 < (∑ i, lam i) * 2 := by positivity
      _ = ∑ i, lam i * 2 := by rw [Finset.sum_mul]
      _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => this i
  have hΛpos : 0 < Λ := lt_of_lt_of_le hcpos hΛ
  set pL := ∑ i, lam i * Real.exp (x i) / Λ
  set pD := ∑ i, lam i * Real.exp (-x i) / Λ
  have hsum : pL + pD = (∑ i, c i) / Λ := by
    simp only [pL, pD, ← Finset.sum_add_distrib, Finset.sum_div, hc]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsumpos : 0 < pL + pD := by rw [hsum]; exact div_pos hcpos hΛpos
  have hsumle : pL + pD ≤ 1 := by rw [hsum, div_le_one hΛpos]; exact hΛ
  refine le_trans (race_bound pL pD hsumpos hsumle n) ?_
  -- the asymmetry is a c-weighted mean of tanh xᵢ
  have hdiff : pL - pD = (∑ i, c i * Real.tanh (x i)) / Λ := by
    simp only [pL, pD, ← Finset.sum_sub_distrib, Finset.sum_div, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tanh_rate_ratio (x i)]
    have h : Real.exp (x i) + Real.exp (-x i) ≠ 0 := by positivity
    field_simp
  have hX : ∀ i, |Real.tanh (x i)| ≤ Real.tanh X := by
    intro i
    refine abs_le.mpr ⟨?_, tanh_mono (by linarith [le_abs_self (x i), hx i])⟩
    rw [← Real.tanh_neg]
    exact tanh_mono (by linarith [neg_abs_le (x i), hx i])
  rw [hdiff, hsum, abs_div, abs_of_pos hΛpos, div_div_div_cancel_right₀ hΛpos.ne']
  rw [div_le_iff₀ hcpos]
  calc |∑ i, c i * Real.tanh (x i)| ≤ ∑ i, |c i * Real.tanh (x i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, c i * |Real.tanh (x i)| :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hc0 i)]
    _ ≤ ∑ i, c i * Real.tanh X := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hX i) (hc0 i)
    _ = Real.tanh X * ∑ i, c i := by rw [← Finset.sum_mul, mul_comm]

end Race

section Cone

variable {S U : Type*} [Fintype S] [Fintype U]

/-- A decision read on `S` from a product chain `S × U` whose `U` part never influences `S`
evolves exactly as on `S` alone. -/
theorem expect_prod_fst (P : S → S → ℝ) (Q : U → U → ℝ) (hQ : ∀ u, ∑ v, Q u v = 1)
    (w : S → ℝ) : ∀ n (x : S) (u : U),
      expect (fun a b : S × U => P a.1 b.1 * Q a.2 b.2) (fun a => w a.1) n (x, u)
        = expect P w n x := by
  intro n
  induction n with
  | zero => intro x u; rfl
  | succ n ih =>
    intro x u
    simp only [expect]
    rw [Fintype.sum_prod_type]
    simp only [ih]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQ, mul_one]

/-- **Causal cone.** If the outside part `U` (with its own PV-biased chiral events) cannot
influence the decision, the selection is exactly that of the inside part alone. The event
bounds therefore hold with the inside events only. -/
theorem outside_irrelevant (P r : S → S → ℝ) (Q r' : U → U → ℝ)
    (hQ : ∀ u, ∑ v, Q u v * r' u v = 1) (w : S → ℝ) (n : ℕ) (x : S) (u : U) :
    expect (fun a b : S × U => (P a.1 b.1 * r a.1 b.1) * (Q a.2 b.2 * r' a.2 b.2))
        (fun a => w a.1) n (x, u)
      = expect (fun a b => P a b * r a b) w n x :=
  expect_prod_fst (fun a b => P a b * r a b) (fun a b => Q a b * r' a b) hQ w n x u

end Cone

end ChiralBound
