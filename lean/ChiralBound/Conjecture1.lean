import ChiralBound.MemoryCost

/-!
# Conjecture 1: refuted as stated, and the sharp replacement

Conjecture 1 read `|S_t| ≤ √Var(c) + m √(Σ_t/2)`, `m = max_edges |(c_x + c_y)/2 − c̄|`.

* `conjecture1_refuted`: a six-state lazy chain in which every edge flips `c = ±1` (so `m = 0`,
  `Var = 1`) and the slope after 36 steps exceeds `1`.
* `memory_dissipation_bound` (continuous time): `|S_t| ≤ 2 √(Σ π (c − k)²) + m √(σ t / 2)` for all
  constants `a, k`, with `m ≥ |(c_x + c_y)/2 − a|` on the edges and `σ` the entropy production rate.
  No `cosh(A_max)`: the bound holds arbitrarily far from equilibrium.

The continuous-time slope is `S_t = Σ π u_t`, where `(h, u)` solves the backward equation and its
first variation: `h' = Q h`, `u' = Q u + Q̇ h`, `h_0 = w`, `u_0 = 0`.
-/

open Finset

namespace ChiralBound

section Conj1

variable {S : Type*} [Fintype S]

/-- Entropy production of the ordered pair with fluxes `f`, `g`. -/
noncomputable def pairEP (f g : ℝ) : ℝ := (f - g) * Real.log (f / g)

/-- Entropy production rate (each unordered edge counted once). -/
noncomputable def epr (Q : S → S → ℝ) (π : S → ℝ) : ℝ :=
  (∑ x, ∑ y, pairEP (π x * Q x y) (π y * Q y x)) / 2

/-- `2 (f − g)² ≤ (f + g)(f − g) log(f/g)`: logarithmic mean at most arithmetic mean. -/
lemma pairEP_ge {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    2 * (f - g) ^ 2 ≤ (f + g) * pairEP f g := by
  have key : ∀ {p q : ℝ}, 0 < q → q ≤ p → 2 * (p - q) ≤ (p + q) * Real.log (p / q) := by
    intro p q hq hqp
    have h := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hqp) hq.le)
    have e1 : 1 + (p - q) / q = p / q := by field_simp; ring
    have e2 : 2 * ((p - q) / q) / ((p - q) / q + 2) = 2 * (p - q) / (p + q) := by
      have : (p - q) / q + 2 = (p + q) / q := by field_simp; ring
      rw [this]
      have : p + q ≠ 0 := by linarith
      field_simp
    rw [e1, e2, div_le_iff₀ (by linarith)] at h
    linarith
  unfold pairEP
  rcases le_total g f with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (key hg h) (sub_nonneg.mpr h)]
  · have hl : Real.log (f / g) = -Real.log (g / f) := by rw [← Real.log_inv, inv_div]
    rw [hl]
    nlinarith [mul_le_mul_of_nonneg_left (key hf h) (sub_nonneg.mpr h)]

/-- One ordered pair: current × midpoint × gradient against dissipation and Dirichlet form. -/
lemma pair_bound {f g μ m d l : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (h0 : f = 0 ↔ g = 0)
    (hm : f ≠ 0 → |μ| ≤ m) (hl : 0 < l) :
    |(f - g) / 2 * μ * d| ≤ l * m ^ 2 * pairEP f g / 8 + (f + g) / 2 * d ^ 2 / (2 * l) := by
  by_cases hfz : f = 0
  · simp [pairEP, hfz, h0.mp hfz]
  have hf' : 0 < f := lt_of_le_of_ne hf (Ne.symm hfz)
  have hg' : 0 < g := lt_of_le_of_ne hg (fun h => hfz (h0.mpr h.symm))
  have hμ := hm hfz
  have hμ2 : μ ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs μ]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
  have hE := pairEP_ge hf' hg'
  have hs : 0 < f + g := by linarith
  have hE' : 2 * (f - g) ^ 2 / (f + g) ≤ pairEP f g := by
    rw [div_le_iff₀ hs]; linarith
  have hq : 0 ≤ 2 * (f - g) ^ 2 / (f + g) := by positivity
  have h1 : μ ^ 2 * (2 * (f - g) ^ 2 / (f + g)) ≤ m ^ 2 * pairEP f g :=
    mul_le_mul hμ2 hE' hq (sq_nonneg m)
  have h2 : |(f - g) / 2 * μ * d|
      ≤ l * (μ ^ 2 * (2 * (f - g) ^ 2 / (f + g))) / 8 + (f + g) / 2 * d ^ 2 / (2 * l) := by
    have e : ∀ s : ℝ, s ^ 2 = 1 →
        l * (μ ^ 2 * (2 * (f - g) ^ 2 / (f + g))) / 8 + (f + g) / 2 * d ^ 2 / (2 * l)
          - s * ((f - g) / 2 * μ * d)
        = (l * μ * (f - g) - s * ((f + g) * d)) ^ 2 / (4 * l * (f + g)) := by
      intro s hs1
      field_simp
      linear_combination (-(32 * d ^ 2 * (f + g) ^ 2)) * hs1
    have p : ∀ s : ℝ, 0 ≤ (l * μ * (f - g) - s * ((f + g) * d)) ^ 2 / (4 * l * (f + g)) :=
      fun s => by positivity
    have a1 := e 1 (by norm_num)
    have a2 := e (-1) (by norm_num)
    have b1 := p 1
    have b2 := p (-1)
    rw [← a1] at b1
    rw [← a2] at b2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 := mul_le_mul_of_nonneg_left h1 hl.le
  linarith

/-- Sums of a flux matrix with zero margins against functions of one endpoint vanish. -/
lemma flux_left (F : S → S → ℝ) (hr : ∀ x, ∑ y, F x y = 0) (g : S → ℝ) :
    ∑ x, ∑ y, F x y * g x = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [← Finset.sum_mul, hr, zero_mul]

lemma flux_right (F : S → S → ℝ) (hc : ∀ y, ∑ x, F x y = 0) (g : S → ℝ) :
    ∑ x, ∑ y, F x y * g y = 0 := by
  rw [Finset.sum_comm]; exact flux_left (fun y x => F x y) hc g

/-- **Midpoint identity.** The response of a vertex perturbation is a Gibbs term plus the current
weighted by the edge midpoints of `c`. -/
lemma midpoint_identity (F : S → S → ℝ) (hr : ∀ x, ∑ y, F x y = 0) (hc : ∀ y, ∑ x, F x y = 0)
    (c h : S → ℝ) (a k : ℝ) :
    ∑ x, ∑ y, F x y * ((c y - c x) / 2 * (h y - h x)) + ∑ x, ∑ y, F x y * ((c x - k) * h y)
      = ∑ x, ∑ y, (F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h y - h x) := by
  have hs : ∑ x, ∑ y, F y x * (((c x + c y) / 2 - a) * (h y - h x))
      = -∑ x, ∑ y, F x y * (((c x + c y) / 2 - a) * (h y - h x)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hR : ∑ x, ∑ y, (F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h y - h x)
      = ∑ x, ∑ y, F x y * (((c x + c y) / 2 - a) * (h y - h x)) := by
    have : ∀ x y, (F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h y - h x)
        = F x y * (((c x + c y) / 2 - a) * (h y - h x)) / 2
          - F y x * (((c x + c y) / 2 - a) * (h y - h x)) / 2 := fun x y => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div, hs]
    ring
  have l1 := flux_left F hr (fun x => c x * h x - a * h x)
  have l2 := flux_right F hc (fun y => (a - k) * h y)
  rw [hR, ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← add_zero (0 : ℝ)]
  nth_rewrite 1 [← l1]
  rw [← l2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma dirichlet_identity (F : S → S → ℝ) (hr : ∀ x, ∑ y, F x y = 0)
    (hc : ∀ y, ∑ x, F x y = 0) (h : S → ℝ) :
    ∑ x, ∑ y, F x y * (2 * h x * h y) = -∑ x, ∑ y, (F x y + F y x) / 2 * (h y - h x) ^ 2 := by
  have hs : ∑ x, ∑ y, F y x * (h y - h x) ^ 2 = ∑ x, ∑ y, F x y * (h y - h x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hT : ∑ x, ∑ y, (F x y + F y x) / 2 * (h y - h x) ^ 2
      = ∑ x, ∑ y, F x y * (h y - h x) ^ 2 := by
    have : ∀ x y, (F x y + F y x) / 2 * (h y - h x) ^ 2
        = F x y * (h y - h x) ^ 2 / 2 + F y x * (h y - h x) ^ 2 / 2 := fun x y => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_div, hs]
    ring
  have l1 := flux_left F hr (fun x => h x ^ 2)
  have l2 := flux_right F hc (fun y => h y ^ 2)
  have e : ∑ x, ∑ y, F x y * (h y - h x) ^ 2
      = ∑ x, ∑ y, F x y * h y ^ 2 - ∑ x, ∑ y, F x y * (2 * h x * h y)
        + ∑ x, ∑ y, F x y * h x ^ 2 := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hT, e, l1, l2]; ring

/-- Optimizing `λB/2 + 1/(2λ)` over `λ > 0`. -/
lemma le_sqrt_of_forall {x B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → x ≤ l * B / 2 + 1 / (2 * l)) : x ≤ Real.sqrt B := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hr := Real.sqrt_nonneg B
  have hp : 0 < Real.sqrt B + e := by linarith
  have h1 := h (1 / (Real.sqrt B + e)) (by positivity)
  have e1 : 1 / (Real.sqrt B + e) * B / 2 + 1 / (2 * (1 / (Real.sqrt B + e)))
      = B / (Real.sqrt B + e) / 2 + (Real.sqrt B + e) / 2 := by field_simp
  have h2 : B / (Real.sqrt B + e) ≤ Real.sqrt B + e := by
    rw [div_le_iff₀ hp]; nlinarith [Real.sq_sqrt hB]
  linarith

/-- **Memory costs dissipation, at any distance from equilibrium.** -/
theorem memory_dissipation_bound (Q : S → S → ℝ) (π c w : S → ℝ) (h u : ℝ → S → ℝ) (a k m : ℝ)
    (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y) (hrow : ∀ x, ∑ y, Q x y = 0)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : ∀ y, ∑ x, π x * Q x y = 0)
    (hrev : ∀ x y, π x * Q x y = 0 → π y * Q y x = 0)
    (hm : ∀ x y, x ≠ y → π x * Q x y ≠ 0 → |(c x + c y) / 2 - a| ≤ m)
    (hw : ∀ x, |w x| ≤ 1)
    (h0 : ∀ x, h 0 x = w x) (u0 : ∀ x, u 0 x = 0)
    (hh : ∀ t x, HasDerivAt (fun s => h s x) (∑ y, Q x y * h t y) t)
    (hu : ∀ t x, HasDerivAt (fun s => u s x)
      (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x))) t)
    (t : ℝ) (ht : 0 ≤ t) :
    |∑ x, π x * u t x|
      ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2) + m * Real.sqrt (epr Q π * t / 2) := by
  classical
  set F : S → S → ℝ := fun x y => π x * Q x y with hF
  have hr : ∀ x, ∑ y, F x y = 0 := fun x => by simp only [hF, ← Finset.mul_sum, hrow, mul_zero]
  have hF0 : ∀ x y, x ≠ y → 0 ≤ F x y := fun x y hxy => mul_nonneg (hπ0 x) (hQ x y hxy)
  -- Dirichlet form, squared norm, memory part
  set E : ℝ → ℝ := fun t => ∑ x, ∑ y, (F x y + F y x) / 2 * (h t y - h t x) ^ 2 with hE
  set N : ℝ → ℝ := fun t => ∑ x, π x * h t x ^ 2 with hN
  set M : ℝ → ℝ := fun t => ∑ x, π x * u t x - ∑ x, π x * (c x - k) * (w x - h t x) with hM
  set D : ℝ → ℝ := fun t =>
    ∑ x, ∑ y, (F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h t y - h t x) with hD
  have hE0 : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    by_cases hxy : x = y
    · subst hxy; simp
    · have := hF0 x y hxy; have := hF0 y x (Ne.symm hxy); positivity
  have dN : ∀ t, HasDerivAt N (-E t) t := by
    intro t
    have e : -E t = ∑ x, π x * (2 * h t x * ∑ y, Q x y * h t y) := by
      rw [hE, ← dirichlet_identity F hr hπ (h t)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_
    have := (hh t x).fun_pow 2
    simpa using this
  have dM : ∀ t, HasDerivAt M (D t) t := by
    intro t
    have d1 : HasDerivAt (fun t => ∑ x, π x * u t x)
        (∑ x, π x * (∑ y, Q x y * u t y + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x)))) t :=
      HasDerivAt.fun_sum fun x _ => (hu t x).const_mul _
    have d2 : HasDerivAt (fun t => ∑ x, π x * (c x - k) * (w x - h t x))
        (∑ x, π x * (c x - k) * (-∑ y, Q x y * h t y)) t :=
      HasDerivAt.fun_sum fun x _ => ((hh t x).const_sub (w x)).const_mul _
    have e : D t = ∑ x, π x * (∑ y, Q x y * u t y
          + ∑ y, Q x y * ((c y - c x) / 2 * (h t y - h t x)))
        - ∑ x, π x * (c x - k) * (-∑ y, Q x y * h t y) := by
      simp only [hD]
      rw [← midpoint_identity F hr hπ c (h t) a k]
      have l := flux_right F hπ (u t)
      rw [← zero_add (∑ x, ∑ y, F x y * ((c y - c x) / 2 * (h t y - h t x))), ← l]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hF, mul_add, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    exact d1.sub d2
  -- pointwise estimate of the memory current
  have hsum2 : ∑ x, ∑ y, pairEP (F x y) (F y x) = 2 * epr Q π := by simp only [epr, hF]; ring
  have hDb : ∀ l : ℝ, 0 < l → ∀ t, |D t| ≤ l * m ^ 2 * epr Q π / 4 + E t / (2 * l) := by
    intro l hl t
    calc |D t| ≤ ∑ x, ∑ y, |(F x y - F y x) / 2 * ((c x + c y) / 2 - a) * (h t y - h t x)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x, ∑ y, (l * m ^ 2 * pairEP (F x y) (F y x) / 8
            + (F x y + F y x) / 2 * (h t y - h t x) ^ 2 / (2 * l)) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp [pairEP]
          · exact pair_bound (hF0 x y hxy) (hF0 y x (Ne.symm hxy)) ⟨hrev x y, hrev y x⟩
              (hm x y hxy) hl
      _ = l * m ^ 2 * epr Q π / 4 + E t / (2 * l) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum2, hE]
          ring
  have hσ : 0 ≤ epr Q π := by
    have : 0 ≤ ∑ x, ∑ y, pairEP (F x y) (F y x) := by
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp [pairEP]
      by_cases hz : F x y = 0
      · simp [pairEP, hz]
      · have p1 := lt_of_le_of_ne (hF0 x y hxy) (Ne.symm hz)
        have p2 := lt_of_le_of_ne (hF0 y x (Ne.symm hxy)) (fun e => hz (hrev y x e.symm))
        have := pairEP_ge p1 p2
        by_contra hneg
        nlinarith [sq_nonneg (F x y - F y x), mul_neg_of_pos_of_neg (add_pos p1 p2) (not_le.mp hneg)]
    linarith
  -- norms
  have hN0 : N 0 ≤ 1 := by
    calc N 0 ≤ ∑ x, π x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            rw [h0]; have := abs_le.mp (hw x); nlinarith) (hπ0 x)
      _ = 1 := by simp [hπ1]
  have hNnn : 0 ≤ N t := Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
  have hNt : N t ≤ N 0 := by
    have : Antitone N := antitone_of_deriv_nonpos (fun t => (dN t).differentiableAt)
      (fun t => by rw [(dN t).deriv]; linarith [hE0 t])
    exact this ht
  have M0 : M 0 = 0 := by simp [hM, u0, h0]
  -- memory part
  have hMs : ∀ s : ℝ, |s| = 1 → ∀ l : ℝ, 0 < l →
      s * M t ≤ l * (m ^ 2 * (epr Q π * t / 2)) / 2 + 1 / (2 * l) := by
    intro s hs l hl
    have dG : ∀ t, HasDerivAt
        (fun t => l * m ^ 2 * epr Q π / 4 * t - 1 / (2 * l) * N t - s * M t)
        (l * m ^ 2 * epr Q π / 4 * 1 - 1 / (2 * l) * (-E t) - s * D t) t := fun t =>
      (((hasDerivAt_id' t).const_mul _).sub ((dN t).const_mul _)).sub ((dM t).const_mul _)
    have hmono := monotone_of_deriv_nonneg (fun t => (dG t).differentiableAt) (fun t => by
      rw [(dG t).deriv]
      have b := hDb l hl t
      have : s * D t ≤ |D t| := by
        calc s * D t ≤ |s * D t| := le_abs_self _
          _ = |D t| := by rw [abs_mul, hs, one_mul]
      have e : E t / (2 * l) = 1 / (2 * l) * E t := by ring
      linarith)
    have g := hmono ht
    simp only [M0, mul_zero, sub_zero, zero_sub] at g
    have hl2 : 0 < 1 / (2 * l) := by positivity
    have n1 : 1 / (2 * l) * N 0 ≤ 1 / (2 * l) * 1 := mul_le_mul_of_nonneg_left hN0 hl2.le
    have n2 : 0 ≤ 1 / (2 * l) * N t := mul_nonneg hl2.le hNnn
    linarith
  have hB : 0 ≤ m ^ 2 * (epr Q π * t / 2) := by positivity
  have hMb : |M t| ≤ |m| * Real.sqrt (epr Q π * t / 2) := by
    rw [← Real.sqrt_sq_eq_abs m, ← Real.sqrt_mul (sq_nonneg m)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := le_sqrt_of_forall hB (hMs (-1) (by simp)); linarith
    · have := le_sqrt_of_forall hB (hMs 1 (by simp)); linarith
  -- Gibbs part
  have hGb : |∑ x, π x * (c x - k) * (w x - h t x)|
      ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2) := by
    have hcs := gibbs_wcs hπ0 (fun x => c x - k) (fun x => w x - h t x)
    have h4 : ∑ x, π x * (w x - h t x) ^ 2 ≤ 4 := by
      have : ∑ x, π x * (w x - h t x) ^ 2 ≤ 2 * N 0 + 2 * N t := by
        simp only [hN, Finset.mul_sum, ← Finset.sum_add_distrib, h0]
        exact Finset.sum_le_sum fun x _ => by
          nlinarith [mul_nonneg (hπ0 x) (sq_nonneg (w x + h t x))]
      linarith
    have hv : 0 ≤ ∑ x, π x * (c x - k) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hv]
  have hMm : |M t| ≤ m * Real.sqrt (epr Q π * t / 2) := by
    by_cases hm0 : 0 ≤ m
    · rwa [abs_of_nonneg hm0] at hMb
    · -- no edge carries flux, so nothing is produced
      have hz : ∀ x y, x ≠ y → F x y = 0 := fun x y hxy => by
        by_contra hne; exact hm0 ((abs_nonneg _).trans (hm x y hxy hne))
      have : epr Q π = 0 := by
        have : ∑ x, ∑ y, pairEP (F x y) (F y x) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy; simp [pairEP]
          · simp [pairEP, hz x y hxy, hz y x (Ne.symm hxy)]
        linarith
      rw [this] at hMb ⊢
      simpa using hMb
  have hsplit : ∑ x, π x * u t x = ∑ x, π x * (c x - k) * (w x - h t x) + M t := by
    simp only [hM]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hGb hMm)

/-! ### The counterexample -/

/-- Integer transition weights (row sums 320) of the ring `+ − + − + −` with slow, fast, slow,
slow, fast, slow states. -/
def cxM : Fin 6 → Fin 6 → ℤ :=
  ![![304, 15, 0, 0, 0, 1], ![10, 160, 150, 0, 0, 0], ![0, 1, 304, 15, 0, 0],
    ![0, 0, 1, 304, 15, 0], ![0, 0, 0, 10, 160, 150], ![15, 0, 0, 0, 1, 304]]
/-- Stationary weights (sum 1344). -/
def cxW : Fin 6 → ℤ := ![320, 32, 320, 320, 32, 320]
/-- Chirality: every edge flips it. -/
def cxC : Fin 6 → ℤ := ![1, -1, 1, -1, 1, -1]

/-- Integer orbit, stored as a list so that the kernel evaluates each step once. -/
def cxStep (v : List ℤ) : List ℤ :=
  (List.finRange 6).map fun x => ((List.finRange 6).map fun y => cxM x y * v.getD y 0).sum
def cxOrb : ℕ → List ℤ
  | 0 => [1, -1, 1, -1, 1, -1]
  | n + 1 => cxStep (cxOrb n)

noncomputable def cxP (x y : Fin 6) : ℝ := (cxM x y : ℝ) / 320
noncomputable def cxπ (x : Fin 6) : ℝ := (cxW x : ℝ) / 1344

lemma cxOrb_succ (n : ℕ) (x : Fin 6) :
    (cxOrb (n + 1)).getD x 0 = ∑ y, cxM x y * (cxOrb n).getD y 0 := by
  fin_cases x <;> simp [cxOrb, cxStep, Fin.sum_univ_six, List.finRange_succ] <;> ring

lemma cx_expect : ∀ n x, expect cxP (fun y => (cxC y : ℝ)) n x
    = ((cxOrb n).getD x 0 : ℤ) / (320 : ℝ) ^ n := by
  intro n
  induction n with
  | zero => intro x; fin_cases x <;> simp [expect, cxC, cxOrb]
  | succ n ih =>
    intro x
    simp only [expect, ih, cxOrb_succ, cxP]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [pow_succ]; field_simp

lemma cx_neg : ∑ x, cxW x * cxC x * (cxOrb 36).getD x 0 < 0 := by decide +kernel

/-- **Conjecture 1 is false.** A six-state, microscopically reversible chain with holding
probability at least `1/2`, in which every edge joins opposite values of `c = ±1` (`m = 0` with
`c̄ = 0`) and `Var(c) = 1`: the slope exceeds `√Var(c) + 0`. -/
theorem conjecture1_refuted : ∃ (P : Fin 6 → Fin 6 → ℝ) (π c w : Fin 6 → ℝ) (n : ℕ),
    (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧ (∀ x, 1 / 2 ≤ P x x) ∧
    (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧ (∀ y, ∑ x, π x * P x y = π y) ∧
    (∀ x y, π x * P x y = 0 → π y * P y x = 0) ∧
    (∑ x, π x * c x = 0) ∧ (∑ x, π x * c x ^ 2 = 1) ∧
    (∀ x y, x ≠ y → π x * P x y ≠ 0 → (c x + c y) / 2 = 0) ∧
    (∀ x, |w x| ≤ 1) ∧
    Real.sqrt (∑ x, π x * c x ^ 2) < |∑ x, π x * sens P (vscore P c) w n x| := by
  have hP : ∀ x y, 0 ≤ cxP x y := fun x y =>
    div_nonneg (by exact_mod_cast (by decide : ∀ x y, 0 ≤ cxM x y) x y) (by norm_num)
  have h1 : ∀ x, ∑ y, cxP x y = 1 := fun x => by
    simp only [cxP, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by norm_num)]
    exact_mod_cast (by decide : ∀ x, ∑ y, cxM x y = 320) x
  have hl : ∀ x, 1 / 2 ≤ cxP x x := fun x => by
    have : (160 : ℝ) ≤ cxM x x := by exact_mod_cast (by decide : ∀ x, 160 ≤ cxM x x) x
    unfold cxP; linarith
  have hW : ∀ x, (0 : ℝ) < cxW x := fun x => by exact_mod_cast (by decide : ∀ x, 0 < cxW x) x
  have hπ0 : ∀ x, 0 < cxπ x := fun x => div_pos (hW x) (by norm_num)
  have hπ1 : ∑ x, cxπ x = 1 := by
    simp only [cxπ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by norm_num)]
    exact_mod_cast (by decide : ∑ x, cxW x = 1344)
  have hst : ∀ y, ∑ x, cxπ x * cxP x y = cxπ y := fun y => by
    have h : (∑ x, (cxW x : ℝ) * cxM x y) = 320 * cxW y := by
      exact_mod_cast (by decide : ∀ y, ∑ x, cxW x * cxM x y = 320 * cxW y) y
    have e : ∀ x, cxπ x * cxP x y = (cxW x : ℝ) * cxM x y / (1344 * 320) := fun x => by
      unfold cxπ cxP; ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_div, h]; unfold cxπ; ring
  have hrev : ∀ x y, cxπ x * cxP x y = 0 → cxπ y * cxP y x = 0 := fun x y h => by
    have h' : cxM x y = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hπ0 x).ne'
      · unfold cxP at h; exact_mod_cast (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    have := (by decide : ∀ x y, cxM x y = 0 → cxM y x = 0) x y h'
    simp [cxP, this]
  have hflip : ∀ x y, x ≠ y → cxπ x * cxP x y ≠ 0 → (cxC x : ℝ) + cxC y = 0 := fun x y hxy h => by
    have h' : cxM x y ≠ 0 := fun e => h (by simp [cxP, e])
    exact_mod_cast (by decide : ∀ x y, x ≠ y → cxM x y ≠ 0 → cxC x + cxC y = 0) x y hxy h'
  have hc2 : ∀ x, (cxC x : ℝ) ^ 2 = 1 := fun x => by
    exact_mod_cast (by decide : ∀ x, cxC x ^ 2 = 1) x
  have hv : ∑ x, cxπ x * (cxC x : ℝ) ^ 2 = 1 := by simp only [hc2, mul_one, hπ1]
  have hmean : ∑ x, cxπ x * (cxC x : ℝ) = 0 := by
    have e : ∀ x, cxπ x * (cxC x : ℝ) = (cxW x * cxC x : ℝ) / 1344 := fun x => by unfold cxπ; ring
    simp only [e, ← Finset.sum_div]
    rw [div_eq_zero_iff]; left
    exact_mod_cast (by decide : ∑ x, cxW x * cxC x = 0)
  refine ⟨cxP, cxπ, fun x => cxC x, fun x => cxC x, 36, hP, h1, hl, hπ0, hπ1, hst, hrev, hmean,
    hv, fun x y hxy h => by rw [hflip x y hxy h, zero_div], fun x => ?_, ?_⟩
  · have := hc2 x; exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [hv, Real.sqrt_one]
  -- the residual score is invisible because every edge flips `c`
  have hne : ∀ x, cxP x x ≠ 0 := fun x => by have := hl x; linarith
  have hg : ∀ y, ∑ x, cxπ x * cxP x y * vscore cxP (fun x => (cxC x : ℝ)) x y
      = cxπ y * (cxC y : ℝ) - ∑ x, cxπ x * (cxC x : ℝ) * cxP x y := by
    intro y
    have g := vres_gibbs cxP (vscore cxP (fun x => (cxC x : ℝ))) cxπ (fun x => (cxC x : ℝ)) 0 0 h1
      hst hrev (vscore_vertex cxP cxπ _ hne) y
    have hz : ∑ x, cxπ x * cxP x y * vres cxP cxπ (fun x => (cxC x : ℝ)) 0 x y = 0 := by
      have e : ∀ x, cxπ x * cxP x y * vres cxP cxπ (fun x => (cxC x : ℝ)) 0 x y
          = -(cxC y : ℝ) * curr cxP cxπ x y := by
        intro x
        rw [flux_mul_vres cxP cxπ _ 0 hrev x y, sub_zero]
        by_cases hxy : x = y
        · subst hxy; simp [curr]
        · by_cases hf : cxπ x * cxP x y = 0
          · simp [curr_zero_of cxP cxπ hrev hf]
          · rw [show (cxC x : ℝ) = -cxC y by linarith [hflip x y hxy hf]]
      simp only [e, ← Finset.mul_sum, curr_col cxP cxπ h1 hst, mul_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero] at g
    exact g
  rw [sens_gibbs cxP _ cxπ (fun x => (cxC x : ℝ)) (fun x => (cxC x : ℝ)) hst hg 36]
  have e1 : ∑ x, cxπ x * (cxC x : ℝ) * cxC x = 1 := by
    rw [← hv]; exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, cxπ x * (cxC x : ℝ) * expect cxP (fun x => (cxC x : ℝ)) 36 x < 0 := by
    have e : ∀ x, cxπ x * (cxC x : ℝ) * expect cxP (fun x => (cxC x : ℝ)) 36 x
        = ((cxW x * cxC x * (cxOrb 36).getD x 0 : ℤ) : ℝ) / (1344 * 320 ^ 36) := by
      intro x; rw [cx_expect]; unfold cxπ; push_cast; ring
    simp only [e, ← Finset.sum_div]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    exact_mod_cast cx_neg
  rw [e1]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Conj1

end ChiralBound

