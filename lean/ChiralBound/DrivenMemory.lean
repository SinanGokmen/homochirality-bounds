import ChiralBound.Conjecture1

/-!
# Memory costs dissipation: arbitrary start, driven protocols, several reaction channels

`q s r x y` is the rate of channel `r` from `x` to `y` at time `s`; `p s` solves the master equation
from any initial law, `H s x = E[w(X_t) | X_s = x]` the backward equation, `U` its first variation under
the energy perturbation `q ↦ q exp(ε (c y − c x)/2)`. The slope is `S = Σ p₀ U₀`.

Each channel has a reference `b r` that the channel itself does not change (for molecule `r` of `N`:
the chirality of the others). Then, with `m ≥ |(c x + c y)/2 − b r|` on the edges of channel `r`,

`|S − (⟨(c−k) w⟩_t − ⟨(c−k) H⟩_0)| ≤ Rel + m √(Σ/2)`

* `driven_memory_core`: this inequality; `Σ` is the true (time-dependent) entropy production,
  `Rel` the relaxation term, which vanishes when every channel is balanced.
* `driven_memory_bound`: `|S| ≤ ⟨|c−k|⟩_t + ⟨|c−k|⟩_0 + Rel + m √(Σ/2)`.
* `channel_memory_bound`: channelwise stationary states: `|S| ≤ 2 √Var(c) + m √(Σ/2)`.
-/

open Finset

namespace ChiralBound

section Driven

variable {S R : Type*} [Fintype S] [Fintype R]

lemma swap3 (f : R → S → S → ℝ) : ∑ r, ∑ x, ∑ y, f r x y = ∑ r, ∑ x, ∑ y, f r y x :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Net change of the occupation of `x` through channel `r`. -/
def chanRate (F : R → S → S → ℝ) (r : R) (x : S) : ℝ := ∑ y, (F r y x - F r x y)

/-- Relaxation term: channel imbalances weighted by the referenced chirality. -/
def relax (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ) : ℝ :=
  ∑ r, ∑ x, chanRate F r x * ((c x - b r x) * H x)

/-- Channel currents weighted by the referenced edge midpoints of `c`. -/
noncomputable def memCurr (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ) : ℝ :=
  ∑ r, ∑ x, ∑ y, (F r x y - F r y x) / 2 * ((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)

/-- Entropy production rate, resolved by channel. -/
noncomputable def chanEP (F : R → S → S → ℝ) : ℝ := (∑ r, ∑ x, ∑ y, pairEP (F r x y) (F r y x)) / 2

lemma relax_eq (F : R → S → S → ℝ) (g : R → S → ℝ) :
    ∑ r, ∑ x, chanRate F r x * g r x = ∑ r, ∑ x, ∑ y, F r x y * (g r y - g r x) := by
  have e1 : ∑ r, ∑ x, chanRate F r x * g r x
      = ∑ r, ∑ x, ∑ y, F r y x * g r x - ∑ r, ∑ x, ∑ y, F r x y * g r x := by
    simp only [chanRate, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  rw [e1, swap3 (fun r x y => F r y x * g r x)]
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma memCurr_eq (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ) :
    memCurr F c b H
      = ∑ r, ∑ x, ∑ y, F r x y * (((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)) := by
  have hs := swap3 (fun r x y => F r y x * (((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)))
  have hs' : ∑ r, ∑ x, ∑ y, F r x y * (((c y + c x) / 2 - (b r y + b r x) / 2) * (H x - H y))
      = -∑ r, ∑ x, ∑ y, F r x y * (((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  have e : ∀ r x y, (F r x y - F r y x) / 2 * ((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)
      = F r x y * (((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)) / 2
        - F r y x * (((c x + c y) / 2 - (b r x + b r y) / 2) * (H y - H x)) / 2 :=
    fun r x y => by ring
  simp only [memCurr, e, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hs, hs']; ring

/-- **Midpoint identity with channels**, for arbitrary (unbalanced) fluxes. -/
lemma channel_identity (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ)
    (hb : ∀ r x y, F r x y ≠ 0 → b r x = b r y) :
    ∑ r, ∑ x, ∑ y, F r x y * ((c y - c x) * H y - (c y - c x) / 2 * (H y - H x))
      = relax F c b H - memCurr F c b H := by
  rw [memCurr_eq, relax, relax_eq F (fun r x => (c x - b r x) * H x)]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  by_cases h : F r x y = 0
  · simp [h]
  · rw [hb r x y h]; ring

/-- `Σ_x p x (A x) ` with `A` a sum over channels and targets, written with fluxes. -/
lemma to_flux (p : S → ℝ) (q : R → S → S → ℝ) (f : S → S → ℝ) :
    ∑ x, p x * ∑ r, ∑ y, q r x y * f x y = ∑ r, ∑ x, ∑ y, (p x * q r x y) * f x y := by
  rw [Finset.sum_comm (γ := R)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring

lemma to_flux' (p : S → ℝ) (q : R → S → S → ℝ) (g : S → ℝ) :
    ∑ x, (∑ r, ∑ y, (p y * q r y x - p x * q r x y)) * g x
      = ∑ r, ∑ x, ∑ y, (p x * q r x y) * (g y - g x) := by
  rw [← relax_eq (fun r x y => p x * q r x y) (fun _ x => g x), Finset.sum_comm (γ := R)]
  exact Finset.sum_congr rfl fun x _ => by simp only [chanRate, Finset.sum_mul]

lemma chanEP_nonneg_aux {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (h0 : f = 0 ↔ g = 0) :
    0 ≤ pairEP f g := by
  by_cases hz : f = 0
  · simp [pairEP, hz, h0.mp hz]
  have p1 := lt_of_le_of_ne hf (Ne.symm hz)
  have p2 := lt_of_le_of_ne hg (fun e => hz (h0.mpr e.symm))
  have := pairEP_ge p1 p2
  by_contra hneg
  nlinarith [sq_nonneg (f - g), mul_neg_of_pos_of_neg (add_pos p1 p2) (not_le.mp hneg)]

/-- Pointwise estimate of the memory current. -/
lemma memCurr_le (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ) (m l : ℝ)
    (hF : ∀ r x y, 0 ≤ F r x y) (hrev : ∀ r x y, F r x y = 0 → F r y x = 0)
    (hm : ∀ r x y, F r x y ≠ 0 → |(c x + c y) / 2 - (b r x + b r y) / 2| ≤ m) (hl : 0 < l) :
    |memCurr F c b H| ≤ l * m ^ 2 * chanEP F / 4
      + (∑ r, ∑ x, ∑ y, F r x y * (H y - H x) ^ 2) / (2 * l) := by
  have hT : ∑ r, ∑ x, ∑ y, (F r x y + F r y x) / 2 * (H y - H x) ^ 2
      = ∑ r, ∑ x, ∑ y, F r x y * (H y - H x) ^ 2 := by
    have hs := swap3 (fun r x y => F r y x * (H y - H x) ^ 2)
    have hs' : ∑ r, ∑ x, ∑ y, F r x y * (H x - H y) ^ 2
        = ∑ r, ∑ x, ∑ y, F r x y * (H y - H x) ^ 2 :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    have e : ∀ r x y, (F r x y + F r y x) / 2 * (H y - H x) ^ 2
        = F r x y * (H y - H x) ^ 2 / 2 + F r y x * (H y - H x) ^ 2 / 2 := fun r x y => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hs, hs']; ring
  calc |memCurr F c b H|
      ≤ ∑ r, ∑ x, ∑ y, (l * m ^ 2 * pairEP (F r x y) (F r y x) / 8
          + (F r x y + F r y x) / 2 * (H y - H x) ^ 2 / (2 * l)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        exact pair_bound (hF r x y) (hF r y x) ⟨hrev r x y, hrev r y x⟩ (hm r x y) hl
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hT, chanEP]
        ring

/-- **Core inequality.** -/
theorem driven_memory_core (q : ℝ → R → S → S → ℝ) (c w : S → ℝ) (b : R → S → ℝ)
    (p H U : ℝ → S → ℝ) (Sig Rel ρ : ℝ → ℝ) (k m t : ℝ) (ht : 0 ≤ t) (hm0 : 0 ≤ m)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ q s r x y)
    (hp0 : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ p s x) (hp1 : ∑ x, p t x = 1)
    (hrev : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y = 0 → p s y * q s r y x = 0)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 → b r x = b r y)
    (hm : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 →
      |(c x + c y) / 2 - (b r x + b r y) / 2| ≤ m)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (dp : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => p s x)
      (∑ r, ∑ y, (p s y * q s r y x - p s x * q s r x y)) s)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, q s r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, q s r x y * (U s y - U s x)
        - ∑ r, ∑ y, q s r x y * ((c y - c x) / 2 * (H s y - H s x))) s)
    (dSig : ∀ s ∈ Set.Icc 0 t, HasDerivAt Sig (chanEP fun r x y => p s x * q s r x y) s)
    (dRel : ∀ s ∈ Set.Icc 0 t, HasDerivAt Rel (ρ s) s)
    (hρ : ∀ s ∈ Set.Icc 0 t, |relax (fun r x y => p s x * q s r x y) c b (H s)| ≤ ρ s) :
    |∑ x, p 0 x * U 0 x - (∑ x, p t x * ((c x - k) * w x) - ∑ x, p 0 x * ((c x - k) * H 0 x))|
        ≤ (Rel t - Rel 0) + m * Real.sqrt ((Sig t - Sig 0) / 2)
      ∧ ∑ x, p 0 x * H 0 x ^ 2 ≤ 1 := by
  set F : ℝ → R → S → S → ℝ := fun s r x y => p s x * q s r x y with hF
  have hF0 : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ F s r x y := fun s hs r x y =>
    mul_nonneg (hp0 s hs x) (hq s hs r x y)
  set N : ℝ → ℝ := fun s => ∑ x, p s x * H s x ^ 2 with hN
  set E : ℝ → ℝ := fun s => ∑ r, ∑ x, ∑ y, F s r x y * (H s y - H s x) ^ 2 with hE
  set Ψ : ℝ → ℝ := fun s => ∑ x, p s x * U s x + ∑ x, p s x * ((c x - k) * H s x) with hΨ
  have dpair : ∀ s ∈ Set.Icc 0 t, ∀ (g : ℝ → S → ℝ) (g' : S → ℝ),
      (∀ x, HasDerivAt (fun s => g s x) (g' x) s) →
      HasDerivAt (fun s => ∑ x, p s x * g s x)
        (∑ r, ∑ x, ∑ y, F s r x y * (g s y - g s x) + ∑ x, p s x * g' x) s := by
    intro s hs g g' hg
    rw [← to_flux' (p s) (q s) (g s), ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun x _ => (dp s hs x).mul (hg x)
  have neg_flux : ∀ s (f : S → S → ℝ), ∑ x, p s x * (-∑ r, ∑ y, q s r x y * f x y)
      = -∑ r, ∑ x, ∑ y, F s r x y * f x y := fun s f => by
    rw [← to_flux (p s) (q s) f, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have dN : ∀ s ∈ Set.Icc 0 t, HasDerivAt N (E s) s := by
    intro s hs
    have h := dpair s hs (fun s x => H s x ^ 2)
      (fun x => -∑ r, ∑ y, q s r x y * (2 * H s x * (H s y - H s x))) (fun x => by
        have h2 := (dH s hs x).fun_pow 2
        have e : -∑ r, ∑ y, q s r x y * (2 * H s x * (H s y - H s x))
            = 2 * H s x * -∑ r, ∑ y, q s r x y * (H s y - H s x) := by
          rw [mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [e]; simpa using h2)
    rw [neg_flux s (fun x y => 2 * H s x * (H s y - H s x))] at h
    have e : E s = ∑ r, ∑ x, ∑ y, F s r x y * (H s y ^ 2 - H s x ^ 2)
        + -∑ r, ∑ x, ∑ y, F s r x y * (2 * H s x * (H s y - H s x)) := by
      rw [← sub_eq_add_neg]
      simp only [hE, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    rw [e]; exact h
  have dΨ : ∀ s ∈ Set.Icc 0 t, HasDerivAt Ψ
      (relax (F s) c b (H s) - memCurr (F s) c b (H s)) s := by
    intro s hs
    have h1 := dpair s hs U (fun x => -∑ r, ∑ y, q s r x y
        * ((U s y - U s x) + (c y - c x) / 2 * (H s y - H s x))) (fun x => by
      have h := dU s hs x
      have e : -∑ r, ∑ y, q s r x y * ((U s y - U s x) + (c y - c x) / 2 * (H s y - H s x))
          = -∑ r, ∑ y, q s r x y * (U s y - U s x)
            - ∑ r, ∑ y, q s r x y * ((c y - c x) / 2 * (H s y - H s x)) := by
        simp only [mul_add, Finset.sum_add_distrib]; ring
      rw [e]; exact h)
    have h2 := dpair s hs (fun s x => (c x - k) * H s x) (fun x => -∑ r, ∑ y, q s r x y
        * ((c x - k) * (H s y - H s x))) (fun x => by
      have h := (dH s hs x).const_mul (c x - k)
      have e : -∑ r, ∑ y, q s r x y * ((c x - k) * (H s y - H s x))
          = (c x - k) * -∑ r, ∑ y, q s r x y * (H s y - H s x) := by
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e]; exact h)
    rw [neg_flux s (fun x y => (U s y - U s x) + (c y - c x) / 2 * (H s y - H s x))] at h1
    rw [neg_flux s (fun x y => (c x - k) * (H s y - H s x))] at h2
    have h := h1.add h2
    rw [← channel_identity (F s) c b (H s) (hb s hs)]
    convert h using 1
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  have hE0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ E s := fun s hs => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hF0 s hs r x y) (sq_nonneg _)
  have h0m : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have htm : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have mono : ∀ (G G' : ℝ → ℝ), (∀ s ∈ Set.Icc 0 t, HasDerivAt G (G' s) s) →
      (∀ s ∈ Set.Icc 0 t, 0 ≤ G' s) → G 0 ≤ G t := by
    intro G G' hG hG'
    have := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hG s (interior_subset hs)).deriv]; exact hG' s (interior_subset hs))
    exact this h0m htm ht
  have hNt : N t ≤ 1 := by
    calc N t ≤ ∑ x, p t x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            rw [Ht]; have := abs_le.mp (hw x); nlinarith) (hp0 t htm x)
      _ = 1 := by simp [hp1]
  have hN0 : 0 ≤ N 0 := Finset.sum_nonneg fun x _ => mul_nonneg (hp0 0 h0m x) (sq_nonneg _)
  have hSig : 0 ≤ Sig t - Sig 0 := by
    have := mono Sig _ dSig (fun s hs => by
      have : 0 ≤ ∑ r, ∑ x, ∑ y, pairEP (F s r x y) (F s r y x) :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          chanEP_nonneg_aux (hF0 s hs r x y) (hF0 s hs r y x) ⟨hrev s hs r x y, hrev s hs r y x⟩
      exact div_nonneg this (by norm_num))
    linarith
  have key : ∀ e : ℝ, |e| = 1 → e * (Ψ t - Ψ 0) - (Rel t - Rel 0)
      ≤ Real.sqrt (m ^ 2 * ((Sig t - Sig 0) / 2)) := by
    intro e he
    refine le_sqrt_of_forall (by positivity) fun l hl => ?_
    have g := mono (fun s => l * m ^ 2 / 4 * Sig s + 1 / (2 * l) * N s + Rel s - e * Ψ s) _
      (fun s hs => ((((dSig s hs).const_mul _).add ((dN s hs).const_mul _)).add
        (dRel s hs)).sub ((dΨ s hs).const_mul e)) (fun s hs => by
        have b1 := memCurr_le (F s) c b (H s) m l (hF0 s hs) (hrev s hs) (hm s hs) hl
        have b2 := hρ s hs
        have b3 : e * (relax (F s) c b (H s) - memCurr (F s) c b (H s))
            ≤ |relax (F s) c b (H s)| + |memCurr (F s) c b (H s)| := by
          calc _ ≤ |e * (relax (F s) c b (H s) - memCurr (F s) c b (H s))| := le_abs_self _
            _ = |relax (F s) c b (H s) - memCurr (F s) c b (H s)| := by rw [abs_mul, he, one_mul]
            _ ≤ _ := abs_sub _ _
        have e1 : E s / (2 * l) = 1 / (2 * l) * E s := by ring
        have e2 : l * m ^ 2 * chanEP (F s) / 4 = l * m ^ 2 / 4 * chanEP (F s) := by ring
        rw [e2] at b1
        have b1' : |memCurr (F s) c b (H s)| ≤ l * m ^ 2 / 4 * chanEP (F s) + E s / (2 * l) := b1
        rw [e1] at b1'
        change 0 ≤ l * m ^ 2 / 4 * chanEP (F s) + 1 / (2 * l) * E s + ρ s - _
        linarith)
    have hl2 : 0 < 1 / (2 * l) := by positivity
    have n1 := mul_le_mul_of_nonneg_left hNt hl2.le
    have n2 := mul_nonneg hl2.le hN0
    linarith
  have hsq : Real.sqrt (m ^ 2 * ((Sig t - Sig 0) / 2)) = m * Real.sqrt ((Sig t - Sig 0) / 2) := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm0]
  have eΨ : ∑ x, p 0 x * U 0 x
      - (∑ x, p t x * ((c x - k) * w x) - ∑ x, p 0 x * ((c x - k) * H 0 x)) = -(Ψ t - Ψ 0) := by
    simp only [hΨ, Ut, Ht, mul_zero, Finset.sum_const_zero]; ring
  refine ⟨?_, ?_⟩
  · have k1 := key 1 (by simp)
    have k2 := key (-1) (by simp)
    rw [hsq] at k1 k2
    rw [eΨ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := mono N E dN hE0
    exact this.trans hNt

/-- **Driven, non-stationary bound.** -/
theorem driven_memory_bound (q : ℝ → R → S → S → ℝ) (c w : S → ℝ) (b : R → S → ℝ)
    (p H U : ℝ → S → ℝ) (Sig Rel : ℝ → ℝ) (k m t : ℝ) (ht : 0 ≤ t) (hm0 : 0 ≤ m)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ q s r x y)
    (hp0 : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ p s x) (hp1 : ∑ x, p t x = 1)
    (hrev : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y = 0 → p s y * q s r y x = 0)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 → b r x = b r y)
    (hm : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 →
      |(c x + c y) / 2 - (b r x + b r y) / 2| ≤ m)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (hH : ∀ s ∈ Set.Icc 0 t, ∀ x, |H s x| ≤ 1)
    (dp : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => p s x)
      (∑ r, ∑ y, (p s y * q s r y x - p s x * q s r x y)) s)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, q s r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, q s r x y * (U s y - U s x)
        - ∑ r, ∑ y, q s r x y * ((c y - c x) / 2 * (H s y - H s x))) s)
    (dSig : ∀ s ∈ Set.Icc 0 t, HasDerivAt Sig (chanEP fun r x y => p s x * q s r x y) s)
    (dRel : ∀ s ∈ Set.Icc 0 t, HasDerivAt Rel
      (∑ r, ∑ x, |chanRate (fun r x y => p s x * q s r x y) r x| * |c x - b r x|) s) :
    |∑ x, p 0 x * U 0 x| ≤ ∑ x, p t x * |c x - k| + ∑ x, p 0 x * |c x - k|
      + (Rel t - Rel 0) + m * Real.sqrt ((Sig t - Sig 0) / 2) := by
  have h := (driven_memory_core q c w b p H U Sig Rel _ k m t ht hm0 hq hp0 hp1 hrev hb hm hw Ht Ut
    dp dH dU dSig dRel (fun s hs => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (hH s hs x)) (abs_nonneg _))).1
  have g : ∀ s ∈ Set.Icc 0 t, ∀ f : S → ℝ, (∀ x, |f x| ≤ 1) →
      |∑ x, p s x * ((c x - k) * f x)| ≤ ∑ x, p s x * |c x - k| := fun s hs f hf => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hp0 s hs x)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hf x)) (hp0 s hs x)
  have g1 := abs_le.mp (g t ⟨ht, le_rfl⟩ w hw)
  have g0 := abs_le.mp (g 0 ⟨le_rfl, ht⟩ (H 0) (hH 0 ⟨le_rfl, ht⟩))
  have h' := abs_le.mp h
  exact abs_le.mpr ⟨by linarith [h'.1, g1.1, g0.2], by linarith [h'.2, g1.2, g0.1]⟩

/-- **Channelwise stationary states** (in particular `N` independent driven molecules, `b r` the
chirality of all molecules except `r`): `m` is a single-channel quantity, whatever the size. -/
theorem channel_memory_bound (q : R → S → S → ℝ) (π c w : S → ℝ) (b : R → S → ℝ)
    (H U : ℝ → S → ℝ) (k m t : ℝ) (ht : 0 ≤ t) (hm0 : 0 ≤ m)
    (hq : ∀ r x y, 0 ≤ q r x y) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hbal : ∀ r x, ∑ y, (π y * q r y x - π x * q r x y) = 0)
    (hrev : ∀ r x y, π x * q r x y = 0 → π y * q r y x = 0)
    (hb : ∀ r x y, π x * q r x y ≠ 0 → b r x = b r y)
    (hm : ∀ r x y, π x * q r x y ≠ 0 → |(c x + c y) / 2 - (b r x + b r y) / 2| ≤ m)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, q r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, q r x y * (U s y - U s x)
        - ∑ r, ∑ y, q r x y * ((c y - c x) / 2 * (H s y - H s x))) s) :
    |∑ x, π x * U 0 x| ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2)
      + m * Real.sqrt ((chanEP fun r x y => π x * q r x y) * t / 2) := by
  set σ := chanEP fun r x y => π x * q r x y with hσ
  obtain ⟨h, hN⟩ := driven_memory_core (fun _ => q) c w b (fun _ => π) H U (fun s => σ * s)
    (fun _ => 0) (fun _ => 0) k m t ht hm0 (fun _ _ => hq) (fun _ _ => hπ0) hπ1 (fun _ _ => hrev)
    (fun _ _ => hb) (fun _ _ => hm) hw Ht Ut
    (fun s _ x => by simp only [hbal, Finset.sum_const_zero]; exact hasDerivAt_const _ _)
    dH dU (fun s _ => by simpa using (hasDerivAt_id' s).const_mul σ)
    (fun s _ => hasDerivAt_const _ _) (fun s _ => by simp [relax, chanRate, hbal])
  simp only [mul_zero, sub_zero, zero_add] at h
  have e : ∑ x, π x * ((c x - k) * w x) - ∑ x, π x * ((c x - k) * H 0 x)
      = ∑ x, π x * (c x - k) * (w x - H 0 x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e] at h
  have hG : |∑ x, π x * (c x - k) * (w x - H 0 x)| ≤ 2 * Real.sqrt (∑ x, π x * (c x - k) ^ 2) := by
    have hcs := gibbs_wcs hπ0 (fun x => c x - k) (fun x => w x - H 0 x)
    have hw2 : ∑ x, π x * w x ^ 2 ≤ 1 := by
      rw [← hπ1]
      exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hπ0 x) (by
        have := abs_le.mp (hw x); nlinarith)
    have h4 : ∑ x, π x * (w x - H 0 x) ^ 2 ≤ 4 := by
      have : ∑ x, π x * (w x - H 0 x) ^ 2
          ≤ 2 * ∑ x, π x * w x ^ 2 + 2 * ∑ x, π x * H 0 x ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => by
          nlinarith [mul_nonneg (hπ0 x) (sq_nonneg (w x + H 0 x))]
      linarith
    have hv : 0 ≤ ∑ x, π x * (c x - k) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hπ0 x) (sq_nonneg _)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hv]
  have h' := abs_le.mp h
  have hG' := abs_le.mp hG
  exact abs_le.mpr ⟨by linarith [h'.1, hG'.1], by linarith [h'.2, hG'.2]⟩

end Driven

end ChiralBound

