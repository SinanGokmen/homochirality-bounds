import ChiralBound.DrivenMemory

/-!
# Storage or dissipation: the edge-weighted bound

The bound of `DrivenMemory` uses the largest midpoint `m`. For a collective chirality `c = #L − #D` that
is wasteful. Here each edge pays with its own midpoint:

`|S| ≤ ⟨|c−k|⟩_t + ⟨|c−k|⟩_0 + Rel + √(½ ∫ Σ_edges ((c x + c y)/2 − b)² σ_edge)`.
-/

open Finset

namespace ChiralBound

section Weighted

variable {S R : Type*} [Fintype S] [Fintype R]

/-- Entropy production rate weighted with the squared, referenced edge midpoints of `c`. -/
noncomputable def weightedEP (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) : ℝ :=
  (∑ r, ∑ x, ∑ y, ((c x + c y) / 2 - (b r x + b r y) / 2) ^ 2 * pairEP (F r x y) (F r y x)) / 2

/-- Pointwise estimate of the memory current. -/
lemma memCurr_le_weighted (F : R → S → S → ℝ) (c : S → ℝ) (b : R → S → ℝ) (H : S → ℝ) (l : ℝ)
    (hF : ∀ r x y, 0 ≤ F r x y) (hrev : ∀ r x y, F r x y = 0 → F r y x = 0)
    (hl : 0 < l) :
    |memCurr F c b H| ≤ l * weightedEP F c b / 4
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
      ≤ ∑ r, ∑ x, ∑ y, (l * (((c x + c y) / 2 - (b r x + b r y) / 2) ^ 2
            * pairEP (F r x y) (F r y x)) / 8
          + (F r x y + F r y x) / 2 * (H y - H x) ^ 2 / (2 * l)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        have h := pair_bound (d := H y - H x) (hF r x y) (hF r y x) ⟨hrev r x y, hrev r y x⟩
          (fun _ => le_refl |(c x + c y) / 2 - (b r x + b r y) / 2|) hl
        rw [sq_abs] at h
        linarith
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hT, weightedEP]
        ring

/-- **Core inequality.** -/
theorem weighted_memory_core (q : ℝ → R → S → S → ℝ) (c w : S → ℝ) (b : R → S → ℝ)
    (p H U : ℝ → S → ℝ) (Sig Rel ρ : ℝ → ℝ) (k t : ℝ) (ht : 0 ≤ t)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ q s r x y)
    (hp0 : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ p s x) (hp1 : ∑ x, p t x = 1)
    (hrev : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y = 0 → p s y * q s r y x = 0)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 → b r x = b r y)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (dp : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => p s x)
      (∑ r, ∑ y, (p s y * q s r y x - p s x * q s r x y)) s)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, q s r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, q s r x y * (U s y - U s x)
        - ∑ r, ∑ y, q s r x y * ((c y - c x) / 2 * (H s y - H s x))) s)
    (dSig : ∀ s ∈ Set.Icc 0 t, HasDerivAt Sig (weightedEP (fun r x y => p s x * q s r x y) c b) s)
    (dRel : ∀ s ∈ Set.Icc 0 t, HasDerivAt Rel (ρ s) s)
    (hρ : ∀ s ∈ Set.Icc 0 t, |relax (fun r x y => p s x * q s r x y) c b (H s)| ≤ ρ s) :
    |∑ x, p 0 x * U 0 x - (∑ x, p t x * ((c x - k) * w x) - ∑ x, p 0 x * ((c x - k) * H 0 x))|
        ≤ (Rel t - Rel 0) + Real.sqrt ((Sig t - Sig 0) / 2)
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
      have : 0 ≤ ∑ r, ∑ x, ∑ y, ((c x + c y) / 2 - (b r x + b r y) / 2) ^ 2
          * pairEP (F s r x y) (F s r y x) :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (sq_nonneg _) <| chanEP_nonneg_aux (hF0 s hs r x y) (hF0 s hs r y x) ⟨hrev s hs r x y, hrev s hs r y x⟩
      exact div_nonneg this (by norm_num))
    linarith
  have key : ∀ e : ℝ, |e| = 1 → e * (Ψ t - Ψ 0) - (Rel t - Rel 0)
      ≤ Real.sqrt ((Sig t - Sig 0) / 2) := by
    intro e he
    refine le_sqrt_of_forall (by positivity) fun l hl => ?_
    have g := mono (fun s => l / 4 * Sig s + 1 / (2 * l) * N s + Rel s - e * Ψ s) _
      (fun s hs => ((((dSig s hs).const_mul _).add ((dN s hs).const_mul _)).add
        (dRel s hs)).sub ((dΨ s hs).const_mul e)) (fun s hs => by
        have b1 := memCurr_le_weighted (F s) c b (H s) l (hF0 s hs) (hrev s hs) hl
        have b2 := hρ s hs
        have b3 : e * (relax (F s) c b (H s) - memCurr (F s) c b (H s))
            ≤ |relax (F s) c b (H s)| + |memCurr (F s) c b (H s)| := by
          calc _ ≤ |e * (relax (F s) c b (H s) - memCurr (F s) c b (H s))| := le_abs_self _
            _ = |relax (F s) c b (H s) - memCurr (F s) c b (H s)| := by rw [abs_mul, he, one_mul]
            _ ≤ _ := abs_sub _ _
        have e1 : E s / (2 * l) = 1 / (2 * l) * E s := by ring
        have e2 : l * weightedEP (F s) c b / 4 = l / 4 * weightedEP (F s) c b := by ring
        rw [e2] at b1
        have b1' : |memCurr (F s) c b (H s)| ≤ l / 4 * weightedEP (F s) c b + E s / (2 * l) := b1
        rw [e1] at b1'
        change 0 ≤ l / 4 * weightedEP (F s) c b + 1 / (2 * l) * E s + ρ s - _
        linarith)
    have hl2 : 0 < 1 / (2 * l) := by positivity
    have n1 := mul_le_mul_of_nonneg_left hNt hl2.le
    have n2 := mul_nonneg hl2.le hN0
    linarith
  have eΨ : ∑ x, p 0 x * U 0 x
      - (∑ x, p t x * ((c x - k) * w x) - ∑ x, p 0 x * ((c x - k) * H 0 x)) = -(Ψ t - Ψ 0) := by
    simp only [hΨ, Ut, Ht, mul_zero, Finset.sum_const_zero]; ring
  refine ⟨?_, ?_⟩
  · have k1 := key 1 (by simp)
    have k2 := key (-1) (by simp)
    rw [eΨ]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := mono N E dN hE0
    exact this.trans hNt

/-- **Storage or dissipation.** Beyond the chirality present at the two ends and the relaxation term,
selection is paid by entropy production weighted with the squared edge midpoints of `c`. -/
theorem weighted_memory_bound (q : ℝ → R → S → S → ℝ) (c w : S → ℝ) (b : R → S → ℝ)
    (p H U : ℝ → S → ℝ) (Sig Rel : ℝ → ℝ) (k t : ℝ) (ht : 0 ≤ t)
    (hq : ∀ s ∈ Set.Icc 0 t, ∀ r x y, 0 ≤ q s r x y)
    (hp0 : ∀ s ∈ Set.Icc 0 t, ∀ x, 0 ≤ p s x) (hp1 : ∑ x, p t x = 1)
    (hrev : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y = 0 → p s y * q s r y x = 0)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ r x y, p s x * q s r x y ≠ 0 → b r x = b r y)
    (hw : ∀ x, |w x| ≤ 1) (Ht : ∀ x, H t x = w x) (Ut : ∀ x, U t x = 0)
    (hH : ∀ s ∈ Set.Icc 0 t, ∀ x, |H s x| ≤ 1)
    (dp : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => p s x)
      (∑ r, ∑ y, (p s y * q s r y x - p s x * q s r x y)) s)
    (dH : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => H s x)
      (-∑ r, ∑ y, q s r x y * (H s y - H s x)) s)
    (dU : ∀ s ∈ Set.Icc 0 t, ∀ x, HasDerivAt (fun s => U s x)
      (-∑ r, ∑ y, q s r x y * (U s y - U s x)
        - ∑ r, ∑ y, q s r x y * ((c y - c x) / 2 * (H s y - H s x))) s)
    (dSig : ∀ s ∈ Set.Icc 0 t, HasDerivAt Sig (weightedEP (fun r x y => p s x * q s r x y) c b) s)
    (dRel : ∀ s ∈ Set.Icc 0 t, HasDerivAt Rel
      (∑ r, ∑ x, |chanRate (fun r x y => p s x * q s r x y) r x| * |c x - b r x|) s) :
    |∑ x, p 0 x * U 0 x| ≤ ∑ x, p t x * |c x - k| + ∑ x, p 0 x * |c x - k|
      + (Rel t - Rel 0) + Real.sqrt ((Sig t - Sig 0) / 2) := by
  have h := (weighted_memory_core q c w b p H U Sig Rel _ k t ht hq hp0 hp1 hrev hb hw Ht Ut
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

end Weighted

end ChiralBound

