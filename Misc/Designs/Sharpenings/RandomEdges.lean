import Designs.Strong.Additive.SecondMoments.Architectures
import Misc.Designs.Sharpenings.RandomEdgeProfile
import Misc.Designs.Sharpenings.RandomEdgesStatement

/-!
# Random edges, sharper constants

Proofs of `Misc/Designs/Sharpenings/RandomEdgesStatement.lean`.

## Main results

* `twoDesignRandomEdgesSharp`, `twoDesignExpansionSharp`, `twoDesignAllToAllSharp`, `twoDesignStarSharp`.
* `TwoDesign.profile_le`: `T ≥ 5 ∑ 1/φ + (18/c) log (n/ε)` random edges, for a boundary profile `φ ≥ c`.

Mixed queries use `profileAbar` instead of `randomEdgeBoundary`; queries in the same direction use
`connectivityTheorem`, as on the main line.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign Boundary

variable {n q : ℕ}

namespace TwoDesign

/-- `T ≥ 5 (∑ 1/φ + log (n/ε)/c)` and `T ≥ (18/c) log (n/ε)` random edges, for a boundary profile `φ ≥ c`. -/
theorem profile_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 5 * profSum n φ + 18 / c * log (n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hcut' : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A := fun A hA => by
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    exact (hφ _ a1 a2).trans (hcut A hA)
  have hL : 0 ≤ log (n / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  have hS : 0 ≤ profSum n φ := sum_nonneg fun s hs => by
    obtain ⟨a1, a2⟩ := mem_Ico.1 hs
    exact inv_nonneg.2 (hc.le.trans (hφ s a1 a2))
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact same_le hq hn w h0 h1 hc hcut' hε hε1 T (by linarith only [hT, hS]) Q₁ Q₂ hQ x
  · have y0 : Fin n := ⟨0, by omega⟩
    have hc1 : c ≤ 1 := (hcut' {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one h0 h1 _)
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
    have hA5 : profA q ≤ 5 := by
      unfold profA
      rw [div_le_iff₀ (by linarith only [h4])]
      linarith only [h4]
    have hA1 : 1 ≤ profA q := by
      unfold profA
      rw [le_div_iff₀ (by linarith only [h4])]
      linarith only [h4]
    have hA : 0 < profA q := by linarith only [hA1]
    have hx1 : c / profA q ≤ 1 := (div_le_one hA).2 (hc1.trans hA1)
    have hT' : c * profSum n φ + log (n / ε) ≤ c / profA q * T := by
      have h2 := mul_le_mul_of_nonneg_left hT (div_pos hc hA).le
      have h3 : c * profSum n φ + log (n / ε) ≤ c / profA q * (5 * profSum n φ + 18 / c * log (n / ε)) := by
        have e : c / profA q * (5 * profSum n φ + 18 / c * log (n / ε)) =
            (5 / profA q) * (c * profSum n φ) + (18 / profA q) * log (n / ε) := by field_simp
        rw [e]
        exact add_le_add (le_mul_of_one_le_left (by positivity) ((one_le_div hA).2 hA5))
          (le_mul_of_one_le_left hL ((one_le_div hA).2 (by linarith only [hA5])))
      exact h3.trans h2
    refine (annAdvantage_le_sum_abar hq hn w h0 h1 T Q₁ Q₂ hQ α x).trans ?_
    calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, exp (c * profSum n φ) * (1 - c / profA q) ^ T :=
          sum_le_sum fun y _ => profileAbar n q w φ c hq hn h0 h1 hc hφ hcut T y
      _ = (n : ℝ) * (exp (c * profSum n φ) * (1 - c / profA q) ^ T) := by simp
      _ ≤ ε := profile_tail hn0 hx1 hε T hT'

/-- Strong 2-design from `T ≥ (18/c) log (2n/ε)` random edges, for a boundary profile `φ ≥ c` with
`c ∑ 1/φ ≤ 2 (1 + log n)`. -/
theorem strong_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hS : c * profSum n φ ≤ 2 * (1 + log n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ)
    (hT : 18 / c * log (2 * n / ε) ≤ T) (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hcut' : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A := fun A hA => by
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    exact (hφ _ a1 a2).trans (hcut A hA)
  have e1 : log (2 * n / ε) = log 2 + log (n / ε) := by
    rw [mul_div_assoc, log_mul two_ne_zero (by positivity)]
  have e2 : log (n / ε) = log n - log ε := log_div hn0.ne' hε.ne'
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hln : log 2 ≤ log n := log_le_log two_pos hn'
  have hle : log ε ≤ 0 := log_nonpos hε.le hε1
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine same_le hq hn w h0 h1 hc hcut' hε hε1 T (le_trans ?_ hT) Q₁ Q₂ hQ x
    exact mul_le_mul_of_nonneg_left (by linarith only [e1, hl2]) (by positivity)
  · have y0 : Fin n := ⟨0, by omega⟩
    have hc1 : c ≤ 1 := (hcut' {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one h0 h1 _)
    have hP := coefP_ge q hq
    have hinv := inv_profA q
    have hA : 0 < profA q := one_div_pos.1 (by rw [hinv]; linarith only [hP])
    have hA5 : profA q ≤ 5 := by
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
      unfold profA
      rw [div_le_iff₀ (by linarith only [h4])]
      linarith only [h4]
    have hx0 : 0 ≤ c / profA q := (div_pos hc hA).le
    have hx5 : c / 5 ≤ c / profA q := div_le_div_of_nonneg_left hc.le hA hA5
    have hx1 : c / profA q ≤ 1 := by
      have h2 : 1 ≤ profA q := by
        have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
        unfold profA
        rw [le_div_iff₀ (by linarith only [h4])]
        linarith only [h4]
      exact (div_le_one hA).2 (hc1.trans h2)
    have h18 : 18 * log (2 * n / ε) ≤ c * T := by
      have := mul_le_mul_of_nonneg_left hT hc.le
      have e : c * (18 / c * log (2 * n / ε)) = 18 * log (2 * n / ε) := by field_simp
      linarith only [this, e]
    have hT' : c * profSum n φ + log (n / ε) ≤ c / profA q * T := by
      have h3 := mul_le_mul_of_nonneg_right hx5 (Nat.cast_nonneg (α := ℝ) T)
      have l2 := log_two_gt_d9
      norm_num at l2
      linarith only [hS, h3, h18, e1, e2, hln, hle, l2]
    refine (annAdvantage_le_sum_abar hq hn w h0 h1 T Q₁ Q₂ hQ α x).trans ?_
    calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, exp (c * profSum n φ) * (1 - c / profA q) ^ T :=
          sum_le_sum fun y _ => profileAbar n q w φ c hq hn h0 h1 hc hφ hcut T y
      _ = (n : ℝ) * (exp (c * profSum n φ) * (1 - c / profA q) ^ T) := by simp
      _ ≤ ε := profile_tail hn0 hx1 hε T hT'

end TwoDesign

open TwoDesign

/-- **Random edges, from the edge expansion and the minimum cut.** -/
theorem twoDesignRandomEdgesSharp : TwoDesignRandomEdgesSharp := by
  intro n q _ G _ h c ε T hq hn hh hexp hc hconn hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hE, hcutc⟩ := edgeConnected_cutW hn hc hconn
  obtain ⟨-, -, -, hcuth, -⟩ := expansion_data hn hh hexp
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set φ : ℕ → ℝ := fun s => max (c : ℝ) (h * (min s (n - s) : ℕ)) / reE G with hφ
  have hsum : profSum n φ ≤ 2 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) := by
    have hterm : ∀ s : ℕ, (max (c : ℝ) (h * (s : ℝ)) / reE G)⁻¹ = (reE G : ℝ) / h * (max (c / h) (s : ℝ))⁻¹ := by
      intro s
      have e : max (c : ℝ) (h * s) = h * max (c / h) (s : ℝ) := by
        rw [mul_max_of_nonneg _ _ hh.le, mul_div_cancel₀ _ hh.ne']
      rw [e, inv_div, div_mul_eq_div_div, div_eq_mul_inv]
    have h1 : profSum n φ ≤ 2 * ∑ s ∈ Icc 1 (n / 2), (max (c : ℝ) (h * (s : ℝ)) / reE G)⁻¹ :=
      sum_min_le (n := n) (fun s => (max (c : ℝ) (h * (s : ℝ)) / reE G)⁻¹) fun s _ =>
        inv_nonneg.2 (div_nonneg (hcr.le.trans (le_max_left _ _)) hEr.le)
    simp_rw [hterm] at h1
    rw [← mul_sum] at h1
    have ha : 0 < (c : ℝ) / h := div_pos hcr hh
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := by exact_mod_cast Nat.cast_div_le (m := n) (n := 2)
    have h2 : ∑ s ∈ Icc 1 (n / 2), (max ((c : ℝ) / h) (s : ℝ))⁻¹ ≤ 1 + log (max 1 (h * n / (2 * c))) := by
      obtain ⟨b1, b2⟩ := sum_inv_max_le ha (n / 2)
      rcases le_total ((n / 2 : ℕ) : ℝ) ((c : ℝ) / h) with hle | hle
      · have := (div_le_one ha).2 hle
        have h0 : 0 ≤ log (max 1 (h * n / (2 * c))) := log_nonneg (le_max_left _ _)
        linarith only [b1 hle, this, h0]
      · refine (b2 hle).trans (add_le_add le_rfl ?_)
        refine log_le_log (div_pos (ha.trans_le hle) ha) (le_trans ?_ (le_max_right _ _))
        refine (div_le_div_of_nonneg_right hhalf ha.le).trans (le_of_eq ?_)
        field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hEr hh).le
    linarith only [h1, h3]
  refine profile_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) φ (div_pos hcr hEr)
    (fun s _ _ => div_le_div_of_nonneg_right (le_max_left _ _) hEr.le) (fun A hA => ?_) hε hε1 T ?_ Q₁ Q₂ x
  · simp only [hφ]
    rw [← max_div_div_right hEr.le]
    exact max_le (hcutc A hA) (hcuth A hA)
  · refine le_trans (add_le_add ?_ (le_of_eq ?_)) hT
    · linarith only [hsum]
    · rw [div_div_eq_mul_div, mul_div_assoc]

/-- **Uniformly random edges of an expander.** -/
theorem twoDesignExpansionSharp : TwoDesignExpansionSharp := by
  intro n q _ G _ h ε T hq hn hh hexp hε hε1 hT Q₁ Q₂ α _ _ x
  obtain ⟨hE, hc, hφ, hcut, hS⟩ := expansion_data hn hh hexp
  refine strong_le hq hn (reW G) (reW_nonneg G) (sum_reW hE) _ hc hφ hcut hS hε hε1 T ?_ Q₁ Q₂ x
  rwa [div_div_eq_mul_div, mul_div_assoc]

/-- **All-to-all random circuits.** -/
theorem twoDesignAllToAllSharp : TwoDesignAllToAllSharp := by
  intro n q _ ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hc, hφ, hcut, hS⟩ := complete_data hn
  have hS' : 2 * log (2 * n) ≤ 2 * (1 + log n) := by
    have l2 := log_two_lt_d9
    norm_num at l2
    rw [log_mul two_ne_zero (by positivity)]
    linarith only [l2]
  refine strong_le hq hn (unifW n) (fun e => ?_) (sum_unifW hn) _ hc hφ hcut (hS.trans hS') hε hε1 T ?_ Q₁ Q₂ x
  · unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  · have e : (18 : ℝ) / (2 / n) = 9 * n := by
      rw [div_div_eq_mul_div]
      ring
    rwa [e]

/-- **Uniformly random edges of a star.** -/
theorem twoDesignStarSharp : TwoDesignStarSharp := by
  intro n q _ c ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  refine twoDesignExpansionSharp n q (starGraph c) 1 ε T hq hn one_pos (starGraph_expansion c) hε hε1 ?_ Q₁ Q₂ α x
  rwa [div_one, reE_starGraph, Nat.cast_sub (by omega), Nat.cast_one]

end StrongDesign

end
