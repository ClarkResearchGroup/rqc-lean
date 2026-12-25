import Designs.TwoCopies.SupportCoupling.Criterion
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.Interface
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer

/-!
# Random perfect matchings: two queries in opposite directions

`matchingOppositeDirection`: against `T ≥ 1` layers of random perfect matchings on `n` sites, every experiment with one
forward and one backward query has advantage at most `2 (n - 1)² ρ^T`, `ρ = matchingRate q`.

This is the support-coupling criterion (`RandomSchedule.advantage_opposite_le_siteGap`) with the contraction of the
inverse size of the support (`matchAvg_suppEx_le`). If the support from one site has size `w'` and the one from all
sites has size `w ≥ w'`, then `w - w' ≤ n (n - 1) (1/w' - 1/w)`, and at time zero `1/w' - 1/w = 1 - 1/n`.
-/

open Finset

noncomputable section

namespace StrongDesign

open StrongKDesign

variable {n q : ℕ}

theorem sub_le_inv_sub {w' w n : ℕ} (h1 : 1 ≤ w') (h : w' ≤ w) (hn : w ≤ n) :
    (w : ℝ) - w' ≤ n * ((n : ℝ) - 1) * (1 / (w' : ℝ) - 1 / (w : ℝ)) := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  have h1' : (1 : ℝ) ≤ w' := by exact_mod_cast h1
  have hlt' : (w' : ℝ) + 1 ≤ w := by exact_mod_cast hlt
  have hn' : (w : ℝ) ≤ n := by exact_mod_cast hn
  have hw' : (0 : ℝ) < w' := by linarith only [h1']
  have hw : (0 : ℝ) < w := by linarith only [h1', hlt']
  have e : 1 / (w' : ℝ) - 1 / (w : ℝ) = (w - w') / (w * w') := by
    field_simp
  rw [e, mul_div_assoc', le_div_iff₀ (mul_pos hw hw'), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hlt'])
  exact mul_le_mul hn' (by linarith only [hlt', hn']) hw'.le (by linarith only [hw, hn'])

/-- The mean difference of the sizes of the supports from all sites and from one site. -/
theorem matchAvg_siteGap_le (hq : 2 ≤ q) (hn : Even n) (hn1 : 1 ≤ n) (T : ℕ) (u : Fin n) :
    matchAvg n T (fun l => siteGap q l u) ≤ ((n : ℝ) - 1) ^ 2 * matchingRate q ^ T := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : ∀ l : List (Edge n), siteGap q l u ≤
      n * ((n : ℝ) - 1) * suppEx q l fun φ => 1 / ((φ {u}).card : ℝ) - 1 / ((φ univ).card : ℝ) := by
    intro l
    rw [← suppEx_const_mul]
    refine suppEx_mono_nested hq1 l fun φ hmono hne => ?_
    refine sub_le_inv_sub (card_pos.2 (hne _ (singleton_nonempty u))) (card_le_card (hmono (subset_univ _))) ?_
    simpa using card_le_univ (φ univ)
  refine (matchAvg_mono (G := fun l => n * ((n : ℝ) - 1) *
    suppEx q l fun φ => 1 / ((φ {u}).card : ℝ) - 1 / ((φ univ).card : ℝ)) fun σ => h1 (matchSched σ)).trans ?_
  rw [matchAvg_const_mul]
  refine (mul_le_mul_of_nonneg_left (matchAvg_suppEx_le hq hn T (singleton_nonempty u) (subset_univ _))
    (mul_nonneg (by linarith only [hn0]) (by linarith only [hn0]))).trans_eq ?_
  rw [card_singleton, card_univ, Fintype.card_fin]
  have : (n : ℝ) ≠ 0 := by linarith only [hn0]
  push_cast
  field_simp

/-- For even `n` one layer touches every site. -/
theorem mean_untouched_matchingSchedule (hn : Even n) {T : ℕ} (hT : 1 ≤ T) :
    (matchingSchedule n T).mean untouchedInd = 0 := by
  refine sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  unfold untouchedInd
  refine ite_eq_left fun x => ?_
  obtain ⟨e, he, h⟩ := exists_mem_matchLayer hn (σ ⟨0, hT⟩) x
  have hmem : e ∈ matchSched σ :=
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  exact ⟨i, by change ((matchSched σ).get i).1.1 = x ∨ ((matchSched σ).get i).1.2 = x; rw [hi]; exact h⟩

/-- One forward and one backward query against random perfect matchings. -/
theorem matchingOppositeDirection : MatchingOppositeDirection := by
  intro n q _ T hq hn hn10 hT Q₁ Q₂ hQ α _ _ x
  have h := (matchingSchedule n T).advantage_opposite_le_siteGap hq (by omega) hQ
    (fun u => matchAvg_siteGap_le hq hn (by omega) T u)
    (fun u => (matchAvg_reverse fun l => siteGap q l u).trans_le (matchAvg_siteGap_le hq hn (by omega) T u)) x
  rw [mean_untouched_matchingSchedule hn hT, add_zero, ← mul_assoc] at h
  exact h

end StrongDesign

end
