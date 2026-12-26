import Misc.Designs.Sharpenings.InfluenceBlocksStatement
import Designs.TwoCopies.Criteria.CriteriaProof

/-!
# Independent blocks with a lower bound on the influences, better constants

`influenceBlocksSharp : InfluenceBlocksSharp`. The voter model contracts over the blocks and bounds the advantage of a
mixed pair directly (`mean_concat_notAbs_le`, `advantage_mixed_le`), without the factor `(q² + 1)/(q² - 1)` of
`influenceUpper`.
-/

open Finset

noncomputable section

namespace StrongDesign

open Coins Graphical RandomSchedule

variable {n q : ℕ}

/-- **Block contraction.** `R` independent blocks with all pair influences at least `c`. -/
theorem mean_concat_notAbs_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    (concat Bs).mean (fun S => ex q S {y} notAbs) ≤ ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R :=
  ((concat Bs).mean_mono fun _ => ex_mono q _ _ notAbs_le_inactive).trans (mean_concat_inactive_le hq hn Bs R hc hR y)

/-- Reversing a concatenation reverses the order of the blocks and each block. -/
theorem mean_concat_rev (Bs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat Bs).rev.mean f = (concat (Bs.reverse.map RandomSchedule.rev)).mean f := by
  induction Bs generalizing f with
  | nil => simp [mean_rev, mean_concat_nil]
  | cons B Bs ih =>
    rw [List.reverse_cons, List.map_append, mean_concat_append, ← ih, mean_rev, mean_concat_cons]
    simp only [List.reverse_append, List.map_cons, List.map_nil, mean_concat_cons, mean_concat_nil,
      List.append_nil, mean_rev]
    exact mean_comm _ _ _

/-- **Block contraction, reversed order.** -/
theorem mean_concat_rev_notAbs_le (hq : 2 ≤ q) (hn : 2 ≤ n) (Bs : List (RandomSchedule n)) (R : ℕ) {c : ℝ}
    (hc : 0 ≤ c) (hR : R ≤ countBlocks (fun B => ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y) Bs) (y : Fin n) :
    (concat Bs).rev.mean (fun S => ex q S {y} notAbs) ≤ ((n : ℝ) - 1) * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R := by
  classical
  rw [mean_concat_rev]
  refine mean_concat_notAbs_le hq hn _ R hc (hR.trans ?_) y
  unfold countBlocks
  rw [List.countP_map, List.countP_reverse]
  refine List.countP_mono_left fun B _ hB => ?_
  have hB' : ∀ x y, x ≠ y → c ≤ B.voterInfluence q x y := by simpa only [decide_eq_true_eq] using hB
  simp only [Function.comp_apply, decide_eq_true_eq]
  intro x z hxz
  rw [voterInfluence_rev hq]
  exact hB' z x hxz.symm

/-- Proof of `InfluenceBlocksSharp`. -/
theorem influenceBlocksSharp : InfluenceBlocksSharp := by
  intro n q _ hq hn Bs R c hc a ha hR Q₁ Q₂ α _ _ x
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hvot : ∀ B : RandomSchedule n, B.Influences c a → ∀ s t, s ≠ t → c ≤ B.voterInfluence q s t := by
    intro B hB s t hst
    rw [← B.influence_eq_voterInfluence hq ha]
    exact hB s t hst
  have hcut : ∀ B : RandomSchedule n, B.Influences c a → B.CrossesCuts c := fun B hB =>
    crossesCuts_of_voterInfluence B (hvot B hB)
  have hRv := hR.trans (countBlocks_mono hvot Bs)
  have hRc := hR.trans (countBlocks_mono hcut Bs)
  set r : ℝ := 1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2)) with hr
  set s : ℝ := 1 - c * (1 - 1 / (q : ℝ) ^ 2) with hs
  have hsq : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [hq']
  have hsq0 : 0 < 1 / (q : ℝ) ^ 2 := by positivity
  have hg : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hq']
  have hsr : s ≤ r := by
    rw [hr, hs]
    have := mul_le_mul_of_nonneg_left (show ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2) ≤ 1 - 1 / (q : ℝ) ^ 2 by
      linarith only [hg, hsq]) hc
    linarith only [this]
  have hpow : 0 ≤ s ^ R ∧ s ^ R ≤ r ^ R ∧ (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) ^ R ≤ r ^ R := by
    rcases Nat.eq_zero_or_pos R with rfl | hpos
    · simp
    · obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hpos.trans_le hR)
      have hc1 := le_one_of_crossesCuts hn (hcut B hB)
      have hs0 : 0 ≤ s := by
        rw [hs]
        nlinarith only [mul_nonneg hc hsq0.le, hc1]
      have hr1 : ((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith only [hq']
      have h1 := mul_le_mul_of_nonneg_left hr1 hc
      have h2 := mul_le_mul_of_nonneg_left (mergeRate_le q) hc
      exact ⟨pow_nonneg hs0 R, pow_le_pow_left₀ hs0 hsr R,
        pow_le_pow_left₀ (by linarith only [h1, hc1]) (by linarith only [h2, hr]) R⟩
  have hr0 : 0 ≤ r ^ R := hpow.1.trans hpow.2.1
  have hmix : Q₁.forward ≠ Q₂.forward →
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ (n : ℝ) ^ 2 * s ^ R := by
    intro hQ
    have hy : ∀ y : Fin n, (((RandomSchedule.concat Bs).orient Q₂).mean fun S => Coins.ex q S {y} Coins.notAbs) ≤
        ((n : ℝ) - 1) * s ^ R := by
      intro y
      have hf := mean_concat_notAbs_le hq hn Bs R hc hRv y
      have hb := mean_concat_rev_notAbs_le hq hn Bs R hc hRv y
      cases Q₂
      · exact hb
      · exact hf
      · exact hf
      · exact hb
    refine ((RandomSchedule.concat Bs).advantage_mixed_le hq hn Q₁ Q₂ hQ x).trans ?_
    refine (Finset.sum_le_sum fun y _ => hy y).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ n by linarith only [hn']) hpow.1]
  refine ⟨?_, hmix⟩
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (connectivityTheorem n q hq hn Bs R c hc hRc Q₁ Q₂ hQ α x).trans ?_
    refine (mul_le_mul_of_nonneg_left hpow.2.2 (by linarith only [hn'])).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn']) hr0
  · exact (hmix hQ).trans (mul_le_mul_of_nonneg_left hpow.2.1 (by positivity))

end StrongDesign

end
