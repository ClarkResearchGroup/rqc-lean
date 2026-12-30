import Designs.Weak.Relative.HigherMoments.Merging.BlockGap
import Designs.Weak.Relative.HigherMoments.Merging.PathPair
import Misc.Designs.Sharpenings.Merge.Statement

/-!
# A gate between two blocks merges them with weight at least `1 - f`, `f < 1/2`: proof

`mergingBound` proves `MergingBound`. The contraction factor of a gate between two blocks is the sum of its factors
against each of the two blocks (`RegionProj.merge` in
`Designs/Weak/Relative/HigherMoments/Merging/BlockGap.lean`). These factors are at most `1 / (q² + 1)`, except for
qubits and a block of two sites, where the bound is `1/4`. Two blocks of two qubits are a path of four sites, for which
the brickwork norm gives `8/25`.
-/

open Matrix Finset

noncomputable section

namespace StrongKDesign

open Rqc StrongDesign

theorem mergeLoss_nonneg (q : ℕ) : 0 ≤ mergeLoss q := by
  unfold mergeLoss; split_ifs <;> positivity

theorem mergeLoss_le {q : ℕ} (hq : 2 ≤ q) : mergeLoss q ≤ 9 / 20 := by
  unfold mergeLoss
  split_ifs with h
  · exact le_rfl
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h3]

/-- **The merging bound**: the proof of `MergingBound`. -/
theorem mergingBound : MergingBound := by
  intro n q t α _ _ A B e hq hAB h₁ h₂ V hA hB h0
  rw [sub_sub_cancel]
  have hP := regionProj_regionOp (n := n) (q := q) t 0 α hq
  -- the bound from the two blocks separately
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (2 ≤ #A → BlockSq (regionOp (q := q) t 0 α) 1 1 (#A - 1) a) →
      (2 ≤ #B → BlockSq (regionOp (q := q) t 0 α) 1 1 (#B - 1) b) → a + b ≤ mergeLoss q →
      hsN (gateCE t 0 α e V) ≤ mergeLoss q * hsN V := fun a b ha0 hb0 ha hb hab => by
    have k := hP.merge (v := vecE V) hAB h₁ h₂ ha0 hb0 ha hb (by rw [regionOp_vecE, hA]) (by rw [regionOp_vecE, hB])
      (by rw [regionOp_vecE, h0, map_zero])
    rw [regionOp_vecE, norm_sq_vecE, norm_sq_vecE] at k
    rw [gateCE_eq_regionCE_pair]
    exact k.trans (mul_le_mul_of_nonneg_right hab (hsN_nonneg V))
  rcases hq.eq_or_lt with rfl | h3
  · have hbd := blockBounds_regionOp_qubit (n := n) t 0 α
    have half : ∀ l, 2 ≤ l → BlockSq (regionOp (n := n) (q := 2) t 0 α) 1 1 (l - 1) (1 / 4) := fun l hl =>
      (hbd.corner_half (l - 1) (by omega)).mono (by norm_num)
    have fifth : ∀ l, l ≠ 2 → 2 ≤ l → BlockSq (regionOp (n := n) (q := 2) t 0 α) 1 1 (l - 1) (1 / 5) := fun l h2 hl =>
      (hbd.corner (l - 1) (by omega)).mono (by norm_num)
    have hf : mergeLoss 2 = 9 / 20 := ite_eq_left rfl
    by_cases hA2 : #A = 2
    · by_cases hB2 : #B = 2
      · have h4 : PathGap.BrickworkBound 2 (t + 0) (#A + #B) (4 / 5 * Real.cos (Real.pi / (4 : ℕ))) := by
          rw [hA2, hB2]
          exact PathGap.Qubit.brickworkBound_two_four (t + 0)
        refine (hsN_gateCE_le_of_brickworkBound α hAB h₁ h₂ h4 hA hB h0).trans
          (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg V))
        rw [hf, Nat.cast_ofNat, Real.cos_pi_div_four, mul_pow, div_pow √2, Real.sq_sqrt zero_le_two]
        norm_num
      · exact key (1 / 4) (1 / 5) (by norm_num) (by norm_num) (half _) (fifth _ hB2) (by rw [hf]; norm_num)
    · exact key (1 / 5) (1 / 4) (by norm_num) (by norm_num) (fifth _ hA2) (half _) (by rw [hf]; norm_num)
  · have hbd := blockBounds_regionOp (n := n) (q := q) t 0 α h3
    have hc : ∀ l, 2 ≤ l → BlockSq (regionOp (n := n) (q := q) t 0 α) 1 1 (l - 1) (1 / ((q : ℝ) ^ 2 + 1)) :=
      fun l hl => hbd.corner (l - 1) (by omega)
    refine key _ _ (by positivity) (by positivity) (hc _) (hc _) (le_of_eq ?_)
    rw [mergeLoss, ite_eq_right (by omega)]
    ring

end StrongKDesign

end
