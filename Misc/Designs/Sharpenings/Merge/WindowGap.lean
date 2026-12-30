import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import Misc.Designs.Sharpenings.Merge.Recursion
import Misc.Designs.Sharpenings.Merge.WindowGapStatement

/-!
# The spectral gap of every circuit that connects all sites, for large local dimension: proof

Proofs of `WindowGapLargeQ` and `WindowProductGapLargeQ`. The argument is that of `windowProductGap`
(`Designs/Weak/Relative/HigherMoments/Merging/WindowGap.lean`), which works for every recursion with a potential
(`PotRec`). Only the potential is different. By the merging bound the weight of a failed merge is `f = mergeLoss q` for
all block sizes, `f < 1/2`. The potential is `z^m` for a partition with `m` blocks. A gate between two blocks lowers `m`
by one with the weight `1 - f`, and otherwise raises it by at most one. So the mean of the potential changes by the
factor `(1 - f)/z + f z`. The best choice is `z = √((1 - f)/f)`, which gives `2 √(f (1 - f))`.

## Main results

* `MergeRecC.potRec`: the recursion with a constant weight `1 - f ≥ 1/2` has the potential `z^m`.
* `gapFactor_le_three_div`, `gapFactor_le_four_fifths`: `gapFactor q ≤ 3/q`, and `gapFactor q ≤ 4/5` for `q ≥ 3`.
* **`windowProductGapLargeQ : WindowProductGapLargeQ`**, **`windowGapLargeQ : WindowGapLargeQ`**.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The potential for a constant weight.** If a gate between two blocks merges them with the weight `1 - f`,
`0 < f ≤ 1/2`, then `z ^ (number of blocks)` with `z = √((1 - f)/f)` is a potential with the factor `√(4 f (1 - f))`. -/
theorem MergeRecC.potRec {n : ℕ} {f : ℝ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRecC (1 - f) K)
    (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) :
    PotRec (√(4 * f * (1 - f))) (fun P => √((1 - f) / f) ^ nBlocks P) K := by
  have hc : 0 ≤ 1 - f := by linarith only [hf1]
  have hz1 : 1 ≤ √((1 - f) / f) := by
    rw [Real.one_le_sqrt, one_le_div hf0]
    linarith only [hf1]
  have hz2 : f * √((1 - f) / f) ^ 2 = 1 - f := by
    rw [Real.sq_sqrt (div_nonneg hc hf0.le), mul_div_assoc', div_eq_iff hf0.ne']
    ring
  have hlz : √(4 * f * (1 - f)) * √((1 - f) / f) = 2 * (1 - f) := by
    have e : 4 * f * (1 - f) * ((1 - f) / f) = (2 * (1 - f)) ^ 2 := by
      rw [mul_div_assoc', div_eq_iff hf0.ne']
      ring
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hf0.le) hc), e,
      Real.sqrt_sq (mul_nonneg (by norm_num) hc)]
  generalize √((1 - f) / f) = z at hz1 hz2 hlz ⊢
  generalize √(4 * f * (1 - f)) = lam at hlz ⊢
  exact {
    perm := hK.perm
    pot_perm := fun P P' h => by
      have e : nBlocks P = nBlocks P' := h.countP_eq _
      show z ^ nBlocks P = z ^ nBlocks P'
      rw [e]
    one_le_pot := fun P => one_le_pow₀ hz1
    inside := hK.inside
    merge := fun l e A B R hP h₁ h₂ => by
      refine ⟨1 - f, hc, by linarith only [hf0], hK.merge l e A B R hP h₁ h₂, ?_⟩
      show (1 - f) * z ^ nBlocks ((A ∪ B) :: R) + (1 - (1 - f)) * z ^ nBlocks (keepGateP e A B R) ≤
        lam * z ^ nBlocks (A :: B :: R)
      have hk := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (nBlocks_keepGateP_le (R := R) h₁ h₂)) hf0.le
      rw [← nBlocks_merge (R := R) h₁ h₂] at hk ⊢
      generalize nBlocks ((A ∪ B) :: R) = s at hk ⊢
      rw [sub_sub_cancel]
      calc (1 - f) * z ^ s + f * z ^ nBlocks (keepGateP e A B R)
          ≤ (1 - f) * z ^ s + f * z ^ (s + 1 + 1) := by linarith only [hk]
        _ = z ^ s * (1 - f) + z ^ s * (f * z ^ 2) := by ring
        _ = z ^ s * (lam * z) := by
          rw [hz2, hlz]
          ring
        _ = lam * z ^ (s + 1) := by ring }

/-! ## The factor -/

theorem mergeLoss_pos (q : ℕ) : 0 < mergeLoss q := by
  unfold mergeLoss
  split_ifs <;> positivity

theorem gapFactor_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gapFactor q := by
  have h := mergeLoss_le hq
  exact Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) (mergeLoss_pos q)) (by linarith only [h]))

theorem gapFactor_le_one (q : ℕ) : gapFactor q ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  linarith only [sq_nonneg (1 - 2 * mergeLoss q)]

/-- For `q ≥ 3` the factor is at most `4/5`, so it is better than `28/29`. -/
theorem gapFactor_le_four_fifths {q : ℕ} (hq : 3 ≤ q) : gapFactor q ≤ 4 / 5 := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hf : mergeLoss q ≤ 1 / 5 := by
    rw [mergeLoss, ite_eq_right (by omega), div_le_iff₀ (by positivity)]
    nlinarith only [h3]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h := mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 (hf.trans (by norm_num : (1 : ℝ) / 5 ≤ 4 / 5)))
  linarith only [h]

/-- The factor is at most `3/q`, so it tends to `0` for large `q`. -/
theorem gapFactor_le_three_div {q : ℕ} (hq : 2 ≤ q) : gapFactor q ≤ 3 / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rcases hq.eq_or_lt with rfl | h3
  · rw [show mergeLoss 2 = 9 / 20 from ite_eq_left rfl]
    norm_num
  · have h1 : 4 * mergeLoss q ≤ (3 / q) ^ 2 := by
      rw [mergeLoss, ite_eq_right (by omega), div_pow, mul_div_assoc',
        div_le_div_iff₀ (by positivity) (pow_pos hq0 2)]
      linarith only [sq_nonneg (q : ℝ)]
    linarith only [h1, sq_nonneg (mergeLoss q)]

/-! ## The theorems -/

/-- **The gap of a product of different windows, with a factor that depends on `q`**: the proof of
`WindowProductGapLargeQ`. -/
theorem windowProductGapLargeQ : WindowProductGapLargeQ := fun q n k _ _ _ hq hn hS R _ _ X =>
  sqNorm_moment_sub_le_of_potRec (gapFactor_pos hq) (gapFactor_le_one q) hn
    (fun Y => (mergeRecursionBound n q k R Y hq).potRec (mergeLoss_pos q)
      ((mergeLoss_le hq).trans (by norm_num))) hS X

/-- **The spectral gap of every circuit that connects all sites, with a factor that depends on `q`**: the proof of
`WindowGapLargeQ`. -/
theorem windowGapLargeQ : WindowGapLargeQ := by
  intro q n k L S hq hn hS R _ _ X
  have h := windowProductGapLargeQ q n k L 1 S hq hn (hasWindows_one hS) R X
  rwa [pow_one] at h

end StrongKDesign

end
