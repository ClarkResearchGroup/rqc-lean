import BlockEquilibration.RandomEdge.Depth
import Misc.BlockEquilibration.RandomEdgeStatement

/-!
# Theorem R: qubit depth form

Proves `theoremRQubit : TheoremRQubit` (`Misc/BlockEquilibration/RandomEdgeStatement.lean`) from `theoremRDepth`
(`BlockEquilibration/RandomEdge/Depth.lean`): the case `q = 2`, where `A_2 (q+1) 1.72 ≤ 17.2` after `2^{−n} ≤ 1/4`.

## Main results

* `theoremRQubit : TheoremRQubit`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

theorem theoremRQubit : TheoremRQubit := by
  intro n w cG ε hn hw hcG hε hε1 T hT σ τ hστ
  refine theoremRDepth n 2 w cG ε hn (by norm_num) hw hcG hε hε1 T ?_ σ τ hστ
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : pPrime 2 = 1 / 9 := by unfold pPrime; norm_num
  have hA : constA n 2 = 8 / 3 * (1 + (2⁻¹ : ℝ) ^ n) := by unfold constA; ring
  have h2n : (2⁻¹ : ℝ) ^ n ≤ 1 / 4 := by
    calc (2⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 4 := by norm_num
  have hcoef : 2 / (pPrime 2 * cG) = 18 / cG := by rw [hp]; field_simp; norm_num
  rw [hcoef, hA]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
    (by positivity)) hT
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (2⁻¹ : ℝ) ^ n := by positivity
  nlinarith [mul_pos hε (by linarith : (0:ℝ) < n)]

end BlockEquilibration
