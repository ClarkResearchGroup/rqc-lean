import RqcLean.Haar.DiagMoments
import EntropyRates.Covariance.Defs

/-!
# Rate note §7: the numerical bound on `c_b` (`lem:diag4`)

Lemma diag4 itself (`E ξ⁴ ≤ c_b h₄ P₂²` for `ξ = Σ K_i C̃_ii`), the value `h₄ = E C̃₁₁⁴` (`m4diag_eq`) and its size
(`h4_bounds`) are in `RqcLean/Haar/DiagMoments.lean` (`Rqc.DiagMoments.diag4`, `m4diag_eq`, `h4_bounds`, with the
constants `fourthMomentConst` and `h4`). This file keeps the numerical bound of the rate note: `0 ≤ c_b ≤ 3.4781` for `d ≥ 16`.
-/

open Rqc.DiagMoments (fourthMomentConst)
open MeasureTheory Rqc

noncomputable section

namespace Covariance

variable {d : ℕ} {c : Fin d → ℝ}

/-- `0 ≤ c_b ≤ 3.4781` for `d ≥ 16` (`c_b` is decreasing, `c_b(16) = 633/182 = 3.47802…`).
Paper slip: the note states `c_b ≤ 3.478`, which fails at `d = 16` by `2·10⁻⁵`; its only use,
`√2 · 9 c_b · 3.387 ≤ 150`, still holds (`149.94`). -/
theorem cb_le (d : ℝ) (hd : 16 ≤ d) : 0 ≤ fourthMomentConst d ∧ fourthMomentConst d ≤ 3.4781 := by
  have hd2 : (0:ℝ) < d - 2 := by linarith
  have hd3 : (0:ℝ) < d - 3 := by linarith
  have hden : (0:ℝ) < (d - 2) * (d - 3) := mul_pos hd2 hd3
  unfold fourthMomentConst
  constructor
  · apply div_nonneg
    · nlinarith [sq_nonneg (d - 3/2)]
    · linarith
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (d - 16), hd]

end Covariance
