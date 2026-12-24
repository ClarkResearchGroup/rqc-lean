import Mathlib.Basic.Real.Basic

/-!
# The accuracy ladder of the strong `k`-design interval induction: constants

This file imports only Mathlib and is part of the audit surface. It holds the constants of the accuracy ladder that the
interval induction for random gates uses (`sErrLe_iidLawW_of_blocks`, `StrongKDesign/RandomEdge/Exp/IntervalW.lean`).

The accuracy ladder `ε_{r−1} = ε_r² / κ` (`κ ≥ 136`) starting from `ε_k = ε` has the closed form
`ε_r = κ (ε/κ)^(2^(k−r))` (`ladder_eq`, `StrongKDesign/LadderLemmas.lean`). The strong 2-design blocks need
`s_2 ≤ ε_2 = κ (ε/κ)^(2^(k−2))` (`kEpsTwo`); the middle target is `θ = ε_3 / 2 = κ (ε/κ)^(2^(k−3)) / 2` (`kTheta`).

## Main definitions

* `kEpsTwo κ ε k = κ (ε/κ)^(2^(k−2))`, `kTheta κ ε k = κ (ε/κ)^(2^(k−3)) / 2`.
-/

noncomputable section

namespace StrongKDesign

/-- The accuracy of the `L` blocks for the strong 2-error: `ε_2 = κ (ε/κ)^(2^(k−2))`. -/
def kEpsTwo (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 2)

/-- The middle target: `θ = ε_3 / 2 = κ (ε/κ)^(2^(k−3)) / 2`. -/
def kTheta (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 3) / 2

end StrongKDesign
