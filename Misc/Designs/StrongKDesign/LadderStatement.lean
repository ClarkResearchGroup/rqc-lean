import Mathlib.Basic.Real.Basic

/-!
# The accuracy ladder of the strong `k`-design interval induction: constants

The accuracy ladder `ε_{r−1} = ε_r² / κ` (`κ ≥ 136`) starting from `ε_k = ε` has the closed form
`ε_r = κ (ε/κ)^(2^(k−r))` (`ladder_eq`, `Misc/Designs/StrongKDesign/LadderLemmas.lean`).

The strong 2-design blocks need `s_2 ≤ ε_2` (`kEpsTwo`) and `m ≤ η θ`, the target of the middle theorem at `θ = kTheta`,
so their accuracy is `ε_L = min(ε_2, η θ)`.

## Main definitions

* `kEpsTwo κ ε k = κ (ε/κ)^(2^(k−2))`, `kTheta κ ε k = κ (ε/κ)^(2^(k−3)) / 2`;
* `kEpsL κ ε k η = min(kEpsTwo, η kTheta)`.
-/

noncomputable section

namespace StrongKDesign

section

/-- The accuracy of the `L` blocks for the strong 2-error: `ε_2 = κ (ε/κ)^(2^(k−2))`. -/
def kEpsTwo (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 2)

/-- The middle target: `θ = ε_3 / 2 = κ (ε/κ)^(2^(k−3)) / 2`. -/
def kTheta (κ ε : ℝ) (k : ℕ) : ℝ := κ * (ε / κ) ^ 2 ^ (k - 3) / 2

end

/-- The accuracy of the `L` blocks: `ε_L = min(ε_2, η θ)`. -/
def kEpsL (κ ε : ℝ) (k : ℕ) (η : ℝ → ℝ) : ℝ := min (kEpsTwo κ ε k) (η (kTheta κ ε k))

end StrongKDesign
