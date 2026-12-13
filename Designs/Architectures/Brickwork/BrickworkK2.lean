import StrongKDesign.Bridge2
import Architectures.Grid.GridDBrickworkProof

/-!
# Strong `k`-designs from brickwork: the case `k = 2`

## Main results

* `StrongKDesign.brickworkDepth_k2`: brickwork on the `D`-dimensional grid of the depth of `GridDBrickworkDepthMeas`
  (`Architectures/Grid/GridDBrickworkStatement.lean`) has `s_2 ≤ ε` and `m ≤ ε`, by `sErrLe_two_of_measErrLe` and
  `mErrLe_of_measErrLe` (`StrongKDesign/Bridge2.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `D`-dimensional brickwork of the depth of `GridDBrickworkDepthMeas` has `s_2 ≤ ε` and `m ≤ ε`. -/
theorem brickworkDepth_k2 (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : IsBrickOrder D σ)
    (hS : List.ofFn S = brickwork L D T σ)
    (hT : 156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T) :
    SErrLe (lawAvg (q := q) S) 2 ε ∧ MErrLe (q := q) S ε :=
  have h := gridDBrickworkDepthMeas L D q T M σ S ε hD hL hq hε hε1 hσ hS hT
  ⟨sErrLe_two_of_measErrLe h, mErrLe_of_measErrLe h⟩

end StrongKDesign
