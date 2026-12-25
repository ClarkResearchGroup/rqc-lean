import ApproxDesign.TwoQuery
import BlockEquilibration.Quantum.BrickworkCircuit
import BlockEquilibration.Quantum.BrickworkLower
import StrongDesign.GridDBrickworkProof

/-!
# Random circuits as approximate 2-designs: proofs

Proofs of the statements of `CircuitStatement.lean`, except the lower bounds for strong designs, which are in
`LowerBounds.lean`. `TwoQuery.lean` translates the operational definitions into those
of `StrongDesign` and `BlockEquilibration`, and the theorems of these two projects are then applied.

* Relative error: `relativeWindows`, `relativeWindowsBound`, `relativeBrickwork`, `relativeBrickworkLower`.
* Strong designs, upper bounds: `strongWindows`, `strongWall`, `strongGridBrickwork`, `strongHypercube`,
  `strongRandomEdges`.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

/-! ## Relative error -/

theorem relativeWindows : RelativeWindows := fun _ _ _ _ S ε hn hq hε hε1 hW hR =>
  (isRelativeDesign_circuitLaw_iff S ε).2 (relErr_of_windows hn hq hε hε1 hW hR)

theorem relativeWindowsBound : RelativeWindowsBound := by
  intro n q L K S hn hq hK hW hδ x hx o
  have h := (prob_between_iff_momentBetween S _ _).2 (BlockEquilibration.circuitTheorem n q (gateList S) K hn hq hK
    (hasDisjointWindows_of_hasWindows hn hW) hδ) x hx o
  have h1 : 0 < 1 - BlockEquilibration.delta n q K := sub_pos.2 hδ
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rwa [one_div, inv_mul_eq_div, le_div_iff₀ h1, mul_comm] at h2

theorem relativeBrickwork : RelativeBrickwork := by
  intro n q L P K S ε hn hq hK hKP hε hS hδ
  rw [isRelativeDesign_circuitLaw_iff_momentBetween, hS]
  exact BlockEquilibration.brickworkDesign n q P K ε hn hq hK hKP hε hδ

theorem relativeBrickworkLower : RelativeBrickworkLower := by
  intro n q L T S ε hn hn4 hq hT hε hS h
  rw [isRelativeDesign_circuitLaw_iff_momentBetween, hS] at h
  exact BlockEquilibration.brickworkDepthLower n q T ε hn hn4 hq hT hε h

/-! ## Strong designs: upper bounds -/

theorem strongWindows : StrongWindows := by
  intro n q L R S ε hn hq hε hε1 hW hR hR'
  have : NeZero q := ⟨by omega⟩
  exact (isStrongDesign_circuitLaw_iff S ε).2 (strongDesignUniversalMeas n q L R S ε hn hq hε hε1 hW hR hR')

theorem strongWall : StrongWall := by
  intro n q L R S W B ε hn hq hε hε1 hB hS hR
  have : NeZero q := ⟨by omega⟩
  exact (isStrongDesign_circuitLaw_iff S ε).2 (strongDesignWallMeas n q L R S W B ε hn hq hε hε1 hB hS hR)

theorem strongGridBrickwork : StrongGridBrickwork := by
  intro ℓ D q T L σ S ε hD hℓ hq hε hε1 hσ hS hT
  have : NeZero q := ⟨by omega⟩
  exact (isStrongDesign_circuitLaw_iff S ε).2
    (gridDBrickworkDepthMeas ℓ D q T L σ S ε hD hℓ hq hε hε1 hσ hS hT)

theorem strongHypercube : StrongHypercube := by
  intro d q L R S ε hd hq hε hε1 hW hR hR'
  have : NeZero q := ⟨by omega⟩
  exact (isStrongDesign_circuitLaw_iff S ε).2 (strongDesignHypercubeMeas d q L R S ε hd hq hε hε1 hW hR hR')

theorem strongRandomEdges : StrongRandomEdges := by
  classical
  intro n q w c ε hq hn hw hw1 hc hcut hε hε1 T hT hT'
  have : NeZero q := ⟨by omega⟩
  have := isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
  refine (strongIffTV _ _ _ _).2 fun x => ?_
  have h := strongDesignRandomEdgeMeas n q w c ε hq hn hw hw1 hc hcut hε hε1 T hT hT' (x.query 0) (x.query 1)
    _ _ _ x.toComb
  simp only [annMeasErr, ← integral_randomEdgeLaw hw T (continuous_combProb _ _ x.toComb _), ← x.prob_eq_comb] at h
  exact h

end ApproxDesign
