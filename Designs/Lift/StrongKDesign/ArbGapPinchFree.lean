import StrongKDesign.ArbGapPinchStatement
import StrongKDesign.MiddleArbPinch
import StrongKDesign.NoOS
import StrongKDesign.Middle.PathGapPos

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap, pinched levels

Proofs of the statements of `StrongKDesign/ArbGapPinchStatement.lean`: `arbBlocksK`, `arbWindowsK` (`StrongKDesign/NoOS.lean`)
with the middle theorem supplied by `middleGSweep_pathGapP` (`StrongKDesign/MiddleArbPinch.lean`), whose count is
`NarbP` and whose seed accuracy is `etaArbP`.

## Main results

* `middleGSweepGapP : MiddleGSweepGapP`;
* `arbBlocksKGapP : ArbBlocksKGapP`;
* `arbWindowsKGapP : ArbWindowsKGapP`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **`MiddleGSweepGapP`** (`StrongKDesign/ArbGapPinchStatement.lean`): `middleGSweep_pathGapP`. -/
theorem middleGSweepGapP : MiddleGSweepGapP := fun _ _ _ _ hq hk =>
  middleGSweep_pathGapP (pathGap_pos hq hk)

/-- **`ArbBlocksKGapP`** (`StrongKDesign/ArbGapPinchStatement.lean`): `arbBlocksK` at `κ = 136` with
`middleGSweep_pathGapP`. -/
theorem arbBlocksKGapP : ArbBlocksKGapP := by
  intro n q k g ε B X Y M S hn hq hg hk hε0 hε1 hL hM hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact arbBlocksK n q k g 136 ε (NarbP n q k g (pathGap q k)) (etaArbP n q k) B X Y M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_pathGapP hgap) hL hM hS

/-- **`ArbWindowsKGapP`** (`StrongKDesign/ArbGapPinchStatement.lean`): `arbWindowsK` at `κ = 136` with
`middleGSweep_pathGapP`, the minimum evaluated by `kEpsL_136_arbP`. -/
theorem arbWindowsKGapP : ArbWindowsKGapP := by
  intro n q k g P R₂ ε R M S hn hq hg hk hε0 hε1 hK2 hP hR2 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have e := kEpsL_136_arbP hq hn hk hε0 hε1
  refine arbWindowsK n q k g P R₂ 136 ε (NarbP n q k g (pathGap q k)) (etaArbP n q k) R M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_pathGapP hgap) hK2 hP (etaArbP_kTheta_pos hn hq hk hε0) (by rwa [e]) hS ?_
  rwa [e]

end StrongKDesign

end
