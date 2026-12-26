import Designs.Strong.Additive.HigherMoments.Criteria.Design
import Designs.Strong.Additive.HigherMoments.Criteria.Statement
import Designs.Strong.Additive.HigherMoments.Criteria.Middle
import Designs.KCopies.TwoHalves.Layout
import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.ArbGapPinchStatement
import Misc.Designs.StrongKDesign.ArbStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.MiddleArbPinchConst

/-!
# Theorem 9 in terms of the path gap, with the count `NarbP`: proofs

The part of `Designs/Strong/Additive/HigherMoments/Criteria/Design.lean` that the main line does not use: `arbBlocksK`
and `arbWindowsK` (`Misc/Designs/StrongKDesign/NoOS.lean`) with the middle theorem `middleGSweep_explicitP` at
`Δ = pathGap q k`. The main-line theorem for fixed circuits is `windowsKDesign`.

## Main results

* `arbBlocksKGapP : ArbBlocksKGapP`;
* `arbWindowsKGapP : ArbWindowsKGapP`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **`ArbBlocksKGapP`** (`Misc/Designs/StrongKDesign/ArbGapPinchStatement.lean`): `arbBlocksK` at `κ = 136`
with `middleGSweep_explicitP`. -/
theorem arbBlocksKGapP : ArbBlocksKGapP := by
  intro n q k g ε B X Y M S hn hq hg hk hε0 hε1 hL hM hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact arbBlocksK n q k g 136 ε (NarbP n q k g (pathGap q k)) (etaArbP n q k) B X Y M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_explicitP (by omega) hgap (pathGapGe_pathGap q k)) hL hM hS

/-- **`ArbWindowsKGapP`** (`Misc/Designs/StrongKDesign/ArbGapPinchStatement.lean`): `arbWindowsK` at `κ = 136`
with `middleGSweep_explicitP`, the minimum evaluated by `kEpsL_136_arbP`. -/
theorem arbWindowsKGapP : ArbWindowsKGapP := by
  intro n q k g P R₂ ε R M S hn hq hg hk hε0 hε1 hK2 hP hR2 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have e := kEpsL_136_arbP hq hn hk hε0 hε1
  refine arbWindowsK n q k g P R₂ 136 ε (NarbP n q k g (pathGap q k)) (etaArbP n q k) R M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_explicitP (by omega) hgap (pathGapGe_pathGap q k)) hK2 hP (etaArbP_kTheta_pos hn hq hk hε0)
    (by rwa [e]) hS ?_
  rwa [e]

end StrongKDesign

end
