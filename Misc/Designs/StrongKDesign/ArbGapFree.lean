import Misc.Designs.StrongKDesign.ArbGapStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.Rows.Proof
import Misc.Designs.StrongKDesign.MiddleArbFree
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.ArbStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.StrongKDesign.Rows.Statement
import Misc.Designs.StrongKDesign.LadderLemmas

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap

Proofs of the statements of `Misc/Designs/StrongKDesign/ArbGapStatement.lean`. Each is the corresponding statement of
`Misc/Designs/StrongKDesign/ArbStatement.lean` or `Misc/Designs/StrongKDesign/Rows/Statement.lean` (`ArbBlocksK`,
`ArbWindowsK`, `PathRowK`, `ExpanderRowK`, `PathStairK`, `PathBrickK`) at `κ = 136`, with the middle theorem supplied by
`middleGSweep_pathGap` (`Misc/Designs/StrongKDesign/MiddleArbFree.lean`), the positivity `0 < etaArb n q k θ` by
`etaArb_pos`, and the block accuracy `kEpsL 136 ε k (etaArb n q k)` evaluated to `etaArb n q k θ` by `kEpsL_136_arb`.

## Main results

* `arbBlocksKGap : ArbBlocksKGap`;
* `arbWindowsKGap : ArbWindowsKGap`;
* `pathRowKGap : PathRowKGap`;
* `expanderRowKGap : ExpanderRowKGap`;
* `pathStairKGap : PathStairKGap`;
* `pathBrickKGap : PathBrickKGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `0 < etaArb n q k θ` at the middle target `θ = kTheta 136 ε k`. -/
theorem etaArb_kTheta_pos {n q k : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) :
    0 < etaArb n q k (kTheta 136 ε k) :=
  etaArb_pos hq (by omega) hn (kTheta_pos (by norm_num) hε0 k)

/-- **`ArbBlocksKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `arbBlocksK` at `κ = 136` with
`middleGSweep_pathGap`. -/
theorem arbBlocksKGap : ArbBlocksKGap := by
  intro n q k g ε B X Y M S hn hq hg hk hε0 hε1 hL hM hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact arbBlocksK n q k g 136 ε (Narb n q k g (pathGap q k)) (etaArb n q k) B X Y M S hn hq hg hk le_rfl hε0 hε1
    (middleGSweep_pathGap hgap) hL hM hS

/-- **`ArbWindowsKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `arbWindowsK` at `κ = 136` with
`middleGSweep_pathGap`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem arbWindowsKGap : ArbWindowsKGap := by
  intro n q k g P R₂ ε R M S hn hq hg hk hε0 hε1 hK2 hP hR2 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have e := kEpsL_136_arb hq hn hk hε0 hε1
  refine arbWindowsK n q k g P R₂ 136 ε (Narb n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_pathGap hgap) hK2 hP (etaArb_kTheta_pos hn hq hk hε0) (by rwa [e]) hS ?_
  rwa [e]

/-- **`PathRowKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `pathRowK` at `κ = 136` with
`middleGSweep_pathGap`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathRowKGap : PathRowKGap := by
  intro n q k g ε R M S hn hq hg hk hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathRowK n q k g 136 ε (Narb n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk le_rfl hε0 hε1
    (middleGSweep_pathGap hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`ExpanderRowKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `expanderRowK` at `κ = 136` with
`middleGSweep_pathGap`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem expanderRowKGap : ExpanderRowKGap := by
  intro n q k g h ε R M S hn hq hg hk h0 h1 hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine expanderRowK n q k g h 136 ε (Narb n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk h0 h1 le_rfl
    hε0 hε1 (middleGSweep_pathGap hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`PathStairKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `pathStairK` at `κ = 136` with
`middleGSweep_pathGap` (`g = 1`), the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathStairKGap : PathStairKGap := by
  intro n q k ε R M S hn hq hk hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathStairK n q k 136 ε (Narb n q k 1 (pathGap q k)) (etaArb n q k) R M S hn hq hk le_rfl hε0 hε1
    (middleGSweep_pathGap hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`PathBrickKGap`** (`Misc/Designs/StrongKDesign/ArbGapStatement.lean`): `pathBrickK` at `κ = 136` with
`middleGSweep_pathGap` (`g = 2`), the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathBrickKGap : PathBrickKGap := by
  intro L q k ε σ s M S hL hq hk hε0 hε1 hσ hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathBrickK L q k 136 ε (Narb L q k 2 (pathGap q k)) (etaArb L q k) σ s M S hL hq hk le_rfl hε0 hε1
    (middleGSweep_pathGap hgap) (etaArb_kTheta_pos hL hq hk hε0) hσ hS ?_
  rwa [kEpsL_136_arb hq hL hk hε0 hε1]

end StrongKDesign

end
