import Misc.Designs.StrongKDesign.Rows.Statement
import Designs.Graphs.Staircase
import Misc.Designs.StrongKDesign.Graph.Rows.Expander
import Designs.Graphs.Brickwork
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.StrongKDesign.Rows.Path

/-!
# Strong `k`-designs: the rows of TEX Corollary 10 (superseded)

Proofs of the statements of `Misc/Designs/StrongKDesign/Rows/Statement.lean` from `arbWindowsK`
(`Misc/Designs/StrongKDesign/NoOS.lean`) and the main-line `k = 2` inputs and window lemmas: `k2Windows_path`,
`stair_isGSweep`, `hasWindowsL_replicate`
(`Designs/Graphs/Staircase.lean`), `k2Windows_expander` (`Misc/Designs/StrongKDesign/Graph/Rows/Expander.lean`) and
`hasWindows_brickwork_gSweep` (`Designs/Graphs/Brickwork.lean`).

## Main results

* `pathRowK : PathRowK`.
* `pathStairK : PathStairK`.
* `expanderRowK : ExpanderRowK`.
* `pathBrickK : PathBrickK`: `PathRowK` for brickwork on the path (`D = 1`, `2`-sweeps), counted in brickwork sweeps.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem pathRowK : PathRowK := by
  intro n q k g κ ε N η R M S hn hq hg hk hκ hε0 hε1 hMid hη hS hR
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  exact arbWindowsK n q k g (IsGSweep g) (pathR₂ n q) κ ε N η R M S hn hq hg hk hκ hε0 hε1 hMid
    (k2Windows_path hn hq) (fun _ hB => hB) hη (pathR₂_nonneg (by omega) hq hE0 hE1) hS hR

theorem pathStairK : PathStairK := by
  intro n q k κ ε N η R M S hn hq hk hκ hε0 hε1 hMid hη hS hR
  refine pathRowK n q k 1 κ ε N η R M S hn hq le_rfl hk hκ hε0 hε1 hMid hη ?_ hR
  rw [hasWindows_iff, hS]
  exact hasWindowsL_replicate (stair_isGSweep hn) R

theorem expanderRowK : ExpanderRowK := by
  intro n q k g h κ ε N η R M S hn hq hg hk h0 h1 hκ hε0 hε1 hMid hη hS hR
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  exact arbWindowsK n q k g (ExpanderSweep n g h) (expanderR₂ n q h) κ ε N η R M S hn hq hg hk hκ hε0 hε1
    hMid (k2Windows_expander hn hq h0 h1) (fun _ hB => hB.1) hη
    (expanderR₂_nonneg (by omega) h0.le hE0 hE1) hS hR

section Brick

open StrongDesign.GridDBrick

theorem pathBrickK : PathBrickK := by
  intro L q k κ ε N η σ s M S hL hq hk hκ hε0 hε1 hMid hη hσ hS hR
  have e : L ^ 1 = L := pow_one L
  have hT : List.ofFn S = brickwork L 1 (2 * 1 * s) σ := by rw [hS, Nat.mul_one]
  have hW : HasWindows S s (IsGSweep 2) := hasWindows_brickwork_gSweep hL hσ hT
  exact pathRowK (L ^ 1) q k 2 κ ε N η s M S (by rw [e]; exact hL) hq (by norm_num) hk hκ hε0 hε1
    (by rw [e]; exact hMid) hη hW (by rw [e]; exact hR)

end Brick

end StrongKDesign
