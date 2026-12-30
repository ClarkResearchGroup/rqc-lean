import Misc.Designs.Sharpenings.AnticoncentrationGeneral.LayoutCircuit
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.MinCutChain
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.MinCutCircuit
import Misc.Designs.Sharpenings.AnticoncentrationGeneral.Words

/-!
# Anticoncentration gives a weak 2-design with relative error: the theorems

The three theorems of `Statement.lean`, from the theorems for the label chain (`Words.lean`, `MinCutChain.lean`) and the
passage to circuits (`LayoutCircuit.lean`, `MinCutCircuit.lean`).
-/

namespace BlockEquilibration.Collision

/-- **Anticoncentration and the relative error, any fixed layouts.** -/
theorem anticoncentrationRelativeLayouts : ApproxDesign.AnticoncentrationRelativeLayouts :=
  anticoncentrationRelativeLayouts_of collisionRelativeWords

/-- **Anticoncentration and the relative error, a fixed sequence of layers.** -/
theorem anticoncentrationRelativeLayers : ApproxDesign.AnticoncentrationRelativeLayers :=
  anticoncentrationRelativeLayers_of anticoncentrationRelativeLayouts

/-- **Anticoncentration and the relative error, random edges of a graph with minimum cut `c`.** -/
theorem anticoncentrationRelativeMinCut : ApproxDesign.AnticoncentrationRelativeMinCut :=
  anticoncentrationRelativeMinCut_of collisionRelativeMinCut

end BlockEquilibration.Collision
