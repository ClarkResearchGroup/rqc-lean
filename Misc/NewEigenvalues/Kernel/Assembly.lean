import Misc.NewEigenvalues.Kernel.Proof
import Misc.NewEigenvalues.Kernel.Spectral
import Misc.NewEigenvalues.PositiveOp.Proof
import Misc.NewEigenvalues.RectBounds.Proof

/-!
# The `[k⁴, k⁴]` kernel: assembled theorems

`Kernel/Proof.lean` proves the operator statements of `Kernel/Statement.lean` from `GapBounds`,
`MinMaxRatio`, `Uniqueness`, `LkGt` and `UpperTrivial`; this file discharges those hypotheses with
`Kernel/Spectral.lean`, `PositiveOp/Proof.lean` and `RectBounds/Proof.lean`.

## Main results

`kcPositive`, `kcOneGe`, `kcOneLe`, `hypHUnique`, `theoremL`, `theoremLProduct`, `theoremUa`.
-/

namespace NewEigenvalues

theorem kcPositive : KcPositive := kcPositive_of gapBounds
theorem kcOneGe : KcOneGe := kcOneGe_of gapBounds
theorem kcOneLe : KcOneLe := kcOneLe_of gapBounds upperTrivial
theorem hypHUnique : HypHUnique := hypHUnique_of gapBounds uniqueness.{0}
theorem theoremL : TheoremL := theoremL_of gapBounds minMaxRatio.{0}
theorem theoremLProduct : TheoremLProduct := theoremLProduct_of gapBounds minMaxRatio.{0} lkGt
theorem theoremUa : TheoremUa := theoremUa_of gapBounds minMaxRatio.{0} upperTrivial

end NewEigenvalues
