import Architectures.Brickwork.BrickworkRelDesign
import StrongKDesign.Operational.Relative
import Misc.Designs.StrongKDesign.Brickwork.RelStatement
import Misc.Designs.StrongKDesign.StrongRelAdaptive

/-!
# One-dimensional brickwork against adaptive experiments, with expectation functionals

* `brickworkRelDesignAdaptive : BrickworkRelDesignAdaptive`, from `brickworkRelDesign`
  (`Architectures/Brickwork/BrickworkRelDesign.lean`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Adaptive experiments**: after `1 + (2 n k log q + log (1/ε)) / brickRate q` layers of brickwork, every outcome of
every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar
value. -/
theorem brickworkRelDesignAdaptive : BrickworkRelDesignAdaptive := fun q k n s ε hq hn hε T hT =>
  strongRelProbLe_of_circuitAvgC
    ((isStrongRelativeDesign_circuitLaw_iff (by omega) _ k ε).1 (brickworkRelDesign q k n s ε hq hn hε T hT))

end StrongKDesign

end
