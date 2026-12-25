import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs

/-!
# Weak designs with additive error

Bob queries only `U`.

* `RelativeImpliesWeak`: relative error `ε` implies `ApproxDesign.IsWeakDesign` with error `ε/2`, so every theorem in
  `Results/Weak/Relative/` gives a weak design with additive error. By definition a strong design is also a weak one.
-/

noncomputable section

namespace ApproxDesign

open MeasureTheory
open StrongDesign (UG)

/-- A design with relative error `ε` is a weak design with additive error `ε / 2`: if every outcome of every experiment
that queries only `U` has the right probability up to a factor `1 ± ε`, then Bob is right with probability at most
`1/2 + ε/4`. -/
def RelativeImpliesWeak : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ),
    IsRelativeDesign ν t ε → IsWeakDesign ν t (ε / 2)

end ApproxDesign

end
