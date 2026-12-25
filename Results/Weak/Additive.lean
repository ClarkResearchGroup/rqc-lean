import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs

/-!
# Weak designs with additive error

Bob queries only `U`, and the probability of telling the circuit from a Haar random unitary is bounded
(`ApproxDesign.IsWeakDesign`). The experiments may be adaptive. Many papers call the diamond norm between the `t`-copy
channels the additive error; that notion covers only experiments that make all queries in parallel, so (up to a factor
2 in the normalization) it is implied by the one here.

* `RelativeImpliesWeak`: relative error `ε` implies `IsWeakDesign` with error `ε/2`, so every upper bound in
  `Results/Weak/Relative/` also gives a weak design with additive error. A strong design is also a weak one, by
  definition.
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
