import StrongKDesign.RandomEdge.Exp.SchedW
import StrongKDesign.Bridge2
import StrongKDesign.RandomEdge.Annealed.SchedDist
import StrongKDesign.RandomEdge.WeakStatement

/-!
# The law of random gates drawn from `w` as an integral: superseded part

The part of `Designs/Lift/StrongKDesign/RandomEdge/Exp/SchedW.lean` that the main line does not use.

## Main declarations

* `IidLevelW`
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- One level of the recursion for blocks of random gates drawn from `w`. It is `IidLevel`
(`Misc/Designs/StrongKDesign/RandomEdge/Annealed/Chan.lean`) for general weights and without the premise `2 ≤ n` (the weight
hypotheses are arguments of the theorem that proves it). -/
def IidLevelW (n q : ℕ) (w : Edge n → ℝ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (δ η : ℝ) (a v₁ b v₂ : ℕ), v₁ + a = b + v₂ →
    SErrLe (iidLawW n q w a) (k - 1) δ → AFwdLe (iidLawW n q w v₁) k η →
    SErrLe (iidLawW n q w b) (k - 1) δ → AFwdLe (iidLawW n q w v₂) k η →
    SErrLe (iidLawW n q w (v₁ + a)) k (η + 2 * δ + 4 * Real.sqrt (2 * δ))

end StrongKDesign
