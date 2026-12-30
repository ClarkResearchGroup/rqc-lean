import Designs.Weak.Relative.HigherMoments.EveryCircuit.WindowLinks
import Results.Weak.Relative.HigherMoments

/-!
# Every fixed circuit: `k + log n + log (1/ε)` windows

The target of this folder. It is `RelKDesign` (`Results/Weak/Relative/HigherMoments.lean`) with a smaller number of
windows: the factor `log (2k)` is absent, and the constant is not explicit.

## Main results

* `RelKDesignLinear`: the statement.
* **`relKDesignLinear_of_oneWindowBound`**: it follows from the bound for one window. This is the recursion in the
  number of copies; it does not use anything else on the windows but that they connect all sites.
* **`relKDesignLinear`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs on every architecture, linear in `k`.** For every `q ≥ 2` there is `C` such that
every fixed schedule on `n ≥ 2` sites that contains `K ≥ C (k + log n + log (1/ε))` disjoint windows is a weak
`k`-design with relative error `ε ≤ 1`. A window is a block of consecutive gates that connects all `n` sites; the gates
between the windows are arbitrary. -/
def RelKDesignLinear : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S K IsWindow → C * (k + Real.log n + Real.log (1 / ε)) ≤ K → IsRelativeDesign (circuitLaw q S) k ε

/-- **From one window to the theorem.** -/
theorem relKDesignLinear_of_oneWindowBound (h : ∀ q : ℕ, 2 ≤ q → ∃ (L a τ C : ℝ) (m : ℕ), 1 ≤ L ∧
    GateAverageBound q (1 / 10) L 0 1 ∧ 0 < a ∧ a ≤ 1 ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ C ∧ OneWindowBound q L a τ C m) :
    RelKDesignLinear := by
  sorry

/-- **Every fixed circuit with `C (k + log n + log (1/ε))` windows is a weak `k`-design with relative error `ε`.** -/
theorem relKDesignLinear : RelKDesignLinear := relKDesignLinear_of_oneWindowBound fun _ => exists_oneWindowBound

end StrongKDesign

end
