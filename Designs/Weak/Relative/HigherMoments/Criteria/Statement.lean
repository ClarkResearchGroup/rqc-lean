import Designs.ApproxDesign.LawStatement
import Designs.Model.ChoiStatement
import Designs.Model.RelativeErrorStatement

/-!
# Weak `k`-designs with relative error on every architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean`.

## The model

`S` is a fixed sequence of independent Haar gates on `U(q²)`, each on a given ordered pair of sites. A window
(`IsWindow`) is a block of consecutive gates whose graph connects all `n` sites. `HasWindows S K IsWindow` says that `S`
contains `K` disjoint windows, one after the other; the gates between the windows act on arbitrary pairs of sites. There
is no condition on the geometry, the degree, the order of the gates or the number of gates in a window, and `q ≥ 2` is
arbitrary.

`circuitLaw q S` is the law of the circuit. `IsRelativeDesign ν k ε` (`Designs/ApproxDesign/Statement.lean`) says that
in every
adaptive experiment with `k` queries to `U` the probability of every outcome is within a factor `1 ± ε` of its Haar value.
This is the same as `WeakRelLe` (`Designs/Model/RelativeErrorStatement.lean`): for every `t ≤ k` the twirl
`X ↦ 𝔼 U^{⊗t} X (U^{⊗t})†` lies between `1 − ε` and `1 + ε` times that of Haar in the completely positive order
(`isRelativeDesign_circuitLaw_iff`). `lawAvg S` is the expectation functional of the circuit.

## Main statements

* `RelKDesign`: `K ≥ C log (n/ε)` windows give a `k`-design with relative error `ε`, with `C` depending on `q` and `k`
  only. It is also a weak `ε`-approximate `k`-design (`ApproxDesign.IsRelativeDesign.isWeakDesign`).
* `RelKDesignAdaptive`: the same number of windows gives error at most `ε` (total variation, i.e. half trace norm)
  against every adaptive experiment with at most `k` queries, all in `{U, Uᵀ}` or all in `{U†, Ū}`. The operations
  between the queries may depend on earlier outcomes; the word of query types is fixed in advance.

The constants are existential. `C` is chosen after `q, k` and before `n, S, K, ε`. The value that the proof gives is
astronomically large: it exceeds `10^1000` for `k = 3`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs on every architecture.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that every
schedule on `n ≥ 2` sites with `K ≥ C log (n/ε)` disjoint consecutive windows has weak relative error `ε` of order
`k`. -/
def RelKDesign : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      HasWindows S K IsWindow → C * Real.log (n / ε) ≤ K →
      IsRelativeDesign (circuitLaw q S) k ε

/-- **Adaptive experiments with queries of one direction.** Under the same hypotheses every experiment with at most `k`
queries, on a fixed word in `{U, Uᵀ}` or in `{U†, Ū}`, has error at most `ε` in the half norm. -/
def RelKDesignAdaptive : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      HasWindows S K IsWindow → C * Real.log (n / ε) ≤ K →
      SErrLeFT (lawAvg (q := q) S) k ε ∧ SErrLeBwd (lawAvg (q := q) S) k ε

end StrongKDesign

end
