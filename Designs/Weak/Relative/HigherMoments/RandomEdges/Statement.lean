import Designs.ApproxDesign.LawStatement
import Designs.Model.RandomEdgeStatement
import Designs.Weak.Relative.HigherMoments.Criteria.Statement
import Designs.Model.RelativeErrorStatement

/-!
# Weak `k`-designs with relative error from random edges: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Designs/Weak/Relative/HigherMoments/RandomEdges/Proof.lean`.

## The model

Each of `T` gates is an independent Haar gate on `U(q²)`, on an ordered pair of distinct sites drawn independently from
a probability vector `w`. `IsCutBoundE w c` says that `w` is a probability vector and that for every nonempty proper
subset of the sites the pairs with exactly one end in it have total weight at least `c`
(`Designs/Model/RandomEdgeStatement.lean`). There is no other condition on `w`. For uniformly random edges of a
connected graph with `E` edges and edge connectivity `m`, `c = m / E`.

`randomEdgeLaw q w T` is the law of the random circuit, with the average over the gates and over the pairs of sites
(`iidLawW n q w T` is its expectation functional), and `IsRelativeDesign ν k ε` (`Designs/ApproxDesign/Statement.lean`)
says that in every adaptive experiment with `k` queries to `U` the probability of every outcome is within a factor
`1 ± ε` of its Haar value.

## Main statements

* `RelRandomEdge`: `T ≥ (C / c) log (n/ε)` gates give a `k`-design with relative error `ε`, with `C` depending on `q`
  and `k` only.
* `RelRandomEdgeAdaptive`: the same number of gates gives error at most `ε` (total variation, i.e. half trace norm)
  against every adaptive experiment with at most `k` queries, on a fixed word in `{U, Uᵀ}` or in `{U†, Ū}`.

Both assume `n ≥ 2` and `0 < ε ≤ 1`. Experiments with queries to both `U` and `U†` are not covered. For the additive
weak error `WeakRandomEdgeCutGap` (`Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`) has a constant that is an explicit
function of `q`, `k` and the path gap.

The constants are existential. `C` is chosen after `q, k` and before `n, w, c, T, ε`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign randomEdgeLaw)

/-- **Weak relative-error `k`-designs from random edges.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that for every
law `w` of the pairs on `n ≥ 2` sites whose cuts all have weight at least `c > 0`, `T ≥ (C / c) log (n/ε)` random gates
have weak relative error `ε` of order `k`. -/
def RelRandomEdge : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Adaptive experiments with queries of one direction.** Under the same hypotheses every experiment with at most `k`
queries, on a fixed word in `{U, Uᵀ}` or in `{U†, Ū}`, has error at most `ε` in the half norm. -/
def RelRandomEdgeAdaptive : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → SErrLeFT (iidLawW n q w T) k ε ∧ SErrLeBwd (iidLawW n q w T) k ε

end StrongKDesign

end
