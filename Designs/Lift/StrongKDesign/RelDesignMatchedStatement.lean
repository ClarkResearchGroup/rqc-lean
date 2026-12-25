import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.WeakStatement
import StrongKDesign.RelErrorStatement

/-!
# Matched weak reduction from `k` to `2` with relative error and a factor `log log n`: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `StrongKDesign/RelDesign/MatchedProof.lean`.

## The model

`G` is a connected graph on `n` sites, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an
ordered pair of adjacent sites drawn uniformly (`reW G`). The law of this random circuit is `iidLawW n q (reW G) T`.
`WeakRelLe μ k ε` (`StrongKDesign/RelErrorStatement.lean`) says that the ensemble `μ` is a weak `k`-design with relative
error `ε`: for every `t ≤ k` its `t`-fold twirl lies between `1 − ε` and `1 + ε` times that of Haar in the completely
positive order. `ParErrLe μ 2 0 ε` says that the 2-fold channel of `μ` is within `ε` of the Haar one in half diamond norm
(weak additive 2-error).

## Main statements

* `RelRandomEdgeMatched`: if `T₂` gates are a weak 2-design with relative error `ε ≤ 1/4`, then every
  `T ≥ C (1 + log (1 + log n)) T₂` gates are a weak `k`-design with relative error `ε`, with a constant `C` that depends
  on `q` and `k` only.
* `RelRandomEdgeMatchedAdd`: the same conclusion, if `T₂` gates have only weak additive 2-error `ε`.

This is the weak relative counterpart of `RandomEdgeMatchedLogLog` (`StrongKDesign/RandomEdge/LogLog/Statement.lean`).
There is no condition on the degrees, the expansion or the edge connectivity of `G`. The constants are existential. `C`
is chosen after `q, k` and before `n, ε, G, T₂, T`. All logarithms are natural.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Matched weak reduction with relative error, random edges of any connected graph.** Let `ε ≤ 1/4`. If `T₂`
uniformly random edges of `G` have weak relative error `ε` of order 2, then `T ≥ C (1 + log (1 + log n)) T₂` of them
have weak relative error `ε` of order `k`, with `C` depending on `q` and `k` only. -/
def RelRandomEdgeMatched : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      WeakRelLe (iidLawW n q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      WeakRelLe (iidLawW n q (reW G) T) k ε

/-- **From additive 2-error to relative `k`-error.** The conclusion of `RelRandomEdgeMatched` holds already if `T₂`
gates have weak additive 2-error at most `ε`. -/
def RelRandomEdgeMatchedAdd : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      ParErrLe (iidLawW n q (reW G) T₂) 2 0 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      WeakRelLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
