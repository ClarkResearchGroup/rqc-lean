import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement

/-!
# Matched weak reduction from `k` to `2` with relative error and a factor `log log n`: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Designs/Weak/Relative/HigherMoments/RandomEdges/MatchedProof.lean`.

## The model

`G` is a connected graph on `n` sites, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an
ordered pair of adjacent sites drawn uniformly (`reW G`). The law of this random circuit is
`randomEdgeLaw q (reW G) T`. In `IsRelativeDesign ν k ε` and `IsWeakDesign ν k ε` the experiments make `k` adaptive
queries to `U`: relative error bounds the probability of every outcome within a factor `1 ± ε` of its Haar value, and weak
error bounds the success probability of distinguishing `ν` from Haar by `1/2 + ε/2`.

## Main statements

* `RelRandomEdgeMatched`: if `T₂` gates form a 2-design with relative error `ε ≤ 1/4`, then every
  `T ≥ C (1 + log (1 + log n)) T₂` gates form a `k`-design with relative error `ε`, with a constant `C` that depends
  on `q` and `k` only.
* `RelRandomEdgeMatchedAdd`: the same conclusion, if `T₂` gates form only a weak `ε`-approximate 2-design. The proof uses
  only the error of the 2-fold channel, `ParErrLe _ 2 0 ε` (`weakRelLe_of_parErrLe_two` in the proof file).

This is the weak relative counterpart of `RandomEdgeMatchedLogLog`
(`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Statement.lean`). There is no condition on the degrees, the
expansion or the edge connectivity of `G`. The constants are existential. `C` is chosen after `q, k` and before
`n, ε, G, T₂, T`. All logarithms are natural.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsWeakDesign randomEdgeLaw)

/-- **Matched weak reduction with relative error, random edges of any connected graph.** Let `ε ≤ 1/4`. If `T₂`
uniformly random edges of `G` have weak relative error `ε` of order 2, then `T ≥ C (1 + log (1 + log n)) T₂` of them
have weak relative error `ε` of order `k`, with `C` depending on `q` and `k` only. -/
def RelRandomEdgeMatched : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **From additive 2-error to relative `k`-error.** The conclusion of `RelRandomEdgeMatched` holds already if `T₂`
gates form a weak `ε`-approximate 2-design. -/
def RelRandomEdgeMatchedAdd : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsWeakDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

end
