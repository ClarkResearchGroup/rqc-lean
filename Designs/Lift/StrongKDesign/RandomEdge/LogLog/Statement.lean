import ApproxDesign.LawStatement
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Matched strong additive reduction from `k` to `2` with a factor `log log n`: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a connected graph on `n` sites, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an
ordered pair of adjacent sites drawn uniformly (`randomEdgeLaw q (reW G) T`). The accuracy `θ` is the same on both
sides. Of the strong 2-design the proof uses only its parallel error in every sector `p + p' ≤ 2` (`AFwdLe`; see
`matchedLogLog_of_aFwdLe` in `StrongKDesign/RandomEdge/LogLog/Main.lean`).

## Main statement

* `RandomEdgeMatchedLogLog`: if `T₂` gates form a strong `θ`-approximate 2-design, `θ ≤ 1/4`, then every
  `T ≥ C (1 + log (1 + log n)) T₂` gates form a strong `θ`-approximate `k`-design, with a constant `C` that depends on `q` and `k`
  only.

There is no condition on the degrees, the expansion or the edge connectivity of `G`, and no hypothesis on the path gap.
The constant is existential. `C` is chosen after `q, k` and before `n, θ, G, T₂, T`, so it cannot depend on the latter.
All logarithms are natural. For `n ≥ 2` both of them are logarithms of numbers at least `1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **Matched reduction with a factor `log log n`, random edges of any connected graph.** Let `θ ≤ 1/4`. If `T₂`
uniformly random edges of `G` form a strong `θ`-approximate 2-design, then `T ≥ C (1 + log (1 + log n)) T₂` of them form
a strong `θ`-approximate `k`-design, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedLogLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

end StrongKDesign

end
