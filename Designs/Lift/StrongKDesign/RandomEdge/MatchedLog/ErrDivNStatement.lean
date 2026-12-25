import StrongKDesign.RandomEdge.MatchedLog.CascStatement

/-!
# Matched reduction from a 2-design of error `θ/n`, with a constant factor: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

The model is that of `StrongKDesign/RandomEdge/MatchedLog/Statement.lean`: `T` independent Haar gates on uniformly
random edges of a connected graph `G` on `n` sites. All errors are additive, in the half norm. The hypothesis is the
parallel error in every sector `p + p' ≤ 2` (`AFwdLe`), which the strong 2-error bounds (`aFwdLe_of_sErrLe`). The
conclusion is the strong `k`-error (`SErrLe`).

## Main statements

* `RandomEdgeMatchedErrDivN`: if `T₂` gates have parallel 2-error at most `θ/n`, `θ ≤ 1/4`, then every `T ≥ C T₂` has
  strong `k`-error at most `θ/n`, with a constant `C` that depends on `q` and `k` only.
* `RandomEdgeMatchedErrDivNConst`: the same with the explicit constant
  `25 · matchedLogCascC q k`.

There is no condition on the degrees, the expansion or the edge connectivity of `G`, and no hypothesis on the path gap.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Matched reduction at 2-design error `θ/n`, random edges of any connected graph.** Let `θ ≤ 1/4`. If `T₂` uniformly
random edges of `G` have parallel 2-error at most `θ/n`, then `T ≥ C T₂` of them have strong `k`-error at most `θ/n`, with
`C` depending on `q` and `k` only. -/
def RandomEdgeMatchedErrDivN : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      AFwdLe (iidLawW n q (reW G) T₂) 2 (θ / n) → C * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k (θ / n)

/-- `RandomEdgeMatchedErrDivN` with the explicit constant `25 · matchedLogCascC q k`. -/
def RandomEdgeMatchedErrDivNConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      AFwdLe (iidLawW n q (reW G) T₂) 2 (θ / n) → 25 * matchedLogCascC q k * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k (θ / n)

end StrongKDesign

end
