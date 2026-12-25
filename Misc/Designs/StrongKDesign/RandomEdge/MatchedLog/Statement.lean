import StrongKDesign.RandomEdge.MatchedLog.Statement
import StrongDesign.ExpanderDefs
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.WeakStatement
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Matched strong additive reduction from `k` to `2` for random edges: statements

The part of `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Statement.lean` that the main line does not use. The model
is that of the main-line file.

## Main statements

* `RandomEdgeMatchedLogConst`: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then every
  `T ≥ matchedLogC q k · (T₂ + (E/c) log n)` has strong `k`-error at most `θ`.
* `RandomEdgeMatchedLog`: on every connected graph with `E` edges and edge connectivity `c`, if `T₂` gates have strong
  2-error at most `θ ≤ 1/4`, then every `T ≥ C (T₂ + (E/c) log n)` has strong `k`-error at most `θ`. The constant `C` is
  chosen after `q, k` and before `n, c, θ, G, T₂, T`, so it depends on `q` and `k` only.
* `RandomEdgeMatchedDegAny`: on graphs of maximum degree at most `D`, every `T ≥ C T₂` suffices, with a constant `C`
  that depends on `q`, `k` and `D` only.
* `RandomEdgeMatchedDegAnyConst`: the same with the explicit constant `matchedDegC q k D`.
-/

noncomputable section

namespace StrongKDesign

section

open StrongDesign

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ matchedLogC q k (T₂ + (E/c) log n)` of them have strong `k`-error at most `θ`. -/
def RandomEdgeMatchedLogConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ →
      matchedLogC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

end

open StrongDesign

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ C (T₂ + (E/c) log n)` of them have strong `k`-error at most `θ`, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ →
      C * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction at any bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if `T₂` uniformly
random edges of `G` have strong 2-error at most `θ`, then `T ≥ C T₂` of them have strong `k`-error at most `θ`, with
`C` depending on `q`, `k` and `D` only. -/
def RandomEdgeMatchedDegAny : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ → C * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- `RandomEdgeMatchedDegAny` with the explicit constant `matchedDegC q k D`. -/
def RandomEdgeMatchedDegAnyConst : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ → matchedDegC q k D * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

end StrongKDesign

end
