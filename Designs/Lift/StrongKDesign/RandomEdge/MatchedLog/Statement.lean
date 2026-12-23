import StrongKDesign.Graph.ExpanderDefs
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Matched strong additive reduction from `k` to `2` with an additive `log n`: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a connected graph on `n` sites with `E = reE G` edges
and edge connectivity `c` (`IsMinCut G c`), and each of `T` gates is an independent Haar gate on `U(q²)` acting on an
ordered pair of adjacent sites drawn uniformly (`iidLawW n q (reW G) T`). Errors are strong additive errors in the half
norm (`SErrLe`), at the same accuracy `θ` on both sides. The only non-arithmetic assumption is `0 < pathGap q k`.

## Main statements

* `IsMinCut G c`: the smallest cut of `G` has `c` edges.
* `RandomEdgeMatchedLog`: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then every
  `T ≥ C (T₂ + (E/c) log n)` has strong `k`-error at most `θ`, with a constant `C` that depends on `q` and `k` only.
* `RandomEdgeMatchedDegAny`: on graphs of maximum degree at most `D`, every `T ≥ C T₂` suffices, with a constant `C`
  that depends on `q`, `k` and `D` only.

* `RandomEdgeMatchedLogConst`, `RandomEdgeMatchedDegAnyConst`: the same two statements with the explicit constants
  `matchedLogC q k` and `matchedDegC q k D` of `StrongKDesign/RandomEdge/MatchedLog/ConstStatement.lean`.

In the first two statements the constants are existential. `C` is chosen after `q, k` (and `D`) and before
`n, c, θ, G, T₂, T`, so it cannot depend on the latter.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `c` is the edge connectivity of `G`: removing fewer than `c` edges leaves `G` connected, and some nonempty
proper set `A` of sites has exactly `c` edges leaving it. -/
def IsMinCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) : Prop :=
  G.IsEdgeConnected c ∧ ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = c

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** Let `c` be the edge
connectivity of `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` have strong 2-error at most `θ`, then
`T ≥ C (T₂ + (E/c) log n)` of them have strong `k`-error at most `θ`, with `C` depending on `q` and `k` only. -/
def RandomEdgeMatchedLog : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → 0 < pathGap q k → ∃ C : ℝ, 0 < C ∧
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ →
      C * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction at any bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if `T₂` uniformly
random edges of `G` have strong 2-error at most `θ`, then `T ≥ C T₂` of them have strong `k`-error at most `θ`, with
`C` depending on `q`, `k` and `D` only. -/
def RandomEdgeMatchedDegAny : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 3 ≤ k → 0 < pathGap q k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ → C * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- `RandomEdgeMatchedLog` with the explicit constant `matchedLogC q k`. -/
def RandomEdgeMatchedLogConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → 0 < pathGap q k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ →
      matchedLogC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

/-- `RandomEdgeMatchedDegAny` with the explicit constant `matchedDegC q k D`. -/
def RandomEdgeMatchedDegAnyConst : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 3 ≤ k → 0 < pathGap q k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      SErrLe (iidLawW n q (reW G) T₂) 2 θ → matchedDegC q k D * (T₂ : ℝ) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ

end StrongKDesign

end
