import StrongKDesign.Graph.ExpanderDefs
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Strong `k`-designs from random edges of a graph: gate counts, statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a graph on `n` sites with `E = reE G` edges. Each of `T` gates is an independent Haar gate on `U(q²)` acting on
an ordered pair of adjacent sites drawn uniformly (`iidLawW n q (reW G) T`). Edge expansion at least `h`
(`EdgeExpansionGe G h`) means that every set `A` of at most `n/2` sites has at least `h |A|` edges leaving it. Errors
are strong additive errors in the half norm (`SErrLe`).

## Main statements

* `RandomEdgeExpansion`: `T ≥ C (E/h) log (n/ε)` gates have strong `k`-error at most `ε`.
* `RandomEdgeExpansionDeg`: on graphs of maximum degree at most `d`, `T ≥ C (d/h) n log (n/ε)` gates suffice.
* `RandomEdgeAllToAll`: gates on uniformly random pairs of sites (`iidLaw`), `T ≥ C n log (n/ε)`.
* `RandomEdgeStar`: gates on uniformly random edges of a star, `T ≥ C n log (n/ε)`.
* `RandomEdgeDiam`: on connected graphs of maximum degree at most `q²`, `T ≥ C E (diam G + log (1/ε))` gates suffice.

* `RandomEdgeExpansionConst`, `RandomEdgeExpansionDegConst`, `RandomEdgeAllToAllConst`, `RandomEdgeStarConst`,
  `RandomEdgeDiamConst`: the same statements with the explicit constants `randomEdgeC q k` (twice that for all-to-all
  circuits) and `randomEdgeDiamC q k`. These are functions of `q`, `k` and `pathGap q k`.

In the first five statements the constant `C` is existential. It is chosen after `q` and `k` and before every other
variable, so it depends on `q` and `k` only. All statements hold for every `n ≥ 2` and have no path-gap hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The star on `n` sites with centre `c`: `c` is adjacent to every other site, and there are no other edges. -/
def starGraph {n : ℕ} (c : Fin n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i _ => i = c

instance starGraph_decAdj {n : ℕ} (c : Fin n) : DecidableRel (starGraph c).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i = c ∨ j = c)))

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h > 0`**:
`T ≥ C (E/h) log (n/ε)` gates, with `C` depending on `q` and `k` only. -/
def RandomEdgeExpansion : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      C * ((reE G : ℝ) / h * Real.log (n / ε)) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **Random edges of a graph of maximum degree at most `d` and edge expansion at least `h > 0`**:
`T ≥ C (d/h) n log (n/ε)` gates, with `C` depending on `q` and `k` only. -/
def RandomEdgeExpansionDeg : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      C * ((d : ℝ) / h * (n * Real.log (n / ε))) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- **All-to-all random circuits**: `T ≥ C n log (n/ε)` gates on uniformly random pairs of sites, with `C` depending on
`q` and `k` only. -/
def RandomEdgeAllToAll : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      C * (n * Real.log (n / ε)) ≤ T → SErrLe (iidLaw n q T) k ε

/-- **Random edges of a star**: `T ≥ C n log (n/ε)` gates, with `C` depending on `q` and `k` only. -/
def RandomEdgeStar : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      C * (n * Real.log (n / ε)) ≤ T → SErrLe (iidLawW n q (reW (starGraph c)) T) k ε

/-- **Random edges of a connected graph of maximum degree at most `q²`**: `T ≥ C E (diam G + log (1/ε))` gates, with
`C` depending on `q` and `k` only. -/
def RandomEdgeDiam : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
      C * ((reE G : ℝ) * (G.diam + Real.log (1 / ε))) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-! ## Explicit constants -/

/-- The factor of the strong 2-design count: accuracy `η` takes at most `exSeedC q · (E/h) (log n + 1 + log (1/η))`
gates. -/
def exSeedC (q : ℕ) : ℝ :=
  5 * (((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 + 4 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2) + 1

/-- The constant for forward `k`-error `1/4`: `forwardQuarterC q k · (E/h) (log n + 1)` gates suffice. -/
def forwardQuarterC (q k : ℕ) : ℝ := mlMidC q k (pathGap q k) * (3 * exSeedC q + 2) + 1

/-- **The constant of the theorem for graphs with edge expansion at least `h`.** -/
def randomEdgeC (q k : ℕ) : ℝ := matchedLogC q k * (5 * exSeedC q + 1)

/-- **The constant of the theorem for connected graphs of maximum degree at most `q²`.** -/
def randomEdgeDiamC (q k : ℕ) : ℝ := matchedLogC q k * (3 * (mcS q * (1 + (q : ℝ) ^ 2)) + (q : ℝ) ^ 2)

/-- `RandomEdgeExpansion` with the explicit constant `randomEdgeC q k`. -/
def RandomEdgeExpansionConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      randomEdgeC q k * ((reE G : ℝ) / h * Real.log (n / ε)) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- `RandomEdgeExpansionDeg` with the explicit constant `randomEdgeC q k`. -/
def RandomEdgeExpansionDegConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      randomEdgeC q k * ((d : ℝ) / h * (n * Real.log (n / ε))) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

/-- `RandomEdgeAllToAll` with the explicit constant `randomEdgeC q k * 2`. -/
def RandomEdgeAllToAllConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      randomEdgeC q k * 2 * (n * Real.log (n / ε)) ≤ T → SErrLe (iidLaw n q T) k ε

/-- `RandomEdgeStar` with the explicit constant `randomEdgeC q k`. -/
def RandomEdgeStarConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      randomEdgeC q k * (n * Real.log (n / ε)) ≤ T → SErrLe (iidLawW n q (reW (starGraph c)) T) k ε

/-- `RandomEdgeDiam` with the explicit constant `randomEdgeDiamC q k`. -/
def RandomEdgeDiamConst : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 3 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
      randomEdgeDiamC q k * ((reE G : ℝ) * (G.diam + Real.log (1 / ε))) ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
