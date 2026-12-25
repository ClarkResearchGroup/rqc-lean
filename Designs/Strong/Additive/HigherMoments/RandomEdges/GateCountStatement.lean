import Designs.ApproxDesign.LawStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Statement

/-!
# Strong `k`-designs from random edges of a graph through the cascade lift: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The model,
`starGraph` and `exSeedC` are those of `GateCountDefsStatement.lean`; `mlMidCK` and `maKCasc` are
defined in `Designs/Strong/Additive/HigherMoments/RandomEdges/Statement.lean`.

The constants are explicit in `q` and `k`; `(q − 1)² / (q² + 1)` is the value of the path gap. The strong 2-design
seed at accuracy `θ = min ε (1/4)` feeds the middle at accuracy `θ² / (2 (4k + 2)²)` once, and the cascade lift
(`Designs/Strong/Additive/HigherMoments/RandomEdges/CascadeStatement.lean`) turns two halves of `⌈C S⌉` gates into
strong error `θ`.

## Main definitions

* **`randomEdgeCascC q k = 10 (exSeedC q + 1) (mlMidCK q k ((q − 1)² / (q² + 1)) (maKCasc k) + 1)`**: with
  `S = T₂ + (E/c) (log n + log (1/θ)) ≤ 5 (exSeedC q + 1) (E/h) log (n/ε)`.
* **`randomEdgeDiamCascC q k = 6 (1 + q²) (mcS q + 1) (mlMidCK q k ((q − 1)² / (q² + 1)) (maKCasc k) + 1)`**: with
  `S ≤ 3 (1 + q²) (mcS q + 1) E (diam G + log (1/ε))`.

## Main statements

* `RandomEdgeExpansionConstCasc`: `T ≥ randomEdgeCascC q k · (E/h) log (n/ε)` gates form a strong `ε`-approximate `k`-design.
* `RandomEdgeExpansionDegConstCasc`: at maximum degree at most `d`, `T ≥ randomEdgeCascC q k · (d/h) n log (n/ε)`.
* `RandomEdgeAllToAllConstCasc`: all-to-all circuits, `T ≥ 2 randomEdgeCascC q k · n log (n/ε)`.
* `RandomEdgeStarConstCasc`: random edges of a star, `T ≥ randomEdgeCascC q k · n log (n/ε)`.
* `RandomEdgeDiamConstCasc`: connected graphs of maximum degree at most `q²`,
  `T ≥ randomEdgeDiamCascC q k · E (diam G + log (1/ε))`.

All statements hold for every `n ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-! ## Explicit constants -/

/-- **The constant of the theorem for graphs with edge expansion at least `h`, through the cascade.** -/
def randomEdgeCascC (q k : ℕ) : ℝ :=
  10 * (exSeedC q + 1) * (mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1)

/-- **The constant of the theorem for connected graphs of maximum degree at most `q²`, through the cascade.** -/
def randomEdgeDiamCascC (q k : ℕ) : ℝ :=
  6 * (1 + (q : ℝ) ^ 2) * (mcS q + 1) * (mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1)

/-! ## The statements -/

/-- **Random edges of a graph with edge expansion at least `h`**: `T ≥ randomEdgeCascC q k · (E/h) log (n/ε)` gates form a
strong `ε`-approximate `k`-design. -/
def RandomEdgeExpansionConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      randomEdgeCascC q k * ((reE G : ℝ) / h * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Random edges of a graph with edge expansion at least `h` and maximum degree at most `d`**:
`T ≥ randomEdgeCascC q k · (d/h) n log (n/ε)` gates form a strong `ε`-approximate `k`-design. -/
def RandomEdgeExpansionDegConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
      randomEdgeCascC q k * ((d : ℝ) / h * (n * Real.log (n / ε))) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

/-- **All-to-all random circuits**: `T ≥ 2 randomEdgeCascC q k · n log (n/ε)` gates on uniformly random pairs of sites
form a strong `ε`-approximate `k`-design. -/
def RandomEdgeAllToAllConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      randomEdgeCascC q k * 2 * (n * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a star**: `T ≥ randomEdgeCascC q k · n log (n/ε)` gates form a strong `ε`-approximate `k`-design. -/
def RandomEdgeStarConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      randomEdgeCascC q k * (n * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε

/-- **Random edges of a connected graph of maximum degree at most `q²`**:
`T ≥ randomEdgeDiamCascC q k · E (diam G + log (1/ε))` gates form a strong `ε`-approximate `k`-design. -/
def RandomEdgeDiamConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
      randomEdgeDiamCascC q k * ((reE G : ℝ) * (G.diam + Real.log (1 / ε))) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

end
