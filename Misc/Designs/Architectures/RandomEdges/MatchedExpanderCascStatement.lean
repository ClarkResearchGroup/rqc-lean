import Designs.Model.MinCutDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Definitions.Laws
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Matched reduction on expanders through the cascade lift: statements

`mlMidCK` is defined in `Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/ConstStatement.lean` and `exSeedC` in
`Designs/Strong/Additive/HigherMoments/RandomEdges/GateCountDefsStatement.lean`. The constants are doubly exponential
in `k`.

## The model

`G` is a graph on `n` sites, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of
adjacent sites drawn uniformly (`randomEdgeLaw q (reW G) T`). `G` has maximum degree at most `d` and edge expansion at
least `h`, with `d ≤ A h`.

The statements are `RandomEdgeMatchedExpanderEx` and `RandomEdgeMatchedAllToAllEx`
(`Misc/Designs/Architectures/RandomEdges/MatchedExpanderStatement.lean`) with explicit constants and with `k ≥ 2`
instead of `k ≥ 3`. Of the strong 2-design the proofs use only its parallel error `1/4` in every sector `p + p' ≤ 2`
(`AFwdLe`; see `matchedExpander_of_aFwdLe` and `matchedAllToAll_of_aFwdLe` in the proof file). They use
`RandomEdgeStrongTime` (`Designs/Strong/Additive/HigherMoments/RandomEdges/CascadeStatement.lean`): forward `k`-error
`1/4` after `T₁` gates gives strong `k`-error `θ` after
`2 max(1, ⌈2 log₂ ((4k + 2)/θ)⌉) T₁ ≤ strongRepCascC k · log (1/θ) · T₁` gates.

## Main definitions

* `strongRepCascC k = 4 / log 2 + (4 log (4k + 2) / log 2 + 2) / log 4`: the repetition factor of
  `RandomEdgeStrongTime` divided by `log (1/θ)`, for `θ ≤ 1/4`.
* `forwardQuarterCascC q k = mlMidCK q k ((q − 1)² / (q² + 1)) 1 · (3 exSeedC q + 2) + 1`, with the value
  `(q − 1)² / (q² + 1)` of the path gap: forward `k`-error `1/4` after
  `forwardQuarterCascC q k · (E/h) (log n + 1)` gates. The middle runs at accuracy `1/4`, that is at accuracy
  exponent `1`.
* **`matchedExpanderCascC q k A = strongRepCascC k · (202 A · forwardQuarterCascC q k)`**.

## Main statements

* `RandomEdgeMatchedExpanderExConstCasc`: if `T₂` gates form a strong `1/4`-approximate 2-design, then
  `T ≥ matchedExpanderCascC q k A · log (1/θ) · T₂` gates form a strong `θ`-approximate `k`-design, for every
  `θ ≤ 1/4`.
* `RandomEdgeMatchedAllToAllExConstCasc`: the case of gates on uniformly random pairs of sites, with `A = 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-! ## Explicit constants -/

/-- The repetition factor of the cascade per unit of `log (1/θ)`:
`2 max(1, ⌈2 log₂ ((4k + 2)/θ)⌉) ≤ strongRepCascC k · log (1/θ)` for `0 < θ ≤ 1/4`. -/
def strongRepCascC (k : ℕ) : ℝ :=
  4 / Real.log 2 + (4 * Real.log (4 * (k : ℝ) + 2) / Real.log 2 + 2) / Real.log 4

/-- The constant for forward `k`-error `1/4` through the middle at accuracy exponent `1`:
`forwardQuarterCascC q k · (E/h) (log n + 1)` gates suffice. -/
def forwardQuarterCascC (q k : ℕ) : ℝ :=
  mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) 1 * (3 * exSeedC q + 2) + 1

/-- **The constant of the matched reduction on expanders with `d ≤ A h`, through the cascade.** -/
def matchedExpanderCascC (q k : ℕ) (A : ℝ) : ℝ := strongRepCascC k * (202 * A * forwardQuarterCascC q k)

/-! ## The statements -/

/-- **Matched reduction on expanders** (`d ≤ A h`), with the explicit constant `matchedExpanderCascC q k A` and the
hypothesis that `T₂` gates form a strong `1/4`-approximate 2-design. -/
def RandomEdgeMatchedExpanderExConstCasc : Prop :=
  ∀ (q k : ℕ) (A : ℝ), 2 ≤ q → 2 ≤ k → 0 < A →
    ∀ (n d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h → 0 < θ → θ ≤ 1 / 4 →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 (1 / 4) →
      matchedExpanderCascC q k A * Real.log (1 / θ) * T₂ ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **Matched reduction for all-to-all random circuits**, with the explicit constant `matchedExpanderCascC q k 2` and
the hypothesis that `T₂` gates form a strong `1/4`-approximate 2-design. -/
def RandomEdgeMatchedAllToAllExConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (T₂ T : ℕ), 2 ≤ n → 0 < θ → θ ≤ 1 / 4 →
      IsStrongDesign (randomEdgeLaw q (unifW n) T₂) 2 (1 / 4) →
      matchedExpanderCascC q k 2 * Real.log (1 / θ) * T₂ ≤ T →
      IsStrongDesign (randomEdgeLaw q (unifW n) T) k θ

end StrongKDesign

end
