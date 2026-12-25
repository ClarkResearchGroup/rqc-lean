import Designs.ApproxDesign.LawStatement
import Designs.Model.MinCutDefsStatement

/-!
# Matched reduction for random edges through the cascade lift: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The model,
`IsMinCut` and the constants `mlA`, `mlKap`, `mlSmallC` are those of
`Designs/Model/MinCutDefsStatement.lean` and
`Designs/Strong/Additive/HigherMoments/RandomEdges/Law/ConstantsStatement.lean`.

The theorems go through the cascade lift (`Designs/Strong/Additive/HigherMoments/RandomEdges/CascadeStatement.lean`):
the middle blocks run at the accuracy `θ² / (2 (4k + 2)²)`, and two halves of them give strong error `θ`. Of the strong
2-design the proofs use only its parallel error in the sectors `p + p' ≤ 2` (`AFwdLe`; see `matchedLog_of_aFwdLe` and
`matchedDegAny_of_aFwdLe` in the proof file): the sectors `(1, 1)` (the seed), `(2, 0)` (the cut lower bound `(E/c) log (1/θ) ≤ 24 T₂`) and, at bounded degree, `(1, 0)`
(the coupon lower bound).

The version whose proof uses `k − 1` strong 2-designs is `RandomEdgeMatchedLogConst`
(`Misc/Designs/StrongKDesign/RandomEdge/MatchedLog/Statement.lean`).

## Main definitions

* `mlMK k K`, `mlAMK q k Δ K`, `mlMidCK q k Δ K`: the constants of the middle. At an accuracy `τ` with
  `log (1/τ) ≤ K log (1/θ)` it takes `mlMidCK q k Δ K · (T₂ + (E/c) (log n + log (1/θ)))` gates.
* `maKCasc k = 2 + log (2 (4k + 2)²) / log 4`: `log (1/τ) ≤ maKCasc k · log (1/θ)` for `τ = θ² / (2 (4k + 2)²)` and
  `θ ≤ 1/4`.
* **`matchedLogCascC q k = 50 (mlMidCK q k ((q − 1)² / (q² + 1)) (maKCasc k) + 1)`**, with the value
  `(q − 1)² / (q² + 1)` of the path gap: two halves of `⌈C S⌉` gates, with `S = T₂ + (E/c) (log n + log (1/θ)) ≤ 25 (T₂ + (E/c) log n)`.
* **`matchedDegCascC q k D = matchedLogCascC q k · (1 + (16 (D + 1) + 209))`**.

## Main statements

* `RandomEdgeMatchedLogConstCasc`: if `T₂` gates form a strong `θ`-approximate 2-design, `θ ≤ 1/4`, then every
  `T ≥ matchedLogCascC q k · (T₂ + (E/c) log n)` gates form a strong `θ`-approximate `k`-design.
* `RandomEdgeMatchedDegAnyConstCasc`: on graphs of maximum degree at most `D`, every `T ≥ matchedDegCascC q k D · T₂`
  suffices.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-! ## The constants of the middle at a general accuracy exponent -/

/-- The accuracy exponent of a block: `log (1/δ) ≤ mlMK k K · log (1/θ)` for the block accuracy `δ` of a target
`τ` with `log (1/τ) ≤ K log (1/θ)`. -/
def mlMK (k : ℕ) (K : ℝ) : ℝ := 1 + 2 ^ midJ k * (4 + K)

/-- The constant of the cutoffs and of the gates after the seed (`mlA`), times the block exponent `mlMK k K`. -/
def mlAMK (q k : ℕ) (Δ K : ℝ) : ℝ := mlA q k Δ (mlKap q k) 9 * mlMK k K

/-- **The constant of the middle blocks at accuracy exponent `K`.** The four terms count the seed, the growth step with
the entropy decay, the spectral gap, and small systems. -/
def mlMidCK (q k : ℕ) (Δ K : ℝ) : ℝ :=
  (2 * (mlExp k * (Real.log 64 + mlMK k K)) + 1) + mlAMK q k Δ K + midJ k * (4 / Δ ^ 2 * mlMK k K + 1) +
    mlSmallC q k Δ * (2 * mlAMK q k Δ K * (2 + Real.log (2 * mlAMK q k Δ K)) + 1) * K

/-- The accuracy exponent of the cascade: `log (2 (4k + 2)² / θ²) ≤ maKCasc k · log (1/θ)` for `θ ≤ 1/4`. -/
def maKCasc (k : ℕ) : ℝ := 2 + Real.log (2 * (4 * (k : ℝ) + 2) ^ 2) / Real.log 4

/-! ## The constants of the theorems -/

/-- **The constant of the matched reduction through the cascade, with an additive `log n`.** -/
def matchedLogCascC (q k : ℕ) : ℝ := 50 * (mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1)

/-- **The constant of the matched reduction through the cascade at maximum degree at most `D`.** -/
def matchedDegCascC (q k D : ℕ) : ℝ := matchedLogCascC q k * (1 + (16 * ((D : ℝ) + 1) + 209))

/-! ## The statements -/

/-- **Matched reduction through the cascade, additive `log n`.** Let `c` be the edge connectivity of the connected
graph `G` and `θ ≤ 1/4`. If `T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design, then every
`T ≥ matchedLogCascC q k · (T₂ + (E/c) log n)` of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedLogConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ →
      matchedLogCascC q k * ((T₂ : ℝ) + (reE G : ℝ) / c * Real.log n) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

/-- **Matched reduction through the cascade at any bounded degree.** For maximum degree at most `D` and `θ ≤ 1/4`: if
`T₂` uniformly random edges of `G` form a strong `θ`-approximate 2-design, then every `T ≥ matchedDegCascC q k D · T₂`
of them form a strong `θ`-approximate `k`-design. -/
def RandomEdgeMatchedDegAnyConstCasc : Prop :=
  ∀ (q k D : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → MaxDegLe G D →
      IsStrongDesign (randomEdgeLaw q (reW G) T₂) 2 θ → matchedDegCascC q k D * (T₂ : ℝ) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW G) T) k θ

end StrongKDesign

end
