import ExactEntropy.Statement

/-!
# Hypothesis-free statements of the variance bounds (self-contained)

This file imports **only** `ExactEntropy/Statement.lean` (which imports only Mathlib) and uses its
conventions: `U d`, `haar`, `pathMeasure`, the walk entropy `S B t`, `ε B = maxᵢ |cᵢ|` (`cᵢ` the
eigenvalues of `Bᴴ B − 1`) and `κ B`.  The variance of `S_t` under the path measure is written out.

These are `TheoremVar1` / `TheoremVar2` of `Misc/ExactEntropy/VarianceConditionalStatement.lean` with the Poincaré
hypothesis `PoincareU' d` removed; it is proved in `RqcLean/Haar/Poincare/Main.lean`.
Proofs: `ExactEntropyStatement.theoremVar1_final`, `theoremVar2_final` in
`Misc/ExactEntropy/VarianceUnconditionalProof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- **Theorem Var1 (`log²` bound), unconditional.** For `2 ≤ d` and `‖C‖ ≤ 1/33`:
`Var S_t ≤ 138 t ε² log² d / d` for every `t`. -/
def TheoremVar1Final : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), 2 ≤ d → ε B ≤ 1 / 33 → ∀ t : ℕ,
    ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t
      ≤ 138 * t * ε B ^ 2 * Real.log d ^ 2 / d

/-- **Theorem Var2 (moment bound), unconditional.** For `tr(BᴴB) = d`, `16 ≤ d` and `‖C‖ ≤ 1/33`,
with `τ = κ t` and `θτ = d²ε²t/(d²−1)`:
`Var S_t ≤ θτ(1+τ)/d² · e^{3τ/d} · (277 + 68.1 log²(1+τ) + (τ/d)(17.4 + 5.9 log d + 2.53 log² d))`. -/
def TheoremVar2Final : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
    ε B ≤ 1 / 33 → ∀ t : ℕ,
      let τ := κ B * t
      let θτ := (d : ℝ) ^ 2 * ε B ^ 2 * t / ((d : ℝ) ^ 2 - 1)
      ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t
        ≤ θτ * (1 + τ) / (d : ℝ) ^ 2 * Real.exp (3 * τ / d) *
          (277 + 68.1 * Real.log (1 + τ) ^ 2
            + τ / d * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2))

end ExactEntropyStatement
