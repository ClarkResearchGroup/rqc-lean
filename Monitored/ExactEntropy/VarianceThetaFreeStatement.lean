import ExactEntropy.Statement

/-!
# θ-free variance bound (self-contained statement)

This file imports **only** `ExactEntropy/Statement.lean` (which imports only Mathlib) and uses its
conventions: `pathMeasure`, the walk entropy `S B t`, `ε B = maxᵢ |cᵢ|` (`cᵢ` the eigenvalues of
`Bᴴ B − 1`) and `κ B = d p₂/(d²−1)`.  The variance of `S_t` under the path measure is written out.

Theorem B′ of `writeups/variance/route2_note.tex` in the form of `route2_alt.tex`, Theorem `final`
(Lean constant `3` in place of `2.8`, and `4.5 Ḡ_d ≤ 0.667 log² d + 1.56 log d + 4.6`).  Compared with
`TheoremVar2Final` the prefactor `θτ = d²ε²t/(d²−1)` is replaced by `τ` and there is no dependence
on the spectrum of `C` beyond `p₂` and `ε`.  No assumption `p₂ > 0` or `t ≥ 1` is needed.
Proof: `ExactEntropyStatement.theoremVar2'_final` in `ExactEntropy/VarianceThetaFreeProof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- **Theorem Var2′ (θ-free), unconditional.** For `tr(BᴴB) = d`, `16 ≤ d` and `‖C‖ ≤ 1/33`,
with `τ = κ t`:
`Var S_t ≤ τ(1+τ)/d² · e^{3τ/d} · (14.34 + 4.5 log²(1+τ) + (τ/d)(4.6 + 1.56 log d + 0.667 log² d))
  · (1 + 3ε)²`. -/
def TheoremVar2'Final : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
    ε B ≤ 1 / 33 → ∀ t : ℕ,
      let τ := κ B * t
      ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t
        ≤ τ * (1 + τ) / (d : ℝ) ^ 2 * Real.exp (3 * τ / d) *
          (14.34 + 4.5 * Real.log (1 + τ) ^ 2
            + τ / d * (4.6 + 1.56 * Real.log d + 0.667 * Real.log d ^ 2)) * (1 + 3 * ε B) ^ 2

end ExactEntropyStatement
