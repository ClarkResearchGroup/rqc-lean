import ExactEntropy.Statement
import ExactEntropy.VarianceLogFreeStatement

/-!
# Mean entropy for all `τ` (self-contained statement)

Imports only `ExactEntropy/Statement.lean` and `ExactEntropy/VarianceLogFreeStatement.lean` (for
`VS3`; that file imports only `Statement.lean`).  `od_note.tex`, Theorem mean (with the Lean
constants `48` and `2.12` inside `VS3`): for `16 ≤ d`, `ε ≤ 1/33`, `p₂ > 0`, `t ≥ 1` and `τ = κ t`, with no
restriction on `τ`,

  `|E S_t − (log d − D(τ))| ≤ betaOd d ε τ`,
  `betaOd = Vb + √(Vb·V_S) + (τ²+10τ+2)/(24d²) + (τ⁴/1440 + τ³/540)/d⁴ + 1.11ε + τε/d² + τε²/(10d)`.

`p₂ > 0` and `t ≥ 1` exclude `τ = 0`, where the Lean value `D 0` is not the limit `D(0+) = 0`.
Proof: `ExactEntropyStatement.theoremMeanAllTau` in `ExactEntropy/MeanAllTauProof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- the mean offset `β_t` of `od_note.tex`, Theorem mean -/
def betaOd (d ε τ : ℝ) : ℝ :=
  Vb d τ + √(Vb d τ * VS3 d ε τ) + (τ ^ 2 + 10 * τ + 2) / (24 * d ^ 2)
    + (τ ^ 4 / 1440 + τ ^ 3 / 540) / d ^ 4 + 1.11 * ε + τ * ε / d ^ 2 + τ * ε ^ 2 / (10 * d)

/-- **Theorem Mean (all τ).** -/
def TheoremMeanAllTau : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d → ε B ≤ 1 / 33 →
    0 < p B 2 → ∀ t : ℕ, 1 ≤ t →
      |∫ V, S B t V ∂pathMeasure t - (Real.log d - D (κ B * t))| ≤ betaOd d (ε B) (κ B * t)

end ExactEntropyStatement
