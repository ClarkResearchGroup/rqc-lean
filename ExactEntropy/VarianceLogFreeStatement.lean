import ExactEntropy.Statement

/-!
# Log-free variance bound (self-contained statement)

This file imports **only** `ExactEntropy/Statement.lean` and uses its conventions (`pathMeasure`,
`S B t`, `ε B`, `κ B`).  `od_note.tex`, Theorem var, with the Lean ε-constant `2.04` in place of
`2.01` (`od_formal_plan.md` §0.2): with `τ = κ t` and `Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}`,

  `Var S_t ≤ τ Γ(τ) (1 + 2.04 ε)²/d²`   for every `t`.

No `log` appears; no assumption `p₂ > 0` or `t ≥ 1` is needed.
Proof: `ExactEntropyStatement.theoremVar3_final` in `ExactEntropy/VarianceLogFreeProof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- `Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}` -/
def Gam3 (d τ : ℝ) : ℝ := 56.44 * (1 + τ) * Real.exp (6.65 * τ / d)

/-- `V_S = τ Γ(τ) (1 + 2.04 ε)²/d²` -/
def VS3 (d ε τ : ℝ) : ℝ := τ * Gam3 d τ * (1 + 2.04 * ε) ^ 2 / d ^ 2

/-- **Theorem Var3 (log-free).** For `tr(BᴴB) = d`, `16 ≤ d`, `ε ≤ 1/33` and every `t`,
`Var S_t ≤ VS3 d ε (κ t)`. -/
def TheoremVar3Final : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d → ε B ≤ 1 / 33 →
    ∀ t : ℕ, ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t
      ≤ VS3 d (ε B) (κ B * t)

end ExactEntropyStatement
