import ExactEntropy.Statement
import ExactEntropy.MeanAllTauStatement

/-!
# Concentration of `S_t` with the log-free bounds (self-contained statement)

Imports only `ExactEntropy/Statement.lean` and `ExactEntropy/MeanAllTauStatement.lean` (which imports
only `Statement.lean` and `VarianceLogFreeStatement.lean`).  `od_note.tex`, Theorem conc: for
`16 ≤ d`, `ε ≤ 1/33`, `p₂ > 0`, `t ≥ 1`, `τ = κ t` and `x > β = betaOd d ε τ`,

  `P(|S_t − (log d − D(τ))| ≥ x) ≤ VS3 d ε τ / (x − β)²`.

Proof: `ExactEntropyStatement.theoremConc3` in `ExactEntropy/ConcLogFreeProof.lean`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- **Concentration (log-free, all τ).** -/
def TheoremConc3 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d → ε B ≤ 1 / 33 →
    0 < p B 2 → ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, betaOd d (ε B) (κ B * t) < x →
      (pathMeasure t {V | x ≤ |S B t V - (Real.log d - D (κ B * t))|}).toReal
        ≤ VS3 d (ε B) (κ B * t) / (x - betaOd d (ε B) (κ B * t)) ^ 2

end ExactEntropyStatement
