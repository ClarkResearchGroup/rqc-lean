import ExactEntropy.Statement
import Misc.ExactEntropy.ConcStatement

/-!
# Concentration of `S_t` with the θ-free variance bound (self-contained statement)

This file imports only `ExactEntropy/Statement.lean` and `Misc/ExactEntropy/ConcStatement.lean` (for the
mean offset `betaB`; that file imports only `Statement.lean`).  It is `TheoremConc` with the
variance bound `VB` replaced by the θ-free `VB2` (the right-hand side of `TheoremVar2'Final`):
with `τ = κ t`,

  `P(|S_t − (log d − D(τ))| ≥ x) ≤ VB2 / (x − β)²`   for every `x > β`.

Unlike `VB`, `VB2` does not contain `θτ = d²ε²t/(d²−1)`: it is small as soon as
`τ(1+τ)(1 + log²(1+τ)) e^{3τ/d} / d² → 0`, for every spectrum of `C`.
Proof: `ExactEntropyStatement.theoremConc2` in `Misc/EntropyRates/ConcThetaFreeProof.lean` (library `EntropyRates`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- θ-free variance bound (RHS of `TheoremVar2'Final`):
`τ(1+τ)/d² · e^{3τ/d} · (14.34 + 4.5 log²(1+τ) + (τ/d)(4.6 + 1.56 log d + 0.667 log² d)) · (1+3ε)²` -/
def VB2 (d ε τ : ℝ) : ℝ :=
  τ * (1 + τ) / d ^ 2 * Real.exp (3 * τ / d) *
    (14.34 + 4.5 * Real.log (1 + τ) ^ 2 + τ / d * (4.6 + 1.56 * Real.log d + 0.667 * Real.log d ^ 2))
    * (1 + 3 * ε) ^ 2

/-- **Concentration (θ-free).** For `tr(BᴴB) = d`, `16 ≤ d`, `‖C‖ ≤ 1/33`, `p₂ > 0`, `t ≥ 1`,
`τ = κ t` and `x > β`: `P(|S_t − (log d − D(τ))| ≥ x) ≤ VB2/(x − β)²`. -/
def TheoremConc2 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, betaB d (ε B) (κ B * t) < x →
        (pathMeasure t {V | x ≤ |S B t V - (Real.log d - D (κ B * t))|}).toReal
          ≤ VB2 d (ε B) (κ B * t) / (x - betaB d (ε B) (κ B * t)) ^ 2

end ExactEntropyStatement
