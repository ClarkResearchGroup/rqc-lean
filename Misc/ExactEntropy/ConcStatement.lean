import ExactEntropy.Statement

/-!
# Concentration of `S_t` around the leading profile (self-contained statement)

This file imports **only** `ExactEntropy/Statement.lean`.  Combining the second-order mean
estimate `Theorem4` with the moment variance bound `TheoremVar2Final` via Chebyshev's inequality:
with `τ = κ t`,

  `P(|S_t − (log d − D(τ))| ≥ x) ≤ V / (x − β)²`   for every `x > β`,

where `β` bounds `|E S_t − (log d − D(τ))|` (using `|p₃|/p₂ ≤ ε`, `0 ≤ φ ≤ 1/5`,
`0 ≤ g(τ) ≤ (11/24)(1+τ)²`) and `V` is the right-hand side of `TheoremVar2Final`.
Proof: `ExactEntropyStatement.theoremConc` in `Misc/EntropyRates/ConcProof.lean` (library `EntropyRates`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

/-- mean offset `β = ε/5 + 15.4ε² + (11/24)(1+τ)²/d² + 1300(1+τ)³log(2+τ)/d³ + 9(1+τ)⁴(1+log d)²/d⁴` -/
def betaB (d ε τ : ℝ) : ℝ :=
  ε / 5 + 15.4 * ε ^ 2 + 11 / 24 * (1 + τ) ^ 2 / d ^ 2
    + 1300 * (1 + τ) ^ 3 * Real.log (2 + τ) / d ^ 3 + 9 * (1 + τ) ^ 4 * (1 + Real.log d) ^ 2 / d ^ 4

/-- variance bound (RHS of `TheoremVar2Final`), `θτ = d²ε²t/(d²−1)`:
`θτ(1+τ)/d² · e^{3τ/d} · (277 + 68.1 log²(1+τ) + (τ/d)(17.4 + 5.9 log d + 2.53 log² d))` -/
def VB (d ε t τ : ℝ) : ℝ :=
  d ^ 2 * ε ^ 2 * t / (d ^ 2 - 1) * (1 + τ) / d ^ 2 * Real.exp (3 * τ / d) *
    (277 + 68.1 * Real.log (1 + τ) ^ 2 + τ / d * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2))

/-- **Concentration.** For `tr(BᴴB) = d`, `16 ≤ d`, `‖C‖ ≤ 1/33`, `p₂ > 0`, `t ≥ 1`, `τ = κ t` and
`x > β`: `P(|S_t − (log d − D(τ))| ≥ x) ≤ V/(x − β)²`. -/
def TheoremConc : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t → ∀ x : ℝ, betaB d (ε B) (κ B * t) < x →
        (pathMeasure t {V | x ≤ |S B t V - (Real.log d - D (κ B * t))|}).toReal
          ≤ VB d (ε B) t (κ B * t) / (x - betaB d (ε B) (κ B * t)) ^ 2

end ExactEntropyStatement
