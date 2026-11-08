import ExactEntropy.Statement

/-!
# Statement of the variance bounds conditional on a Poincaré inequality (self-contained)

This file imports **only** `ExactEntropy/Statement.lean` (which imports only Mathlib) and uses its
conventions: `U d` (the unitary group), `haar`, `pathMeasure`, the walk entropy `S B t`, and
`ε B = maxᵢ |cᵢ|`, `cᵢ` the eigenvalues of `Bᴴ B − 1`.  It states `TheoremVar1` and `TheoremVar2` (below).  `TheoremVar1`:

  `Var S_t ≤ 138 t ε² log² d / d`  for `2 ≤ d`, `ε ≤ 1/33`, every `t`,

under the hypothesis `PoincareU' d` (a Poincaré inequality on `U(d)`, see below), which is the only
unproved input and appears as a hypothesis, never as an axiom.  No trace normalisation of `B` is
needed.  The proof is `ExactEntropyStatement.theoremVar1` in `ExactEntropy/VarianceConditionalProof.lean`.

`PoincareU' d`: for continuous `g Γ : U d → ℝ` with `g` invariant under scalar multiples
(`v = z • u → g v = g u`) and `Γ` an upper gradient for the chordal Hilbert–Schmidt distance
(`|g v − g u| ≤ (Γ u + δ) hs(v − u)` for `v` near `u`, every `δ > 0`),
`∫ (g − ∫ g)² dhaar ≤ (2/d) ∫ Γ² dhaar`.  This follows from the Bakry–Émery/Lichnerowicz bound on
`SU(d)` (Ricci curvature `d/2` for the metric `⟨iH, iH'⟩ = tr HH'`; Meckes, *The random matrix
theory of the classical compact groups*, Ch. 5), since the chordal distance is at most the geodesic
distance, and the phase invariance of `g` passes it from `SU(d)` to `U(d)`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-- Hilbert–Schmidt (Frobenius) norm -/
def hs (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := √(∑ i, ∑ j, ‖M i j‖ ^ 2)

/-- Poincaré inequality on `U(d)`, upper-gradient form, chordal HS distance, phase-invariant `g`. -/
def PoincareU' (d : ℕ) : Prop :=
  ∀ (g Γ : U d → ℝ), Continuous g → Continuous Γ →
    (∀ (u v : U d) (z : ℂ),
      (v : Matrix (Fin d) (Fin d) ℂ) = z • (u : Matrix (Fin d) (Fin d) ℂ) → g v = g u) →
    (∀ u : U d, ∀ δ > 0, ∀ᶠ v in nhds u,
      |g v - g u| ≤ (Γ u + δ) * hs ((v : Matrix (Fin d) (Fin d) ℂ) - (u : Matrix (Fin d) (Fin d) ℂ))) →
    ∫ u, (g u - ∫ w, g w ∂haar) ^ 2 ∂haar ≤ 2 / (d : ℝ) * ∫ u, Γ u ^ 2 ∂haar

/-- variance of the entropy `S_t` under the path measure -/
def VarS (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : ℝ :=
  ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t

/-- **Theorem Var1 (`log²` bound).** For `2 ≤ d`, the Poincaré hypothesis on `U(d)`, and `‖C‖ ≤ 1/33`:
`Var S_t ≤ 138 t ε² log² d / d` for every `t` (no trace normalisation needed). -/
def TheoremVar1 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), 2 ≤ d → PoincareU' d → ε B ≤ 1 / 33 →
    ∀ t : ℕ, VarS B t ≤ 138 * t * ε B ^ 2 * Real.log d ^ 2 / d

/-- **Theorem Var2 (moment bound; `variance_note.tex` Theorem B, eq. (Bsimple)).** For `tr(BᴴB) = d`,
`16 ≤ d`, the Poincaré hypothesis on `U(d)` and `‖C‖ ≤ 1/33`, with `τ = κ t` and
`θτ = d²ε²t/(d²−1)`:
`Var S_t ≤ θτ(1+τ)/d² · e^{3τ/d} · (277 + 68.1 log²(1+τ) + (τ/d)(17.4 + 5.9 log d + 2.53 log² d))`
for every `t` (no assumption `C ≠ 0` or `t ≥ 1` is needed). -/
def TheoremVar2 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d → PoincareU' d →
    ε B ≤ 1 / 33 → ∀ t : ℕ,
      let τ := κ B * t
      let θτ := (d : ℝ) ^ 2 * ε B ^ 2 * t / ((d : ℝ) ^ 2 - 1)
      VarS B t ≤ θτ * (1 + τ) / (d : ℝ) ^ 2 * Real.exp (3 * τ / d) *
        (277 + 68.1 * Real.log (1 + τ) ^ 2
          + τ / d * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2))

end ExactEntropyStatement
