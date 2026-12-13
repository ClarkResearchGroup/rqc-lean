import ExactEntropy.Statement

/-!
# Statements of Theorems 1, 2, 3 and 3' (self-contained)

This file imports **only** `ExactEntropy/Statement.lean` (which imports only Mathlib) and uses its definitions: `U d`,
`haar`, `pathMeasure`, the walk entropy `S B t`, the scalars `c`, `p`, `ε`, `κ` of `B`, the limiting profile `D`, the
second-order profiles `g`, `φ` and the variance bound `Vb`. It states Theorems 1 and 2 of `exact_entropy_critical.tex`
and Theorem 1 of rate_note3 (here Theorems 3 and 3', the latter with the explicit `R′(τ)/d³` remainder valid for
`τ ≤ d/8`) as propositions `Theorem1`, `Theorem2`, `Theorem3`, `Theorem3'`, together with the definitions that only
they use (`q`, `δD`, `K`, `ρ`, `ηbar`, `ρ₁`, `Mb`, `Λ₀`, `LA`, `cε`, `RHSsimple`, `ellT`, `sT`, `MT`, `Rm`, `Rcoef`,
`Pt`, `Rprime`). `Theorem1` and `Theorem3` hold for all `t ≥ 1` (no `τ ≤ d/8` hypothesis), `Theorem3` with the
closed-form limiting profile `φ(τ)`.

All four are asymptotically weaker than `Theorem4` of `ExactEntropy/Statement.lean` (and than `TheoremMeanAllTau`),
which is why they are kept here, outside the main line. The proofs are `ExactEntropyStatement.theorem1`, `theorem2`
(`Misc/ExactEntropy/Proof.lean`) and `theorem3`, `theorem3'` (`Misc/EntropyRates/Theorem3Proof.lean`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## Theorem 1 -/

/-- **Theorem 1.** For `d ≥ 16`, `B` with `tr B†B = d`, `0 < ‖C‖ ≤ 1/33` and `t ≥ 1`:
`|E S_t − (log d − D(τ))| ≤ |p₃|/p₂ + 3.4 ε² + (1 + τ)³ log d / d`, `τ = κ t`. -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
          ≤ |p B 3| / p B 2 + 3.4 * ε B ^ 2 + (1 + κ B * t) ^ 3 * Real.log d / d

/-! ## Theorem 2 (explicit form) -/

/-- `q = |p₃|/p₂` -/
def q (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := |p B 3| / p B 2

/-- Euler–Maclaurin comparison terms: `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24` -/
def δD (τ : ℝ) : ℝ := (τ ^ 2 - 10 * τ - 2 + 2 * Real.exp (-τ)) / 24

/-- `K(τ) = [|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³] / 720` -/
def K (τ : ℝ) : ℝ :=
  (|6 - τ ^ 4 / 4 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + τ ^ 5 / 5
    + 4 / 3 * (1 - Real.exp (-τ)) * τ ^ 3) / 720

/-- per-step constants `ρ_m = q σ_m + ε²/(1−ε)`, `σ_m = (d(m−1) − 2)/(d² − 4)` (`2 ≤ m ≤ d`) -/
def ρ (B : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) : ℝ :=
  q B * ((d * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4)) + ε B ^ 2 / (1 - ε B)

/-- `η̄ = max_{2 ≤ m ≤ d} (ρ_m + κ(1 + ρ_m)²)` (supremum over the finite, nonempty for `d ≥ 2`, index set) -/
def ηbar (B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ⨆ m : Finset.Icc 2 d, ρ B m + κ B * (1 + ρ B m) ^ 2

/-- `ρ₁ = 2q/(3(d+2)) + ε²/(6(1−ε)³)` -/
def ρ₁ (B : Matrix (Fin d) (Fin d) ℂ) : ℝ := 2 * q B / (3 * (d + 2)) + ε B ^ 2 / (6 * (1 - ε B) ^ 3)

/-- `𝓜 = e^{6τ/d}[(1+τ)² + 8τ³/(3d) + 4τ⁴/d² + (33/5)τε e^{13τε/d²}]` (bounds `E (tr X_t²/d)²`) -/
def Mb (d τ ε : ℝ) : ℝ :=
  Real.exp (6 * τ / d) * ((1 + τ) ^ 2 + 8 * τ ^ 3 / (3 * d) + 4 * τ ^ 4 / d ^ 2
    + 33 / 5 * τ * ε * Real.exp (13 * τ * ε / d ^ 2))

/-- `Λ₀ = −(t/d) log det(B†B)` -/
def Λ₀ (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : ℝ := -((t : ℝ) / d * Real.log (Bᴴ * B).det.re)

/-- `L_𝒜 = d Λ₀ + (d − 1) log(d/2)` -/
def LA (d Λ : ℝ) : ℝ := d * Λ + (d - 1) * Real.log (d / 2)

/-- `c(ε) = ε²/(1−ε) + κ(1 + ε + ε²/(1−ε))²` -/
def cε (B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ε B ^ 2 / (1 - ε B) + κ B * (1 + (ε B + ε B ^ 2 / (1 - ε B))) ^ 2

/-- the simplified right-hand side, valid for `τ ≤ d/8` -/
def RHSsimple (d τ ε q c : ℝ) : ℝ :=
  |δD τ| / d ^ 2 + K τ / d ^ 4 + (q + c) + 1.1 * (q + c) ^ 2 + τ * ε / d ^ 2 + τ * ε ^ 2 / (10 * d)
    + (τ * (2.75 + 2.61 * τ) + τ ^ 2 * (1.16 * τ + 2.27 * Real.log (d / 2))) / d
    + 2.84 * τ ^ 2 * (1 + 0.41 * τ) / d ^ 2

/-- **Theorem 2.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33`, `t ≥ 1`, `τ = κ t`:
`|E S_t − (log d − D(τ))| ≤ |δD|/d² + K/d⁴ + η̄/(1−η̄) + τ(d−1)ρ₁/(2d²) + 2√V(√𝓜 + e⁻¹) + (5 + 4Λ₀ + 4L_𝒜)V`,
and if moreover `τ ≤ d/8`, `|E S_t − (log d − D(τ))| ≤ RHSsimple(d, τ, ε, q, c(ε))`. -/
def Theorem2 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
          ≤ |δD (κ B * t)| / (d : ℝ) ^ 2 + K (κ B * t) / (d : ℝ) ^ 4 + ηbar B / (1 - ηbar B)
            + κ B * t * ((d : ℝ) - 1) * ρ₁ B / (2 * (d : ℝ) ^ 2)
            + 2 * √(Vb d (κ B * t)) * (√(Mb d (κ B * t) (ε B)) + Real.exp (-1))
            + (5 + 4 * Λ₀ B t + 4 * LA d (Λ₀ B t)) * Vb d (κ B * t)
        ∧ (κ B * t ≤ (d : ℝ) / 8 →
          |∫ V, S B t V ∂(pathMeasure t) - (Real.log d - D (κ B * t))|
            ≤ RHSsimple d (κ B * t) (ε B) (q B) (cε B))

/-! ## Theorem 3 (second order in `1/d`, with the first-order `p₃/p₂` term) -/

/-- **Theorem 3.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33` and `t ≥ 1`:
`|E S_t − (log d − D(τ) + (p₃/p₂) φ(τ) + g(τ)/d²)| ≤ 16 ε² + 490 (1 + τ)⁵ / d³`, `τ = κ t`. -/
def Theorem3 : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t →
        |∫ V, S B t V ∂(pathMeasure t)
            - (Real.log d - D (κ B * t) + p B 3 / p B 2 * φ (κ B * t) + g (κ B * t) / (d : ℝ) ^ 2)|
          ≤ 16 * ε B ^ 2 + 490 * (1 + κ B * t) ^ 5 / (d : ℝ) ^ 3

/-! ## Theorem 3' (explicit remainder, `τ ≤ d/8`) -/

/-- `ℓ_τ = 1.134 + log(1+τ)` -/
def ellT (τ : ℝ) : ℝ := 1.134 + Real.log (1 + τ)

/-- `s_τ = 3.25τ + 0.373√τ` -/
def sT (τ : ℝ) : ℝ := 3.25 * τ + 0.373 * √τ

/-- `M_τ = e^{3/4}(1 + 1.19τ)²` -/
def MT (τ : ℝ) : ℝ := Real.exp (3 / 4) * (1 + 1.19 * τ) ^ 2

/-- `R_m(τ) = 1.06 τ s_τ √M_τ + (17.5 + 8.7τ) s_τ² M_τ + 2.83 s_τ^{3/2} M_τ`
(`s^{3/2}` written `s√s`) -/
def Rm (τ : ℝ) : ℝ :=
  1.06 * τ * sT τ * √(MT τ) + (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ
    + 2.83 * (sT τ * √(sT τ)) * MT τ

/-- `R(τ) = 0.084(1+τ)³ + [(0.635ℓ_τ + 3.840)(1+τ)³ + τ³] + K(τ)/16 + R_m(τ)` -/
def Rcoef (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + K τ / 16 + Rm τ

/-- `P(τ) = τ(15.5 + 0.51τ)` -/
def Pt (τ : ℝ) : ℝ := τ * (15.5 + 0.51 * τ)

/-- `R′(τ) = R(τ) + 0.445 P(τ)²` -/
def Rprime (τ : ℝ) : ℝ := Rcoef τ + 0.445 * Pt τ ^ 2

/-- **Theorem 3′.** For `d ≥ 16`, `B` with `tr B†B = d`, `C ≠ 0`, `‖C‖ ≤ 1/33`, `t ≥ 1` and
`τ = κ t ≤ d/8`:
`|E S_t − (log d − D(τ) + (p₃/p₂) φ(τ) + g(τ)/d²)| ≤ 15.4 ε² + τε/(2d²) + R′(τ)/d³`. -/
def Theorem3' : Prop :=
  ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℂ), (Bᴴ * B).trace.re = d → 16 ≤ d →
      ε B ≤ 1 / 33 → 0 < p B 2 →
      ∀ t : ℕ, 1 ≤ t → κ B * t ≤ (d : ℝ) / 8 →
        |∫ V, S B t V ∂(pathMeasure t)
            - (Real.log d - D (κ B * t) + p B 3 / p B 2 * φ (κ B * t) + g (κ B * t) / (d : ℝ) ^ 2)|
          ≤ 15.4 * ε B ^ 2 + κ B * t * ε B / (2 * (d : ℝ) ^ 2) + Rprime (κ B * t) / (d : ℝ) ^ 3

end ExactEntropyStatement
