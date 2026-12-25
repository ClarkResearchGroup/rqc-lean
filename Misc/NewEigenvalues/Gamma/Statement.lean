import Mathlib

/-!
# Gamma-function identities, arcsine moments and the A-symbol (note §6.1, §5.5): statements

Note: `NewEigenvalues/note/main.tex`, §6.1 (layer A) and the corner mass `m(p)` of §5.5. This file
imports only Mathlib and is the audit surface. Proofs are in `Misc/NewEigenvalues/Gamma/Proof.lean`.

## Main definitions

* `betaR a b = Γ(a)Γ(b)/Γ(a+b)` (real Beta function, as in the note's conventions).
* `cornerDensity β x = (3/4)(1-x)^{-1/2} √((β+x)/β)`, the density of the corner measure `μ` of §5.5.
* `arcsineDensity g = 1/(π √(g(1-g)))`.
* `mA q = E[g^{1/2-q}] E[x^{1/2+q}]` for independent arcsine `g, x` (Prop. 6.3).

## Main statements

* `GammaIdentity`, `GammaIdentityCenter`, `TanRatioGt`, `CornerMassGe` (Prop. 6.1).
* `BetaHalfLine`, `BetaUnit`, `CornerMass`: the two Beta integrals of Thm. 5.8(b), step 4, and
  `m(p) = (3/4) B(1/2,p-1) B(2-p,1/2)` (§5.5).
* `ArcsineMoment`, `ArcsineMomentReal`, `ArcsineMass`, `ArcsineMean` (Lemma 6.2).
* `ASymbol`, `ASymbolImag`, `ASymbolZero`, `CothBound`, `ASymbolBound`, `ASymbolSup` (Prop. 6.3).
  `CothBound` is proved directly, not through the Mittag-Leffler expansion (F5) the note uses.
-/

open MeasureTheory Real Complex

noncomputable section

namespace NewEigenvalues

/-- The real Beta function `B(a,b) = Γ(a)Γ(b)/Γ(a+b)`. -/
def betaR (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

/-- Prop. 6.1: `(3/4) B(1/2,p-1) B(2-p,1/2) = (3π/4) tan(πq)/q`, `q = p - 3/2 ≠ 0`. -/
def GammaIdentity : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 → p ≠ 3 / 2 →
    3 / 4 * betaR (1 / 2) (p - 1) * betaR (2 - p) (1 / 2) =
      3 * π / 4 * (Real.tan (π * (p - 3 / 2)) / (p - 3 / 2))

/-- Prop. 6.1 at `q = 0`. -/
def GammaIdentityCenter : Prop :=
  3 / 4 * betaR (1 / 2) (1 / 2) * betaR (1 / 2) (1 / 2) = 3 * π ^ 2 / 4

/-- Prop. 6.1: `tan(πq)/q > π` for `0 < |q| < 1/2`. -/
def TanRatioGt : Prop :=
  ∀ q : ℝ, q ≠ 0 → |q| < 1 / 2 → π < Real.tan (π * q) / q

/-- Prop. 6.1: `m(p) ≥ 3π²/4`, with equality only at `p = 3/2`. -/
def CornerMassGe : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 →
    3 * π ^ 2 / 4 ≤ 3 / 4 * betaR (1 / 2) (p - 1) * betaR (2 - p) (1 / 2) ∧
    (3 / 4 * betaR (1 / 2) (p - 1) * betaR (2 - p) (1 / 2) = 3 * π ^ 2 / 4 ↔ p = 3 / 2)

/-- `∫₀^∞ l^{-1/2} (l+c)^{1/2-p} dl = c^{1-p} B(1/2, p-1)` (Thm. 5.8(b), step 4). -/
def BetaHalfLine : Prop :=
  ∀ c p : ℝ, 0 < c → 1 < p →
    ∫ l in Set.Ioi (0 : ℝ), l ^ (-(1 / 2 : ℝ)) * (l + c) ^ (1 / 2 - p) =
      c ^ (1 - p) * betaR (1 / 2) (p - 1)

/-- `∫₀¹ x^{1-p} (1-x)^{-1/2} dx = B(2-p, 1/2)` (Thm. 5.8(b), step 4). -/
def BetaUnit : Prop :=
  ∀ p : ℝ, p < 2 →
    ∫ x in (0 : ℝ)..1, x ^ (1 - p) * (1 - x) ^ (-(1 / 2 : ℝ)) = betaR (2 - p) (1 / 2)

/-- The density of the corner measure `μ(dβ dx)` of §5.5 on `(0,∞) × (0,1)`. -/
def cornerDensity (β x : ℝ) : ℝ := 3 / 4 * (1 - x) ^ (-(1 / 2 : ℝ)) * Real.sqrt ((β + x) / β)

/-- §5.5: `m(p) = ∫ (β+x)^{-p} dμ = (3/4) B(1/2,p-1) B(2-p,1/2)` for `1 < p < 2`. -/
def CornerMass : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 →
    ∫ x in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioi (0 : ℝ), cornerDensity β x * (β + x) ^ (-p) =
      3 / 4 * betaR (1 / 2) (p - 1) * betaR (2 - p) (1 / 2)

/-- The arcsine density on `(0,1)`. -/
def arcsineDensity (g : ℝ) : ℝ := 1 / (π * Real.sqrt (g * (1 - g)))

/-- Lemma 6.2 (complex exponents): `E g^c = Γ(c+1/2)/(√π Γ(c+1))` for `Re c > -1/2`. -/
def ArcsineMoment : Prop :=
  ∀ c : ℂ, -1 / 2 < c.re →
    ∫ g in (0 : ℝ)..1, (g : ℂ) ^ c * (arcsineDensity g : ℂ) =
      Complex.Gamma (c + 1 / 2) / ((Real.sqrt π : ℂ) * Complex.Gamma (c + 1))

/-- Lemma 6.2 (real exponents). -/
def ArcsineMomentReal : Prop :=
  ∀ c : ℝ, -1 / 2 < c →
    ∫ g in (0 : ℝ)..1, g ^ c * arcsineDensity g =
      Real.Gamma (c + 1 / 2) / (Real.sqrt π * Real.Gamma (c + 1))

/-- The arcsine law is a probability density. -/
def ArcsineMass : Prop := ∫ g in (0 : ℝ)..1, arcsineDensity g = 1

/-- Lemma 6.2: `E g = 1/2`. -/
def ArcsineMean : Prop := ∫ g in (0 : ℝ)..1, g * arcsineDensity g = 1 / 2

/-- The A-symbol `m_A(q) = E[g^{1/2-q}] E[x^{1/2+q}]` (Prop. 6.3). -/
def mA (q : ℂ) : ℂ :=
  (∫ g in (0 : ℝ)..1, (g : ℂ) ^ (1 / 2 - q) * (arcsineDensity g : ℂ)) *
    (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (1 / 2 + q) * (arcsineDensity x : ℂ))

/-- Prop. 6.3: `m_A(q) = q cot(πq) / (π(1/4 - q²))` for `|Re q| < 1/2`, `q ≠ 0`. -/
def ASymbol : Prop :=
  ∀ q : ℂ, |q.re| < 1 / 2 → q ≠ 0 →
    mA q = q * Complex.cot (π * q) / (π * (1 / 4 - q ^ 2))

/-- Prop. 6.3 at `q = iy`: `m_A(iy) = y coth(πy) / (π(y² + 1/4))`. -/
def ASymbolImag : Prop :=
  ∀ y : ℝ, y ≠ 0 →
    mA (y * Complex.I) =
      ((y * Real.cosh (π * y) / Real.sinh (π * y)) / (π * (y ^ 2 + 1 / 4)) : ℝ)

/-- Prop. 6.3 at `q = 0`: `m_A(0) = 4/π²`. -/
def ASymbolZero : Prop := mA 0 = 4 / π ^ 2

/-- `coth z ≤ 1/z + z/3` for `z > 0` (used in Prop. 6.3). -/
def CothBound : Prop :=
  ∀ z : ℝ, 0 < z → Real.cosh z / Real.sinh z ≤ 1 / z + z / 3

/-- Prop. 6.3: `y coth(πy) / (y² + 1/4) ≤ 4/π` for `y ≠ 0` (at `y = 0` the limit is `4/π`; see
`ASymbolSup`). -/
def ASymbolBound : Prop :=
  ∀ y : ℝ, y ≠ 0 → y * Real.cosh (π * y) / Real.sinh (π * y) / (y ^ 2 + 1 / 4) ≤ 4 / π

/-- Prop. 6.3: `(3π²/4) sup_y |m_A(iy)| = 3`, attained at `y = 0`. -/
def ASymbolSup : Prop :=
  (∀ y : ℝ, 3 * π ^ 2 / 4 * ‖mA (y * Complex.I)‖ ≤ 3) ∧ 3 * π ^ 2 / 4 * ‖mA 0‖ = 3

end NewEigenvalues
