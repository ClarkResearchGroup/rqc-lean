import EntropyRates.Coefficient.ExactT2
import EntropyRates.Covariance.CovComp
import RqcLean.Spectral.PowerSums

/-!
# Rate note 3 (`notes/rate_note3/rate_note3.tex`): scalar definitions

The expansion `E S_t = log d − D(τ) − (p₃/p₂)Φ(τ,d) + g(τ)/d² + Err`, `|Err| ≤ 15.4ε² + R′(τ)/d³`.
Definitions only (namespace `FirstOrderTerm`); everything of `Coefficient.Defs` is reused.

* §1 (l. 70–88): `qs` (`q_s = p₃/p₂`, **signed**), `cE` (`c(ε) = ε′ + κ(1+ε+ε′)²`, `= CleanFromExplicit.cPivot`),
  `etab` (`η̄ = q + c(ε)`), `sig` (`σ_m`), `xm` (`x_m = τ(m−1)/d`), `Phi` (`Φ(τ,d)`, v2 Rem. 43);
  `Covariance.Wm` (`W_m`) and `Covariance.zB` (`z_m`) are reused;
* §5 (l. 195–206): `rho2`, `rho11`, `rho1`, `P2`, `P11`, the Brownian brackets `B0`, `betaB`, `gammaB`;
* §9 (l. 96, 390): `Pt` (`P(τ) = τ(15.5 + 0.51τ)`), `Rprime` (`R′ = R + 0.445P²`).
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

/-- `q_s = p₃/p₂` (signed) -/
def qs {d : ℕ} (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.p c 3 / Rqc.PowerSums.p c 2

/-- `c(ε) = ε²/(1−ε) + κ(1 + ε + ε²/(1−ε))²` (v2 Cor. 42; `= CleanFromExplicit.cPivot ε κ (ε + ε′)`) -/
def cE (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  CleanFromExplicit.cPivot (Rqc.PowerSums.ε c) (Rqc.PowerSums.κ d c) (Rqc.PowerSums.ε c + Coefficient.epsP c)

/-- `η̄ = q + c(ε)` -/
def etab (d : ℕ) (c : Fin d → ℝ) : ℝ := Coefficient.qq c + cE d c

/-- `σ_m = (d(m−1) − 2)/(d² − 4)` (1-indexed `m`) -/
def sig (d m : ℕ) : ℝ := ((d : ℝ) * ((m : ℝ) - 1) - 2) / ((d : ℝ) ^ 2 - 4)

/-- `x_m = τ(m−1)/d` -/
def xm (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := τ * ((m : ℝ) - 1) / d

/-- eq. (Phi): `Φ(τ,d) = −τ(d−1)/(3d²(d+2)) − (τ/d²) Σ_{j=1}^{d−1} (d−j)(dj−2)/(d²−4) e^{−τj/d}` -/
def Phi (τ : ℝ) (d : ℕ) : ℝ :=
  -(τ * ((d : ℝ) - 1) / (3 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)))
    - τ / (d : ℝ) ^ 2 * ∑ j ∈ Icc 1 (d - 1),
        ((d : ℝ) - j) * (((d : ℝ) * j - 2) / ((d : ℝ) ^ 2 - 4)) * exp (-τ * j / d)

/-- `ρ₂(m) = m(m−1)/((m+1)(m−2))` -/
def rho2 (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) - 1) / (((m : ℝ) + 1) * ((m : ℝ) - 2))
/-- `ρ₁₁(m) = (m−1)(m−2)/(m(m−3))` -/
def rho11 (m : ℕ) : ℝ := ((m : ℝ) - 1) * ((m : ℝ) - 2) / ((m : ℝ) * ((m : ℝ) - 3))
/-- `ρ₁(m) = (m−1)²/(m(m−2))` -/
def rho1 (m : ℕ) : ℝ := ((m : ℝ) - 1) ^ 2 / ((m : ℝ) * ((m : ℝ) - 2))

/-- `P₂ = (d+1)/(2d)` -/
def P2 (D : ℝ) : ℝ := (D + 1) / (2 * D)
/-- `P₁₁ = (d−1)/(2d)` -/
def P11 (D : ℝ) : ℝ := (D - 1) / (2 * D)

/-- Lemma 5.2 (i): `B₀ = P₂Θ₂ + P₁₁Θ₁₁ − 2θ_B + 1` -/
def B0 (d : ℕ) (τ : ℝ) : ℝ :=
  P2 d * Coefficient.Theta2B d τ + P11 d * Coefficient.Theta11B d τ - 2 * Covariance.thetaB d τ + 1

/-- the Brownian bracket `β_m^B = P₂ρ₂Θ₂ + 1_{m≥4}P₁₁ρ₁₁Θ₁₁ − 2ρ₁θ_B + 1` -/
def betaB (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ :=
  P2 d * rho2 m * Coefficient.Theta2B d τ + (if 4 ≤ m then P11 d * rho11 m * Coefficient.Theta11B d τ else 0)
    - 2 * rho1 m * Covariance.thetaB d τ + 1

/-- the Brownian bracket `γ_m^B = ρ₁θ_B − 1` -/
def gammaB (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := rho1 m * Covariance.thetaB d τ - 1

/-- `P(τ) = τ(15.5 + 0.51τ)` -/
def Pt (τ : ℝ) : ℝ := τ * (15.5 + 0.51 * τ)

/-- `R′(τ) = R(τ) + 0.445 P(τ)²` -/
def Rprime (τ : ℝ) : ℝ := Coefficient.Rcoef τ + 0.445 * Pt τ ^ 2

end FirstOrderTerm
