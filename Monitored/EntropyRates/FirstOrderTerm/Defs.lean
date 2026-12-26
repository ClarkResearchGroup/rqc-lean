import EntropyRates.Coefficient.Defs
import EntropyRates.Covariance.CovComp
import RqcLean.Spectral.PowerSums

/-!
# The first-order term of the mean: scalar definitions

`E S_t = log d − D(τ) − (p₃/p₂)Φ(τ,d) + g(τ)/d² + …`. Definitions only (namespace `FirstOrderTerm`).

* `qs` (`q_s = p₃/p₂`, **signed**), `cE` (`c(ε) = ε′ + κ(1+ε+ε′)²`, `= CleanFromExplicit.cPivot`),
  `etab` (`η̄ = q + c(ε)`), `sig` (`σ_m`), `xm` (`x_m = τ(m−1)/d`), `Phi` (`Φ(τ,d)`);
  `Covariance.Wm` (`W_m`) and `Covariance.zB` (`z_m`) are reused;
* `rho1`, and the Brownian bracket `gammaB`;
* `Pt` (`P(τ) = τ(15.5 + 0.51τ)`).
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

/-- `ρ₁(m) = (m−1)²/(m(m−2))` -/
def rho1 (m : ℕ) : ℝ := ((m : ℝ) - 1) ^ 2 / ((m : ℝ) * ((m : ℝ) - 2))

/-- the Brownian bracket `γ_m^B = ρ₁θ_B − 1` -/
def gammaB (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := rho1 m * Covariance.thetaB d τ - 1

/-- `P(τ) = τ(15.5 + 0.51τ)` -/
def Pt (τ : ℝ) : ℝ := τ * (15.5 + 0.51 * τ)

end FirstOrderTerm
