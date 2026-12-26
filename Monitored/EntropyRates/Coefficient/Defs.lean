import ExactEntropy.Setting
import EntropyRates.Covariance.Defs
import ExactEntropy.EulerMaclaurin
import RqcLean.Spectral.PowerSums
import ExactEntropy.FluctSimple
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# The coefficient `g(τ)` of the second-order mean: scalar definitions

`E S_t = log d − D(τ) + g(τ)/d² + …`. Everything here is a definition (namespace `Coefficient`).

* `Ein`, `cfun` (`c(τ)`, the limit of `d² Cov(D̂,Z)`), `ffun` (`f(τ)`), `g` (`g(τ)`), `ellT` (`ℓ_τ`), `sT` (`s_τ`),
  `MT` (`M_τ`);
* `epsP` (`ε' = ε²/(1−ε)`), `qq` (`q = |p₃|/p₂`), `tau3` (`τ = κt` for `d = k + 3`); the degree-3 Haar moments
  `h3, k3, g3, l3, f3, k111` (as functions of `d` and `p₃`) and `omg` (`ω = κ/d`) are in
  `RqcLean/Haar/DiagMoments.lean` (`Rqc.DiagMoments`).
-/

open Real

noncomputable section

namespace Coefficient

/-! ## §1: the functions of `τ` -/

/-- `Ein(τ) = ∫₀^τ (1 − e^{−s})/s ds = −∫₀¹ g_τ(u) du` (so `EulerMaclaurin.D τ = Ein τ − 1 + (1−e^{−τ})/τ`) -/
def Ein (τ : ℝ) : ℝ := -∫ u in (0 : ℝ)..1, EulerMaclaurin.g τ u

/-- `c(τ) = (τ²/2) Ein(τ) + τ²/4 + τ − 1/2 + (1−τ)e^{−τ}/2` (rate note, Rem. 4.3) -/
def cfun (τ : ℝ) : ℝ := τ ^ 2 / 2 * Ein τ + τ ^ 2 / 4 + τ - 1 / 2 + (1 - τ) * exp (-τ) / 2

/-- `f(τ) = (τ² + τ − 1 + e^{−τ})/2` (the limit of `d² F`, Corollary 1.3) -/
def ffun (τ : ℝ) : ℝ := (τ ^ 2 + τ - 1 + exp (-τ)) / 2

/-- `g(τ) = (11τ² + 22τ − 10 + 10e^{−τ})/24`, the `d⁻²` coefficient (eq. (g)) -/
def g (τ : ℝ) : ℝ := (11 * τ ^ 2 + 22 * τ - 10 + 10 * exp (-τ)) / 24

/-- `ℓ_τ = 1.134 + log(1+τ)` (the bound for `|σ|`, `Covariance.abs_sigmaCov_le`) -/
def ellT (τ : ℝ) : ℝ := 1.134 + log (1 + τ)

/-- `s_τ = 3.25τ + 0.373√τ` -/
def sT (τ : ℝ) : ℝ := 3.25 * τ + 0.373 * √τ

/-- `M_τ = e^{3/4}(1 + 1.19τ)²` (upper bound for `ℳ = FluctSimple.Mb d τ ε`) -/
def MT (τ : ℝ) : ℝ := exp (3 / 4) * (1 + 1.19 * τ) ^ 2

/-! ## §5: error terms (the degree-three moment constants are in `RqcLean/Haar/DiagMoments.lean`) -/

/-- `ε' = ε²/(1−ε)` -/
def epsP {d : ℕ} (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c)
/-- `q = |p₃|/p₂` -/
def qq {d : ℕ} (c : Fin d → ℝ) : ℝ := |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2

/-- `τ = κt` for the step matrix, `d = k + 3` -/
abbrev tau3 {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) (t : ℕ) : ℝ :=
  Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t

end Coefficient
