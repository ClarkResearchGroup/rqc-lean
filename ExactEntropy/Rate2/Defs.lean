import ExactEntropy.Rate.Defs
import ExactEntropy.EulerMaclaurin
import RqcLean.Spectral.PowerSums
import ExactEntropy.FluctSimple
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note 2 (`notes/rate_note2/rate_note2.tex`): scalar definitions

The second-order expansion `E S_t = log d − D(τ) + g(τ)/d² + O(q + ε² + R(τ)/d³)`.
Everything here is a definition (no lemmas), so that the other `Rate2/*` files can state their
results without importing each other. Namespace `Rate2` (the rate note's `Rate` is reused, not changed).

* §1 (l. 83–103): `Ein`, `cfun` (`c(τ)`), `ffun` (`f(τ)`), `g` (`g(τ)`), `ellT` (`ℓ_τ`), `sT` (`s_τ`),
  `MT` (`M_τ`), `Rm` (`R_m(τ)`, Prop. 2.3), `Rcoef` (`R(τ)`, Theorem 1);
* §3 (l. 198–203, 279–283): Weyl dimensions `nW2 … nW111`, bulk weights `w2`, `w11` (1-indexed `m`),
  Brownian exponents `Lam3 … LamE` (`Λ` at the partition labels and at `e₁+2e₂`) and derivatives
  `ellA … ellD` (`ℓ_a … ℓ_d`);
* §5 (l. 456–466): degree-3 Haar moments `h3, k3, g3, l3, f3, k111` (as functions of `d` and `p₃`),
  `omg` (`ω = κ/d`), `epsP` (`ε' = ε²/(1−ε)`), `qq` (`q = |p₃|/p₂`).
-/

open Real

noncomputable section

namespace Rate2

/-! ## §1: the functions of `τ` -/

/-- `Ein(τ) = ∫₀^τ (1 − e^{−s})/s ds = −∫₀¹ g_τ(u) du` (so `EulerMaclaurin.D τ = Ein τ − 1 + (1−e^{−τ})/τ`) -/
def Ein (τ : ℝ) : ℝ := -∫ u in (0 : ℝ)..1, Rqc.EulerMaclaurin.g τ u

/-- `c(τ) = (τ²/2) Ein(τ) + τ²/4 + τ − 1/2 + (1−τ)e^{−τ}/2` (rate note, Rem. 4.3) -/
def cfun (τ : ℝ) : ℝ := τ ^ 2 / 2 * Ein τ + τ ^ 2 / 4 + τ - 1 / 2 + (1 - τ) * exp (-τ) / 2

/-- `f(τ) = (τ² + τ − 1 + e^{−τ})/2` (the limit of `d² F`, Corollary 1.3) -/
def ffun (τ : ℝ) : ℝ := (τ ^ 2 + τ - 1 + exp (-τ)) / 2

/-- `g(τ) = (11τ² + 22τ − 10 + 10e^{−τ})/24`, the `d⁻²` coefficient (eq. (g)) -/
def g (τ : ℝ) : ℝ := (11 * τ ^ 2 + 22 * τ - 10 + 10 * exp (-τ)) / 24

/-- `ℓ_τ = 1.134 + log(1+τ)` (the bound for `|σ|`, `Rate.abs_sigmaCov_le`) -/
def ellT (τ : ℝ) : ℝ := 1.134 + log (1 + τ)

/-- `s_τ = 3.25τ + 0.373√τ` -/
def sT (τ : ℝ) : ℝ := 3.25 * τ + 0.373 * √τ

/-- `M_τ = e^{3/4}(1 + 1.19τ)²` (upper bound for `ℳ = FluctSimple.Mb d τ ε`) -/
def MT (τ : ℝ) : ℝ := exp (3 / 4) * (1 + 1.19 * τ) ^ 2

/-- Prop. 2.3: `R_m(τ) = 1.06 τ s_τ √M_τ + (17.5 + 8.7τ) s_τ² M_τ + 2.83 s_τ^{3/2} M_τ`
(`s^{3/2}` written `s √s`) -/
def Rm (τ : ℝ) : ℝ :=
  1.06 * τ * sT τ * √(MT τ) + (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ + 2.83 * (sT τ * √(sT τ)) * MT τ

/-- Theorem 1: `R(τ) = 0.084(1+τ)³ + [(0.635ℓ_τ + 3.840)(1+τ)³ + τ³] + K(τ)/16 + R_m(τ)` -/
def Rcoef (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + EulerMaclaurin.K τ / 16
    + Rm τ

/-! ## §3: Weyl dimensions, bulk weights, Brownian exponents -/

/-- `n_{(2)} = d(d+1)/2` -/
def nW2 (D : ℝ) : ℝ := D * (D + 1) / 2
/-- `n_{(1,1)} = d(d−1)/2` -/
def nW11 (D : ℝ) : ℝ := D * (D - 1) / 2
/-- `n_{(3)} = d(d+1)(d+2)/6` -/
def nW3 (D : ℝ) : ℝ := D * (D + 1) * (D + 2) / 6
/-- `n_{(2,1)} = d(d²−1)/3` -/
def nW21 (D : ℝ) : ℝ := D * (D ^ 2 - 1) / 3
/-- `n_{(1³)} = d(d−1)(d−2)/6` -/
def nW111 (D : ℝ) : ℝ := D * (D - 1) * (D - 2) / 6

/-- Lemma 3.2, `μ = (2)`, `m ≥ 3` (note's 1-indexed `m`): `c^{(2)′}_m = −n_{(2)} m(d−m+1)/((m+1)(m−2))` -/
def w2 (d m : ℕ) : ℝ :=
  -(nW2 d * ((m : ℝ) * ((d : ℝ) - m + 1)) / (((m : ℝ) + 1) * ((m : ℝ) - 2)))

/-- Lemma 3.2, `μ = (1,1)`, `m ≥ 4`: `c^{(11)′}_m = −n_{(1,1)} (m−2)(d−m+1)/(m(m−3))` -/
def w11 (d m : ℕ) : ℝ :=
  -(nW11 d * (((m : ℝ) - 2) * ((d : ℝ) - m + 1)) / ((m : ℝ) * ((m : ℝ) - 3)))

/-- `Λ((3)) = 3(d−1)/d²` -/
def Lam3 (D : ℝ) : ℝ := 3 * (D - 1) / D ^ 2
/-- `Λ((2,1)) = −3/d²` -/
def Lam21 (D : ℝ) : ℝ := -3 / D ^ 2
/-- `Λ((1³)) = −3(d+1)/d²` -/
def Lam111 (D : ℝ) : ℝ := -(3 * (D + 1)) / D ^ 2
/-- `Λ(e₁ + 2e₂) = −(d+3)/d²` -/
def LamE (D : ℝ) : ℝ := -(D + 3) / D ^ 2

/-- `ℓ_a = 5(d−1)/(2d²)` (label `δ + (n+2)e₁`) -/
def ellA (D : ℝ) : ℝ := 5 * (D - 1) / (2 * D ^ 2)
/-- `ℓ_b = −(1/d)(1/2 + 5/(2d))` (label `δ + 2e₁ + ne₂`) -/
def ellB (D : ℝ) : ℝ := -(1 / D) * (1 / 2 + 5 / (2 * D))
/-- `ℓ_c = (1/d)(3/2 − 5/(2d))` (label `δ + (n+1)e₁ + e₂`) -/
def ellC (D : ℝ) : ℝ := (1 / D) * (3 / 2 - 5 / (2 * D))
/-- `ℓ_d = −(1/d)(3/2 + 5/(2d))` (label `δ + e₁ + e₂ + ne₃`) -/
def ellD (D : ℝ) : ℝ := -(1 / D) * (3 / 2 + 5 / (2 * D))

/-! ## §5: degree-three Haar moments (`C̃ = UCU†`, `tr C = 0`) -/

/-- `h₃ = E C̃_{aa}³ = 2p₃/(d(d+1)(d+2))` -/
def h3 (d : ℕ) (c : Fin d → ℝ) : ℝ := 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2))
/-- `k₃ = E C̃_{aa}²C̃_{bb} = −h₃/(d−1)` -/
def k3 (d : ℕ) (c : Fin d → ℝ) : ℝ := -(h3 d c / ((d : ℝ) - 1))
/-- `g₃ = E C̃_{aa}|C̃_{ab}|² = p₃/((d²−1)(d+2))` -/
def g3 (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.p c 3 / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
/-- `l₃ = E C̃_{cc}|C̃_{ab}|² = −2g₃/(d−2)` -/
def l3 (d : ℕ) (c : Fin d → ℝ) : ℝ := -(2 * g3 d c / ((d : ℝ) - 2))
/-- `f₃ = E C̃_{ab}C̃_{bc}C̃_{ca} = d p₃/((d−2)(d²−1)(d+2))` -/
def f3 (d : ℕ) (c : Fin d → ℝ) : ℝ :=
  (d : ℝ) * Rqc.PowerSums.p c 3 / (((d : ℝ) - 2) * ((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2))
/-- the new moment `k₁₁₁ = E C̃₁₁C̃₂₂C̃₃₃ = 2h₃/((d−1)(d−2))` -/
def k111 (d : ℕ) (c : Fin d → ℝ) : ℝ := 2 * h3 d c / (((d : ℝ) - 1) * ((d : ℝ) - 2))

/-- `ω = κ/d = E|C̃_{ab}|²` -/
def omg (d : ℕ) (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.κ d c / d
/-- `ε' = ε²/(1−ε)` -/
def epsP {d : ℕ} (c : Fin d → ℝ) : ℝ := Rqc.PowerSums.ε c ^ 2 / (1 - Rqc.PowerSums.ε c)
/-- `q = |p₃|/p₂` -/
def qq {d : ℕ} (c : Fin d → ℝ) : ℝ := |Rqc.PowerSums.p c 3| / Rqc.PowerSums.p c 2

end Rate2
