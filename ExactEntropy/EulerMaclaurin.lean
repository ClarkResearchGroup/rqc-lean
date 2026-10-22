import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import RqcLean.Analysis.EulerMaclaurin
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# Theorem EDbound: the Euler–Maclaurin expansion of `EDEM(τ,d)`

For `τ > 0`, `d ≥ 1`, with `H_d = Σ_{i=1}^d 1/i`,

  `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`,

the main theorem `EDbound` states `|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ K(τ)/d⁴` with

  `D(τ)  = −∫_0^1 g − 1 + (1 − e^{−τ})/τ`   (`g(u) = (e^{−τu} − 1)/u`; classically
           `∫_0^1 g = −(γ + log τ + E₁(τ))`, which is *not* proved here),
  `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24`,
  `K(τ)  = (1/720)[|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³]`.

The analytic tools (the Euler–Maclaurin formula `Rqc.EulerMaclaurin.euler_maclaurin_eq/bound`, `phi_tail`,
the kernel `g`) are in `RqcLean/Analysis/EulerMaclaurin.lean`; this file holds `EDEM`, its exact
finite formula `EDEM_exact`, and the assembly: `EDbound_of_integral_bound` proves the expansion for any bound `M`
of `∫₀¹ |g⁗|` (remainder `(|6 − τ⁴/4 − e^{−τ}(6+6τ+3τ²+τ³)| + M + (4/3)(1 − e^{−τ})τ³)/(720 d⁴)`), `EDbound` is
its case `M = τ⁵/5`, and `EDbound_tilde` (`ExactEntropy/EulerMaclaurinJ.lean`) its case `M = J(τ)`.  The
hypothesis `d ≥ τ/π` of the paper is not needed (`phi_tail` holds for all `x > 0`), and `d = 1` is allowed.
-/

open Real Finset MeasureTheory
open Rqc.EulerMaclaurin

noncomputable section

namespace EulerMaclaurin

/-- `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`. -/
def EDEM (τ : ℝ) (d : ℕ) : ℝ :=
  H d - 1 + τ * (d - 1) / (2 * d ^ 2)
    - (1 / d) * ∑ j ∈ Icc 1 (d - 1), ((d : ℝ) - j) / j * exp (-τ * j / d)

/-- The exact formula for `EDEM` after cancelling `H_d` (the display before (5) in the proof of
Theorem EDbound):
`EDEM = −1 + τ(d−1)/(2d²) − (1/d) Σ_{i=1}^d g(i/d) + e^{−τ}/d + (−1/d + (1 − e^{−τ}) φ(τ/d)/τ)`. -/
theorem EDEM_exact (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    EDEM τ d = -1 + τ * (d - 1) / (2 * d ^ 2) - (1 / d) * ∑ i ∈ Icc 1 d, g τ (i / d)
      + exp (-τ) / d + (-1 / d + (1 - exp (-τ)) * φ (τ / d) / τ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hexp : ∀ j : ℕ, exp (-τ * j / d) = exp (-τ / d) ^ j := fun j => by
    rw [← exp_nat_mul]; congr 1; ring
  have hrd : exp (-τ / d) ^ d = exp (-τ) := by
    rw [← exp_nat_mul]; congr 1; field_simp
  unfold EDEM
  rw [sum_congr rfl (fun j _ => by rw [hexp j]), sum_weights, Φ_pred _ _ hd, Φ_eq τ d hd, hrd,
    ← Γ_eq τ d hτ hd]
  field_simp
  ring

/-! ## Theorem EDbound -/

/-- `D(τ) := −∫_0^1 g − 1 + (1 − e^{−τ})/τ`.  Classically `∫_0^1 g(u) du = −(γ + log τ + E₁(τ))`
(`E₁` the exponential integral, `γ` Euler's constant), so this is the paper's
`D(τ) = γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ`; that classical identity is not proved here. -/
def D (τ : ℝ) : ℝ := -(∫ u in (0 : ℝ)..1, g τ u) - 1 + (1 - exp (-τ)) / τ

/-- `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24`. -/
def δD (τ : ℝ) : ℝ := (τ ^ 2 - 10 * τ - 2 + 2 * exp (-τ)) / 24

/-- `K(τ) = (1/720)[|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³]`. -/
def K (τ : ℝ) : ℝ :=
  1 / 720 * (|6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + τ ^ 5 / 5
    + 4 / 3 * (1 - exp (-τ)) * τ ^ 3)

/-- **Theorem EDbound, from a bound on the Euler–Maclaurin remainder.**  If `∫₀¹ |g⁗| ≤ M` then for `τ > 0`
and `d ≥ 1`,
`|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ (|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + M + (4/3)(1 − e^{−τ})τ³)/(720 d⁴)`.
`EDbound` is the case `M = τ⁵/5` and `EDbound_tilde` (`EulerMaclaurinJ.lean`) the case `M = J(τ) = ∫₀¹ |g⁗|`. -/
theorem EDbound_of_integral_bound (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) {M : ℝ}
    (hM : ∫ x in (0 : ℝ)..1, |iteratedDeriv 4 (g τ) x| ≤ M) :
    |EDEM τ d - D τ - δD τ / d ^ 2|
      ≤ 1 / 720 * (|6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + M
        + 4 / 3 * (1 - exp (-τ)) * τ ^ 3) / d ^ 4 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- Stage 1: the exact finite formula
  have h1 := EDEM_exact τ d hτ hd
  -- Stage 4 applied to `g` (Stage 2 supplies the smoothness)
  have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (g τ) (iteratedDeriv 1 (g τ) x) x :=
    fun x _ => by
      have := hasDerivAt_iteratedDeriv_g τ 0 x
      rwa [iteratedDeriv_zero] at this
  have hEM := euler_maclaurin_eq (f := g τ) (f1 := iteratedDeriv 1 (g τ))
    (f2 := iteratedDeriv 2 (g τ)) (f3 := iteratedDeriv 3 (g τ)) (f4 := iteratedDeriv 4 (g τ)) hg0 (fun x _ => hasDerivAt_iteratedDeriv_g τ 1 x)
    (fun x _ => hasDerivAt_iteratedDeriv_g τ 2 x) (fun x _ => hasDerivAt_iteratedDeriv_g τ 3 x)
    (continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR := euler_maclaurin_bound (f4 := iteratedDeriv 4 (g τ))
    (continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR' : |EMrem (iteratedDeriv 4 (g τ)) d| ≤ 1 / 720 / d ^ 4 * M :=
    hR.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  -- Stage 3: the Bernoulli tail of `φ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, φ (τ / d) = 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ :=
    ⟨φ (τ / d) - 1 - τ / d / 2 - (τ / d) ^ 2 / 12, by ring⟩
  have hρb : |ρ| ≤ 4 / 3 * (τ / d) ^ 4 / 720 := by
    have := phi_tail (τ / d) (by positivity)
    rwa [hρ, show 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ - 1 - τ / d / 2 - (τ / d) ^ 2 / 12 = ρ
      by ring] at this
  -- boundary values of `g, g', g'''`
  have v0 : g τ 0 = -τ := g_zero τ
  have v1 : g τ 1 = exp (-τ) - 1 := g_one τ
  have v10 : iteratedDeriv 1 (g τ) 0 = τ ^ 2 / 2 := by rw [iteratedDeriv_g_zero]; push_cast; ring
  have v11 : iteratedDeriv 1 (g τ) 1 = 1 - exp (-τ) * (1 + τ) := by
    rw [iteratedDeriv_one_g τ one_ne_zero, g1]; simp
  have v30 : iteratedDeriv 3 (g τ) 0 = τ ^ 4 / 4 := by rw [iteratedDeriv_g_zero]; push_cast; ring
  have v31 : iteratedDeriv 3 (g τ) 1 = -6 * (exp (-τ) * (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) - 1) := by
    rw [iteratedDeriv_three_g τ one_ne_zero, g3]; simp
  -- collecting the orders `d⁰, d⁻¹, d⁻²` (they give `D`, `0`, `δD`)
  have hdec : EDEM τ d - D τ - δD τ / d ^ 2
      = (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - EMrem (iteratedDeriv 4 (g τ)) d + (1 - exp (-τ)) / τ * ρ := by
    rw [h1, hEM, hρ, v0, v1, v10, v11, v30, v31]
    unfold D δD
    field_simp
    ring
  rw [hdec]
  have hE : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (1 - exp (-τ)) / τ := by apply div_nonneg <;> linarith
  have t1 : ∀ X Y Z : ℝ, |X - Y + Z| ≤ |X| + |Y| + |Z| := fun X Y Z => by
    have := abs_add_three X (-Y) Z
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have t2 := mul_le_mul_of_nonneg_left hρb hc
  have hK : |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| / (720 * d ^ 4)
      + 1 / 720 / d ^ 4 * M + (1 - exp (-τ)) / τ * (4 / 3 * (τ / d) ^ 4 / 720)
      = 1 / 720 * (|6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + M
        + 4 / 3 * (1 - exp (-τ)) * τ ^ 3) / d ^ 4 := by
    field_simp
  calc |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - EMrem (iteratedDeriv 4 (g τ)) d + (1 - exp (-τ)) / τ * ρ|
      ≤ |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)|
        + |EMrem (iteratedDeriv 4 (g τ)) d| + |(1 - exp (-τ)) / τ * ρ| := t1 _ _ _
    _ = |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| / (720 * d ^ 4)
        + |EMrem (iteratedDeriv 4 (g τ)) d| + (1 - exp (-τ)) / τ * |ρ| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 720 * d ^ 4), abs_mul,
          abs_of_nonneg hc]
    _ ≤ _ := by rw [← hK]; linarith

/-- **Theorem EDbound.**  For `τ > 0` and `d ≥ 1`,
`|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ K(τ)/d⁴`.
(The paper assumes `d ≥ max(2, τ/π)`; the condition `d ≥ τ/π` is not needed because the
Bernoulli-tail bound `phi_tail` holds for all `x > 0`.) -/
theorem EDbound (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EDEM τ d - D τ - δD τ / d ^ 2| ≤ K τ / d ^ 4 :=
  EDbound_of_integral_bound τ hτ d hd (integral_abs_g4_le τ hτ)

end EulerMaclaurin

end
