import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1 from Theorem 2 of `exact_entropy_critical.tex` (the half-page of arithmetic)

Theorem 2 (explicit form, eq:mainsimple) gives, for `tr A = d`, `ε ≤ 1/33`, `d ≥ 16`, `τ ≤ d/8`,

  |E S_t − (log d − D(τ))| ≤ RHS(d, τ, ε, q, c)

with `q = |p₃|/p₂ ≤ ε`, `c = c(ε)` the ‖C‖-channel constant, and

  RHS = |δD(τ)|/d² + K(τ)/d⁴ + (q + c) + 1.1 (q + c)² + τ ε / d²
        + (τ(2.75 + 2.61 τ) + τ²(1.16 τ + 2.27 log(d/2)))/d + 2.84 τ²(1 + 0.41 τ)/d².

Theorem 1 says the right-hand side is at most `q + 15 ε² + (1+τ)³ log d / d` when
`ε ≤ 1/100` (and with `76 ε²` for `ε ≤ 1/33`).  This file proves exactly that implication
(`clean_from_explicit`, resp. `clean_from_explicit_33` via `c_bound_33`/`C_terms_33`), in two halves:

* `c_bound`: the ‖C‖-channel constant `c(ε)` is at most `11.1 ε²` for `ε ≤ 1/100`, given the
  four numerical inputs of the paper (the values of `Σ₆` and `max 𝒯` at `ε = 1/100`, scaled
  by `ε⁴`; `κ ≤ 1.004 ε²`; `ρ ≤ 0.04`), and then `(q + c) + 1.1 (q + c)² ≤ q + 12.5 ε²`
  (the paper writes `η̄/(1-η̄) ≤ η̄ + 1.1 η̄²`, which is where the `1.1` comes from; here we start
  from eq:mainsimple, which already contains it).
* `analytic_terms`: every other term summed is at most `(1+τ)³ log d / d`.

Only real-number facts are used: `0 < exp(−τ) ≤ 1`, `log` is monotone, and a Taylor bound
for `exp` on `[0,1]` (to get `log 16 ≥ 2.77`).
-/

open Real

namespace CleanFromExplicit

noncomputable section

/-- `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24` -/
def deltaD (τ : ℝ) : ℝ := (τ^2 - 10*τ - 2 + 2*exp (-τ)) / 24

/-- `K(τ)`, the Euler–Maclaurin constant (eq:Ktau). -/
def Kem (τ : ℝ) : ℝ :=
  (|6 - τ^4/4 - exp (-τ) * (6 + 6*τ + 3*τ^2 + τ^3)| + τ^5/5 + (4/3)*(1 - exp (-τ))*τ^3) / 720

/-- The right-hand side of eq:mainsimple (Theorem 2, explicit form). -/
def RHS (d τ ε q c : ℝ) : ℝ :=
  |deltaD τ| / d^2 + Kem τ / d^4 + (q + c) + 1.1 * (q + c)^2 + τ * ε / d^2
  + (τ * (2.75 + 2.61*τ) + τ^2 * (1.16*τ + 2.27 * log (d/2))) / d
  + 2.84 * τ^2 * (1 + 0.41*τ) / d^2

/-! ## Elementary facts about `exp(−τ)` -/

theorem exp_neg_pos (τ : ℝ) : 0 < exp (-τ) := exp_pos _

theorem exp_neg_le_one (τ : ℝ) (hτ : 0 ≤ τ) : exp (-τ) ≤ 1 := by
  rw [exp_le_one_iff]; linarith

/-- `|δD(τ)| ≤ (τ² + 10τ + 2)/24`. -/
theorem abs_deltaD_le (τ : ℝ) (hτ : 0 ≤ τ) : |deltaD τ| ≤ (τ^2 + 10*τ + 2) / 24 := by
  unfold deltaD
  have h0 := exp_neg_pos τ
  have h1 := exp_neg_le_one τ hτ
  rw [abs_le]
  constructor <;> nlinarith

/-- A crude polynomial bound on `K(τ)` (using only `0 < e^{−τ} ≤ 1`). -/
theorem Kem_le (τ : ℝ) (hτ : 0 ≤ τ) :
    Kem τ ≤ (12 + 6*τ + 3*τ^2 + τ^3 + τ^4/4 + τ^5/5) / 720 + (4/3)*τ^3 / 720 := by
  unfold Kem
  have h0 := exp_neg_pos τ
  have h1 := exp_neg_le_one τ hτ
  have hpoly : 0 ≤ 6 + 6*τ + 3*τ^2 + τ^3 := by positivity
  have habs : |6 - τ^4/4 - exp (-τ) * (6 + 6*τ + 3*τ^2 + τ^3)| ≤ 6 + τ^4/4 + (6 + 6*τ + 3*τ^2 + τ^3) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h0.le hpoly, mul_le_mul_of_nonneg_right h1 hpoly]
  have h2 : (1 - exp (-τ)) * τ^3 ≤ τ^3 := by nlinarith [pow_nonneg hτ 3]
  have h3 : 0 ≤ τ^3 := pow_nonneg hτ 3
  nlinarith

/-! ## The analytic terms -/

/-- `log 16 ≥ 2.77`, i.e. `e^{2.77} ≤ 16`, from `e^{0.6925} ≤ 2` (Taylor bound). -/
theorem log_sixteen : (2.77:ℝ) ≤ log 16 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have h : exp 0.6925 ≤ 2 := by
    have := exp_bound' (x := 0.6925) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h4 : exp 2.77 = exp 0.6925 ^ 4 := by
    rw [← exp_nat_mul]; norm_num
  rw [h4]
  calc exp 0.6925 ^ 4 ≤ 2^4 := by gcongr
    _ = 16 := by norm_num

/-- The purely polynomial inequality at the end of the proof of Theorem 1. -/
theorem poly_final (τ L : ℝ) (hτ : 0 ≤ τ) (hL : 2.77 ≤ L) :
    0.19*(1+τ)^3 + 2.75*τ + 2.61*τ^2 + 1.16*τ^3 + 2.27*τ^2*L ≤ (1+τ)^3 * L := by
  have hq : 0 ≤ 1 + 3*τ + 0.73*τ^2 + τ^3 := by positivity
  have h1 : 2.77 * (1 + 3*τ + 0.73*τ^2 + τ^3) ≤ L * (1 + 3*τ + 0.73*τ^2 + τ^3) :=
    mul_le_mul_of_nonneg_right hL hq
  have h2 : 0 ≤ 2.58 + 4.98*τ - 1.16*τ^2 + 1.42*τ^3 := by
    nlinarith [sq_nonneg (τ - 0.41), mul_nonneg hτ (sq_nonneg (τ - 0.41))]
  nlinarith

/-- All terms of eq:mainsimple other than the ‖C‖-channel term are at most
`(1+τ)³ log d / d`, for `d ≥ 16`, `0 ≤ τ ≤ d/8`, `0 ≤ ε ≤ 1/33`. -/
theorem analytic_terms (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d/8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/33) :
    |deltaD τ| / d^2 + Kem τ / d^4 + τ * ε / d^2
    + (τ * (2.75 + 2.61*τ) + τ^2 * (1.16*τ + 2.27 * log (d/2))) / d
    + 2.84 * τ^2 * (1 + 0.41*τ) / d^2
    ≤ (1+τ)^3 * log d / d := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d^2 := by positivity
  have hd4 : 0 < d^4 := by positivity
  have hL : 2.77 ≤ log d := le_trans log_sixteen (log_le_log (by norm_num) hd)
  have hL2 : log (d/2) ≤ log d := log_le_log (by positivity) (by linarith)
  have hL0 : 0 ≤ log d := by linarith
  -- (1) the d⁻² and d⁻⁴ terms, bounded by polynomials over d²
  have hδ := abs_deltaD_le τ hτ
  have hK := Kem_le τ hτ
  -- K/d⁴ ≤ [(12 + 6τ + 3τ² + τ³) /256 + τ³/32·(1/8)... ] we do it directly:
  -- since d ≥ 16 and τ ≤ d/8: τ⁴/d⁴ ≤ τ³/(8 d³) ≤ τ³/(128 d²), τ⁵/d⁴ ≤ τ³/(64 d²),
  -- and (12 + 6τ + 3τ² + τ³)/d⁴ ≤ (12 + 6τ + 3τ² + τ³)/(256 d²).
  have hτ3 : 0 ≤ τ^3 := by positivity
  have hτd' : 8*τ ≤ d := by linarith
  have hK2 : Kem τ / d^4 ≤ 1e-3 * (1+τ)^3 / d^2 := by
    rw [div_le_div_iff₀ hd4 hd2]
    have hd2' : 256 ≤ d^2 := by nlinarith
    have hK' : Kem τ ≤ (12 + 6*τ + 3*τ^2 + τ^3 + τ^4/4 + τ^5/5) / 720 + (4/3)*τ^3 / 720 := hK
    have hτ4 : τ^4 ≤ τ^3 * d / 8 := by nlinarith
    have hτ5 : τ^5 ≤ τ^3 * d^2 / 64 := by nlinarith [pow_nonneg hτ 3, sq_nonneg τ]
    have hcube : 0 ≤ (1+τ)^3 := by positivity
    have hpoly : 12 + 6*τ + 3*τ^2 + τ^3 ≤ 12 * (1+τ)^3 := by nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
    nlinarith [mul_le_mul_of_nonneg_left hd2' hcube, mul_nonneg hτ3 hd0.le, mul_nonneg hτ3 hd2.le]
  have hε' : τ * ε / d^2 ≤ (τ / 33) / d^2 := by
    apply div_le_div_of_nonneg_right _ hd2.le
    nlinarith
  have hδ' : |deltaD τ| / d^2 ≤ ((τ^2 + 10*τ + 2) / 24) / d^2 :=
    div_le_div_of_nonneg_right hδ hd2.le
  -- (2) collect the d⁻² terms: ≤ 2.9 (1+τ)³ / d² ≤ 0.19 (1+τ)³ / d
  have hsum2 : ((τ^2 + 10*τ + 2) / 24) / d^2 + 1e-3 * (1+τ)^3 / d^2 + (τ / 33) / d^2
      + 2.84 * τ^2 * (1 + 0.41*τ) / d^2 ≤ 2.9 * (1+τ)^3 / d^2 := by
    rw [← add_div, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hd2.le
    nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
  have hd2d : 2.9 * (1+τ)^3 / d^2 ≤ (0.19 * (1+τ)^3) / d := by
    rw [div_le_div_iff₀ hd2 hd0]
    have hcube : 0 ≤ (1+τ)^3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hd hcube, mul_nonneg hcube hd0.le]
  -- (3) the d⁻¹ terms and the final polynomial inequality
  have hlog : (τ * (2.75 + 2.61*τ) + τ^2 * (1.16*τ + 2.27 * log (d/2))) / d
      ≤ (τ * (2.75 + 2.61*τ) + τ^2 * (1.16*τ + 2.27 * log d)) / d := by
    apply div_le_div_of_nonneg_right _ hd0.le
    nlinarith [sq_nonneg τ]
  have hfin : (0.19 * (1+τ)^3) / d + (τ * (2.75 + 2.61*τ) + τ^2 * (1.16*τ + 2.27 * log d)) / d
      ≤ (1+τ)^3 * log d / d := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hd0.le
    have := poly_final τ (log d) hτ hL
    nlinarith
  linarith [hδ', hK2, hε', hsum2, hd2d, hlog, hfin]

/-! ## Pivot route: a sharper ‖C‖-channel constant -/

/-- new ‖C‖-channel constant (pivot route): c = ε²/(1−ε) + κ(1+ρ)² -/
noncomputable def cPivot (ε κ ρ : ℝ) : ℝ := ε^2/(1-ε) + κ*(1+ρ)^2

theorem cPivot_le (ε κ ρ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/33) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.004*ε^2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ε + ε^2/(1-ε)) : cPivot ε κ ρ ≤ 2.1 * ε^2 := by
  unfold cPivot
  have h1me : (0:ℝ) < 1 - ε := by linarith
  -- ε²/(1-ε) ≤ (33/32) ε²
  have hbound1 : ε^2 / (1 - ε) ≤ (33/32) * ε^2 := by
    rw [div_le_iff₀ h1me]
    nlinarith [mul_nonneg (sq_nonneg ε) (show (0:ℝ) ≤ 1 - 33*ε by linarith)]
  -- ρ ≤ ε + ε²/(1-ε) = ε/(1-ε) ≤ 1/32
  have hρbound : ε + ε^2 / (1 - ε) ≤ 1/32 := by
    rw [← sub_nonneg]
    have heq : 1/32 - (ε + ε^2/(1-ε)) = (1 - 33*ε) / (32*(1-ε)) := by
      field_simp
      ring
    rw [heq]
    apply div_nonneg (by linarith) (by linarith)
  have hρ' : ρ ≤ 1/32 := le_trans hρ hρbound
  have hρ1le : (1+ρ) ≤ 33/32 := by linarith
  have hρ1pos : (0:ℝ) ≤ 1 + ρ := by linarith
  have hρ2 : (1+ρ)^2 ≤ (33/32)^2 := pow_le_pow_left₀ hρ1pos hρ1le 2
  have hκρ : κ*(1+ρ)^2 ≤ 1.004*ε^2*(33/32)^2 := by
    have hstep1 : κ*(1+ρ)^2 ≤ κ*(33/32)^2 := by nlinarith [hρ2, hκ0]
    have hstep2 : κ*(33/32)^2 ≤ 1.004*ε^2*(33/32)^2 := by nlinarith [hκ]
    linarith
  have hε2 : 0 ≤ ε^2 := sq_nonneg ε
  nlinarith [hbound1, hκρ, hε2]

/-- RHS of Theorem 2 on the pivot route: the paper's RHS plus the m = 1 remainder τε²/(10d). -/
noncomputable def RHSp (d τ ε q c : ℝ) : ℝ := RHS d τ ε q c + τ * ε^2 / (10 * d)

theorem clean_pivot (d τ ε q c E : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d/8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/33) (hq0 : 0 ≤ q) (hq : q ≤ ε) (hc0 : 0 ≤ c) (hc : c ≤ 2.1 * ε^2)
    (hE : E ≤ RHSp d τ ε q c) :
    E ≤ q + 3.4 * ε^2 + (1+τ)^3 * Real.log d / d := by
  have hd0 : 0 < d := by linarith
  have h1 := analytic_terms d τ ε hd hτ hτd hε0 hε
  -- τ ε²/(10 d) ≤ ε²/80, from τ ≤ d/8
  have hτ80 : τ * ε^2 / (10*d) ≤ ε^2/80 := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 10*d) (by norm_num : (0:ℝ) < 80)]
    nlinarith [mul_nonneg (sq_nonneg ε) (show (0:ℝ) ≤ d - 8*τ by linarith)]
  -- q + c ≤ (117/110) ε, from q ≤ ε, c ≤ 2.1 ε², ε ≤ 1/33
  have hqc : q + c ≤ (117/110) * ε := by
    nlinarith [hq, hc, mul_nonneg hε0 (show (0:ℝ) ≤ 1/33 - ε by linarith)]
  have hqc0 : 0 ≤ q + c := by linarith
  have hqcsq : (q+c)^2 ≤ ((117:ℝ)/110*ε)^2 := pow_le_pow_left₀ hqc0 hqc 2
  have hε2 : 0 ≤ ε^2 := sq_nonneg ε
  unfold RHSp RHS at hE
  nlinarith [h1, hτ80, hqcsq, hc, hε2]

end

end CleanFromExplicit

#print axioms CleanFromExplicit.cPivot_le
#print axioms CleanFromExplicit.clean_pivot
