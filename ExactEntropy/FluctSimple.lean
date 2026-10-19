import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Corollary Phiflsimple of `exact_entropy_critical.tex`

Proposition fluct gives `Φ_fl ≤ 2√V(√ℳ + e⁻¹) + (5 + 4Λ₀ + 4L_𝒜) V` with

  V  = τ²/(2d²) (1 − d⁻²) e^{τ(d−1)/d²},
  ℳ  = e^{6τ/d} [(1+τ)² + 8τ³/(3d) + 4τ⁴/d² + (33/5) τ ε e^{13τε/d²}],
  0 ≤ Λ₀ ≤ 0.511 τ,   L_𝒜 = d Λ₀ + (d−1) log(d/2).

Corollary Phiflsimple: if `d ≥ 16`, `0 ≤ τ ≤ d/8`, `0 ≤ ε ≤ 1/33`, then the right-hand side is at
most `[τ(2.75 + 2.61τ) + τ²(1.16τ + 2.27 log(d/2))]/d + 2.84 τ²(1 + 0.41τ)/d²`.
In the paper this was "checked numerically" (script `pc_fluct.py`); here it is proved.

One correction to the paper's proof text surfaced while formalising: the step
`(33/5) τ ε e^{13τε/d²} ≤ 0.2 τ` is false by a hair at `ε = 1/33` (the exponential exceeds 1);
`0.21 τ` is used instead, and the slack elsewhere absorbs it.
-/

open Real

namespace FluctSimple

noncomputable section

def Vb (d τ : ℝ) : ℝ := τ^2 / (2*d^2) * (1 - 1/d^2) * exp (τ*(d-1)/d^2)
def Mb (d τ ε : ℝ) : ℝ :=
  exp (6*τ/d) * ((1+τ)^2 + 8*τ^3/(3*d) + 4*τ^4/d^2 + (33/5)*τ*ε*exp (13*τ*ε/d^2))
def LA (d Λ0 : ℝ) : ℝ := d*Λ0 + (d-1)*log (d/2)

/-- `e^{1/8} ≤ 1.1333` from the Taylor bound. -/
theorem exp_eighth : exp (1/8) ≤ 1.1333 := by
  have h := exp_bound' (x := 1/8) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{3/4} ≤ 2.1171` from the Taylor bound. -/
theorem exp_three_quarters : exp (3/4) ≤ 2.1171 := by
  have h := exp_bound' (x := 3/4) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{-1} ≤ 0.368`, from `e ≥ Σ_{i<7} 1/i! > 2.718`. -/
theorem exp_neg_one : exp (-1) ≤ 0.368 := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  have h := sum_le_exp_of_nonneg (x := 1) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{0.01} ≤ 1.02` (used for `e^{13τε/d²}`). -/
theorem exp_small : exp (1/100) ≤ 1.02 := by
  have h := exp_bound' (x := 1/100) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem Vb_le (d τ : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d/8) :
    Vb d τ ≤ 0.5667 * τ^2 / d^2 := by
  unfold Vb
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d^2 := by positivity
  have h1 : 1 - 1/d^2 ≤ 1 := by
    have : 0 ≤ 1/d^2 := by positivity
    linarith
  have h1' : 0 ≤ 1 - 1/d^2 := by
    rw [sub_nonneg, div_le_one hd2]; nlinarith
  have hexp : exp (τ*(d-1)/d^2) ≤ 1.1333 := by
    refine le_trans (exp_le_exp.mpr ?_) exp_eighth
    rw [div_le_iff₀ hd2]
    nlinarith
  have hτ2 : 0 ≤ τ^2 / (2*d^2) := by positivity
  calc τ^2 / (2*d^2) * (1 - 1/d^2) * exp (τ*(d-1)/d^2)
      ≤ τ^2 / (2*d^2) * 1 * 1.1333 := by gcongr
    _ = 0.56665 * τ^2 / d^2 := by ring
    _ ≤ 0.5667 * τ^2 / d^2 := by gcongr; norm_num

theorem Mb_le (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d/8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/33) :
    Mb d τ ε ≤ 2.1171 * (1 + 1.19*τ)^2 := by
  unfold Mb
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d^2 := by positivity
  have hexp : exp (6*τ/d) ≤ 2.1171 := by
    refine le_trans (exp_le_exp.mpr ?_) exp_three_quarters
    rw [div_le_iff₀ hd0]; linarith
  have hexp2 : exp (13*τ*ε/d^2) ≤ 1.02 := by
    refine le_trans (exp_le_exp.mpr ?_) exp_small
    rw [div_le_iff₀ hd2]
    have : τ * ε ≤ d / 8 * (1/33) := by
      apply mul_le_mul hτd hε hε0 (by linarith)
    nlinarith
  have hA : 8*τ^3/(3*d) ≤ τ^2/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
  have hB : 4*τ^4/d^2 ≤ τ^2/16 := by
    rw [div_le_div_iff₀ hd2 (by norm_num)]
    have : τ^2 ≤ d^2/64 := by nlinarith
    nlinarith [sq_nonneg τ]
  have hC : (33/5)*τ*ε*exp (13*τ*ε/d^2) ≤ 0.21*τ := by
    have h1 : (33/5)*τ*ε ≤ 0.2*τ := by nlinarith
    have h2 : 0 ≤ (33/5)*τ*ε := by positivity
    calc (33/5)*τ*ε*exp (13*τ*ε/d^2) ≤ (33/5)*τ*ε*1.02 := by gcongr
      _ ≤ 0.2*τ*1.02 := by gcongr
      _ ≤ 0.21*τ := by linarith
  have hsum : (1+τ)^2 + 8*τ^3/(3*d) + 4*τ^4/d^2 + (33/5)*τ*ε*exp (13*τ*ε/d^2) ≤ (1 + 1.19*τ)^2 := by
    nlinarith [sq_nonneg τ]
  have hsum0 : 0 ≤ (1+τ)^2 + 8*τ^3/(3*d) + 4*τ^4/d^2 + (33/5)*τ*ε*exp (13*τ*ε/d^2) := by positivity
  calc exp (6*τ/d) * ((1+τ)^2 + 8*τ^3/(3*d) + 4*τ^4/d^2 + (33/5)*τ*ε*exp (13*τ*ε/d^2))
      ≤ 2.1171 * (1 + 1.19*τ)^2 := by gcongr

/-- Corollary Phiflsimple. -/
theorem Phifl_simple (d τ ε Λ0 : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d/8)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/33) (hΛ0 : 0 ≤ Λ0) (hΛ : Λ0 ≤ 0.511*τ) :
    2 * sqrt (Vb d τ) * (sqrt (Mb d τ ε) + exp (-1)) + (5 + 4*Λ0 + 4*LA d Λ0) * Vb d τ
    ≤ (τ*(2.75 + 2.61*τ) + τ^2*(1.16*τ + 2.27*log (d/2))) / d + 2.84*τ^2*(1 + 0.41*τ)/d^2 := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d^2 := by positivity
  have hV := Vb_le d τ hd hτ hτd
  have hV0 : 0 ≤ Vb d τ := by
    unfold Vb
    have h1' : 0 ≤ 1 - 1/d^2 := by
      rw [sub_nonneg, div_le_one hd2]; nlinarith
    have : 0 ≤ τ^2 / (2*d^2) := by positivity
    exact mul_nonneg (mul_nonneg this h1') (exp_pos _).le
  have hM := Mb_le d τ ε hd hτ hτd hε0 hε
  have hM0 : 0 ≤ Mb d τ ε := by unfold Mb; positivity
  have hlog : 0 ≤ log (d/2) := log_nonneg (by linarith)
  -- √V ≤ 0.7528 τ/d
  have hsV : sqrt (Vb d τ) ≤ 0.7528 * τ / d := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc Vb d τ ≤ 0.5667 * τ^2 / d^2 := hV
      _ ≤ (0.7528 * τ / d)^2 := by
        rw [div_pow, mul_pow]
        apply div_le_div_of_nonneg_right _ hd2.le
        nlinarith [sq_nonneg τ]
  -- √ℳ ≤ 1.4551 (1 + 1.19τ)
  have hsM : sqrt (Mb d τ ε) ≤ 1.4551 * (1 + 1.19*τ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc Mb d τ ε ≤ 2.1171 * (1 + 1.19*τ)^2 := hM
      _ ≤ (1.4551 * (1 + 1.19*τ))^2 := by
        rw [mul_pow]; have : 0 ≤ (1 + 1.19*τ)^2 := by positivity
        nlinarith
  have he := exp_neg_one
  have he0 : 0 ≤ exp (-1) := (exp_pos _).le
  have hsV0 : 0 ≤ sqrt (Vb d τ) := sqrt_nonneg _
  have hsM0 : 0 ≤ sqrt (Mb d τ ε) := sqrt_nonneg _
  -- first term
  have hT1 : 2 * sqrt (Vb d τ) * (sqrt (Mb d τ ε) + exp (-1))
      ≤ (2.75*τ + 2.61*τ^2) / d := by
    calc 2 * sqrt (Vb d τ) * (sqrt (Mb d τ ε) + exp (-1))
        ≤ 2 * (0.7528 * τ / d) * (1.4551 * (1 + 1.19*τ) + 0.368) := by gcongr
      _ = (2 * 0.7528 * (1.4551 * (1 + 1.19*τ) + 0.368) * τ) / d := by ring
      _ ≤ (2.75*τ + 2.61*τ^2) / d := by
        apply div_le_div_of_nonneg_right _ hd0.le
        nlinarith [sq_nonneg τ]
  -- second term
  have hLA : LA d Λ0 ≤ d * (0.511*τ + log (d/2)) := by
    unfold LA
    nlinarith
  have hcoef : 0 ≤ 5 + 4*Λ0 + 4*LA d Λ0 := by
    unfold LA
    have : 0 ≤ (d-1) * log (d/2) := by apply mul_nonneg (by linarith) hlog
    nlinarith
  have hT2 : (5 + 4*Λ0 + 4*LA d Λ0) * Vb d τ
      ≤ (1.16*τ^3 + 2.27*τ^2*log (d/2)) / d + (2.84*τ^2 + 1.16*τ^3) / d^2 := by
    calc (5 + 4*Λ0 + 4*LA d Λ0) * Vb d τ
        ≤ (5 + 4*(0.511*τ) + 4*(d*(0.511*τ + log (d/2)))) * (0.5667 * τ^2 / d^2) := by
          gcongr
      _ = (5 + 2.044*τ) * 0.5667 * τ^2 / d^2
          + (4 * 0.5667 * (0.511*τ + log (d/2)) * τ^2) / d := by
          field_simp
          ring
      _ ≤ (2.84*τ^2 + 1.16*τ^3) / d^2 + (1.16*τ^3 + 2.27*τ^2*log (d/2)) / d := by
          gcongr ?_ + ?_
          · apply div_le_div_of_nonneg_right _ hd2.le
            nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ)]
          · apply div_le_div_of_nonneg_right _ hd0.le
            nlinarith [sq_nonneg τ, mul_nonneg hτ (sq_nonneg τ), mul_nonneg hlog (sq_nonneg τ)]
      _ = _ := by ring
  -- assemble
  have hT3 : (2.84*τ^2 + 1.16*τ^3) / d^2 ≤ 2.84*τ^2*(1 + 0.41*τ)/d^2 := by
    apply div_le_div_of_nonneg_right _ hd2.le
    nlinarith [mul_nonneg hτ (sq_nonneg τ)]
  have hfin : (2.75*τ + 2.61*τ^2) / d + (1.16*τ^3 + 2.27*τ^2*log (d/2)) / d
      = (τ*(2.75 + 2.61*τ) + τ^2*(1.16*τ + 2.27*log (d/2))) / d := by ring
  linarith [hT1, hT2, hT3, hfin]


end

end FluctSimple

#print axioms FluctSimple.Phifl_simple
