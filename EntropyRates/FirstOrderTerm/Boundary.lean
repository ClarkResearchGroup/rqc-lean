import EntropyRates.FirstOrderTerm.Regroup
import RqcLean.Spectral.Master
import ExactEntropy.Tools.PowerSumBounds
import EntropyRates.FirstOrderTerm.Drift
import EntropyRates.Coefficient.Deriv3
import EntropyRates.FirstOrderTerm.BoundaryG
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note 3, §7: the boundary terms in `q(τ/d²)K + bε²` form (l. 321–352)

`d = k + 3`, `D = d`, `τ = tau3 B t`, `q = |p₃|/p₂`. Restatements of rate_note2 Prop. 6.2 (A)–(C)
(`Coefficient.abs_GA_le` …) and rate note Prop. 6.1 (`Δ_I`, `Δ_II`, `Δ_IV`; cf. `Covariance.abs_ΔI_le`) keeping the
factor `τ/d²`:

| term | `q`-part (units `τq/d²`) | `ε²`-part | Lean |
|---|---|---|---|
| `G_A/d³` | `1.652(1.118 + log d)` | `0.1164` | `GA_q` |
| `G_B/d³` | `3.727` | `0.3931` | `GB_q` |
| `G_C/d³` | `0.551` | `0.2346` | `GC_q` |
| `Δ_I/d²` | `0` | `0.01707` | `dI_q` (**proved** from `Covariance.abs_ΔI_le`) |
| `Δ_II/d²` | `1.081` | `0.2297` | `dII_q` |
| `t(g₁ − κ(d−1)/(2d²))` | `1/3` | `0.01143` | `g1_q` |
| `W₂(ζ₂^t − z₂)` | `1` | `0.2714` | `W2_q` |

**Deviation (rounding):** the note's `ε²`-parts `0.117, 0.394, 0.2345, 0.0171, 0.2296, 0.0115, 0.272` are replaced by
the unrounded-then-rounded-up `0.1164, 0.3931, 0.2346, 0.01707, 0.2297, 0.01143, 0.2714` (`assemble3_lean.py`); the
note's `0.2345` (`G_C`) and `0.2296` (`Δ_II`) were rounded down (`0.234515`, `0.229671`).
Proofs: `GA_q`, `GB_q`, `GC_q` are in `FirstOrderTerm/BoundaryG.lean` (imported; the chains of rate_note2 Prop. 6.2
with `ξ/d = τ/d²` kept symbolic); `dII_q` follows the rate note's `Δ_II` bound with the `q`-terms of `r₁`, `r₂`
kept as `τq/d²` (`dII_q_aux`, stated for `k + 2`); `g1_q` from `g1_exact`; `W2_q` from `drift` at `m = 2`
(`W₂x₂σ₂ = τ/(d(d+2))`). None of `Coefficient.abs_GA_le/GB/GC_le` is needed for `Main.main_eps2`.
-/

open Real

noncomputable section

namespace FirstOrderTerm

section dII

variable {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)

/-- `Δ_II` with the factor `τ/d²` kept: the `q`-terms `e^{ty}(τ/(2d))·2q/(3(d+2)) ≤ e^{1/8}τq/(3d²)`
(from `r₁`) and `(τ/(2d))·1.4q/d` (from `r₂`); `e^{1/8}/3 + 0.7 ≤ 1.081` (rate note Prop. 6.1) -/
theorem dII_q_aux (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 2 : ℕ))
    (hd : 16 ≤ k + 2) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Covariance.tauB B t ≤ ((k + 2 : ℕ) : ℝ) / 8) :
    |Covariance.ΔII B t| ≤ ((k + 2 : ℕ) : ℝ) ^ 2
      * (Covariance.tauB B t * Coefficient.qq (Setting.stepC B) / ((k + 2 : ℕ) : ℝ) ^ 2 * 1.081
        + 0.2297 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) := by
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 2) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hκε : Rqc.PowerSums.κ (k + 2) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 :=
    PowerSums.κ_le_eps hd _
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hq0 : 0 ≤ |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2 :=
    div_nonneg (abs_nonneg _) hp2.le
  have hqε : |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2
      ≤ Rqc.PowerSums.ε (Setting.stepC B) := by rw [div_le_iff₀ hp2]; exact Rqc.PowerSums.abs_p3_le _
  have hc0 : ∑ i, Setting.stepC B i = 0 := Setting.sum_stepC B htr
  have hP1 : |Covariance.Psi1' B - 3 / 2 * Rqc.DiagMoments.yP (k + 2) (Setting.stepC B)|
      ≤ Rqc.DiagMoments.yP (k + 2) (Setting.stepC B) * Covariance.r1 ((k + 2 : ℕ) : ℝ)
          (|Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2)
          (Rqc.PowerSums.ε (Setting.stepC B)) :=
    Covariance.P1 (k := k + 1) (by omega) (Setting.stepC B) hc0 hε hp2
  have hP2 : |Covariance.Psi2' B + Rqc.PowerSums.κ (k + 2) (Setting.stepC B) / (2 * ((k + 2 : ℕ) : ℝ))
        * (1 + 3 / ((k + 2 : ℕ) : ℝ))|
      ≤ Rqc.PowerSums.κ (k + 2) (Setting.stepC B) / ((k + 2 : ℕ) : ℝ) * Covariance.r2 ((k + 2 : ℕ) : ℝ)
          (|Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2)
          (Rqc.PowerSums.ε (Setting.stepC B)) :=
    Covariance.P2 hd (Setting.stepC B) hc0 hε hp2
  have hz2 : Walk.zeta2 B = 1 + Rqc.PowerSums.p (Setting.stepC B) 2
      / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) :=
    Fluct.zeta2_stepMat B (by omega) hB htr
  have hz11 : Walk.zeta11 B = 1 - Rqc.PowerSums.p (Setting.stepC B) 2
      / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) :=
    Fluct.zeta11_stepMat B (by omega) hB htr
  have hκp : Rqc.PowerSums.κ (k + 2) (Setting.stepC B) = ((k + 2 : ℕ) : ℝ)
      * Rqc.PowerSums.p (Setting.stepC B) 2 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1) := rfl
  have hn2 : Covariance.n2 k = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) / 2 := by
    unfold Covariance.n2; push_cast; ring
  have hn11 : Covariance.n11 k = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 := by
    unfold Covariance.n11; push_cast; ring
  have hD16 : (16 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hd
  have hτd' : Rqc.PowerSums.κ (k + 2) (Setting.stepC B) * t ≤ ((k + 2 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold Rqc.DiagMoments.yP Covariance.r1 at hP1
  unfold Covariance.r2 at hP2
  unfold Covariance.ΔII Covariance.alphaB Covariance.alphaB' Covariance.tauB Coefficient.qq
  rw [hz2, hz11, hn2, hn11]
  clear hz2 hz11 hn2 hn11 hc0 hτd
  generalize Covariance.Psi1' B = P at *
  generalize Covariance.Psi2' B = P' at *
  generalize |Rqc.PowerSums.p (Setting.stepC B) 3| / Rqc.PowerSums.p (Setting.stepC B) 2 = q at *
  generalize Rqc.PowerSums.ε (Setting.stepC B) = ε at *
  generalize Rqc.PowerSums.p (Setting.stepC B) 2 = p at *
  generalize Rqc.PowerSums.κ (k + 2) (Setting.stepC B) = κ at *
  generalize ((k + 2 : ℕ) : ℝ) = D at *
  clear hB htr hd
  have hD0 : 0 < D := by linarith only [hD16]
  have hD1 : D - 1 ≠ 0 := by linarith only [hD16]
  have hD2 : D ^ 2 - 1 ≠ 0 := by nlinarith only [hε, hε0, hκ0, hκε, hD16]
  have hy : p / (D * (D + 1)) = κ * (D - 1) / D ^ 2 := by
    rw [hκp]; field_simp; ring
  have hy' : p / (D * (D - 1)) = κ * (D + 1) / D ^ 2 := by
    rw [hκp]; field_simp; ring
  rw [hy] at hP1
  rw [hy, hy']
  clear hκp hy hy' hp2
  set y := κ * (D - 1) / D ^ 2 with hydef
  set y' := κ * (D + 1) / D ^ 2 with hy'def
  have ea : κ * t * (D - 1) / D ^ 2 = t * y := by rw [hydef]; ring
  have ea' : κ * t * (D + 1) / D ^ 2 = t * y' := by rw [hy'def]; ring
  have eK : κ * t / (2 * D) * (1 + 3 / D) = t * (κ / (2 * D) * (1 + 3 / D)) := by ring
  rw [ea, ea', eK]
  have hε2 : ε ^ 2 ≤ (1 / 33) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have hε20 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hκs : κ ≤ 1 / 1000 := by linarith only [hκ0, hκε, hε2]
  have hr1 : (D - 1) / D ≤ 1 := by rw [div_le_one hD0]; linarith only [hκ0, hκε, hε2]
  have hr2 : (D + 1) / D ≤ 17 / 16 := by rw [div_le_iff₀ hD0]; linarith only [hD16]
  have eyy : y = κ / D * ((D - 1) / D) := by rw [hydef]; field_simp
  have eyy' : y' = κ / D * ((D + 1) / D) := by rw [hy'def]; field_simp
  have hsκ : 0 ≤ κ / D := by positivity
  have hsκ16 : κ / D ≤ κ / 16 := div_le_div_of_nonneg_left hκ0.le (by norm_num) hD16
  have hy0 : 0 ≤ y := by rw [eyy]; exact mul_nonneg hsκ (div_nonneg (by linarith only [hκ0, hκε, hD16, hε2]) hD0.le)
  have hyκ : y ≤ κ / D := by rw [eyy]; exact mul_le_of_le_one_right hsκ hr1
  have hy'0 : 0 ≤ y' := by rw [eyy']; positivity
  have hy'κ : y' ≤ 17 / 16 * (κ / D) := by
    rw [eyy', mul_comm (17 / 16 : ℝ)]; exact mul_le_mul_of_nonneg_left hr2 hsκ
  have hy1 : y ≤ 1 := by linarith only [hκ0, hκε, hε2, hsκ16, hyκ]
  have hty : t * y ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hyκ ht0
    have h2 : (t : ℝ) * (κ / D) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hD0]; linarith only [hτd']
    linarith only [h, h2]
  have hty' : t * y' ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hy'κ ht0
    have h2 : (t : ℝ) * (κ / D) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hD0]; linarith only [hτd']
    nlinarith only [hκ0, hκε, hε2, this, h2]
  have hq1 : 2 * q / (3 * (D + 2)) ≤ 2 * q / 54 :=
    div_le_div_of_nonneg_left (by linarith only [hq0]) (by norm_num) (by linarith only [hD16])
  have hq2 : 0 ≤ 2 * q / (3 * (D + 2)) := by positivity
  have he1 : ε ^ 2 / (12 * (1 - ε) ^ 2) ≤ 0.08863 * ε ^ 2 := by
    have h : (32 / 33 : ℝ) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hε]) 2
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h hε20
    linarith only [this, hε20]
  have he10 : 0 ≤ ε ^ 2 / (12 * (1 - ε) ^ 2) := by positivity
  set rq := 2 * q / (3 * (D + 2)) with hrqdef
  set re := ε ^ 2 / (12 * (1 - ε) ^ 2) with hredef
  have hrs : rq + re ≤ 0.0013 := by linarith only [hε, hqε, hκ0, hκε, hε2, hq1, he1]
  have hq3 : 1.4 * q / D ≤ 1.4 * q / 16 :=
    div_le_div_of_nonneg_left (by linarith only [hq0]) (by norm_num) hD16
  have hr2b : 3.41 * ε ^ 2 + 1.4 * q / D ≤ 0.0058 := by
    have : 1.4 * q / 16 ≤ 1.4 / 33 / 16 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [hε, hqε]
    linarith only [hε, hqε, hκ0, hκε, hε2, hq3]
  -- `|Ψ₂′| ≤ 0.6 κ/d`
  have hPM : |P'| ≤ 0.6 * (κ / D) := by
    have h1 := abs_sub_abs_le_abs_sub P' (-(κ / (2 * D) * (1 + 3 / D)))
    rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (a := κ / (2 * D) * (1 + 3 / D)) (by positivity)]
      at h1
    have h2 : κ / D * (3.41 * ε ^ 2 + 1.4 * q / D) ≤ κ / D * 0.0058 :=
      mul_le_mul_of_nonneg_left hr2b hsκ
    have h3 : κ / (2 * D) * (1 + 3 / D) ≤ κ / D * (19 / 32) := by
      have : 3 / D ≤ 3 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD16
      rw [show κ / (2 * D) * (1 + 3 / D) = κ / D * ((1 + 3 / D) / 2) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith only [this]) hsκ
    linarith only [hP2, hsκ, h1, h2, h3]
  -- the two parts
  have part1 := Covariance.cc_DII1 (N := D * (D + 1) / 2) ht (by positivity) hy0 hy1 hP1
  have part2 := Covariance.cc_DII2 (N := D * (D - 1) / 2) ht
    (div_nonneg (mul_nonneg hD0.le (by linarith only [hκ0, hκε, hD16, hε2])) (by norm_num)) hy'0
    (by linarith only [hκ0, hκε, hε2, hsκ16, hy'κ]) hty' hP2 hPM
  have hE : Real.exp (t * y) ≤ 1.1333 :=
    (Real.exp_le_exp.2 hty).trans (by simpa using FluctSimple.exp_eighth)
  have hE0 := Real.exp_pos (t * y)
  have hNty : D * (D + 1) / 2 * t * y ≤ D ^ 2 / 16 := by
    have e : D * (D + 1) / 2 * t * y = (κ * t) * ((D ^ 2 - 1) / (2 * D)) := by
      rw [hydef]; field_simp; ring
    rw [e]
    have hpos : 0 ≤ (D ^ 2 - 1) / (2 * D) := div_nonneg (by nlinarith only [hD16]) (by positivity)
    calc κ * t * ((D ^ 2 - 1) / (2 * D)) ≤ D / 8 * ((D ^ 2 - 1) / (2 * D)) :=
          mul_le_mul_of_nonneg_right hτd' hpos
      _ = (D ^ 2 - 1) / 16 := by field_simp; ring
      _ ≤ D ^ 2 / 16 := by linarith only [hκ0, hκε, hε2]
  -- the `q`-term of part 1: `N t y rq ≤ κ t q / 3`
  have hNq : D * (D + 1) / 2 * t * y * rq ≤ κ * t * q / 3 := by
    have e : D * (D + 1) / 2 * t * y * rq
        = κ * t * q / 3 * ((D ^ 2 - 1) / (D * (D + 2))) := by
      rw [hydef, hrqdef]; field_simp; ring
    rw [e]
    have hκtq : 0 ≤ κ * t * q / 3 := by positivity
    refine mul_le_of_le_one_right hκtq ?_
    rw [div_le_one (by positivity)]; nlinarith only [hκ0, hκε, hD16, hε2]
  have hYb : (1 + t * y / 2) * y * (3 / 2 + (rq + re)) + re
      ≤ 17 / 16 * (κ / 16) * (3 / 2 + 0.0013) + 0.08863 * ε ^ 2 := by
    have h1 : (1 + t * y / 2) * y ≤ 17 / 16 * (κ / 16) :=
      mul_le_mul (by linarith only [hty]) (hyκ.trans hsκ16) hy0 (by norm_num)
    have h2 := mul_le_mul h1
      (by linarith only [hε, hqε, hκ0, hκε, hε2, hq1, he1] : 3 / 2 + (rq + re) ≤ 3 / 2 + 0.0013)
      (by linarith only [hκ0, hκε, hε2, hq2, he10])
      (by positivity)
    linarith only [he1, h2]
  have X1 : D * (D + 1) / 2 * t * y * Real.exp (t * y)
        * ((1 + t * y / 2) * y * (3 / 2 + (rq + re)) + (rq + re))
      ≤ D ^ 2 * (1.1333 / 16 * (17 / 16 * (κ / 16) * (3 / 2 + 0.0013) + 0.08863 * ε ^ 2))
        + 1.1333 * (κ * t * q / 3) := by
    have hY0 : 0 ≤ (1 + t * y / 2) * y * (3 / 2 + (rq + re)) + re := by positivity
    have hNty0 : 0 ≤ D * (D + 1) / 2 * t * y := by positivity
    have e : D * (D + 1) / 2 * t * y * Real.exp (t * y)
        * ((1 + t * y / 2) * y * (3 / 2 + (rq + re)) + (rq + re))
        = D * (D + 1) / 2 * t * y * Real.exp (t * y)
            * ((1 + t * y / 2) * y * (3 / 2 + (rq + re)) + re)
          + Real.exp (t * y) * (D * (D + 1) / 2 * t * y * rq) := by ring
    rw [e]
    have h1 : D * (D + 1) / 2 * t * y * Real.exp (t * y)
        * ((1 + t * y / 2) * y * (3 / 2 + (rq + re)) + re)
        ≤ D ^ 2 / 16 * 1.1333 * (17 / 16 * (κ / 16) * (3 / 2 + 0.0013) + 0.08863 * ε ^ 2) :=
      mul_le_mul (mul_le_mul hNty hE hE0.le (by positivity)) hYb hY0 (by positivity)
    have h2 : Real.exp (t * y) * (D * (D + 1) / 2 * t * y * rq) ≤ 1.1333 * (κ * t * q / 3) :=
      mul_le_mul hE hNq (by positivity) (by norm_num)
    linarith only [h1, h2]
  have hNt : D * (D - 1) / 2 * t * (κ / D) ≤ D ^ 2 / 16 := by
    have e : D * (D - 1) / 2 * t * (κ / D) = (κ * t) * ((D - 1) / 2) := by field_simp
    rw [e]
    calc κ * t * ((D - 1) / 2) ≤ D / 8 * ((D - 1) / 2) :=
          mul_le_mul_of_nonneg_right hτd' (by linarith only [hκ0, hκε, hD16, hε2])
      _ = (D ^ 2 - D) / 16 := by ring
      _ ≤ D ^ 2 / 16 := by linarith only [hκ0, hκε, hD16, hε2]
  have hyy : y' / (1 - y') ≤ 1.001 * (17 / 16 * (κ / 16)) := by
    rw [div_le_iff₀ (by linarith only [hκ0, hκε, hε2, hsκ16, hy'κ])]
    have h1 : y' ≤ 17 / 16 * (κ / 16) := hy'κ.trans (by linarith only [hsκ16])
    have h2 : 0 ≤ 17 / 16 * (κ / 16) := by positivity
    have h3 : 1 ≤ 1.001 * (1 - y') := by linarith only [hκ0, hκε, hε2, hsκ16, hy'κ]
    have h4 := le_mul_of_one_le_right h2 h3
    linarith only [hsκ16, hy'κ, h4]
  have hNq2 : D * (D - 1) / 2 * t * (κ / D) * (1.4 * q / D) ≤ 0.7 * (κ * t * q) := by
    have e : D * (D - 1) / 2 * t * (κ / D) * (1.4 * q / D) = 0.7 * (κ * t * q) * ((D - 1) / D) := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hr1
  have X2 : D * (D - 1) / 2 * t * (y' / (1 - y') * (0.6 * (κ / D))
        + κ / D * (3.41 * ε ^ 2 + 1.4 * q / D))
      ≤ D ^ 2 * (1 / 16 * (0.6 * (1.001 * (17 / 16 * (κ / 16))) + 3.41 * ε ^ 2))
        + 0.7 * (κ * t * q) := by
    have e : D * (D - 1) / 2 * t * (y' / (1 - y') * (0.6 * (κ / D))
          + κ / D * (3.41 * ε ^ 2 + 1.4 * q / D))
        = (D * (D - 1) / 2 * t * (κ / D)) * (0.6 * (y' / (1 - y')) + 3.41 * ε ^ 2)
          + D * (D - 1) / 2 * t * (κ / D) * (1.4 * q / D) := by ring
    rw [e]
    have hZ0 : 0 ≤ 0.6 * (y' / (1 - y')) + 3.41 * ε ^ 2 := by
      have : 0 ≤ y' / (1 - y') := div_nonneg hy'0 (by linarith only [hκ0, hκε, hε2, hsκ16, hy'κ])
      linarith only [hκ0, hκε, this]
    have h1 : (D * (D - 1) / 2 * t * (κ / D)) * (0.6 * (y' / (1 - y')) + 3.41 * ε ^ 2)
        ≤ D ^ 2 / 16 * (0.6 * (1.001 * (17 / 16 * (κ / 16))) + 3.41 * ε ^ 2) :=
      mul_le_mul hNt (by linarith only [hyy]) hZ0 (by positivity)
    linarith only [hNq2, h1]
  calc _ ≤ |D * (D + 1) / 2 * (t * (1 + y) ^ (t - 1) * P - 3 / 2 * (t * y) * Real.exp (t * y))|
        + |D * (D - 1) / 2 * (t * (1 - y') ^ (t - 1) * P'
          + t * (κ / (2 * D) * (1 + 3 / D)) * Real.exp (-(t * y')))| := abs_add_le _ _
    _ ≤ (D ^ 2 * (1.1333 / 16 * (17 / 16 * (κ / 16) * (3 / 2 + 0.0013) + 0.08863 * ε ^ 2))
          + 1.1333 * (κ * t * q / 3))
        + (D ^ 2 * (1 / 16 * (0.6 * (1.001 * (17 / 16 * (κ / 16))) + 3.41 * ε ^ 2))
          + 0.7 * (κ * t * q)) := add_le_add (part1.trans X1) (part2.trans X2)
    _ ≤ D ^ 2 * (κ * t * q / D ^ 2 * 1.081 + 0.2297 * ε ^ 2) := by
        have e : D ^ 2 * (κ * t * q / D ^ 2 * 1.081 + 0.2297 * ε ^ 2)
            = 1.081 * (κ * t * q) + D ^ 2 * (0.2297 * ε ^ 2) := by field_simp
        rw [e]
        have hκtq : 0 ≤ κ * t * q := by positivity
        have hD2p : 0 ≤ D ^ 2 := by positivity
        have h3 : D ^ 2 * (1.1333 / 16 * (17 / 16 * (κ / 16) * (3 / 2 + 0.0013) + 0.08863 * ε ^ 2))
            + D ^ 2 * (1 / 16 * (0.6 * (1.001 * (17 / 16 * (κ / 16))) + 3.41 * ε ^ 2))
            ≤ D ^ 2 * (0.2297 * ε ^ 2) := by
          rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ hD2p; linarith only [hκ0, hκε]
        linarith only [hκtq, h3]

end dII

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) (hB : IsUnit B.det)
  (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (ht : 1 ≤ t) (hτd : Coefficient.tau3 B t ≤ ((k + 3 : ℕ) : ℝ) / 8)
include hB htr hd hε hp2 ht hτd

theorem dI_q :
    |Covariance.ΔI B t| ≤ ((k + 3 : ℕ) : ℝ) ^ 2 * (0.01707 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) := by
  have h := Covariance.abs_ΔI_le (k := k + 1) B hB htr hd hε hp2 t ht hτd
  have hκ := PowerSums.κ_le_eps hd (Setting.stepC B)
  have hD : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 2 := by positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hD)
  nlinarith only [hκ]

theorem dII_q :
    |Covariance.ΔII B t| ≤ ((k + 3 : ℕ) : ℝ) ^ 2
      * (Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2 * 1.081
        + 0.2297 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2) :=
  dII_q_aux (k := k + 1) B hB htr hd hε hp2 t ht hτd

set_option linter.unusedSectionVars false in
theorem g1_q :
    |t * (Covariance.g1 B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
        / (2 * ((k + 3 : ℕ) : ℝ) ^ 2))|
      ≤ Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2 * (1 / 3)
        + 0.01143 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  obtain ⟨ϱ, hϱ0, hϱ1, hg⟩ := g1_exact (k := k + 2) B htr (by omega) hε hp2
  have hg' : Covariance.g1 B = Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (((k + 3 : ℕ) : ℝ) - 1)
      / (2 * ((k + 3 : ℕ) : ℝ) ^ 2)
      * (1 - 2 * qs (Setting.stepC B) / (3 * (((k + 3 : ℕ) : ℝ) + 2)) + ϱ) := hg
  have hqa := abs_qs (Setting.stepC B)
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [hg']
  unfold Coefficient.tau3
  rw [← hqa]
  clear hg hg' hqa hτd
  generalize qs (Setting.stepC B) = Q at *
  generalize Rqc.PowerSums.ε (Setting.stepC B) = ε at *
  generalize Rqc.PowerSums.κ (k + 3) (Setting.stepC B) = κ at *
  generalize ((k + 3 : ℕ) : ℝ) = D at *
  have hD0 : 0 < D := by linarith only [hD16]
  set A := κ * (D - 1) / (2 * D ^ 2) with hA
  have hA0 : 0 ≤ t * A := by rw [hA]; exact mul_nonneg ht0 (div_nonneg (by nlinarith only [hκ0, hD16]) (by positivity))
  have e : (t : ℝ) * (A * (1 - 2 * Q / (3 * (D + 2)) + ϱ) - A)
      = t * A * (-(2 * Q / (3 * (D + 2))) + ϱ) := by ring
  rw [e, abs_mul, abs_of_nonneg hA0]
  have h1 : |-(2 * Q / (3 * (D + 2))) + ϱ| ≤ 2 * |Q| / (3 * (D + 2)) + ϱ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * (D + 2)),
      abs_of_nonneg hϱ0, abs_two]
  have hQ0 : 0 ≤ |Q| := abs_nonneg Q
  have h2 : t * A * (2 * |Q| / (3 * (D + 2))) ≤ κ * t * |Q| / D ^ 2 * (1 / 3) := by
    have e2 : t * A * (2 * |Q| / (3 * (D + 2))) = κ * t * |Q| / D ^ 2 * (1 / 3) * ((D - 1) / (D + 2)) := by
      rw [hA]; field_simp
    rw [e2]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by linarith only [hD16])]; linarith only [])
  have h3 : t * A ≤ 1 / 16 := by
    rw [hA, show (t : ℝ) * (κ * (D - 1) / (2 * D ^ 2)) = (κ * t) * (D - 1) / (2 * D ^ 2) by ring,
      div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hτd' (by linarith only [hD16] : (0 : ℝ) ≤ D - 1)
    nlinarith only [hD16, this]
  have h4 : ε ^ 2 / (6 * (1 - ε) ^ 3) ≤ 0.18288 * ε ^ 2 := by
    have h : (32 / 33 : ℝ) ^ 3 ≤ (1 - ε) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hε]) 3
    rw [div_le_iff₀ (by have : (0:ℝ) < 1 - ε := by linarith only [hε]
                        positivity)]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg ε)
    linarith only [this, sq_nonneg ε]
  have h5 : t * A * ϱ ≤ 1 / 16 * (0.18288 * ε ^ 2) :=
    mul_le_mul h3 (hϱ1.trans h4) hϱ0 (by norm_num)
  have := mul_le_mul_of_nonneg_left h1 hA0
  nlinarith only [h2, h5, this, sq_nonneg ε]

set_option linter.unusedSectionVars false in
theorem W2_q :
    |Covariance.Wm (k + 3) 2 * (OneStep.zeta B 2 ^ t - Covariance.zB (k + 3) (Coefficient.tau3 B t) 2)|
      ≤ Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2
        + 0.2714 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  have h1 := (drift B htr hd hε hp2 t 2 le_rfl (by omega)).1
  have hqa := abs_qs (Setting.stepC B)
  obtain ⟨hc0, hc⟩ := cE_le hd (Setting.stepC B) hε
  obtain ⟨hη0, hη1, hη2⟩ := etab_le hd (Setting.stepC B) hε hp2
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B) := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hε0 : 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) := norm_nonneg _
  have hD16 : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  have hτd' : Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t ≤ ((k + 3 : ℕ) : ℝ) / 8 := hτd
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hτ0' : 0 ≤ Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (t : ℝ) := by positivity
  have ez : Covariance.zB (k + 3) (Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t) 2
      = exp (-(Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t / ((k + 3 : ℕ) : ℝ))) := by
    unfold Covariance.zB; congr 1; push_cast; ring
  unfold Coefficient.tau3
  unfold xm sig at h1
  unfold Covariance.Wm
  rw [← hqa]
  rw [ez] at h1 ⊢
  simp only [Nat.cast_ofNat] at h1 ⊢
  clear hqa hτd ez
  generalize OneStep.zeta B 2 ^ t = Z at *
  generalize qs (Setting.stepC B) = Q at *
  generalize cE (k + 3) (Setting.stepC B) = c at *
  generalize etab (k + 3) (Setting.stepC B) = η at *
  generalize Rqc.PowerSums.ε (Setting.stepC B) = ε at *
  generalize Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * (t : ℝ) = τ at *
  generalize ((k + 3 : ℕ) : ℝ) = D at *
  have hD0 : 0 < D := by linarith only [hD16]
  have ex : τ * (2 - 1) / D = τ / D := by ring
  have es : (D * (2 - 1) - 2) / (D ^ 2 - 4) = 1 / (D + 2) := by
    have : D ^ 2 - 4 = (D - 2) * (D + 2) := by ring
    have h2 : D - 2 ≠ 0 := by intro h; linarith only [hD16, h]
    rw [this]; field_simp; ring
  rw [ex, es] at h1
  set z := exp (-(τ / D)) with hz
  have hz0 : 0 < z := exp_pos _
  have hz1 : z ≤ 1 := by rw [hz, exp_le_one_iff]; have : 0 ≤ τ / D := by positivity
                         linarith only [this]
  set x := τ / D with hx
  have hx0 : 0 ≤ x := by positivity
  have hx8 : x ≤ 1 / 8 := by rw [hx, div_le_iff₀ hD0]; linarith only [hτd']
  have eW : (D - 2 + 1) / (D * (2 - 1)) = (D - 1) / D := by ring_nf
  rw [eW]
  have hW0 : 0 ≤ (D - 1) / D := div_nonneg (by linarith only [hD16]) hD0.le
  have hW1 : (D - 1) / D ≤ 1 := by rw [div_le_one hD0]; linarith only []
  -- the `q`-part
  have hq : (D - 1) / D * (z * (|Q| * x * (1 / (D + 2)))) ≤ τ * |Q| / D ^ 2 := by
    have e : (D - 1) / D * (z * (|Q| * x * (1 / (D + 2))))
        = τ * |Q| / D ^ 2 * (z * ((D - 1) / (D + 2))) := by rw [hx]; field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    have : (D - 1) / (D + 2) ≤ 1 := by rw [div_le_one (by linarith only [hD16])]; linarith only []
    have : 0 ≤ (D - 1) / (D + 2) := div_nonneg (by linarith only [hD16]) (by linarith only [hD16])
    nlinarith
  -- the `ε²`-part
  have hE : exp (x * η) ≤ 1 / (1 - 0.0041) :=
    bg_exp_le (by positivity) (by nlinarith only [hη0, hη2, hx8]) (by norm_num)
  have hηε : η ^ 2 ≤ 1.1315 * ε ^ 2 := by
    have h : η ≤ ε * (1 + 2.1 / 33) := by nlinarith only [hε, hε0, hη1]
    have h' : η ^ 2 ≤ (ε * (1 + 2.1 / 33)) ^ 2 := pow_le_pow_left₀ hη0 h 2
    have e : (ε * (1 + 2.1 / 33)) ^ 2 = (1 + 2.1 / 33) ^ 2 * ε ^ 2 := by ring
    rw [e] at h'; nlinarith only [h', sq_nonneg ε]
  have he : x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2 ≤ 0.2714 * ε ^ 2 := by
    have h1 : x * c ≤ 1 / 8 * (2.1 * ε ^ 2) := mul_le_mul hx8 hc hc0 (by norm_num)
    have hx2 : x ^ 2 ≤ 1 / 64 := by nlinarith only [hx0, hx8]
    have h2 : x ^ 2 * η ^ 2 ≤ 1 / 64 * (1.1315 * ε ^ 2) :=
      mul_le_mul hx2 hηε (sq_nonneg _) (by norm_num)
    have h3 : x ^ 2 * η ^ 2 * exp (x * η) ≤ 1 / 64 * (1.1315 * ε ^ 2) * (1 / (1 - 0.0041)) :=
      mul_le_mul h2 hE (exp_pos _).le (by positivity)
    linarith only [hc0, hc, h1, h3]
  have hsplit : Z - z = (Z - z * (1 + Q * x * (1 / (D + 2)))) + z * (Q * x * (1 / (D + 2))) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg hW0]
  have habs : |Z - z * (1 + Q * x * (1 / (D + 2))) + z * (Q * x * (1 / (D + 2)))|
      ≤ z * (x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2) + z * (|Q| * x * (1 / (D + 2))) := by
    refine (abs_add_le _ _).trans (add_le_add h1 (le_of_eq ?_))
    rw [abs_mul, abs_of_pos hz0, abs_mul, abs_mul, abs_of_nonneg hx0,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (D + 2))]
  have hA : (D - 1) / D * (z * (x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2)) ≤ 0.2714 * ε ^ 2 := by
    have h0 : 0 ≤ x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2 := by positivity
    calc (D - 1) / D * (z * (x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2))
        ≤ 1 * (1 * (x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2)) :=
          mul_le_mul hW1 (mul_le_mul_of_nonneg_right hz1 h0) (by positivity) (by norm_num)
      _ ≤ 0.2714 * ε ^ 2 := by linarith only [he]
  calc (D - 1) / D * |Z - z * (1 + Q * x * (1 / (D + 2))) + z * (Q * x * (1 / (D + 2)))|
      ≤ (D - 1) / D * (z * (x * c + x ^ 2 * η ^ 2 * exp (x * η) / 2)
          + z * (|Q| * x * (1 / (D + 2)))) := mul_le_mul_of_nonneg_left habs hW0
    _ ≤ τ * |Q| / D ^ 2 + 0.2714 * ε ^ 2 := by rw [mul_add]; linarith only [hq, hA]

end FirstOrderTerm
