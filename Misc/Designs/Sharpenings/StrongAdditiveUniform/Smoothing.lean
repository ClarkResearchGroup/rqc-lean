import Designs.Operational.AdditiveFromRelative
import RqcLean.Entropy.Pinsker
import RqcLean.Matrix.Functions.FourthRoot
import RqcLean.Matrix.Functions.NegativePart
import RqcLean.Matrix.Functions.OperatorJensen
import RqcLean.Matrix.HilbertSchmidt.Norm

/-!
# Smoothing a state under a multiple of a reference state

Let `ρ`, `ρF`, `σ` be positive definite states with `D(ρ‖ρF) ≤ d` and `‖Q ρF Q‖₂² ≤ C`, where `Q = σ^{-1/4}`. If
`Λ` is so large that `2 (d + log 2) / η ≤ log (Λ / C)`, then `ρ` is close in trace norm to a positive operator
below `Λ σ`.

## Main results

* **`exists_smoothed`**: there is `Y` with `0 ≤ Y ≤ Λ σ`, `tr Y ≤ 1` and `‖ρ − Y‖₁ ≤ 3 √η`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The projection onto the nonnegative eigenspaces of a Hermitian matrix, with its positive part. -/
theorem exists_posProj {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ∃ E Δ : Matrix m m ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧ Δ.PosSemidef ∧ (Δ - H).PosSemidef ∧
      Δ.trace.re = (E * H).trace.re := by
  refine ⟨1 - Rqc.negSpecProj hH, Rqc.matPosPart hH, Rqc.posSemidef_one_sub_negSpecProj hH, ?_,
    Rqc.posSemidef_matPosPart hH, ?_, ?_⟩
  · rw [sub_sub_cancel]; exact Rqc.posSemidef_negSpecProj hH
  · rw [← Rqc.add_matNegPart hH, add_sub_cancel_left]; exact Rqc.posSemidef_matNegPart hH
  · rw [Rqc.re_trace_matPosPart, Rqc.re_trace_one_sub_negSpecProj_mul]

/-- The weight of a projection `E` in `ρF` is small if its weight in `σ` is small. -/
theorem sq_re_trace_proj_le {E ρF σ P Q : Matrix m m ℂ} {C : ℝ} (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef)
    (hρF : ρF.PosSemidef) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP4 : P * P * (P * P) = σ) (hC : hsN (Q * ρF * Q) ≤ C) :
    (E * ρF).trace.re ^ 2 ≤ C * (E * σ).trace.re := by
  set B := Q * ρF * Q with hB
  have hBh : Bᴴ = B := by simp only [hB, conjTranspose_mul, hQ, hρF.1.eq, Matrix.mul_assoc]
  have hρB : ρF = P * B * P := by
    calc ρF = (P * Q) * ρF * (Q * P) := by rw [hPQ, hQP, Matrix.one_mul, Matrix.mul_one]
      _ = P * B * P := by simp only [hB, Matrix.mul_assoc]
  have h1 : (E * ρF).trace = (P * E * P * B).trace := by
    rw [hρB, show E * (P * B * P) = (E * P * B) * P by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 := Rqc.re_trace_mul_sq_le (P * E * P) B
  have hEh : Eᴴ = E := hE.1.eq
  have h3 : (P * E * P * (P * E * P)ᴴ).trace = (E * (P * P) * E * (P * P)).trace := by
    simp only [conjTranspose_mul, hP, hEh, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h4 : (E * (P * P) * E * (P * P)).trace.re ≤ (E * σ).trace.re := by
    have hM : (P * P * (1 - E) * (P * P)).PosSemidef := by
      have := hE1.mul_mul_conjTranspose_same (P * P)
      rwa [conjTranspose_mul, hP] at this
    have h5 := Rqc.re_trace_mul_nonneg hE hM
    have e : E * (P * P * (1 - E) * (P * P)) = E * σ - E * (P * P) * E * (P * P) := by
      rw [← hP4]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [e, trace_sub, Complex.sub_re] at h5
    linarith only [h5]
  have h6 : (Bᴴ * B).trace.re = hsN B := rfl
  have h7 : 0 ≤ (E * (P * P) * E * (P * P)).trace.re := by
    rw [← h3]
    exact (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (P * E * P)).trace_nonneg).1
  rw [h3, h6, ← h1] at h2
  calc (E * ρF).trace.re ^ 2 ≤ (E * (P * P) * E * (P * P)).trace.re * hsN B := h2
    _ ≤ (E * σ).trace.re * C := mul_le_mul h4 hC (hsN_nonneg B) (h7.trans h4)
    _ = C * (E * σ).trace.re := mul_comm _ _

/-- Data processing for the measurement `{E, 1 − E}`, in the weakened form `t log (1/f) ≤ D + log 2`. -/
theorem mul_neg_log_le_Drel {ρ ρF E : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1) (hρF : ρF.PosDef)
    (hρF1 : ρF.trace.re = 1) (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) (h0 : E ≠ 0) (h1 : 1 - E ≠ 0) :
    (E * ρ).trace.re * -Real.log (E * ρF).trace.re ≤ Rqc.Drel ρ ρF + Real.log 2 := by
  have hPov : ∀ b, (Rqc.effPovm E b).PosSemidef := by
    intro b; cases b
    · exact hE1
    · exact hE
  have hPov0 : ∀ b, Rqc.effPovm E b ≠ 0 := by
    intro b; cases b
    · exact h1
    · exact h0
  have hsum : ∑ b, Rqc.effPovm E b = 1 := by
    rw [Fintype.sum_bool]; simp [Rqc.effPovm]
  have hdpi := Rqc.Drel_map_le_of_mem_stateSet (Rqc.povmMap (Rqc.effPovm E)) (Rqc.povmMap_posSemidef hPov)
    (Rqc.povmMap_trace hsum) (Rqc.povmMap_posDef hPov hPov0) (ρ := ρ) ⟨hρ, hρ1⟩ hρF
  rw [Rqc.povmMap_eq_diagonal_re (fun b => (hPov b).1) hρ.1,
    Rqc.povmMap_eq_diagonal_re (fun b => (hPov b).1) hρF.1, Rqc.Drel_diagonal_ofReal, Fintype.sum_bool] at hdpi
  simp only [Rqc.effPovm, Bool.cond_true, Bool.cond_false] at hdpi
  have hp : ((1 - E) * ρ).trace.re = 1 - (E * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ1]
  have hf : ((1 - E) * ρF).trace.re = 1 - (E * ρF).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρF1]
  rw [hp, hf] at hdpi
  have ht0 := Rqc.re_trace_mul_nonneg hE hρ
  have ht1 := Rqc.re_trace_mul_nonneg hE1 hρ
  have hf0 := Rqc.re_trace_mul_pos_of_posDef hE h0 hρF
  have hf1 := Rqc.re_trace_mul_pos_of_posDef hE1 h1 hρF
  rw [hp] at ht1
  rw [hf] at hf1
  set t := (E * ρ).trace.re
  set f := (E * ρF).trace.re
  have hent := Real.binEntropy_le_log_two (p := t)
  rw [Real.binEntropy, Real.log_inv, Real.log_inv] at hent
  have hlog : (1 - t) * Real.log (1 - f) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht1 (Real.log_nonpos hf1.le (by linarith only [hf0]))
  linarith only [hdpi, hent, hlog]

/-- The smoothing step: if `ρ ≤ τ + Δ`, then `ρ` is close to a positive operator below `τ`. -/
theorem exists_below {ρ τ Δ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace.re = 1) (hτ : τ.PosDef)
    (hΔ : Δ.PosSemidef) (hle : (τ + Δ - ρ).PosSemidef) :
    ∃ Y : Matrix m m ℂ, Y.PosSemidef ∧ (τ - Y).PosSemidef ∧ Y.trace.re ≤ 1 ∧
      ApproxDesign.traceNorm (ρ - Y) ≤ 2 * √Δ.trace.re := by
  set S := τ + Δ with hSdef
  have hS : S.PosDef := hτ.add_posSemidef hΔ
  set A := Rqc.msqrt τ with hAdef
  set R := Rqc.msqrt S with hRdef
  have hAA : A * A = τ := Rqc.msqrt_mul_msqrt_of_posSemidef hτ.posSemidef
  have hRR : R * R = S := Rqc.msqrt_mul_msqrt_of_posSemidef hS.posSemidef
  have hAh : Aᴴ = A := Rqc.msqrt_conjTranspose τ
  have hRh : Rᴴ = R := Rqc.msqrt_conjTranspose S
  have hRdet : IsUnit R.det := by
    refine isUnit_iff_ne_zero.2 fun h => hS.det_pos.ne' ?_
    rw [← hRR, det_mul, h, mul_zero]
  have hRi : R * R⁻¹ = 1 := mul_nonsing_inv R hRdet
  have hiR : R⁻¹ * R = 1 := nonsing_inv_mul R hRdet
  have hRih : (R⁻¹)ᴴ = R⁻¹ := by rw [conjTranspose_nonsing_inv, hRh]
  set G := A * R⁻¹ with hGdef
  have hGh : Gᴴ = R⁻¹ * A := by rw [hGdef, conjTranspose_mul, hAh, hRih]
  have hGS : G * S = A * R := by
    rw [hGdef, ← hRR, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹, hiR, Matrix.one_mul]
  have hSG : S * Gᴴ = R * A := by
    rw [hGh, ← hRR, Matrix.mul_assoc R, ← Matrix.mul_assoc R R⁻¹, hRi, Matrix.one_mul]
  have hGSG : G * S * Gᴴ = τ := by
    rw [hGS, hGh, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRi, Matrix.one_mul, hAA]
  set Y := G * ρ * Gᴴ with hYdef
  have hY : Y.PosSemidef := hρ.mul_mul_conjTranspose_same G
  have hYτ : (τ - Y).PosSemidef := by
    have := hle.mul_mul_conjTranspose_same G
    rwa [Matrix.mul_sub, Matrix.sub_mul, hGSG] at this
  have hY1 : Y.trace.re ≤ 1 := by
    have hK : (1 - Gᴴ * G).PosSemidef := by
      have h := hΔ.mul_mul_conjTranspose_same R⁻¹
      have e : R⁻¹ * Δ * (R⁻¹)ᴴ = 1 - Gᴴ * G := by
        have eΔ : Δ = R * R - A * A := by rw [hRR, hAA, hSdef, add_sub_cancel_left]
        have e1 : R⁻¹ * (R * R) * R⁻¹ = 1 := by
          rw [← Matrix.mul_assoc, hiR, Matrix.one_mul, hRi]
        rw [hRih, eΔ, Matrix.mul_sub, Matrix.sub_mul, e1, hGh, hGdef]
        simp only [Matrix.mul_assoc]
      rwa [e] at h
    have h := Rqc.re_trace_mul_nonneg hK hρ
    have e : (Gᴴ * G * ρ).trace = Y.trace := by rw [hYdef, trace_mul_cycle, trace_mul_cycle]
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, e, hρ1] at h
    linarith only [h]
  refine ⟨Y, hY, hYτ, hY1, ?_⟩
  set F := 1 - G with hFdef
  have hAR : τ.trace.re ≤ (A * R).trace.re := by
    have hmono : (R - A).PosSemidef := by
      refine Rqc.posSemidef_msqrt_sub_of_sq_le (Rqc.msqrt_posSemidef hτ.posSemidef) hS.posSemidef ?_
      rw [hAA, hSdef, add_sub_cancel_left]
      exact hΔ
    have h := Rqc.re_trace_mul_nonneg (Rqc.msqrt_posSemidef hτ.posSemidef) hmono
    rw [← hAdef, Matrix.mul_sub, trace_sub, Complex.sub_re, hAA] at h
    linarith only [h]
  set e := (F * ρ * Fᴴ).trace.re with hedef
  have heΔ : e ≤ Δ.trace.re := by
    have h := (Complex.nonneg_iff.mp (hle.mul_mul_conjTranspose_same F).trace_nonneg).1
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
    have eF : F * S * Fᴴ = S - R * A - A * R + τ := by
      have : F * S * Fᴴ = S - S * Gᴴ - G * S + G * S * Gᴴ := by
        rw [hFdef, conjTranspose_sub, conjTranspose_one]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [this, hGSG, hSG, hGS]
    have htr : S.trace.re = τ.trace.re + Δ.trace.re := by rw [hSdef, trace_add, Complex.add_re]
    rw [eF, trace_add, trace_sub, trace_sub, trace_mul_comm R A] at h
    simp only [Complex.add_re, Complex.sub_re] at h
    linarith only [h, htr, hAR, hedef]
  -- Cauchy–Schwarz for the two parts of `ρ − G ρ Gᴴ = F ρ + G ρ Fᴴ`
  have hdiff : ρ - Y = F * ρ + G * ρ * Fᴴ := by
    rw [hYdef, hFdef, conjTranspose_sub, conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  obtain ⟨T, hT, hTT, htr⟩ := ApproxDesign.exists_sign_eq_traceNorm (hρ.1.sub hY.1)
  set r := Rqc.msqrt ρ with hrdef
  have hrr : r * r = ρ := Rqc.msqrt_mul_msqrt_of_posSemidef hρ
  have hrh : rᴴ = r := Rqc.msqrt_conjTranspose ρ
  have he : ((F * r)ᴴ * (F * r)).trace.re = e := by
    rw [trace_mul_comm, conjTranspose_mul, hrh, hedef, ← hrr]
    simp only [Matrix.mul_assoc]
  have he' : ((r * Fᴴ)ᴴ * (r * Fᴴ)).trace.re = e := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hrh, hedef, ← hrr]
    simp only [Matrix.mul_assoc]
  have h1 : (T * (F * ρ)).trace.re ≤ √e := by
    have h := Rqc.re_trace_mul_sq_le (r * T) (F * r)
    have e1 : (r * T * (F * r)).trace = (T * (F * ρ)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, ← hrr]
      simp only [Matrix.mul_assoc]
    have e2 : (r * T * (r * T)ᴴ).trace.re = 1 := by
      rw [conjTranspose_mul, hT, hrh, Matrix.mul_assoc, ← Matrix.mul_assoc T, hTT, Matrix.one_mul, hrr, hρ1]
    rw [e1, e2, he, one_mul] at h
    exact Real.le_sqrt_of_sq_le h
  have h2 : (T * (G * ρ * Fᴴ)).trace.re ≤ √e := by
    have h := Rqc.re_trace_mul_sq_le (T * G * r) (r * Fᴴ)
    have e1 : (T * G * r * (r * Fᴴ)).trace = (T * (G * ρ * Fᴴ)).trace := by
      rw [← hrr]; simp only [Matrix.mul_assoc]
    have e2 : (T * G * r * (T * G * r)ᴴ).trace = Y.trace := by
      have e3 : T * G * r * (T * G * r)ᴴ = T * Y * T := by
        rw [hYdef, ← hrr]
        simp only [conjTranspose_mul, hT, hrh, Matrix.mul_assoc]
      rw [e3, trace_mul_cycle, hTT, Matrix.one_mul]
    rw [e1, e2, he'] at h
    have he0 : 0 ≤ e := (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same F).trace_nonneg).1
    exact Real.le_sqrt_of_sq_le (h.trans (mul_le_of_le_one_left he0 hY1))
  have h3 := Real.sqrt_le_sqrt heΔ
  rw [← htr, hdiff, Matrix.mul_add, trace_add, Complex.add_re]
  linarith only [h1, h2, h3]

/-- A state `ρ` whose relative entropy to `ρF` is at most `d`, where `ρF` has squared norm at most `C` in the
weighting by `σ`, is `3 √η`-close in trace norm to a positive operator below `Λ σ`, if `log (Λ / C)` is at least
`2 (d + log 2) / η`. -/
theorem exists_smoothed {m : Type} [Fintype m] [DecidableEq m] {ρ ρF σ P Q : Matrix m m ℂ}
    (hρ : ρ.PosDef) (hρ1 : ρ.trace.re = 1) (hρF : ρF.PosDef) (hρF1 : ρF.trace.re = 1) (hσ : σ.PosDef)
    (_hσ1 : σ.trace.re = 1) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP4 : P * P * (P * P) = σ) {d C Λ η : ℝ} (hd : Rqc.Drel ρ ρF ≤ d) (hC0 : 0 < C) (hC : hsN (Q * ρF * Q) ≤ C)
    (hη : 0 < η) (_hη1 : η ≤ 1) (hΛ0 : 0 < Λ) (hΛ : 2 * (d + Real.log 2) / η ≤ Real.log (Λ / C)) (hCΛ : C < Λ) :
    ∃ Y : Matrix m m ℂ, Y.PosSemidef ∧ (Λ • σ - Y).PosSemidef ∧ Y.trace.re ≤ 1 ∧
      ApproxDesign.traceNorm (ρ - Y) ≤ 3 * √η := by
  have hτ : (Λ • σ).PosDef := hσ.smul hΛ0
  obtain ⟨E, Δ, hE, hE1, hΔ, hΔH, hΔtr⟩ := exists_posProj (hρ.1.sub hτ.1)
  have hle : (Λ • σ + Δ - ρ).PosSemidef := by
    have e : Λ • σ + Δ - ρ = Δ - (ρ - Λ • σ) := by abel
    rwa [e]
  set t := (E * ρ).trace.re with htdef
  set s := (E * σ).trace.re with hsdef
  have hs0 : 0 ≤ s := Rqc.re_trace_mul_nonneg hE hσ.posSemidef
  have hΔts : Δ.trace.re = t - Λ * s := by
    rw [hΔtr, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
      Complex.re_ofReal_mul]
  have hΔ0 : 0 ≤ Δ.trace.re := (Complex.nonneg_iff.mp hΔ.trace_nonneg).1
  have ht0 : 0 ≤ t := Rqc.re_trace_mul_nonneg hE hρ.posSemidef
  have ht1 : t ≤ 1 := by
    have h := Rqc.re_trace_mul_nonneg hE1 hρ.posSemidef
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ1] at h
    linarith only [h, htdef]
  have htη : t ≤ η := by
    by_cases h0 : E = 0
    · have : t = 0 := by rw [htdef, h0, Matrix.zero_mul, trace_zero, Complex.zero_re]
      linarith only [this, hη]
    set f := (E * ρF).trace.re with hfdef
    have hf2 : f ^ 2 ≤ C / Λ := by
      refine (sq_re_trace_proj_le hE hE1 hρF.posSemidef hP hQ hPQ hQP hP4 hC).trans ?_
      rw [← hsdef, le_div_iff₀ hΛ0, mul_assoc]
      refine mul_le_of_le_one_right hC0.le ?_
      rw [mul_comm]
      linarith only [hΔts, hΔ0, ht1]
    have h1 : 1 - E ≠ 0 := by
      intro h
      have hf1 : f = 1 := by rw [hfdef, ← sub_eq_zero.1 h, Matrix.one_mul, hρF1]
      rw [hf1, one_pow, le_div_iff₀ hΛ0, one_mul] at hf2
      exact absurd hf2 (not_le.2 hCΛ)
    have hf0 : 0 < f := Rqc.re_trace_mul_pos_of_posDef hE h0 hρF
    have hbin := mul_neg_log_le_Drel hρ.posSemidef hρ1 hρF hρF1 hE hE1 h0 h1
    rw [← htdef, ← hfdef] at hbin
    have hD0 := Rqc.Drel_nonneg hρ.posSemidef hρF hρ1 hρF1
    have hlog2 := Real.log_pos (one_lt_two (α := ℝ))
    set L := Real.log (Λ / C) with hLdef
    have hL : 2 * (d + Real.log 2) ≤ L * η := (div_le_iff₀ hη).1 hΛ
    have hL0 : 0 < L := by
      refine lt_of_lt_of_le (div_pos ?_ hη) hΛ
      linarith only [hD0, hd, hlog2]
    have hfL : L ≤ 2 * -Real.log f := by
      have h := Real.log_le_log (pow_pos hf0 2) hf2
      rw [Real.log_pow, Nat.cast_ofNat, ← inv_div, Real.log_inv, ← hLdef] at h
      linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left hfL ht0
    refine le_of_mul_le_mul_right ?_ hL0
    linarith only [h2, hbin, hd, hL]
  obtain ⟨Y, hY, hYτ, hY1, hYn⟩ := exists_below hρ.posSemidef hρ1 hτ hΔ hle
  refine ⟨Y, hY, hYτ, hY1, hYn.trans ?_⟩
  have hΔη : Δ.trace.re ≤ η := by
    have := mul_nonneg hΛ0.le hs0
    linarith only [hΔts, this, htη]
  have h := Real.sqrt_le_sqrt hΔη
  have := Real.sqrt_nonneg η
  linarith only [h, this]

end StrongKDesign.UnifAdd
