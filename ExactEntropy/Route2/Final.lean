import ExactEntropy.Route2.Assembly
import ExactEntropy.Variance.Tier2
import ExactEntropy.Fluct.VarZ
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums

/-!
# The θ-free variance bound: moment inputs and the main theorem

* `dint_Gm_le_23`, `int_dqf_le`: `E[d G(ρ_t)] ≤ 𝒢(τ)` and `E m̃₂(ρ_t) ≤ M₂(τ)` at `z = 2/3`, `τ = κ t`
  (from the exact moments `Variance.Em2_le`, `Variance.Em3_le`, `Fluct.intZsq_le` and `Variance.Vb_le_simple`);
* `var_S_route2`: `Var S_t ≤ finalBound d Ḡ_d τ ε` (`route2_alt.tex`, Theorem `final`, constant `3`).

Split off `Route2/Assembly.lean` so that the part of the assembly used by `Od/*` does not import
`Variance/Moments.lean` (and with it the degree-3 partition-function values of the rate notes).
-/

open Rqc
open MeasureTheory Matrix Real
open scoped ComplexOrder

noncomputable section

namespace Route2

open Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Moment inputs at `z = 2/3` -/

/-- **`E[d G(ρ_t)] ≤ 𝒢(τ)`** at `z = 2/3`, `τ = κ t`. -/
theorem dint_Gm_le_23 (B : Mat) (hd : 16 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (t : ℕ) :
    (d : ℝ) * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t
      ≤ Gcal d (Pointwise.Gbar d) (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  set a := 1 + τ with ha
  have ha0 : 0 < a := by linarith
  set Gb := Pointwise.Gbar d
  have hGb := Gbar_nonneg (d := d) (by omega)
  have hGi := Walk.integrable_of_continuous_path (continuous_Gm_X B hB t)
  have hm3i := integrable_m3 B hB t
  have hm2i := Walk.integrable_of_continuous_path (Walk.continuous_m2 B hB t)
  have hZc : Continuous fun V => (Walk.Z B t V - 1) ^ 2 :=
    ((Walk.continuous_Z B hB t).sub continuous_const).pow 2
  have hZi := Walk.integrable_of_continuous_path hZc
  set k3 : ℝ := (2148 / 1000 : ℝ) / (2 / 3) ^ 3 / a
  set k2 : ℝ := 2 / (2 / 3) ^ 2 * Real.log a ^ 2
  set k4 : ℝ := d * Gb / (1 - 2 / 3) ^ 2
  have hpt : ∀ V, (d : ℝ) * Rqc.vnGradSq (Walk.X B t V) ≤ (1065 / 1000 : ℝ) * a
      + k3 * m3 B t V + k2 * Walk.m2 B t V + k4 * (Walk.Z B t V - 1) ^ 2 := fun V => by
    have h := dGm_split_23 (Walk.X_posDef B hB t V) (by omega) a ha0
    rw [m3, Walk.m2, Walk.Z]
    calc _ ≤ _ := h
      _ = _ := by ring
  have i1 : Integrable (fun _ : Fin t → Rqc.UG d => (1065 / 1000 : ℝ) * a) (Walk.P t) :=
    integrable_const _
  have i2 : Integrable (fun V => k3 * m3 B t V) (Walk.P t) := hm3i.const_mul _
  have i3 : Integrable (fun V => k2 * Walk.m2 B t V) (Walk.P t) := hm2i.const_mul _
  have i4 : Integrable (fun V => k4 * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := hZi.const_mul _
  have i12 : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V) (Walk.P t) := i1.add i2
  have i123 : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V
      + k2 * Walk.m2 B t V) (Walk.P t) := i12.add i3
  have hR : Integrable (fun V => (1065 / 1000 : ℝ) * a + k3 * m3 B t V
      + k2 * Walk.m2 B t V + k4 * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := i123.add i4
  have hmono := integral_mono (hGi.const_mul (d : ℝ)) hR hpt
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have H := Rqc.HC.harishChandra d
  have hE2 := Em2_le B H (by omega) hB htr (by linarith) t
  have hE3 := Em3_le B H hd hB htr hε t
  have hZ := Fluct.intZsq_le B (by omega) hB htr (by linarith) t
  have hV := Vb_le_simple d τ (by linarith) hτ
  rw [← hτdef] at hE2 hE3 hZ
  set E3 := ∫ V, m3 B t V ∂Walk.P t
  set E2 := ∫ V, Walk.m2 B t V ∂Walk.P t
  set EZ := ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t
  have e1 : 0 < exp (τ / d) := exp_pos _
  have e3 : 0 < exp (3 * τ / d) := exp_pos _
  have hL : 0 ≤ Real.log a ^ 2 := sq_nonneg _
  have t3 : k3 * E3 ≤ 13.266585 * ((1 + τ) * exp (3 * τ / d)) := by
    have hk3 : k3 = (2148 / 1000 : ℝ) * (27 / 8) / a := by
      simp only [k3]; norm_num
    rw [hk3]
    have hk0 : 0 ≤ (2148 / 1000 : ℝ) * (27 / 8) / a := by positivity
    calc (2148 / 1000 : ℝ) * (27 / 8) / a * E3
        ≤ (2148 / 1000 : ℝ) * (27 / 8) / a * (183 / 100 * (1 + τ) ^ 2 * exp (3 * τ / d)) :=
          mul_le_mul_of_nonneg_left hE3 hk0
      _ = 13.266585 * ((1 + τ) * exp (3 * τ / d)) := by
          rw [ha]; field_simp; norm_num
  have t2 : k2 * E2 ≤ 4.5 * Real.log a ^ 2 * ((1 + τ) * exp (τ / d)) := by
    have hk2 : k2 = 4.5 * Real.log a ^ 2 := by simp only [k2]; norm_num
    rw [hk2]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm] at hE2 ⊢; linarith) (by positivity)
  have t4 : k4 * EZ ≤ 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by
    have hk4 : k4 = 9 * d * Gb := by simp only [k4]; norm_num; ring
    rw [hk4]
    calc 9 * d * Gb * EZ ≤ 9 * d * Gb * (τ ^ 2 / (2 * d ^ 2) * exp (τ / d)) :=
          mul_le_mul_of_nonneg_left (hZ.trans hV) (by positivity)
      _ = 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by field_simp; ring
  have hG : Gcal d Gb τ = (1065 / 1000 : ℝ) * a + 13.267125 * ((1 + τ) * exp (3 * τ / d))
      + 4.5 * Real.log a ^ 2 * ((1 + τ) * exp (τ / d)) + 4.5 * Gb * τ ^ 2 * exp (τ / d) / d := by
    unfold Gcal; rw [ha]; ring
  have hx : 0 ≤ (1 + τ) * exp (3 * τ / d) := by positivity
  rw [hG]
  nlinarith

/-- **`E m̃₂(ρ_t) ≤ M₂(τ)`** at `z = 2/3`, `τ = κ t`. -/
theorem int_dqf_le (B : Mat) (hd : 16 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (t : ℕ) :
    ∫ V, (d : ℝ) * qf (Walk.X B t V) ∂Walk.P t ≤ M2cal d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  have hqc : Continuous fun V => (d : ℝ) * qf (Walk.X B t V) :=
    continuous_const.mul ((WinReg_qf (d := d)).continuous_X hB t)
  have hm2i := Walk.integrable_of_continuous_path (Walk.continuous_m2 B hB t)
  have hZc : Continuous fun V => (Walk.Z B t V - 1) ^ 2 :=
    ((Walk.continuous_Z B hB t).sub continuous_const).pow 2
  have hZi := Walk.integrable_of_continuous_path hZc
  have hpt : ∀ V, (d : ℝ) * qf (Walk.X B t V)
      ≤ 2.25 * Walk.m2 B t V + (9 * d) * (Walk.Z B t V - 1) ^ 2 := fun V => by
    have hP := Walk.X_posDef B hB t V
    rw [dqf_eq hP.1, Walk.m2, Walk.Z]
    have hZ0 : 0 < Rqc.specSum id (Walk.X B t V) / d := by
      rw [Rqc.specSum_of_isHermitian hP.1]
      exact div_pos (Finset.sum_pos (fun j _ => hP.eigenvalues_pos j)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hd0
    have hm0 : 0 ≤ Rqc.specSum (fun x => x ^ 2) (Walk.X B t V) / d := by
      rw [Rqc.specSum_of_isHermitian hP.1]
      exact div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) hd0.le
    have hD : (Rqc.specSum (fun x => x ^ 2) (Walk.X B t V) / d)
        / (Rqc.specSum id (Walk.X B t V) / d) ^ 2 ≤ d := by
      rw [← dqf_eq hP.1]
      have := qf_le_one hP (by omega)
      nlinarith
    have := mt2_split _ _ _ hZ0 hm0 hD
    linarith
  have i2 : Integrable (fun V => 2.25 * Walk.m2 B t V) (Walk.P t) := hm2i.const_mul _
  have i4 : Integrable (fun V => (9 * d) * (Walk.Z B t V - 1) ^ 2) (Walk.P t) := hZi.const_mul _
  have i24 : Integrable (fun V => 2.25 * Walk.m2 B t V + (9 * d) * (Walk.Z B t V - 1) ^ 2)
    (Walk.P t) := i2.add i4
  have hmono := integral_mono (Walk.integrable_of_continuous_path hqc) i24 hpt
  rw [integral_add i2 i4, integral_const_mul (2.25 : ℝ), integral_const_mul (9 * (d : ℝ))] at hmono
  have H := Rqc.HC.harishChandra d
  have hE2 := Em2_le B H (by omega) hB htr (by linarith) t
  have hZ := Fluct.intZsq_le B (by omega) hB htr (by linarith) t
  have hV := Vb_le_simple d τ (by linarith) hτ
  rw [← hτdef] at hE2 hZ
  have e1 : 0 < exp (τ / d) := exp_pos _
  have t4 : (9 * d) * ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t ≤ 4.5 * τ ^ 2 / d * exp (τ / d) := by
    calc (9 * d) * ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t
        ≤ (9 * d) * (τ ^ 2 / (2 * d ^ 2) * exp (τ / d)) :=
          mul_le_mul_of_nonneg_left (hZ.trans hV) (by positivity)
      _ = 4.5 * τ ^ 2 / d * exp (τ / d) := by field_simp; ring
  have hM : M2cal d τ = 2.25 * ((1 + τ) * exp (τ / d)) + 4.5 * τ ^ 2 / d * exp (τ / d) := by
    unfold M2cal; ring
  rw [hM]
  nlinarith

/-! ## The main theorem -/

/-- **θ-free variance bound** (`route2_alt.tex`, Theorem `final`, constant `3`): for
`tr BᴴB = d`, `d ≥ 16`, `ε ≤ 1/33` and every `t`, with `τ = κ t`,
`Var S_t ≤ τ(1+τ)/d² e^{3τ/d} [14.34 + 4.5 log²(1+τ) + 4.5 Ḡ_d τ/d] (1+3ε)²`. -/
theorem var_S_route2 (hd : 16 ≤ d) (B : Mat)
    (htr : (Bᴴ * B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤
      finalBound d (Pointwise.Gbar d) (Rqc.PowerSums.κ d (Setting.stepC B) * t)
        (Rqc.PowerSums.ε (Setting.stepC B)) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε < 1 := by linarith
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  obtain ⟨hB, hC, hup, hlw⟩ := walk_setup hε1 heig
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  have hC0 : C.trace = 0 := trace_C_zero B htr
  have hp2 : (C * C).trace.re = Rqc.PowerSums.p (Setting.stepC B) 2 := p2_eq_trace B
  have htrS : (Setting.stepMat B).trace.re = d := htr
  -- the steps
  have hS := pvar_le_steps hε0 hε1 hC hup hlw (by omega) hBB hC0 t
  set P := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hPdef
  set IG := ∫ V, Rqc.vnGradSq (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIG
  set IL := ∫ V, LamSq ε (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIL
  set Iq := ∫ V, qf (Walk.X B (t - 1) V) ∂Walk.P (t - 1) with hIq
  have hP0 : 0 ≤ P := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    rw [hPdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  have hIG0 : 0 ≤ IG := integral_nonneg fun V => vnGradSq_nonneg _
  have hIq0 : 0 ≤ Iq := integral_nonneg fun V => qf_nonneg (Walk.X_posDef B hB _ V).1
  have hIL0 : 0 ≤ IL := integral_nonneg fun V => sq_nonneg _
  have hLam := int_LamSq_le B hB hd0 hε0 hε1 (t - 1)
  rw [integral_const_mul] at hLam
  have hdel : Real.log ((1 + ε) / (1 - ε)) = deltaEps ε := rfl
  rw [hdel] at hLam
  have hcomb := combine_real d t P IG IL Iq ε hdpos (Nat.cast_nonneg t) hP0 hIG0 hIq0 hIL0 hε0 hε
    hLam
  -- `τ = d t P = κ t`
  have hτ : (d : ℝ) * t * P = Rqc.PowerSums.κ d (Setting.stepC B) * t := by
    rw [hPdef, hp2]; unfold Rqc.PowerSums.κ; ring
  rw [hτ] at hcomb
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
    unfold Rqc.PowerSums.κ
    have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
  have hτ0 : 0 ≤ τ := mul_nonneg hκ (Nat.cast_nonneg t)
  have hτ' : Rqc.PowerSums.κ d (Setting.stepC B) * ((t - 1 : ℕ) : ℝ) ≤ τ :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le t 1)) hκ
  have hτ'0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) * ((t - 1 : ℕ) : ℝ) :=
    mul_nonneg hκ (Nat.cast_nonneg _)
  have hGb2 := Gbar_ge_two hd
  have hg : d * IG ≤ Gcal d (Pointwise.Gbar d) τ :=
    (dint_Gm_le_23 B hd hB htrS hε (t - 1)).trans
      (Gcal_mono d _ _ _ hdpos (by linarith) hτ'0 hτ')
  have hm : d * Iq ≤ M2cal d τ := by
    have h := int_dqf_le B hd hB htrS hε (t - 1)
    rw [integral_const_mul] at h
    exact h.trans (M2cal_mono d _ _ hdpos hτ'0 hτ')
  calc pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤ _ := hS
    _ ≤ interBound' d τ ε (d * IG) (d * Iq) := hcomb
    _ ≤ finalBound d (Pointwise.Gbar d) τ ε :=
        route2_scalar' d _ τ ε _ _ hdR hτ0 hε0 hε hGb2 hg hm

end Route2

#print axioms Route2.var_S_route2
