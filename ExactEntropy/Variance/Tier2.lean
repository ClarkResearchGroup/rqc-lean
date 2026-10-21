import ExactEntropy.Variance.PropA
import ExactEntropy.Variance.Tier1
import ExactEntropy.Variance.Moments
import ExactEntropy.Rate2.Cubic
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Matrix.SpecSum
import RqcLean.Analysis.Entropy
import RqcLean.Matrix.Klein
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.Poincare.Statement

/-!
# Tier 2: Theorem B of `variance_note.tex` (eq. (Bsimple))

* `mt_normEig`: with `l = normEig X`, `m̃ₙ = m̂ₙ / Zⁿ` (`m̂ₙ = tr Xⁿ / d`, `Z = tr X / d`).
* `dGm_split`: the threshold split at `Z = 1/2` done **pointwise**:
  `d·Gm X ≤ 1.065 a + 2.148·8 m̂₃/a + 8 m̂₂ log² a + 4 d Ḡ_d (Z − 1)²`
  (on `Z ≥ 1/2` Lemma pointwise with `m̃ₙ ≤ 2ⁿ m̂ₙ`; on `Z < 1/2`, `G ≤ Ḡ_d` and `(Z−1)² ≥ 1/4`,
  i.e. Chebyshev in pointwise form).
* `dint_Gm_le`: integrated, with `E(Z − 1)² ≤ 𝒱 = FluctSimple.Vb` (`Rate2.intZsq_le`).
* `tier2_scalar`: the real-arithmetic assembly (constants 277, 68.1, 17.4, 5.9, 2.53).
* `var_S_tier2`: Theorem B, (Bsimple).
-/

open Rqc
open MeasureTheory Matrix Real
open scoped ComplexOrder

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Pointwise split -/

theorem mt_normEig {X : Mat} (hX : X.PosDef) (hd : 0 < d) (n : ℕ) :
    Pointwise.mt (normEig hX.1) n
      = (Rqc.specSum (fun x => x ^ n) X / d) / (Rqc.specSum id X / d) ^ n := by
  have hp := hX.eigenvalues_pos
  have hc : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Rqc.specSum_of_isHermitian hX.1, Rqc.specSum_of_isHermitian hX.1]
  unfold Pointwise.mt normEig
  simp only [id]
  rw [Finset.sum_div, Finset.sum_div, one_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  rw [← mul_pow]
  congr 1
  field_simp

theorem Gbar_nonneg (hd : 2 ≤ d) : 0 ≤ Pointwise.Gbar d := by
  unfold Pointwise.Gbar
  have h1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hl := Real.log_nonneg h1
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- the threshold split at `Z = 1/2`, pointwise -/
theorem dGm_split {X : Mat} (hX : X.PosDef) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.vnGradSq X ≤ (1065 / 1000 : ℝ) * a
        + (2148 / 1000 : ℝ) * 8 * (Rqc.specSum (fun x => x ^ 3) X / d) / a
        + 8 * (Rqc.specSum (fun x => x ^ 2) X / d) * Real.log a ^ 2
        + 4 * d * Pointwise.Gbar d * (Rqc.specSum id X / d - 1) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set l := normEig hX.1
  have hpos : ∀ i, 0 < l i := normEig_pos hX
  have hsum : ∑ i, l i = 1 := normEig_sum hX hd0
  have hp := hX.eigenvalues_pos
  set Z := Rqc.specSum id X / d with hZ
  set m2 := Rqc.specSum (fun x => x ^ 2) X / d with hm2
  set m3 := Rqc.specSum (fun x => x ^ 3) X / d with hm3
  have hZ0 : 0 < Z := by
    rw [hZ, Rqc.specSum_of_isHermitian hX.1]
    exact div_pos (Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩) hdR
  have hm20 : 0 ≤ m2 := by
    rw [hm2, Rqc.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hm30 : 0 ≤ m3 := by
    rw [hm3, Rqc.specSum_of_isHermitian hX.1]
    exact div_nonneg (Finset.sum_nonneg fun j _ => by have := hp j; positivity) hdR.le
  have hGb := Gbar_nonneg hd
  have hlog2 : 0 ≤ Real.log a ^ 2 := sq_nonneg _
  have hT3 : 0 ≤ (2148 / 1000 : ℝ) * 8 * m3 / a := by positivity
  have hT2 : 0 ≤ 8 * m2 * Real.log a ^ 2 := by positivity
  rw [Gm_of_isHermitian hX.1]
  by_cases hZh : 1 / 2 ≤ Z
  · have hpw := Pointwise.dG_pointwise hpos hsum a ha
    rw [mt_normEig hX hd0, mt_normEig hX hd0] at hpw
    rw [← hZ, ← hm2, ← hm3] at hpw
    have h3 : m3 / Z ^ 3 ≤ 8 * m3 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 8 * Z ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hZh 3]
      nlinarith
    have h2 : m2 / Z ^ 2 ≤ 4 * m2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 4 * Z ^ 2 := by nlinarith
      nlinarith
    have e3 : (2148 / 1000 : ℝ) * (m3 / Z ^ 3) / a ≤ (2148 / 1000 : ℝ) * 8 * m3 / a := by
      rw [mul_assoc (2148 / 1000 : ℝ) 8]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    have e2 : 2 * (m2 / Z ^ 2) * Real.log a ^ 2 ≤ 8 * m2 * Real.log a ^ 2 := by
      nlinarith
    have e4 : 0 ≤ 4 * d * Pointwise.Gbar d * (Z - 1) ^ 2 := by positivity
    linarith
  · push Not at hZh
    have hG := Pointwise.G_le_Gbar hpos hsum hd
    have hsq : (1 : ℝ) ≤ 4 * (Z - 1) ^ 2 := by nlinarith
    have : (d : ℝ) * Rqc.sqLogVar l ≤ 4 * d * Pointwise.Gbar d * (Z - 1) ^ 2 := by
      have h1 : (d : ℝ) * Rqc.sqLogVar l ≤ d * Pointwise.Gbar d :=
        mul_le_mul_of_nonneg_left hG hdR.le
      have h2 : (d : ℝ) * Pointwise.Gbar d ≤ (d * Pointwise.Gbar d) * (4 * (Z - 1) ^ 2) :=
        le_mul_of_one_le_right (by positivity) hsq
      linarith
    have ha1 : 0 ≤ (1065 / 1000 : ℝ) * a := by positivity
    linarith

/-! ## Integrated form -/

theorem dint_Gm_le (B : Mat) (hd : 2 ≤ d) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1)
    (t : ℕ) (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t ≤ (1065 / 1000 : ℝ) * a
        + (2148 / 1000 : ℝ) * 8 * (∫ V, m3 B t V ∂Walk.P t) / a
        + 8 * (∫ V, Walk.m2 B t V ∂Walk.P t) * Real.log a ^ 2
        + 4 * d * Pointwise.Gbar d * FluctSimple.Vb d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  have hGi := Walk.integrable_of_continuous_path (continuous_Gm_X B hB t)
  have hm3i := integrable_m3 B hB t
  have hm2i := Walk.integrable_of_continuous_path (Walk.continuous_m2 B hB t)
  have hZc : Continuous fun V => (Walk.Z B t V - 1) ^ 2 :=
    ((Walk.continuous_Z B hB t).sub continuous_const).pow 2
  have hZi := Walk.integrable_of_continuous_path hZc
  have hZ := Rate2.intZsq_le B hd hB htr hε t
  have hGb := Gbar_nonneg hd
  have hpt : ∀ V, (d : ℝ) * Rqc.vnGradSq (Walk.X B t V) ≤ (1065 / 1000 : ℝ) * a
      + (2148 / 1000 : ℝ) * 8 / a * m3 B t V + 8 * Real.log a ^ 2 * Walk.m2 B t V
      + 4 * d * Pointwise.Gbar d * (Walk.Z B t V - 1) ^ 2 := fun V => by
    have h := dGm_split (Walk.X_posDef B hB t V) hd a ha
    rw [m3, Walk.m2, Walk.Z]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hR : Integrable (fun V => (1065 / 1000 : ℝ) * a
      + (2148 / 1000 : ℝ) * 8 / a * m3 B t V + 8 * Real.log a ^ 2 * Walk.m2 B t V
      + 4 * d * Pointwise.Gbar d * (Walk.Z B t V - 1) ^ 2) (Walk.P t) :=
    (((integrable_const _).add (hm3i.const_mul _)).add (hm2i.const_mul _)).add
      (hZi.const_mul _)
  have hI : ∫ V, ((1065 / 1000 : ℝ) * a
      + (2148 / 1000 : ℝ) * 8 / a * m3 B t V + 8 * Real.log a ^ 2 * Walk.m2 B t V
      + 4 * d * Pointwise.Gbar d * (Walk.Z B t V - 1) ^ 2) ∂Walk.P t
      = (1065 / 1000 : ℝ) * a + (2148 / 1000 : ℝ) * 8 / a * (∫ V, m3 B t V ∂Walk.P t)
      + 8 * Real.log a ^ 2 * (∫ V, Walk.m2 B t V ∂Walk.P t)
      + 4 * d * Pointwise.Gbar d * ∫ V, (Walk.Z B t V - 1) ^ 2 ∂Walk.P t := by
    have i1 : Integrable (fun _ : Fin t → Rqc.UG d => (1065 / 1000 : ℝ) * a) (Walk.P t) :=
      integrable_const _
    have i2 : Integrable (fun V => (2148 / 1000 : ℝ) * 8 / a * m3 B t V) (Walk.P t) :=
      hm3i.const_mul _
    have i3 : Integrable (fun V => 8 * Real.log a ^ 2 * Walk.m2 B t V) (Walk.P t) :=
      hm2i.const_mul _
    have i4 : Integrable (fun V => 4 * d * Pointwise.Gbar d * (Walk.Z B t V - 1) ^ 2)
      (Walk.P t) := hZi.const_mul _
    have i12 : Integrable (fun V => (1065 / 1000 : ℝ) * a
      + (2148 / 1000 : ℝ) * 8 / a * m3 B t V) (Walk.P t) := i1.add i2
    have i123 : Integrable (fun V => (1065 / 1000 : ℝ) * a
      + (2148 / 1000 : ℝ) * 8 / a * m3 B t V + 8 * Real.log a ^ 2 * Walk.m2 B t V) (Walk.P t) :=
      i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [probReal_univ, one_smul]
  have hmono := integral_mono (hGi.const_mul (d : ℝ)) hR hpt
  rw [integral_const_mul, hI] at hmono
  have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 4 * d * Pointwise.Gbar d)
  have e : (2148 / 1000 : ℝ) * 8 / a * (∫ V, m3 B t V ∂Walk.P t)
      = (2148 / 1000 : ℝ) * 8 * (∫ V, m3 B t V ∂Walk.P t) / a := by ring
  rw [e] at hmono
  nlinarith

/-! ## The real-arithmetic assembly -/

theorem Vb_le_simple (d τ : ℝ) (hd : 1 ≤ d) (hτ : 0 ≤ τ) :
    FluctSimple.Vb d τ ≤ τ ^ 2 / (2 * d ^ 2) * exp (τ / d) := by
  unfold FluctSimple.Vb
  have hd0 : 0 < d := by linarith
  have h1 : 1 - 1 / d ^ 2 ≤ 1 := by have : 0 ≤ 1 / d ^ 2 := by positivity
                                    linarith
  have h1' : 0 ≤ 1 - 1 / d ^ 2 := by
    have : 1 / d ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hex : exp (τ * (d - 1) / d ^ 2) ≤ exp (τ / d) := by
    apply exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) hd0]
    nlinarith
  have hA : 0 ≤ τ ^ 2 / (2 * d ^ 2) := by positivity
  calc τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * exp (τ * (d - 1) / d ^ 2)
      ≤ τ ^ 2 / (2 * d ^ 2) * 1 * exp (τ / d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) hex (exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `17.015625 Ḡ ≤ 17.4 + 5.9 log d + 2.53 log² d` (with `log(d−1) ≤ log d`) -/
theorem Gbar_const (d : ℝ) (hd : 2 ≤ d) :
    2 * (8 * (33 / 32) ^ 2) * (4 / 27 * Real.log (d - 1) ^ 2 + Real.log 2 / 2 * Real.log (d - 1)
      + Real.log 2 ^ 2 + 4 * exp (-2))
      ≤ 17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2 := by
  have hl0 : 0 ≤ Real.log (d - 1) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (d - 1) ≤ Real.log d := Real.log_le_log (by linarith) (by linarith)
  have h2 := Real.log_two_lt_d9
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := Pointwise.exp_neg_two_le
  have hsq : Real.log (d - 1) ^ 2 ≤ Real.log d ^ 2 := pow_le_pow_left₀ hl0 hl1 2
  have hl2 : Real.log 2 ^ 2 ≤ 0.6931471808 ^ 2 := pow_le_pow_left₀ h2'.le h2.le 2
  have hm : Real.log 2 * Real.log (d - 1) ≤ 0.6931471808 * Real.log d :=
    mul_le_mul h2.le hl1 hl0 (by norm_num)
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Assembly of (Bsimple)** from the pieces (pure real arithmetic). -/
theorem tier2_scalar (d τ ε t I E2 E3 Vz G : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ)
    (hε : ε ≤ 1 / 33) (ht : 0 ≤ t)
    (hI : d * I ≤ (1065 / 1000 : ℝ) * (1 + τ) + (2148 / 1000 : ℝ) * 8 * E3 / (1 + τ)
      + 8 * E2 * Real.log (1 + τ) ^ 2 + 4 * d * G * Vz)
    (hE2 : E2 ≤ (1 + τ) * exp (τ / d)) (hE3 : E3 ≤ 183 / 100 * (1 + τ) ^ 2 * exp (3 * τ / d))
    (hV : Vz ≤ FluctSimple.Vb d τ) (hG0 : 0 ≤ G)
    (hG : G ≤ 4 / 27 * Real.log (d - 1) ^ 2 + Real.log 2 / 2 * Real.log (d - 1) + Real.log 2 ^ 2
      + 4 * exp (-2)) :
    8 * t * ε ^ 2 / ((1 - ε) ^ 2 * d) * I
      ≤ d ^ 2 * ε ^ 2 * t / (d ^ 2 - 1) * (1 + τ) / d ^ 2 * exp (3 * τ / d) *
        (277 + 68.1 * Real.log (1 + τ) ^ 2
          + τ / d * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2)) := by
  have hd0 : 0 < d := by linarith
  have h1τ : 0 < 1 + τ := by linarith
  set e1 := exp (τ / d)
  set e3 := exp (3 * τ / d)
  have he1 : 0 < e1 := exp_pos _
  have he13 : e1 ≤ e3 := exp_le_exp.mpr (by
    rw [div_le_div_iff_of_pos_right hd0]; linarith)
  have he3 : 1 ≤ e3 := one_le_exp (by positivity)
  set L := Real.log (1 + τ) ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  set Gb := 4 / 27 * Real.log (d - 1) ^ 2 + Real.log 2 / 2 * Real.log (d - 1) + Real.log 2 ^ 2
      + 4 * exp (-2)
  -- the four terms
  have A1 : (1065 / 1000 : ℝ) * (1 + τ) ≤ (1065 / 1000 : ℝ) * ((1 + τ) * e3) := by
    have := mul_le_mul_of_nonneg_left he3 h1τ.le; nlinarith
  have A2 : (2148 / 1000 : ℝ) * 8 * E3 / (1 + τ)
      ≤ (2148 / 1000 : ℝ) * 8 * (183 / 100) * ((1 + τ) * e3) := by
    rw [div_le_iff₀ h1τ]
    have : (2148 / 1000 : ℝ) * 8 * E3 ≤ (2148 / 1000 : ℝ) * 8 * (183 / 100 * (1 + τ) ^ 2 * e3) :=
      mul_le_mul_of_nonneg_left hE3 (by norm_num)
    nlinarith
  have A3 : 8 * E2 * L ≤ 8 * L * ((1 + τ) * e3) := by
    have : E2 ≤ (1 + τ) * e3 := hE2.trans (mul_le_mul_of_nonneg_left he13 h1τ.le)
    nlinarith
  have hVb := (hV.trans (Vb_le_simple d τ (by linarith) hτ))
  have A4 : 4 * d * G * Vz ≤ τ / d * (2 * Gb) * ((1 + τ) * e3) := by
    have h4 : 4 * d * G * Vz ≤ 4 * d * G * (τ ^ 2 / (2 * d ^ 2) * e1) :=
      mul_le_mul_of_nonneg_left hVb (by positivity)
    have hτ2 : τ ^ 2 * e1 ≤ τ * ((1 + τ) * e3) := by
      have : τ ^ 2 ≤ τ * (1 + τ) := by nlinarith
      calc τ ^ 2 * e1 ≤ τ * (1 + τ) * e3 := mul_le_mul this he13 he1.le (by positivity)
        _ = _ := by ring
    have e : 4 * d * G * (τ ^ 2 / (2 * d ^ 2) * e1) = 2 * G / d * (τ ^ 2 * e1) := by
      field_simp; ring
    have e' : τ / d * (2 * Gb) * ((1 + τ) * e3) = 2 * Gb / d * (τ * ((1 + τ) * e3)) := by
      field_simp
    rw [e'] 
    refine h4.trans (le_of_eq_of_le e ?_)
    have hGd : 2 * G / d ≤ 2 * Gb / d := div_le_div_of_nonneg_right (by linarith) hd0.le
    exact mul_le_mul hGd hτ2 (by positivity) (by
      have : 0 ≤ G := hG0
      have : 0 ≤ Gb := hG0.trans hG
      positivity)
  set Q := (1065 / 1000 : ℝ) + (2148 / 1000 : ℝ) * 8 * (183 / 100) + 8 * L + τ / d * (2 * Gb)
  have hQ : d * I ≤ ((1 + τ) * e3) * Q := by
    have : ((1 + τ) * e3) * Q = (1065 / 1000 : ℝ) * ((1 + τ) * e3)
        + (2148 / 1000 : ℝ) * 8 * (183 / 100) * ((1 + τ) * e3) + 8 * L * ((1 + τ) * e3)
        + τ / d * (2 * Gb) * ((1 + τ) * e3) := by ring
    linarith
  -- prefactor
  set θτ := d ^ 2 * ε ^ 2 * t / (d ^ 2 - 1)
  have hd21 : 0 < d ^ 2 - 1 := by nlinarith
  have h1ε : 0 < 1 - ε := by linarith
  have hpre : 8 * t * ε ^ 2 / (1 - ε) ^ 2 ≤ 8 * (33 / 32) ^ 2 * θτ := by
    have hθ : t * ε ^ 2 ≤ θτ := by
      simp only [θτ]
      rw [le_div_iff₀ hd21]; nlinarith [mul_nonneg ht (sq_nonneg ε)]
    rw [div_le_iff₀ (by positivity)]
    have h32 : 1 ≤ (33 / 32) ^ 2 * (1 - ε) ^ 2 := by
      have : (32 / 33 : ℝ) ≤ 1 - ε := by linarith
      have := pow_le_pow_left₀ (by norm_num) this 2
      nlinarith
    have hθ0 : 0 ≤ θτ := (mul_nonneg ht (sq_nonneg ε)).trans hθ
    calc 8 * t * ε ^ 2 = 8 * (t * ε ^ 2) := by ring
      _ ≤ 8 * θτ := by linarith
      _ ≤ 8 * θτ * ((33 / 32) ^ 2 * (1 - ε) ^ 2) := le_mul_of_one_le_right (by linarith) h32
      _ = _ := by ring
  have hR : 8 * (33 / 32) ^ 2 * Q ≤ 277 + 68.1 * L
      + τ / d * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2) := by
    have hG' : 2 * (8 * (33 / 32) ^ 2) * Gb
        ≤ 17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2 := Gbar_const d (by linarith)
    have hτd : 0 ≤ τ / d := by positivity
    have h1 := mul_le_mul_of_nonneg_left hG' hτd
    have e : 8 * (33 / 32) ^ 2 * Q = 8 * (33 / 32) ^ 2 * ((1065 / 1000 : ℝ)
        + (2148 / 1000 : ℝ) * 8 * (183 / 100)) + 8 * (33 / 32) ^ 2 * 8 * L
        + τ / d * (2 * (8 * (33 / 32) ^ 2) * Gb) := by simp only [Q]; ring
    rw [e]
    have h2 : 8 * (33 / 32) ^ 2 * 8 * L ≤ 68.1 * L := by nlinarith
    have h3 : 8 * (33 / 32) ^ 2 * ((1065 / 1000 : ℝ) + (2148 / 1000 : ℝ) * 8 * (183 / 100))
        ≤ (277 : ℝ) := by norm_num
    linarith
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Gb := hG0.trans hG
    positivity
  have hθ0 : 0 ≤ θτ := by positivity
  calc 8 * t * ε ^ 2 / ((1 - ε) ^ 2 * d) * I
      = 8 * t * ε ^ 2 / (1 - ε) ^ 2 / d ^ 2 * (d * I) := by field_simp
    _ ≤ 8 * t * ε ^ 2 / (1 - ε) ^ 2 / d ^ 2 * (((1 + τ) * e3) * Q) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
    _ ≤ 8 * (33 / 32) ^ 2 * θτ / d ^ 2 * (((1 + τ) * e3) * Q) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpre (by positivity))
          (by positivity)
    _ = θτ * (1 + τ) / d ^ 2 * e3 * (8 * (33 / 32) ^ 2 * Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

/-! ## Theorem B -/

/-- **Theorem B, eq. (Bsimple)**: for `tr(BᴴB) = d`, `16 ≤ d`, the Poincaré hypothesis and
`ε ≤ 1/33`, with `τ = κ t` and `θτ = d²ε²t/(d²−1)`,
`Var S_t ≤ θτ(1+τ)/d² · e^{3τ/d} · (277 + 68.1 log²(1+τ) + τ/d (17.4 + 5.9 log d + 2.53 log² d))`. -/
theorem var_S_tier2 (hd : 16 ≤ d) (hP : PoincareU d) (B : Mat)
    (htr : (Bᴴ * B).trace.re = d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    pvar t (Rqc.vnEntropy ∘ Walk.X B t) ≤
      (d : ℝ) ^ 2 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * t / ((d : ℝ) ^ 2 - 1)
        * (1 + Rqc.PowerSums.κ d (Setting.stepC B) * t) / (d : ℝ) ^ 2
        * exp (3 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d)
        * (277 + 68.1 * Real.log (1 + Rqc.PowerSums.κ d (Setting.stepC B) * t) ^ 2
          + Rqc.PowerSums.κ d (Setting.stepC B) * t / d
            * (17.4 + 5.9 * Real.log d + 2.53 * Real.log d ^ 2)) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε3 : 3 * ε < 1 := by linarith
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  -- glue as in `var_S_tier1`: `Bᴴ B ∈ [1 − ε, 1 + ε]`, `B Bᴴ = 1 + C`, `−ε ⪯ C ⪯ ε`
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hlo : 0 < 1 - ε := by linarith
  have hB : IsUnit B.det := by
    have hApd : (Bᴴ * B).PosDef := by
      have e : Bᴴ * B = (1 - ε) • (1 : Mat) + (Bᴴ * B - (1 - ε) • (1 : Mat)) := by abel
      rw [e]
      exact (PosDef.one.smul hlo).add_posSemidef
        (psd_sub_of_eig_ge (isHermitian_conjTranspose_mul_self B) fun i => (heig' i).1)
    have hdet := hApd.det_pos
    rw [det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  have hC : Cᴴ = C := by
    rw [hCdef, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hH' := isHermitian_mul_conjTranspose_self B
  have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
    rw [eig_mul_conj_eq B]; exact heig' i
  have hup : (ε • (1 : Mat) - C).PosSemidef := by
    have e : ε • (1 : Mat) - C = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [hCdef, add_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_le hH' fun i => (heigBB i).2
  have hlw : (ε • (1 : Mat) + C).PosSemidef := by
    have e : ε • (1 : Mat) + C = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [hCdef, sub_smul, one_smul]; abel
    rw [e]; exact psd_sub_of_eig_ge hH' fun i => (heigBB i).1
  -- the pieces
  have hτ : 0 ≤ τ := by
    have hκ : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
      unfold Rqc.PowerSums.κ
      have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
    exact mul_nonneg hκ (Nat.cast_nonneg t)
  have H := Rqc.HC.harishChandra d
  have hA := propA_S hε0 hε3 hC hBB hup hlw hd0 hP t
  have hI := dint_Gm_le B (by omega) hB htr (by linarith) t (1 + τ) (by linarith)
  have hE2 := Em2_le B H (by omega) hB htr (by linarith) t
  have hE3 := Em3_le B H hd hB htr hε t
  have hG0 := Gbar_nonneg (d := d) (by omega)
  have hsc := tier2_scalar (d : ℝ) τ ε t (∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t)
    (∫ V, Walk.m2 B t V ∂Walk.P t) (∫ V, m3 B t V ∂Walk.P t)
    (FluctSimple.Vb d τ) (Pointwise.Gbar d) hdR hτ hε (Nat.cast_nonneg t) hI hE2 hE3 le_rfl hG0
    le_rfl
  exact hA.trans hsc

end Variance

#print axioms Variance.var_S_tier2
