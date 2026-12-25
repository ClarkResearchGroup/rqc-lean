import RqcLean.Entropy.Weighted.Hellinger
import RqcLean.Entropy.Frenkel
import RqcLean.Entropy.JensenShannon.Corner
import RqcLean.Entropy.JensenShannon.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Relative entropy from the Jensen–Shannon divergence and the Hellinger distance

For positive definite `X, Y` with `X ⪯ c Y` the unnormalized relative entropy
`D̃(X‖Y) = D(X‖Y) − re tr X + re tr Y` (`drelU`) is bounded by the Jensen–Shannon divergence `J(X, Y)` (`qjs`)
and the squared Hellinger distance `H²(X, Y) = re tr (√X − √Y)²` (`whell 1 X Y`).

## Main results

* `drelU_le_six_qjs_add_log_mul_hell`: `D̃(X‖Y) ≤ 6 J(X, Y) + log (c − 1) · H²(X, Y)` for `c ≥ 2`;
* `drelU_le_six_qjs_of_le_two`: `D̃(X‖Y) ≤ 6 J(X, Y)` for `c ≤ 2`;
* `drelU_le_six_qjs_add_log_mul_hell_of_one_le`: `D̃(X‖Y) ≤ 6 J(X, Y) + log c · H²(X, Y)` for `c ≥ 1`.

On the way: `negTrace_pencil_le_whell`, the bound `tr₋((1 − s) X + s Y) ≤ (s − 1) s H²(X, Y)` for `s ≥ 1`,
from the identity `(1 − s) X + s Y + (s − 1) s (√X − √Y)² = (√Y − (s − 1)(√X − √Y))²`.

## Proof

Write `N(s) = tr₋((1 − s) X + s Y)` (`pencilNegTrace`) and `w = frenkelWeight`. Frenkel's formula
(`frenkel_integral`) gives `D̃(X‖Y) = ∫ w(s) N(s) ds`, and, applied to the pairs `(X, M)` and `(Y, M)` with
`M = ½(X + Y)` and the substitutions `t = 2s`, `t = 2(1 − s)`,
`2 J(X, Y) = D̃(X‖M) + D̃(Y‖M) = 2 ∫ (w(2s) + w(2(1 − s))) N(s) ds`. Pointwise,
`w(s) N(s) − 6 (w(2s) + w(2(1 − s))) N(s) ≤ 1_{(c/(c−1), 2]}(s) · H² / (s − 1)` (`frenkel_pointwise_le`):
for `s < 0` and `s > 2` because `w(s) ≤ 6 (w(2s) + w(2(1 − s)))`; for `0 ≤ s ≤ c/(c − 1)` because the pencil is
positive semidefinite there; on `(c/(c−1), 2]` by the Hellinger bound on `N`. The right side integrates to
`H² log (c − 1)`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set
open scoped ComplexOrder

/-! ## Scalar facts -/

theorem inv_le_six_mul_inv_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : b * c ≤ 6 * a * (b + c)) : a⁻¹ ≤ 6 * (b⁻¹ + c⁻¹) := by
  rw [← sub_nonneg]
  have e : 6 * (b⁻¹ + c⁻¹) - a⁻¹ = (6 * a * (b + c) - b * c) / (a * b * c) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-- `w(s) ≤ 6 (w(2s) + w(2(1 − s)))` for `s < 0`, `w = frenkelWeight`. -/
theorem frenkelWeight_le_of_neg {s : ℝ} (hs : s < 0) :
    frenkelWeight s ≤ 6 * (frenkelWeight (2 * s) + frenkelWeight (2 * (1 - s))) := by
  unfold frenkelWeight
  rw [abs_of_neg hs, abs_of_neg (by linarith : 2 * s < 0), abs_of_pos (by linarith : (0 : ℝ) < 2 * (1 - s))]
  have h1 : 0 ≤ -s := by linarith
  have h2 : 0 ≤ 1 - s := by linarith
  have h3 : 0 ≤ 1 - 2 * s := by linarith
  have h4 : 0 ≤ 2 - s := by linarith
  have hR : 0 ≤ 4 * -s * (1 - s) * (1 - 2 * s) ^ 3 * (2 - s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) (pow_nonneg h3 3)) h4
  refine inv_le_six_mul_inv_add (mul_pos (by linarith) (by nlinarith)) (mul_pos (by linarith) (by nlinarith))
    (mul_pos (by linarith) (by nlinarith)) ?_
  have e : 6 * (-s * (s - 1) ^ 2) * (-(2 * s) * (2 * s - 1) ^ 2 + 2 * (1 - s) * (2 * (1 - s) - 1) ^ 2) -
      -(2 * s) * (2 * s - 1) ^ 2 * (2 * (1 - s) * (2 * (1 - s) - 1) ^ 2) =
      4 * -s * (1 - s) * (1 - 2 * s) ^ 3 * (2 - s) := by ring
  nlinarith [e, hR]

/-- `w(s) ≤ 6 (w(2s) + w(2(1 − s)))` for `s ≥ 2`, `w = frenkelWeight`. -/
theorem frenkelWeight_le_of_two_le {s : ℝ} (hs : 2 ≤ s) :
    frenkelWeight s ≤ 6 * (frenkelWeight (2 * s) + frenkelWeight (2 * (1 - s))) := by
  unfold frenkelWeight
  rw [abs_of_pos (by linarith : (0 : ℝ) < s), abs_of_pos (by linarith : (0 : ℝ) < 2 * s),
    abs_of_neg (by linarith : 2 * (1 - s) < 0)]
  have h1 : 0 ≤ s := by linarith
  have h2 : 0 ≤ s - 1 := by linarith
  have h3 : 0 ≤ 2 * s - 1 := by linarith
  have h4 : 0 ≤ s - 2 := by linarith
  have hR : 0 ≤ 4 * s * (s - 1) * (2 * s - 1) ^ 3 * (s - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) (pow_nonneg h3 3)) h4
  refine inv_le_six_mul_inv_add (mul_pos (by linarith) (by nlinarith)) (mul_pos (by linarith) (by nlinarith))
    (mul_pos (by linarith) (by nlinarith)) ?_
  have e : 6 * (s * (s - 1) ^ 2) * (2 * s * (2 * s - 1) ^ 2 + -(2 * (1 - s)) * (2 * (1 - s) - 1) ^ 2) -
      2 * s * (2 * s - 1) ^ 2 * (-(2 * (1 - s)) * (2 * (1 - s) - 1) ^ 2) =
      4 * s * (s - 1) * (2 * s - 1) ^ 3 * (s - 2) := by ring
  nlinarith [e, hR]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The pencil -/

/-- `N(s) = tr₋((1 − s) X + s Y)`, the integrand of Frenkel's formula without the weight. -/
def pencilNegTrace (X Y : Mat) (s : ℝ) : ℝ := negTrace ((1 - s) • X + s • Y)

/-- `√X √X = X` for `X ⪰ 0`. -/
theorem msqrt_mul_self {X : Mat} (hX : X.PosSemidef) : msqrt X * msqrt X = X := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt X]
  conv_rhs => rw [← cfc_id' ℝ X (hX.isHermitian : IsSelfAdjoint X)]
  refine cfc_congr fun x hx => ?_
  rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Real.mul_self_sqrt (hX.eigenvalues_nonneg i)

/-- **Hellinger bound on the pencil.** For `X, Y ⪰ 0` and `s ≥ 1`:
`tr₋((1 − s) X + s Y) ≤ (s − 1) s · re tr (√X − √Y)²`. -/
theorem negTrace_pencil_le_whell {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) {s : ℝ} (hs : 1 ≤ s) :
    pencilNegTrace X Y s ≤ (s - 1) * s * whell 1 X Y := by
  set A := msqrt X with hAdef
  set B := msqrt Y with hBdef
  have hA : Aᴴ = A := msqrt_conjTranspose X
  have hB : Bᴴ = B := msqrt_conjTranspose Y
  have hAA : A * A = X := msqrt_mul_self hX
  have hBB : B * B = Y := msqrt_mul_self hY
  set D := A - B with hDdef
  set R := B - (s - 1) • D with hRdef
  have hD : Dᴴ = D := by rw [hDdef, conjTranspose_sub, hA, hB]
  have hR : Rᴴ = R := by rw [hRdef, conjTranspose_sub, conjTranspose_smul, hD, hB, star_trivial]
  have hN : (((s - 1) * s) • (D * D)).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self D
    rw [hD] at h
    exact h.smul (mul_nonneg (by linarith) (by linarith))
  have key : (1 - s) • X + s • Y + ((s - 1) * s) • (D * D) = Rᴴ * R := by
    rw [hR, ← hAA, ← hBB, hRdef, hDdef]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
    module
  have h := negTrace_le hN (by rw [key]; exact posSemidef_conjTranspose_mul_self R)
  refine h.trans (le_of_eq ?_)
  unfold whell
  rw [trace_smul, Complex.smul_re, smul_eq_mul, Matrix.one_mul, sq]

omit [Fintype ι] [DecidableEq ι] in
/-- For `X ⪯ c Y`, `c > 1`, the pencil `(1 − s) X + s Y` is positive semidefinite for `0 ≤ s ≤ c/(c − 1)`. -/
theorem pencil_posSemidef {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) {c : ℝ} (hc : 1 < c)
    (hXY : (c • Y - X).PosSemidef) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ c / (c - 1)) :
    ((1 - s) • X + s • Y).PosSemidef := by
  rcases le_total s 1 with h1 | h1
  · exact (hX.smul (by linarith)).add (hY.smul hs0)
  · have hc1 : 0 < c - 1 := by linarith
    have h2 : 0 ≤ s - (s - 1) * c := by
      rw [le_div_iff₀ hc1] at hs
      nlinarith
    have e : (1 - s) • X + s • Y = (s - 1) • (c • Y - X) + (s - (s - 1) * c) • Y := by module
    rw [e]
    exact (hXY.smul (by linarith)).add (hY.smul h2)

/-! ## Frenkel's formula at the midpoint -/

/-- `D̃(X‖Y) = ∫ w(s) N(s) ds`. -/
theorem drelU_eq_integral_pencil {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) :
    Integrable (fun s => frenkelWeight s * pencilNegTrace X Y s) ∧
      drelU X Y = ∫ s, frenkelWeight s * pencilNegTrace X Y s := by
  obtain ⟨hint, hD⟩ := frenkel_integral hX hY
  refine ⟨hint, ?_⟩
  unfold drelU pencilNegTrace
  rw [hD, trace_sub, Complex.sub_re]
  ring

/-- `∫ w(2s) N(s) ds = ½ D̃(X‖M)`, `M = ½(X + Y)`. -/
theorem integral_pencil_left_mid {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) :
    Integrable (fun s => frenkelWeight (2 * s) * pencilNegTrace X Y s) ∧
      ∫ s, frenkelWeight (2 * s) * pencilNegTrace X Y s = drelU X ((1 / 2 : ℂ) • (X + Y)) / 2 := by
  set M := (1 / 2 : ℂ) • (X + Y) with hMdef
  have hM : M.PosDef := posDef_half_smul_add hX hY
  have hMr : M = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := half_smul_add_eq X Y
  obtain ⟨hint, hD⟩ := frenkel_integral hX hM
  have hpt : ∀ s : ℝ, (1 - 2 * s) • X + (2 * s) • M = (1 - s) • X + s • Y := fun s => by
    rw [hMr]; module
  have h1 := Measure.integral_comp_mul_left (fun t => frenkelWeight t * negTrace ((1 - t) • X + t • M)) 2
  have h2 := hint.comp_mul_left' (two_ne_zero : (2 : ℝ) ≠ 0)
  simp only [hpt] at h1 h2
  refine ⟨h2, ?_⟩
  unfold pencilNegTrace
  rw [h1, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  unfold drelU
  rw [hD, trace_sub, Complex.sub_re]
  ring

/-- `∫ w(2(1 − s)) N(s) ds = ½ D̃(Y‖M)`, `M = ½(X + Y)`. -/
theorem integral_pencil_right_mid {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) :
    Integrable (fun s => frenkelWeight (2 * (1 - s)) * pencilNegTrace X Y s) ∧
      ∫ s, frenkelWeight (2 * (1 - s)) * pencilNegTrace X Y s = drelU Y ((1 / 2 : ℂ) • (X + Y)) / 2 := by
  set M := (1 / 2 : ℂ) • (X + Y) with hMdef
  have hM : M.PosDef := posDef_half_smul_add hX hY
  have hMr : M = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := half_smul_add_eq X Y
  obtain ⟨hint, hD⟩ := frenkel_integral hY hM
  have hpt : ∀ s : ℝ, (1 - 2 * (1 - s)) • Y + (2 * (1 - s)) • M = (1 - s) • X + s • Y := fun s => by
    rw [hMr]; module
  have h1 := Measure.integral_comp_mul_left (fun t => frenkelWeight t * negTrace ((1 - t) • Y + t • M)) 2
  have h3 := integral_sub_left_eq_self
    (fun u => frenkelWeight (2 * u) * negTrace ((1 - 2 * u) • Y + (2 * u) • M)) volume (1 : ℝ)
  have h2 := (hint.comp_mul_left' (two_ne_zero : (2 : ℝ) ≠ 0)).comp_sub_left (1 : ℝ)
  simp only [hpt] at h2 h3
  refine ⟨h2, ?_⟩
  unfold pencilNegTrace
  rw [h3, h1, smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  unfold drelU
  rw [hD, trace_sub, Complex.sub_re]
  ring

/-! ## The pointwise comparison -/

/-- **Pointwise comparison of the Frenkel integrands.** For `X, Y ≻ 0`, `X ⪯ c Y`, `c ≥ 2`:
`w(s) N(s) − 6 (w(2s) + w(2(1 − s))) N(s) ≤ 1_{(c/(c−1), 2]}(s) · H²(X, Y) / (s − 1)`. -/
theorem frenkel_pointwise_le {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) {c : ℝ} (hc : 2 ≤ c)
    (hXY : (c • Y - X).PosSemidef) (s : ℝ) :
    frenkelWeight s * pencilNegTrace X Y s -
        6 * (frenkelWeight (2 * s) * pencilNegTrace X Y s +
          frenkelWeight (2 * (1 - s)) * pencilNegTrace X Y s) ≤
      indicator (Ioc (c / (c - 1)) 2) (fun s => whell 1 X Y * (s - 1)⁻¹) s := by
  have hn : 0 ≤ pencilNegTrace X Y s := negTrace_nonneg _
  have hH : 0 ≤ whell 1 X Y := whell_nonneg PosSemidef.one X Y
  have hc1 : 0 < c - 1 := by linarith
  have ha1 : 1 < c / (c - 1) := by rw [lt_div_iff₀ hc1]; linarith
  have hind : 0 ≤ indicator (Ioc (c / (c - 1)) 2) (fun s => whell 1 X Y * (s - 1)⁻¹) s :=
    indicator_nonneg (fun x hx => mul_nonneg hH (inv_nonneg.2 (by linarith [hx.1]))) s
  have hw1 := frenkelWeight_nonneg (2 * s)
  have hw2 := frenkelWeight_nonneg (2 * (1 - s))
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hw := mul_le_mul_of_nonneg_right (frenkelWeight_le_of_neg hs0) hn
    nlinarith
  rcases le_or_gt s (c / (c - 1)) with hsa | hsa
  · have h0 : pencilNegTrace X Y s = 0 :=
      negTrace_of_posSemidef (pencil_posSemidef hX.posSemidef hY.posSemidef (by linarith) hXY hs0 hsa)
    rw [h0]
    simpa using hind
  rcases le_or_gt s 2 with hs2 | hs2
  · rw [indicator_of_mem (show s ∈ Ioc (c / (c - 1)) 2 from ⟨hsa, hs2⟩)]
    have hs1 : 1 < s := ha1.trans hsa
    have hb := negTrace_pencil_le_whell hX.posSemidef hY.posSemidef hs1.le
    have hwb := mul_le_mul_of_nonneg_left hb (frenkelWeight_nonneg s)
    have e : frenkelWeight s * ((s - 1) * s * whell 1 X Y) = whell 1 X Y * (s - 1)⁻¹ := by
      unfold frenkelWeight
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]
      have : s - 1 ≠ 0 := by linarith
      have : s ≠ 0 := by linarith
      field_simp
    nlinarith [mul_nonneg hw1 hn, mul_nonneg hw2 hn]
  · rw [indicator_of_notMem (show s ∉ Ioc (c / (c - 1)) 2 from fun h => by linarith [h.2])]
    have hw := mul_le_mul_of_nonneg_right (frenkelWeight_le_of_two_le hs2.le) hn
    nlinarith

/-- `∫_{c/(c−1)}^2 H² / (s − 1) ds = H² log (c − 1)`. -/
theorem integral_indicator_inv_sub_one {c H : ℝ} (hc : 2 ≤ c) :
    Integrable (indicator (Ioc (c / (c - 1)) 2) (fun s => H * (s - 1)⁻¹)) ∧
      ∫ s, indicator (Ioc (c / (c - 1)) 2) (fun s => H * (s - 1)⁻¹) s = H * Real.log (c - 1) := by
  have hc1 : 0 < c - 1 := by linarith
  have ha1 : 1 < c / (c - 1) := by rw [lt_div_iff₀ hc1]; linarith
  have ha2 : c / (c - 1) ≤ 2 := by rw [div_le_iff₀ hc1]; linarith
  have hcont : ContinuousOn (fun s : ℝ => H * (s - 1)⁻¹) (Icc (c / (c - 1)) 2) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => by linarith [hx.1])
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).2
    ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x⁻¹) 1,
    integral_inv_of_pos (by linarith) (by norm_num)]
  congr 2
  field_simp
  ring

/-! ## Main results -/

/-- **Relative entropy from the Jensen–Shannon divergence and the Hellinger distance.** For positive definite
`X, Y` with `X ⪯ c Y`, `c ≥ 2`: `D̃(X‖Y) ≤ 6 J(X, Y) + log (c − 1) · re tr (√X − √Y)²`. -/
theorem drelU_le_six_qjs_add_log_mul_hell {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) {c : ℝ} (hc : 2 ≤ c)
    (hXY : (c • Y - X).PosSemidef) :
    drelU X Y ≤ 6 * qjs X Y + Real.log (c - 1) * whell 1 X Y := by
  obtain ⟨hF, hdrel⟩ := drelU_eq_integral_pencil hX hY
  obtain ⟨hF1, hI1⟩ := integral_pencil_left_mid hX hY
  obtain ⟨hF2, hI2⟩ := integral_pencil_right_mid hX hY
  obtain ⟨hint, hval⟩ := integral_indicator_inv_sub_one (H := whell 1 X Y) hc
  have hq := drelU_add_drelU_mid X Y
  have hG : Integrable (fun s => 6 * (frenkelWeight (2 * s) * pencilNegTrace X Y s +
      frenkelWeight (2 * (1 - s)) * pencilNegTrace X Y s)) := (hF1.add hF2).const_mul 6
  have hmono : ∫ s, (frenkelWeight s * pencilNegTrace X Y s - 6 * (frenkelWeight (2 * s) *
      pencilNegTrace X Y s + frenkelWeight (2 * (1 - s)) * pencilNegTrace X Y s)) ≤
      ∫ s, indicator (Ioc (c / (c - 1)) 2) (fun s => whell 1 X Y * (s - 1)⁻¹) s :=
    integral_mono (hF.sub hG) hint (frenkel_pointwise_le hX hY hc hXY)
  rw [integral_sub hF hG, integral_const_mul, integral_add hF1 hF2, hI1, hI2, hval] at hmono
  rw [hdrel]
  linarith

/-- For `X ⪯ c Y` with `c ≤ 2` the Hellinger term is not needed: `D̃(X‖Y) ≤ 6 J(X, Y)`. -/
theorem drelU_le_six_qjs_of_le_two {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) {c : ℝ} (hc : c ≤ 2)
    (hXY : (c • Y - X).PosSemidef) : drelU X Y ≤ 6 * qjs X Y := by
  have h2 : ((2 : ℝ) • Y - X).PosSemidef := by
    have e : (2 : ℝ) • Y - X = (c • Y - X) + (2 - c) • Y := by module
    rw [e]
    exact hXY.add (hY.posSemidef.smul (by linarith))
  have h := drelU_le_six_qjs_add_log_mul_hell hX hY le_rfl h2
  norm_num at h
  exact h

/-- `D̃(X‖Y) ≤ 6 J(X, Y) + log c · re tr (√X − √Y)²` for positive definite `X ⪯ c Y`, `c ≥ 1`. -/
theorem drelU_le_six_qjs_add_log_mul_hell_of_one_le {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) {c : ℝ}
    (hc : 1 ≤ c) (hXY : (c • Y - X).PosSemidef) :
    drelU X Y ≤ 6 * qjs X Y + Real.log c * whell 1 X Y := by
  have hH : 0 ≤ whell 1 X Y := whell_nonneg PosSemidef.one X Y
  rcases le_total c 2 with h | h
  · have h1 := drelU_le_six_qjs_of_le_two hX hY h hXY
    nlinarith [mul_nonneg (Real.log_nonneg hc) hH]
  · have h1 := drelU_le_six_qjs_add_log_mul_hell hX hY h hXY
    have hl : Real.log (c - 1) ≤ Real.log c := Real.log_le_log (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hl hH]

end Rqc
