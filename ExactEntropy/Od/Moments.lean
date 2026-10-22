import ExactEntropy.Od.StepM3
import ExactEntropy.Od.StepMh
import ExactEntropy.Od.Renyi
import RqcLean.Matrix.Klein
import RqcLean.Spectral.PowerSums

/-!
# Od/Moments: Theorem mom (d), `E[d G(ρ_t)] ≤ Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}`

* `dGm_le_P_mat`: matrix form of `Renyi.dG_le_P`,
  `d·Gm X ≤ 1.065 a + 10.81 m̃₃(X)/a + 8.67 a^{3/2} m̃_{1/2}(X)`;
* `gam_scalar`: the scalar bracket with the Rényi constants,
  `1.065 + 1.732·10.81 + 8.67/√0.05602 ≤ 56.44` (value `56.42`);
* **`EdG_le`**: `d ∫ Gm(X_t) ≤ Gam d τ`, `τ = κ t`, at `a = 1 + τ`, from `Em3n_le`, `Emhn_le`.

Reconciliation with `Scalar.bracket_le`: that lemma uses `K₃ = 64e⁻² ≤ 8.662`, but `dG_le_P` is
proved with `K₃ = 8.67`, `K₁ = 1.065`, `K₂ = 10.81`; the bracket is re-proved here with those
constants and still fits under `56.44`.
-/

open Matrix MeasureTheory Real
open scoped ComplexOrder

noncomputable section

namespace Od

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}` -/
def Gam3 (d τ : ℝ) : ℝ := 56.44 * (1 + τ) * Real.exp (6.65 * τ / d)

theorem Gam3_ge (d τ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ) : 56.44 ≤ Gam3 d τ := by
  unfold Gam3
  have h1 : 1 ≤ Real.exp (6.65 * τ / d) := Real.one_le_exp (by positivity)
  nlinarith

theorem Gam3_mono (d τ₁ τ₂ : ℝ) (hd : 0 < d) (h0 : 0 ≤ τ₁) (h : τ₁ ≤ τ₂) :
    Gam3 d τ₁ ≤ Gam3 d τ₂ := by
  unfold Gam3
  have he : Real.exp (6.65 * τ₁ / d) ≤ Real.exp (6.65 * τ₂ / d) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
  have he0 := Real.exp_pos (6.65 * τ₁ / d)
  have : 56.44 * (1 + τ₁) ≤ 56.44 * (1 + τ₂) := by linarith
  exact mul_le_mul this he he0.le (by linarith)

/-- matrix form of Lemma P -/
theorem dGm_le_P_mat (hd : 0 < d) {X : Mat} (hX : X.PosDef) (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.vnGradSq X ≤ (1065 / 1000 : ℝ) * a + (1081 / 100 : ℝ) * m3n X / a
      + (867 / 100 : ℝ) * a ^ (3 / 2 : ℝ) * mhn X := by
  have hpos := Rqc.normEig_pos hX
  have hsum := Rqc.normEig_sum hX hd
  have h := dG_le_P hpos hsum a ha
  rw [Rqc.vnGradSq_of_isHermitian hX.1, m3n_eq_mt hX.1, mhn_eq_normEig hd hX]
  exact h

/-- the scalar bracket of Theorem mom (d) with the constants of `dG_le_P` -/
theorem gam_scalar (d τ E3 Eh : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ)
    (h3 : E3 ≤ 1.732 * (1 + τ) ^ 2 * Real.exp (6.65 * τ / d))
    (hh : Eh ≤ Real.exp (0.4268 * τ / d) / √(1 + 0.05602 * τ)) :
    (1065 / 1000 : ℝ) * (1 + τ) + (1081 / 100 : ℝ) * E3 / (1 + τ)
      + (867 / 100 : ℝ) * (1 + τ) ^ (3 / 2 : ℝ) * Eh ≤ Gam3 d τ := by
  set a := 1 + τ with ha
  have ha0 : 0 < a := by linarith
  set E := Real.exp (6.65 * τ / d) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE' : Real.exp (0.4268 * τ / d) ≤ E :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hd.le)
  have hrp : a ^ (3 / 2 : ℝ) = a * √a := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha0,
      Real.rpow_one]
  have hs0 : 0 < √(1 + 0.05602 * τ) := Real.sqrt_pos.mpr (by positivity)
  -- `0.23668 √a ≤ √(1 + c τ)`
  have hsa : 0.23668 * √a ≤ √(1 + 0.05602 * τ) := by
    rw [show (0.23668 : ℝ) = √(0.23668 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by rw [ha]; nlinarith)
  -- term 2
  have t2 : (1081 / 100 : ℝ) * E3 / a ≤ (1081 / 100 : ℝ) * 1.732 * a * E := by
    rw [div_le_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1081 / 100)
    nlinarith
  -- term 3
  have t3 : (867 / 100 : ℝ) * a ^ (3 / 2 : ℝ) * Eh ≤ (867 / 100 : ℝ) / 0.23668 * a * E := by
    rw [hrp]
    rcases le_or_gt Eh 0 with hneg | hpos
    · have : 0 ≤ (867 / 100 : ℝ) / 0.23668 * a * E := by positivity
      have : (867 / 100 : ℝ) * (a * √a) * Eh ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    · have hb : √a * Eh ≤ E / 0.23668 := by
        have h1 : √a * Eh ≤ √a * (Real.exp (0.4268 * τ / d) / √(1 + 0.05602 * τ)) :=
          mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
        have h2 : √a * (Real.exp (0.4268 * τ / d) / √(1 + 0.05602 * τ))
            ≤ √a * (E / √(1 + 0.05602 * τ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE' hs0.le) (Real.sqrt_nonneg _)
        have h3' : √a * (E / √(1 + 0.05602 * τ)) ≤ E / 0.23668 := by
          rw [mul_div_assoc', div_le_div_iff₀ hs0 (by norm_num)]
          have := mul_le_mul_of_nonneg_left hsa (by linarith : (0 : ℝ) ≤ E)
          nlinarith
        linarith
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 867 / 100 * a)
      calc (867 / 100 : ℝ) * (a * √a) * Eh = 867 / 100 * a * (√a * Eh) := by ring
        _ ≤ 867 / 100 * a * (E / 0.23668) := this
        _ = (867 / 100 : ℝ) / 0.23668 * a * E := by ring
  have t1 : (1065 / 1000 : ℝ) * a ≤ (1065 / 1000 : ℝ) * a * E := by nlinarith
  have hsum : (1065 / 1000 : ℝ) + (1081 / 100 : ℝ) * 1.732 + (867 / 100 : ℝ) / 0.23668 ≤ 56.44 := by
    norm_num
  have hae : 0 ≤ a * E := by positivity
  unfold Gam3
  rw [← ha, ← hE]
  nlinarith

/-- **Theorem mom (d)**: `E[d G(ρ_t)] ≤ Γ(τ) = 56.44 (1+τ) e^{6.65 τ/d}`, `τ = κ t`. -/
theorem EdG_le (B : Mat) (hd : 16 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    (d : ℝ) * ∫ V, Rqc.vnGradSq (Walk.X B t V) ∂Walk.P t
      ≤ Gam3 d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hε1 : ε < 1 := by linarith
  obtain ⟨C, hBB, hC, hC0, hlo, hhi, hκ⟩ := setupC B htr hε1
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  have hκ0 : 0 ≤ κ := Rqc.PowerSums.κ_nonneg (by omega) _
  set τ := κ * t with hτdef
  have hτ : 0 ≤ τ := mul_nonneg hκ0 (Nat.cast_nonneg t)
  set a := 1 + τ with ha
  have ha0 : 0 < a := by linarith
  have IG := Walk.integrable_of_continuous_path
    ((Variance.WinReg_Gm (d := d)).continuous_X hB t)
  have I3 := Walk.integrable_of_continuous_path ((WinReg_m3n (d := d)).continuous_X hB t)
  have Ih := Walk.integrable_of_continuous_path ((WinReg_mhn (d := d)).continuous_X hB t)
  have hpt : ∀ V, (d : ℝ) * Rqc.vnGradSq (Walk.X B t V)
      ≤ (1065 / 1000 : ℝ) * a + ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V)
        + ((867 / 100 : ℝ) * a ^ (3 / 2 : ℝ)) * mhn (Walk.X B t V) := fun V => by
    have := dGm_le_P_mat hd0 (Walk.X_posDef B hB t V) a ha0
    have e : (1081 / 100 : ℝ) * m3n (Walk.X B t V) / a
        = ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V) := by ring
    linarith
  have Isum : Integrable (fun V => (1065 / 1000 : ℝ) * a + ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V)
      + ((867 / 100 : ℝ) * a ^ (3 / 2 : ℝ)) * mhn (Walk.X B t V)) (Walk.P t) :=
    ((integrable_const _).add (I3.const_mul _)).add (Ih.const_mul _)
  have hint := integral_mono (IG.const_mul (d : ℝ)) Isum hpt
  have eI : ∫ V, ((1065 / 1000 : ℝ) * a + ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V)
      + ((867 / 100 : ℝ) * a ^ (3 / 2 : ℝ)) * mhn (Walk.X B t V)) ∂Walk.P t
      = (1065 / 1000 : ℝ) * a + ((1081 / 100 : ℝ) / a) * ∫ V, m3n (Walk.X B t V) ∂Walk.P t
        + ((867 / 100 : ℝ) * a ^ (3 / 2 : ℝ)) * ∫ V, mhn (Walk.X B t V) ∂Walk.P t := by
    have J1 : Integrable (fun V => (1065 / 1000 : ℝ) * a
        + ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V)) (Walk.P t) :=
      (integrable_const _).add (I3.const_mul _)
    have J2 : Integrable (fun V => ((867 / 100 : ℝ) * a ^ (3 / 2 : ℝ)) * mhn (Walk.X B t V))
        (Walk.P t) := Ih.const_mul _
    have J3 : Integrable (fun V => ((1081 / 100 : ℝ) / a) * m3n (Walk.X B t V)) (Walk.P t) :=
      I3.const_mul _
    rw [integral_add J1 J2, integral_add (integrable_const _) J3, integral_const,
      integral_const_mul, integral_const_mul]
    simp
  rw [eI, integral_const_mul] at hint
  have h3 := Em3n_le B hd htr hε t
  have hh := Emhn_le B hd htr hε t
  have hs := gam_scalar d τ _ _ hdR hτ h3 hh
  rw [← ha] at hs
  have e : (1081 / 100 : ℝ) / a * ∫ V, m3n (Walk.X B t V) ∂Walk.P t
      = (1081 / 100 : ℝ) * (∫ V, m3n (Walk.X B t V) ∂Walk.P t) / a := by ring
  have e2 : (867 / 100 : ℝ) * a ^ (3 / 2 : ℝ) * ∫ V, mhn (Walk.X B t V) ∂Walk.P t
      = (867 / 100 : ℝ) * a ^ (3 / 2 : ℝ) * ∫ V, mhn (Walk.X B t V) ∂Walk.P t := rfl
  linarith

end Od

#print axioms Od.gam_scalar
#print axioms Od.EdG_le
