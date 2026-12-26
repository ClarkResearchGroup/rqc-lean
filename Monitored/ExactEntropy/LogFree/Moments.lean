import ExactEntropy.LogFree.StepM3
import ExactEntropy.LogFree.HalfMoment
import ExactEntropy.LogFree.Renyi
import RqcLean.Entropy.Klein
import RqcLean.Spectral.PowerSums

/-!
# LogFree/Moments: Theorem mom (d), `E[d G(ρ_t)] ≤ Γ(τ) = 48 (1+τ) e^{6.65 τ/d}`

* `dGm_le_P_mat`: matrix form of `Renyi.dG_le_P`, with `μ = (1/d) tr X^{1/2}` (`halfTr`) and `Z = tr X/d`:
  `d·Gm X ≤ 2.6625 a + 9.8524 m̃₃(X)/a + 9.952 a (0.7 √a μ + 0.35 Z⁻²)`;
* `gam_scalar`: the scalar bracket `2.6625 + 1.6285²·9.8524 + 9.952 (0.7·9/4 + 0.35) ≤ 48`;
* **`EdG_le`**: `d ∫ Gm(X_t) ≤ Gam3 d τ`, `τ = κ t`, at `a = 1 + τ`, from `Em3n_le`, `sqrt_mul_E_halfTr_le`,
  `E_invZSq_le`.
-/

open Matrix MeasureTheory Real
open scoped ComplexOrder

noncomputable section

namespace LogFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `Γ(τ) = 48 (1+τ) e^{6.65 τ/d}` -/
def Gam3 (d τ : ℝ) : ℝ := 48 * (1 + τ) * Real.exp (6.65 * τ / d)

theorem Gam3_ge (d τ : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ) : 48 ≤ Gam3 d τ := by
  unfold Gam3
  have h1 : 1 ≤ Real.exp (6.65 * τ / d) := Real.one_le_exp (by positivity)
  nlinarith

theorem Gam3_mono (d τ₁ τ₂ : ℝ) (hd : 0 < d) (h0 : 0 ≤ τ₁) (h : τ₁ ≤ τ₂) :
    Gam3 d τ₁ ≤ Gam3 d τ₂ := by
  unfold Gam3
  have he : Real.exp (6.65 * τ₁ / d) ≤ Real.exp (6.65 * τ₂ / d) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
  have he0 := Real.exp_pos (6.65 * τ₁ / d)
  have : 48 * (1 + τ₁) ≤ 48 * (1 + τ₂) := by linarith
  exact mul_le_mul this he he0.le (by linarith)

/-- `m̃_{1/2}(ρ) = (tr X/d)^{-1/2} (1/d) tr X^{1/2}` for `ρ = X / tr X` -/
theorem mh_normEig {X : Mat} (hX : X.PosDef) :
    mh (Rqc.normEig hX.1) = halfTr X * √((d : ℝ) / X.trace.re) := by
  have hT : 0 ≤ X.trace.re := by
    rw [Rqc.re_trace_eq_sum_eigenvalues hX.1]
    exact Finset.sum_nonneg fun i _ => (hX.eigenvalues_pos i).le
  have e : ∀ i, √((d : ℝ) * Rqc.normEig hX.1 i) = √((d : ℝ) / X.trace.re) * √(hX.1.eigenvalues i) := fun i => by
    rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg d) hT), Rqc.re_trace_eq_sum_eigenvalues hX.1]
    unfold Rqc.normEig
    congr 1
    ring
  unfold mh halfTr
  rw [Rqc.specSum_of_isHermitian hX.1, Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  ring

/-- matrix form of Lemma P -/
theorem dGm_le_P_mat (hd : 0 < d) {X : Mat} (hX : X.PosDef) (a : ℝ) (ha : 0 < a) :
    (d : ℝ) * Rqc.vnGradSq X ≤ (26625 / 10000 : ℝ) * a + (98524 / 10000 : ℝ) * (m3n X / a)
      + (9952 / 1000 : ℝ) * (a * (7 / 10 * (√a * halfTr X) + 7 / 20 * invZSq X)) := by
  have hq : 0 < (d : ℝ) / X.trace.re := div_pos (by exact_mod_cast hd) (Rqc.trace_re_pos hd hX)
  have h4 : √((d : ℝ) / X.trace.re) ^ 4 = invZSq X := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq.le]
    rfl
  have h := dG_le_P (Rqc.normEig_pos hX) (Rqc.normEig_sum hX hd) a ha
    (mul_pos (Real.sqrt_pos.2 ha) (halfTr_pos hd hX)) (Real.sqrt_pos.2 hq)
    (by rw [mh_normEig hX, mul_assoc])
  rw [h4] at h
  rw [Rqc.vnGradSq_of_isHermitian hX.1, m3n_eq_mt hX.1]
  exact h

/-- the scalar bracket of Theorem mom (d) with the constants of `dG_le_P` -/
theorem gam_scalar (d τ E3 Es Er : ℝ) (hd : 0 < d) (hτ : 0 ≤ τ)
    (h3 : E3 ≤ Real.exp (6.65 * τ / d) * (1 + 1.6285 * τ) ^ 2)
    (hs : Es ≤ 9 / 4 * Real.exp (τ / (6 * d))) (hr : Er ≤ Real.exp (4 * τ / d)) :
    (26625 / 10000 : ℝ) * (1 + τ) + (98524 / 10000 : ℝ) * (E3 / (1 + τ))
      + (9952 / 1000 : ℝ) * ((1 + τ) * (7 / 10 * Es + 7 / 20 * Er)) ≤ Gam3 d τ := by
  unfold Gam3
  have ha0 : 0 < 1 + τ := by linarith
  have hE1 : 1 ≤ Real.exp (6.65 * τ / d) := Real.one_le_exp (by positivity)
  have hs' : Real.exp (τ / (6 * d)) ≤ Real.exp (6.65 * τ / d) := by
    rw [← div_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hr' : Real.exp (4 * τ / d) ≤ Real.exp (6.65 * τ / d) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hd.le)
  generalize Real.exp (6.65 * τ / d) = E at h3 hE1 hs' hr' ⊢
  have t1 : (1 + τ) * 1 ≤ (1 + τ) * E := mul_le_mul_of_nonneg_left hE1 ha0.le
  have hsq : (1 + 1.6285 * τ) ^ 2 ≤ 2.6521 * (1 + τ) ^ 2 := by nlinarith only [hτ, sq_nonneg τ]
  have t2 : E3 / (1 + τ) ≤ 2.6521 * ((1 + τ) * E) := by
    rw [div_le_iff₀ ha0]
    linarith only [h3, mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ E)]
  have t3 : (1 + τ) * (7 / 10 * Es + 7 / 20 * Er) ≤ (1 + τ) * (77 / 40 * E) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have t0 : 0 ≤ (1 + τ) * E := by linarith
  linarith

/-- **Theorem mom (d)**: `E[d G(ρ_t)] ≤ Γ(τ) = 48 (1+τ) e^{6.65 τ/d}`, `τ = κ t`. -/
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
  have Is := Walk.integrable_of_continuous_path (continuous_halfTr_X hB t)
  have Ir := Walk.integrable_of_continuous_path ((WinReg_invZSq (d := d)).continuous_X hB t)
  have J1 : Integrable (fun V => (26625 / 10000 : ℝ) * a + (98524 / 10000 : ℝ) * (m3n (Walk.X B t V) / a))
      (Walk.P t) := (integrable_const _).add ((I3.div_const a).const_mul _)
  have J2 : Integrable (fun V => (98524 / 10000 : ℝ) * (m3n (Walk.X B t V) / a)) (Walk.P t) :=
    (I3.div_const a).const_mul _
  have J3 : Integrable (fun V => 7 / 10 * (√a * halfTr (Walk.X B t V))) (Walk.P t) :=
    (Is.const_mul _).const_mul _
  have J4 : Integrable (fun V => 7 / 20 * invZSq (Walk.X B t V)) (Walk.P t) := Ir.const_mul _
  have J5 : Integrable (fun V => (9952 / 1000 : ℝ)
      * (a * (7 / 10 * (√a * halfTr (Walk.X B t V)) + 7 / 20 * invZSq (Walk.X B t V)))) (Walk.P t) :=
    ((J3.add J4).const_mul _).const_mul _
  have hint := integral_mono (IG.const_mul (d : ℝ)) (J1.add J5) fun V =>
    dGm_le_P_mat hd0 (Walk.X_posDef B hB t V) a ha0
  have eI : ∫ V, ((26625 / 10000 : ℝ) * a + (98524 / 10000 : ℝ) * (m3n (Walk.X B t V) / a)
      + (9952 / 1000 : ℝ) * (a * (7 / 10 * (√a * halfTr (Walk.X B t V)) + 7 / 20 * invZSq (Walk.X B t V))))
        ∂Walk.P t
      = (26625 / 10000 : ℝ) * a + (98524 / 10000 : ℝ) * ((∫ V, m3n (Walk.X B t V) ∂Walk.P t) / a)
        + (9952 / 1000 : ℝ) * (a * (7 / 10 * (√a * ∫ V, halfTr (Walk.X B t V) ∂Walk.P t)
          + 7 / 20 * ∫ V, invZSq (Walk.X B t V) ∂Walk.P t)) := by
    rw [integral_add J1 J5, integral_add (integrable_const _) J2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_div, integral_const_mul, integral_const_mul, integral_add J3 J4,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hs := gam_scalar d τ _ _ _ hdR hτ (Em3n_le B hd htr hε t) (sqrt_mul_E_halfTr_le hB (by omega) htr hε t)
    (E_invZSq_le B (by omega) htr hε t)
  rw [integral_const_mul] at hint
  exact hint.trans (eI.le.trans hs)

end LogFree
