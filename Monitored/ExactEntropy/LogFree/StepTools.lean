import ExactEntropy.LogFree.Normalised
import ExactEntropy.LogFree.Scalar
import ExactEntropy.Variance.SpectralWindows
import RqcLean.Analysis.Gronwall
import RqcLean.Haar.Twirl2Real
import ExactEntropy.Tools.IncrementTraces
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Basic
import RqcLean.Matrix.Eigenvalues.UnitaryInvariant
import RqcLean.Spectral.PowerSums

/-!
# LogFree/StepTools: general lemmas for one step of the walk and for its iteration

They serve the moment bounds of `LogFree/StepM3` (`m̃₃`, `m̃₂`) and `LogFree/HalfMoment` (`Z⁻²`).  Throughout, `C` is Hermitian and
traceless with `−ε ⪯ C ⪯ ε`, `C′ = cj u C = u C uᴴ`, and `Γ = Gam F` is the normalised state in the frame `F`.

* `re_trace_Gam`, `re_trace_Gam_sq_le_one`: `tr Γ = 1`, `tr Γ² ≤ 1`;
* `int_comb5`: the Haar mean of a linear combination of five functions;
* `cj_lo`, `cj_hi`, `integrable_frame`: the one-step hypotheses for `C′`;
* `setupC`: `C = B Bᴴ − 1` satisfies the one-step hypotheses;
* `int_step_le`, `iter_lin`, `pow_le_exp`: a one-step bound integrated along the walk, and its iteration.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace LogFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

open ThetaFree

/-! ## The frame -/

section pathwise

theorem re_trace_lin (G X : Mat) (a : ℝ) :
    (G * (X - a • (1 : Mat))).trace.re = (G * X).trace.re - a * G.trace.re := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, Complex.sub_re, re_trace_smul]

variable {F : Matrix (Fin d) (Fin d) ℂ}

theorem Gam_isHermitian (F : Mat) : (Gam F).IsHermitian := Gam_herm F

theorem Gam_sq_psd (F : Mat) : (Gam F * Gam F).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Gam F)
  rwa [(Gam_herm F)] at h

theorem re_trace_Gam (hT : 0 < Tr F) : (Gam F).trace.re = 1 := by
  have h := congrArg Complex.re (trace_Gam hT)
  simpa using h

end pathwise

/-! ## Integration of a pathwise bound -/

section integrate

theorem integrable_comb5 {f1 f2 f3 f4 f5 : UG d → ℝ} (h1 : Integrable f1 haarU)
    (h2 : Integrable f2 haarU) (h3 : Integrable f3 haarU) (h4 : Integrable f4 haarU)
    (h5 : Integrable f5 haarU) (c0 c1 c2 c3 c4 c5 : ℝ) :
    Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U + c5 * f5 U) haarU :=
  (((((integrable_const c0).add (h1.const_mul c1)).add (h2.const_mul c2)).add
    (h3.const_mul c3)).add (h4.const_mul c4)).add (h5.const_mul c5)

theorem int_comb5 {f1 f2 f3 f4 f5 : UG d → ℝ} (h1 : Integrable f1 haarU)
    (h2 : Integrable f2 haarU) (h3 : Integrable f3 haarU) (h4 : Integrable f4 haarU)
    (h5 : Integrable f5 haarU) (c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ U, (c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U + c5 * f5 U) ∂haarU
      = c0 + c1 * ∫ U, f1 U ∂haarU + c2 * ∫ U, f2 U ∂haarU + c3 * ∫ U, f3 U ∂haarU
        + c4 * ∫ U, f4 U ∂haarU + c5 * ∫ U, f5 U ∂haarU := by
  have s1 : Integrable (fun U => c0 + c1 * f1 U) haarU := (integrable_const c0).add (h1.const_mul c1)
  have s2 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U) haarU := s1.add (h2.const_mul c2)
  have s3 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U) haarU :=
    s2.add (h3.const_mul c3)
  have s4 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U) haarU :=
    s3.add (h4.const_mul c4)
  rw [integral_add s4 (h5.const_mul c5), integral_add s3 (h4.const_mul c4),
    integral_add s2 (h3.const_mul c3), integral_add s1 (h2.const_mul c2),
    integral_add (integrable_const c0) (h1.const_mul c1), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

end integrate

/-! ## One step -/

section onestep

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem cj_lo (hlo : (ε • (1 : Mat) + C).PosSemidef) (u : UG d) :
    (cj u C + ε • (1 : Mat)).PosSemidef := by
  rw [← conj_add_smul]
  have h := hlo.mul_mul_conjTranspose_same (u : Mat)
  exact h

theorem cj_hi (hhi : (ε • (1 : Mat) - C).PosSemidef) (u : UG d) :
    (ε • (1 : Mat) - cj u C).PosSemidef := by
  rw [← conj_sub_smul]
  exact hhi.mul_mul_conjTranspose_same (u : Mat)

theorem integrable_frame {f : Mat → ℝ} (hf : Variance.WinReg f) (hfs : Rqc.IsSpectral f)
    (hBB : B * Bᴴ = 1 + C) (hB : IsUnit B.det) {F : Mat} (hY : (F * Fᴴ).PosDef) :
    Integrable (fun u => f (Fᴴ * (1 + cj u C) * F)) haarU := by
  have h := Variance.integrable_comp_step hf hB hY
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  exact spectral_step_frame hfs hBB F u

/-- `tr Γ² ≤ 1` -/
theorem re_trace_Gam_sq_le_one (hd : 0 < d) {F : Mat} (hF : IsUnit F.det) (hY : (F * Fᴴ).PosDef) :
    (Gam F * Gam F).trace.re ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := m2n_le hd hY
  rw [m2n_swap, m2n_frame (Tr_pos hd hF)] at h1
  exact le_of_mul_le_mul_left (by linarith : (d : ℝ) * _ ≤ d * 1) hdR

end onestep

/-! ## The walk: setup and iteration -/

section walk

/-- the repo's standing hypotheses produce `C = B Bᴴ − 1` with the one-step hypotheses
(`Variance.walk_setup`, as in `ThetaFree.var_S_thetaFree`) -/
theorem setupC (B : Mat) (htr : (Bᴴ * B).trace.re = d)
    (hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1) :
    ∃ C : Mat, B * Bᴴ = 1 + C ∧ C.IsHermitian ∧ C.trace = 0
      ∧ (Rqc.PowerSums.ε (Setting.stepC B) • (1 : Mat) + C).PosSemidef
      ∧ (Rqc.PowerSums.ε (Setting.stepC B) • (1 : Mat) - C).PosSemidef
      ∧ (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = Rqc.PowerSums.κ d (Setting.stepC B) := by
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1|
      ≤ Rqc.PowerSums.ε (Setting.stepC B) := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  obtain ⟨_, hC, hup, hlw⟩ := Variance.walk_setup hε1 heig
  refine ⟨B * Bᴴ - 1, by abel, hC, trace_C_zero B htr, hlw, hup, ?_⟩
  rw [p2_eq_trace B]; unfold Rqc.PowerSums.κ; ring

/-- linear recursion `u (k+1) ≤ λ u k + c`, `u 0 ≤ 1` -/
theorem iter_lin {u : ℕ → ℝ} {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (h0 : u 0 ≤ 1)
    (hs : ∀ k, u (k + 1) ≤ lam * u k + c) (t : ℕ) : u t ≤ lam ^ t * (1 + t * c) :=
  (Rqc.rec_growth hlam hc t fun s _ => hs s).trans
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) t))

/-- `(1 + βκ/d)^t ≤ e^{β' τ/d}` for `β ≤ β'`, `τ = κ t` -/
theorem pow_le_exp {β β' κ d : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') (hκ : 0 ≤ κ) (hd : 0 < d) (t : ℕ) :
    (1 + β * κ / d) ^ t ≤ Real.exp (β' * (κ * t) / d) := by
  have h0 : 0 ≤ β * κ / d := by positivity
  calc (1 + β * κ / d) ^ t ≤ Real.exp (t * (β * κ / d)) :=
        Rqc.one_add_pow_le_exp_nat_mul (by linarith) t
    _ ≤ Real.exp (β' * (κ * t) / d) := by
        apply Real.exp_le_exp.mpr
        have : t * (β * κ / d) = β * (κ * t) / d := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hββ (by positivity)) hd.le

theorem int_X_zero (f : Mat → ℝ) (B : Mat) : ∫ V, f (Walk.X B 0 V) ∂Walk.P 0 = f 1 := by
  simp [Walk.X_zero]

/-- one step of the moment recursion along the walk -/
theorem int_step_le {f : Mat → ℝ} (hf : Variance.WinReg f) {B : Mat} (hB : IsUnit B.det)
    {lam : ℝ} {g : Mat → ℝ} (hg : Variance.WinReg g) (c : ℝ)
    (hP : ∀ Y : Mat, Y.PosDef → Variance.P1 B f Y ≤ lam * f Y + c * g Y) (k : ℕ) :
    ∫ V, f (Walk.X B (k + 1) V) ∂Walk.P (k + 1)
      ≤ lam * ∫ V, f (Walk.X B k V) ∂Walk.P k + c * ∫ V, g (Walk.X B k V) ∂Walk.P k := by
  rw [Variance.integral_X_succ_W hf hB k]
  have i1 : Integrable (fun V => Variance.P1 B f (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path ((hf.P1step hB).continuous_X hB k)
  have i2 : Integrable (fun V => f (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path (hf.continuous_X hB k)
  have i3 : Integrable (fun V => g (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path (hg.continuous_X hB k)
  have i23 : Integrable (fun V => lam * f (Walk.X B k V) + c * g (Walk.X B k V)) (Walk.P k) :=
    (i2.const_mul lam).add (i3.const_mul c)
  have h := integral_mono i1 i23 fun V => hP _ (Walk.X_posDef B hB k V)
  rw [integral_add (i2.const_mul lam) (i3.const_mul c), integral_const_mul,
    integral_const_mul] at h
  exact h

end walk

end LogFree
