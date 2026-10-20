import ExactEntropy.Variance.Spectral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import RqcLean.Matrix.SpecSum

/-!
# The matrix logarithm (Route 2)

* `mlog X`: the matrix logarithm in eigenbasis form, `V diag(log λ) Vᴴ` for Hermitian `X`
  (`0` off the Hermitian matrices); it agrees with `CFC.log` (`mlog_eq_log`, stated under the
  scoped `L2Operator` norm);
* `mlog_eq_eig`, `re_trace_mul_mlog` (eigen sum), `mlog_smul`, `mlog_mono` (explicit
  `PosSemidef` form of operator monotonicity), `continuousOn_mlog_specIn`;
* `Lm X = mlog (X / tr X) + Sm X • 1` (the note's `L(ρ) = log ρ + S(ρ) I`) and
  `Sm_eq_neg_trace_mlog : Sm X = −re tr(ρ log ρ)`;
* `sq_le_of_abs_le : −δ ⪯ Ξ ⪯ δ, ρ ⪰ 0, tr ρ = 1 ⇒ re tr(ρ Ξ²) ≤ δ²`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Route2

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- matrix logarithm (eigenbasis form; `0` off the Hermitian matrices) -/
def mlog (X : Mat) : Mat :=
  if h : X.IsHermitian then h.cfc Real.log else 0

theorem mlog_of_isHermitian {X : Mat} (hX : X.IsHermitian) : mlog X = hX.cfc Real.log := by
  simp [mlog, hX]

/-- eigenbasis form with the repo's `eigenvectorUnitary` convention -/
theorem mlog_eq_eig {X : Mat} (hX : X.IsHermitian) :
    mlog X = (hX.eigenvectorUnitary : Mat) *
      diagonal (fun i => (Real.log (hX.eigenvalues i) : ℂ)) * (hX.eigenvectorUnitary : Mat)ᴴ := by
  rw [mlog_of_isHermitian hX, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- `Vᴴ X V = diag λ` -/
theorem eig_conj_self {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat)ᴴ * X * (hX.eigenvectorUnitary : Mat)
      = diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
  have h := hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using h

/-- `X = V diag λ Vᴴ` -/
theorem eig_self {X : Mat} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Mat) * diagonal (fun i => (hX.eigenvalues i : ℂ))
      * (hX.eigenvectorUnitary : Mat)ᴴ := by
  have h := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  rfl

theorem eig_unitary {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat)ᴴ * (hX.eigenvectorUnitary : Mat) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2

theorem eig_unitary' {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat) * (hX.eigenvectorUnitary : Mat)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2

/-- `re tr(Y V diag(f) Vᴴ) = Σⱼ re(VᴴYV)ⱼⱼ fⱼ` (any `V`) -/
theorem re_trace_mul_conj_diagonal (Y V : Mat) (f : Fin d → ℝ) :
    (Y * (V * diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace.re
      = ∑ j, ((Vᴴ * Y * V) j j).re * f j := by
  have e : (Y * (V * diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace
      = (Vᴴ * Y * V * diagonal (fun i => (f i : ℂ))).trace := by
    have h := Matrix.trace_mul_comm (Y * V * diagonal (fun i => (f i : ℂ))) Vᴴ
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  rw [e, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag, Matrix.mul_diagonal]

/-- `re tr(Y log X)` as an eigen sum -/
theorem re_trace_mul_mlog (Y : Mat) {X : Mat} (hX : X.IsHermitian) :
    (Y * mlog X).trace.re = ∑ j, (((hX.eigenvectorUnitary : Mat)ᴴ * Y *
      (hX.eigenvectorUnitary : Mat)) j j).re * Real.log (hX.eigenvalues j) := by
  rw [mlog_eq_eig hX]; exact re_trace_mul_conj_diagonal _ _ _

/-- `re tr(X log X) = Σ λ log λ` -/
theorem re_trace_self_mul_mlog {X : Mat} (hX : X.IsHermitian) :
    (X * mlog X).trace.re = ∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j) := by
  rw [re_trace_mul_mlog X hX, eig_conj_self hX]
  simp

/-! ## Bridge to `CFC.log` (scoped norm/order instances confined here) -/

section CFCBridge
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem mlog_eq_log (X : Mat) : mlog X = CFC.log X := by
  by_cases hX : X.IsHermitian
  · rw [mlog_of_isHermitian hX]; unfold CFC.log; exact (hX.cfc_eq _).symm
  · simp only [mlog, hX, dite_false]; unfold CFC.log
    exact (cfc_apply_of_not_predicate X (fun h => hX h)).symm

/-- `log (c X) = log c • 1 + log X` for `c > 0`, `X ≻ 0` -/
theorem mlog_smul {X : Mat} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    mlog (c • X) = Real.log c • (1 : Mat) + mlog X := by
  rw [mlog_eq_log, mlog_eq_log]
  have := CFC.log_smul (r := c) X
    (fun x hx => ne_of_gt (hX.isStrictlyPositive.spectrum_pos hx)) hc.ne'
    hX.isHermitian.isSelfAdjoint
  rw [this, Algebra.algebraMap_eq_smul_one]

/-- operator monotonicity of `log`, explicit `PosSemidef` form -/
theorem mlog_mono {X Y : Mat} (hX : X.PosDef) (hXY : (Y - X).PosSemidef) :
    (mlog Y - mlog X).PosSemidef := by
  rw [mlog_eq_log, mlog_eq_log, ← Matrix.le_iff]
  exact CFC.log_le_log (Matrix.le_iff.mpr hXY) hX.isStrictlyPositive

theorem continuousOn_mlog_specIn_aux {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (mlog (d := d)) (Rqc.specIn a b) := by
  have hc : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => (ha.trans_le hx.1).ne'
  have h := continuousOn_cfc (A := Mat) (p := IsSelfAdjoint) isCompact_Icc Real.log hc
  have e : (mlog (d := d)) = cfc Real.log := funext fun X => by rw [mlog_eq_log]; rfl
  rw [e]
  refine h.mono fun X hX => ⟨hX.1, ?_⟩
  rw [hX.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Rqc.eigenvalues_mem hX i

end CFCBridge

/-- continuity of `mlog` on spectral windows `[a, b]`, `a > 0` (Pi topology) -/
theorem continuousOn_mlog_specIn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (mlog (d := d)) (Rqc.specIn a b) :=
  continuousOn_mlog_specIn_aux ha

/-! ## The entropy gradient `L` and the entropy -/

/-- `L(X) = log(X / tr X) + S(X / tr X) I` (the note's `L(ρ) = log ρ + S(ρ) I`) -/
def Lm (X : Mat) : Mat :=
  mlog ((X.trace.re)⁻¹ • X) + Variance.Sm X • (1 : Mat)

/-- `Sm X = −re tr(ρ log ρ)`, `ρ = X / tr X`, for `X ≻ 0` -/
theorem Sm_eq_neg_trace_mlog {X : Mat} (hX : X.PosDef) :
    Variance.Sm X = -(((X.trace.re)⁻¹ • X) * mlog ((X.trace.re)⁻¹ • X)).trace.re := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [Variance.Sm, Variance.entVec, Matrix.trace]
  set T := X.trace.re with hTdef
  set lam := hX.1.eigenvalues with hlam
  have hT : T = ∑ i, lam i := by
    rw [hTdef, hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [hlam]
  have hpos : ∀ i, 0 < lam i := hX.eigenvalues_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT0 : 0 < T := hT ▸ Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  rw [mlog_smul hX (inv_pos.mpr hT0)]
  have h1 : ((T⁻¹ • X) * (Real.log T⁻¹ • (1 : Mat) + mlog X)).trace.re
      = T⁻¹ * Real.log T⁻¹ * T + T⁻¹ * (X * mlog X).trace.re := by
    simp only [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, trace_add,
      trace_smul, smul_smul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    rw [← hTdef]; ring
  rw [h1, re_trace_self_mul_mlog hX.1, Variance.Sm_of_isHermitian hX.1, Variance.entVec, ← hlam,
    ← hT]
  have e : ∑ i, lam i / T * Real.log (lam i / T)
      = T⁻¹ * ∑ i, lam i * Real.log (lam i) - T⁻¹ * Real.log T * ∑ i, lam i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hpos i).ne' hT0.ne']; ring
  rw [e, ← hT, Real.log_inv]
  field_simp
  ring

/-! ## `−δ ⪯ Ξ ⪯ δ ⇒ tr(ρ Ξ²) ≤ δ²` -/

theorem isHermitian_real_smul_one (c : ℝ) : (c • (1 : Mat)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]

/-- diagonal of `Vᴴ (Ξ + c I) V` in the eigenbasis of `Ξ` -/
theorem eig_conj_add_smul {Ξ : Mat} (hΞ : Ξ.IsHermitian) (c : ℝ) (j : Fin d) :
    (((hΞ.eigenvectorUnitary : Mat)ᴴ * (Ξ + c • (1 : Mat)) *
      (hΞ.eigenvectorUnitary : Mat)) j j).re = hΞ.eigenvalues j + c := by
  rw [Matrix.mul_add, Matrix.add_mul, eig_conj_self hΞ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eig_unitary hΞ]
  simp

theorem eig_conj_smul_sub {Ξ : Mat} (hΞ : Ξ.IsHermitian) (c : ℝ) (j : Fin d) :
    (((hΞ.eigenvectorUnitary : Mat)ᴴ * (c • (1 : Mat) - Ξ) *
      (hΞ.eigenvectorUnitary : Mat)) j j).re = c - hΞ.eigenvalues j := by
  rw [Matrix.mul_sub, Matrix.sub_mul, eig_conj_self hΞ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eig_unitary hΞ]
  simp

theorem sq_le_of_abs_le {Ξ ρ : Mat} {δ : ℝ} (hlo : (Ξ + δ • (1 : Mat)).PosSemidef)
    (hhi : (δ • (1 : Mat) - Ξ).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    (ρ * (Ξ * Ξ)).trace.re ≤ δ ^ 2 := by
  have hΞ : Ξ.IsHermitian := by
    have := hlo.1.sub (isHermitian_real_smul_one (d := d) δ)
    rwa [add_sub_cancel_right] at this
  set W : Mat := (hΞ.eigenvectorUnitary : Mat) with hW
  set ξ := hΞ.eigenvalues with hξ
  have hsq : Ξ * Ξ = W * diagonal (fun i => ((ξ i ^ 2 : ℝ) : ℂ)) * Wᴴ := by
    have e := eig_self hΞ
    have hu := eig_unitary hΞ
    rw [← hW, ← hξ] at e; rw [← hW] at hu
    calc Ξ * Ξ = W * diagonal (fun i => (ξ i : ℂ)) * (Wᴴ * W) * diagonal (fun i => (ξ i : ℂ))
          * Wᴴ := by
            conv_lhs => rw [e]
            simp only [Matrix.mul_assoc]
      _ = W * diagonal (fun i => ((ξ i ^ 2 : ℝ) : ℂ)) * Wᴴ := by
            rw [hu, Matrix.mul_one, Matrix.mul_assoc W, diagonal_mul_diagonal]
            congr 3; funext i; push_cast; ring
  have hp : ∀ j, 0 ≤ ((Wᴴ * ρ * W) j j).re := fun j =>
    Complex.nonneg_iff.mp ((hρ.conjTranspose_mul_mul_same W).diag_nonneg) |>.1
  have hsum : ∑ j, ((Wᴴ * ρ * W) j j).re = 1 := by
    have := re_trace_mul_conj_diagonal ρ W (fun _ => 1)
    have hone : W * diagonal (fun _ => ((1 : ℝ) : ℂ)) * Wᴴ = 1 := by
      rw [Complex.ofReal_one, diagonal_one, Matrix.mul_one]; exact eig_unitary' hΞ
    rw [hone, Matrix.mul_one, htr] at this
    simpa using this.symm
  have hb : ∀ j, ξ j ^ 2 ≤ δ ^ 2 := fun j => by
    have h1 := eig_conj_add_smul hΞ δ j
    have h2 := eig_conj_smul_sub hΞ δ j
    rw [← hW] at h1 h2
    have g1 := Complex.nonneg_iff.mp ((hlo.conjTranspose_mul_mul_same W).diag_nonneg (i := j)) |>.1
    have g2 := Complex.nonneg_iff.mp ((hhi.conjTranspose_mul_mul_same W).diag_nonneg (i := j)) |>.1
    rw [h1] at g1; rw [h2] at g2
    nlinarith
  rw [hsq, re_trace_mul_conj_diagonal]
  calc ∑ j, ((Wᴴ * ρ * W) j j).re * ξ j ^ 2 ≤ ∑ j, ((Wᴴ * ρ * W) j j).re * δ ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hp j)
    _ = δ ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

end Route2

end

#print axioms Route2.mlog_eq_eig
#print axioms Route2.re_trace_mul_mlog
#print axioms Route2.mlog_smul
#print axioms Route2.mlog_mono
#print axioms Route2.continuousOn_mlog_specIn
#print axioms Route2.Sm_eq_neg_trace_mlog
#print axioms Route2.sq_le_of_abs_le
