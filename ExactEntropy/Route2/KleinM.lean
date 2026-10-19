import ExactEntropy.Route2.MatLog
import ExactEntropy.Route2.Gradient
import ExactEntropy.Variance.Klein

/-!
# Klein's inequality for `mlog`, relative entropy, and the exact entropy split (Route 2)

* `klein_mlog : re tr(ρ′ mlog ρ) ≤ re tr(ρ′ mlog ρ′)` (density matrices, `ρ ≻ 0`);
* `Drel ρ′ ρ := re tr(ρ′ (mlog ρ′ − mlog ρ))`, `Drel_nonneg`;
* `Drel_le_sym`: `Drel ρ′ ρ ≤ re tr((ρ′ − ρ)(mlog ρ′ − mlog ρ))` (both `≻ 0`);
* `Drel_le_log`: `ρ′ ⪯ rρ ⇒ Drel ρ′ ρ ≤ log r`;
* `Sm_eq_neg_trace_mlog_psd`, `S_diff_eq`, `S_diff_eq_unnorm`: the exact identity
  `S(ρ′) − S(ρ) = −re tr((ρ′ − ρ)(mlog ρ + S(ρ) I)) − Drel ρ′ ρ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Route2

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `re tr(Y P) ≥ 0` for `Y, P ⪰ 0` -/
theorem re_trace_mul_nonneg {Y P : Mat} (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  have h : (Y * P).trace.re = ∑ j, (((hP.1.eigenvectorUnitary : Mat)ᴴ * Y *
      (hP.1.eigenvectorUnitary : Mat)) j j).re * hP.1.eigenvalues j := by
    conv_lhs => rw [eig_self hP.1]
    exact re_trace_mul_conj_diagonal _ _ _
  rw [h]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hP.eigenvalues_nonneg j)
  exact (Complex.nonneg_iff.mp
    ((hY.conjTranspose_mul_mul_same _).diag_nonneg (i := j))).1

/-- **Klein's inequality** for `mlog`. -/
theorem klein_mlog {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    (ρ' * mlog ρ).trace.re ≤ (ρ' * mlog ρ').trace.re := by
  have h := Variance.klein hρ' hρ.1 htr' htr hρ.eigenvalues_pos
  rw [re_trace_mul_mlog ρ' hρ.1, re_trace_self_mul_mlog hρ'.1]
  linarith

/-- relative entropy `D(ρ′‖ρ) = re tr(ρ′(log ρ′ − log ρ))` -/
def Drel (ρ' ρ : Mat) : ℝ := (ρ' * (mlog ρ' - mlog ρ)).trace.re

theorem Drel_nonneg {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) : 0 ≤ Drel ρ' ρ := by
  have := klein_mlog hρ' hρ htr' htr
  unfold Drel; rw [Matrix.mul_sub, trace_sub, Complex.sub_re]; linarith

/-- symmetrised bound `D(ρ′‖ρ) ≤ tr((ρ′ − ρ)(log ρ′ − log ρ))` -/
theorem Drel_le_sym {ρ' ρ : Mat} (hρ' : ρ'.PosDef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    Drel ρ' ρ ≤ ((ρ' - ρ) * (mlog ρ' - mlog ρ)).trace.re := by
  have h1 := Drel_nonneg hρ.posSemidef hρ' htr htr'
  unfold Drel at *
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Complex.sub_re] at h1 ⊢
  linarith

/-- Loewner sandwich bound: `ρ′ ⪯ r ρ ⇒ D(ρ′‖ρ) ≤ log r` (`ρ′, ρ ≻ 0`, `tr ρ′ = 1`) -/
theorem Drel_le_log {ρ' ρ : Mat} (hρ' : ρ'.PosDef) (hρ : ρ.PosDef)
    (htr' : ρ'.trace.re = 1) {r : ℝ} (hr : 0 < r) (hle : (r • ρ - ρ').PosSemidef) :
    Drel ρ' ρ ≤ Real.log r := by
  have hm := mlog_mono hρ' hle
  rw [mlog_smul hρ hr] at hm
  have h := re_trace_mul_nonneg hρ'.posSemidef hm
  unfold Drel
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    trace_add, trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, htr', mul_one] at h ⊢
  linarith

/-- `S(X) = −re tr(X log X)` for `X ⪰ 0` of trace one -/
theorem Sm_eq_neg_trace_mlog_psd {X : Mat} (hX : X.PosSemidef) (htr : X.trace.re = 1) :
    Variance.Sm X = -(X * mlog X).trace.re := by
  rw [Variance.Sm_of_isHermitian hX.1, Variance.entVec, re_trace_self_mul_mlog hX.1]
  have hs : ∑ j, hX.1.eigenvalues j = 1 := by
    have h := congrArg Complex.re (hX.1.trace_eq_sum_eigenvalues)
    rw [htr, Complex.re_sum] at h
    rw [h]; rfl
  rw [hs]; simp

/-- **Exact split** (density matrices):
`S(ρ′) − S(ρ) = −re tr((ρ′ − ρ)(mlog ρ + S(ρ) I)) − D(ρ′‖ρ)`. -/
theorem S_diff_eq {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (hρ : ρ.PosSemidef)
    (htr' : ρ'.trace.re = 1) (htr : ρ.trace.re = 1) :
    Variance.Sm ρ' - Variance.Sm ρ
      = -((ρ' - ρ) * (mlog ρ + Variance.Sm ρ • (1 : Mat))).trace.re - Drel ρ' ρ := by
  rw [Sm_eq_neg_trace_mlog_psd hρ' htr', Sm_eq_neg_trace_mlog_psd hρ htr]
  unfold Drel
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_add, trace_smul, Complex.sub_re, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul, htr, htr']
  ring

/-- Unnormalised version: `X′, X ≻ 0` with traces `T′, T`, `ρ′ = X′/T′`, `ρ = X/T`:
`S(X′) − S(X) = −re tr((ρ′ − ρ) Lm X) − D(ρ′‖ρ)`, `Lm X = mlog ρ + S(X) I`. -/
theorem S_diff_eq_unnorm (hd : 0 < d) {X' X : Mat} (hX' : X'.PosDef) (hX : X.PosDef) :
    Variance.Sm X' - Variance.Sm X
      = -(((X'.trace.re)⁻¹ • X' - (X.trace.re)⁻¹ • X) * Lm X).trace.re
        - Drel ((X'.trace.re)⁻¹ • X') ((X.trace.re)⁻¹ • X) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT : ∀ Y : Mat, Y.PosDef → 0 < Y.trace.re := fun Y hY =>
    (Complex.pos_iff.mp hY.trace_pos).1
  have hT' := hT _ hX'
  have hT0 := hT _ hX
  have hp' : ((X'.trace.re)⁻¹ • X').PosDef := hX'.smul (inv_pos.mpr hT')
  have hp : ((X.trace.re)⁻¹ • X).PosDef := hX.smul (inv_pos.mpr hT0)
  have tr1 : ∀ (Y : Mat), 0 < Y.trace.re → ((Y.trace.re)⁻¹ • Y).trace.re = 1 := fun Y h => by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; field_simp
  have h := S_diff_eq hp'.posSemidef hp.posSemidef (tr1 _ hT') (tr1 _ hT0)
  have e1 : Variance.Sm ((X'.trace.re)⁻¹ • X') = Variance.Sm X' := by
    rw [Sm_eq_neg_trace_mlog_psd hp'.posSemidef (tr1 _ hT'), Sm_eq_neg_trace_mlog hX']
  have e2 : Variance.Sm ((X.trace.re)⁻¹ • X) = Variance.Sm X := by
    rw [Sm_eq_neg_trace_mlog_psd hp.posSemidef (tr1 _ hT0), Sm_eq_neg_trace_mlog hX]
  rw [e1, e2] at h
  rw [h]; rfl

end Route2

end

#print axioms Route2.klein_mlog
#print axioms Route2.Drel_nonneg
#print axioms Route2.Drel_le_sym
#print axioms Route2.Drel_le_log
#print axioms Route2.S_diff_eq
#print axioms Route2.S_diff_eq_unnorm
