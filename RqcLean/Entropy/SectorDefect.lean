import RqcLean.Entropy.DPI
import Mathlib.LinearAlgebra.Lagrange

/-!
# Tools for sector bounds: `D(ρ'‖ρ) ≤ log r`, the positive lift, relabelling of conditional expectations

Generic facts used for the entropy defect of a central sector (Eisert's notes, Lemma 5.3). For an orthogonal
projector `Q` commuting with a self-adjoint `Y`, the positive part `X = cfc (max · 0) Y` commutes with `Q` and
`Q X Q = (Q Y Q)₊` (Lagrange interpolation, `mul_cfc_eq_cfc_mul`); this is the positive lift of Eisert (5.11).

## Main results

* `Drel_le_log_of_posSemidef`: `ρ' ⪯ r ρ`, `ρ'` a state (not necessarily positive definite), `ρ ≻ 0` ⟹
  `D(ρ'‖ρ) ≤ log r`;
* `mul_aeval_add_smul`, `mul_cfc_eq_cfc_mul`: for an idempotent `Q` commuting with a self-adjoint `Y` and `f 0 = 0`,
  `Q · f(Y) = f(Q Y)`;
* `exists_posSemidef_lift` (Eisert (5.11)): the positive lift; `posSemidef_mul_of_commute`: commuting positive
  matrices have a positive product;
* `re_trace_mul_pos_of_proj`: `re tr(P ρ) > 0` for a nonzero projector `P` and `ρ ≻ 0`; `ne_zero_of_map_posDef`;
* relabelling `e : κ ≃ ι` of the basis: `pullMap e E Y = (E (Y ∘ e⁻¹)) ∘ e`, `IsCondExp.pullMap` (a CE pulls back
  to a CE), `submatrix_mul_submatrix_equiv`, `submatrix_submatrix_symm`, `submatrix_symm_submatrix`,
  `trace_submatrix_equiv'`.

The abstract Lemma 5.3 built on these (`Drel_condExp_sector_le`, `SectorDefectData`) is in the strong-design project,
`HigherMoment/StrongKDesign/Tools/SectorDefect.lean`.
-/

noncomputable section

namespace Rqc

open Matrix Filter Topology Polynomial
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## `D(ρ'‖ρ) ≤ log r` for a positive semidefinite state `ρ'` -/

section DrelLog

/-- **`ρ' ⪯ r ρ` ⟹ `D(ρ'‖ρ) ≤ log r`** for a state `ρ'` (positive semidefinite, trace one) and `ρ ≻ 0`, `r > 0`.
The positive definite case is `Drel_le_log`; the general case follows by mixing `ρ'` with the identity. -/
theorem Drel_le_log_of_posSemidef {ρ' ρ : Mat} (hρ' : ρ'.PosSemidef) (htr' : ρ'.trace.re = 1) (hρ : ρ.PosDef)
    {r : ℝ} (hr : 0 < r) (hle : (r • ρ - ρ').PosSemidef) : Drel ρ' ρ ≤ Real.log r := by
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card_pos_of_re_trace htr'
  set K : ℝ := ((Fintype.card ι : ℝ) * l)⁻¹ with hK
  have hKpos : 0 < K := inv_pos.2 (mul_pos hN hl)
  have hmem : ρ' ∈ stateSet ι := ⟨hρ', htr'⟩
  have hL : Tendsto (fun δ => Drel (mixId δ ρ') ρ) (𝓝[>] 0) (𝓝 (Drel ρ' ρ)) :=
    (continuousOn_Drel_left ρ ρ' hmem).tendsto.comp (tendsto_mixId hmem)
  have hR : Tendsto (fun δ : ℝ => Real.log (r + δ * K)) (𝓝[>] 0) (𝓝 (Real.log r)) := by
    have h0 : ContinuousAt (fun δ : ℝ => Real.log (r + δ * K)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp only [zero_mul, add_zero]; exact hr.ne')
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ
  have hpd := posDef_mixId hρ' htr' hδ.1 hδ.2.le
  refine Drel_le_log hpd hρ (re_trace_mixId htr' δ) (add_pos hr (mul_pos hδ.1 hKpos)) ?_
  -- `(r + δ K) ρ − mixId δ ρ' = (1 − δ)(r ρ − ρ') + δ r ρ + δ K (ρ − l)`
  have heq : (r + δ * K) • ρ - mixId δ ρ'
      = (1 - δ) • (r • ρ - ρ') + (δ * r) • ρ + (δ * K) • (ρ - l • (1 : Mat)) := by
    have hKl : δ * K * l = δ / Fintype.card ι := by
      have hl0 : l ≠ 0 := hl.ne'
      have hN0 : (Fintype.card ι : ℝ) ≠ 0 := hN.ne'
      rw [hK]; field_simp
    simp only [mixId, smul_sub, smul_smul, hKl]
    module
  rw [heq]
  refine ((hle.smul (by linarith [hδ.2] : (0 : ℝ) ≤ 1 - δ)).add
    (hρ.posSemidef.smul (by nlinarith [hδ.1] : (0 : ℝ) ≤ δ * r))).add
    (hsub.smul (by nlinarith [hδ.1] : (0 : ℝ) ≤ δ * K))

end DrelLog

/-! ## Functional calculus and a commuting projector -/

section Lift

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- For an idempotent `Q` commuting with `Y` and a real polynomial `p`:
`Q p(Y) + p(0) (1 − Q) = p(Q Y)`. -/
theorem mul_aeval_add_smul {Q Y : Mat} (hQQ : Q * Q = Q) (hc : Commute Q Y) (p : ℝ[X]) :
    Q * aeval Y p + p.eval 0 • (1 - Q) = aeval (Q * Y) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.mul_add, eval_add, add_smul, ← hp, ← hq]
    abel
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    rcases n with _ | n
    · simp only [pow_zero, mul_one, Matrix.mul_smul]
      rw [smul_sub]
      abel
    · have hQn : ∀ m : ℕ, Q ^ (m + 1) = Q := by
        intro m
        induction m with
        | zero => rw [zero_add, pow_one]
        | succ m ih => rw [pow_succ, ih, hQQ]
      rw [hc.mul_pow, hQn, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_smul, add_zero, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- **`Q f(Y) = f(Q Y)`** for an idempotent `Q` commuting with a self-adjoint `Y` (with `Q Y` self-adjoint) and any
`f` with `f 0 = 0`: both sides equal a Lagrange interpolation polynomial of `f` on `spec Y ∪ spec (Q Y) ∪ {0}`. -/
theorem mul_cfc_eq_cfc_mul {Q Y : Mat} (hQQ : Q * Q = Q) (hc : Commute Q Y) (hY : IsSelfAdjoint Y)
    (hQY : IsSelfAdjoint (Q * Y)) (f : ℝ → ℝ) (hf0 : f 0 = 0) : Q * cfc f Y = cfc f (Q * Y) := by
  have hfin : (spectrum ℝ Y ∪ spectrum ℝ (Q * Y) ∪ {0}).Finite :=
    ((Matrix.finite_real_spectrum (A := Y)).union (Matrix.finite_real_spectrum (A := Q * Y))).union
      (Set.finite_singleton 0)
  set s := hfin.toFinset
  set p : ℝ[X] := Lagrange.interpolate s id f
  have hp : ∀ x ∈ s, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx
  have h1 : cfc f Y = aeval Y p := by
    rw [← cfc_polynomial p Y hY]
    exact cfc_congr fun x hx => (hp x (by simp [s, hx])).symm
  have h2 : cfc f (Q * Y) = aeval (Q * Y) p := by
    rw [← cfc_polynomial p (Q * Y) hQY]
    exact cfc_congr fun x hx => (hp x (by simp [s, hx])).symm
  have h0 : p.eval 0 = 0 := by rw [hp 0 (by simp [s]), hf0]
  rw [h1, h2, ← mul_aeval_add_smul hQQ hc p, h0, zero_smul, add_zero]

/-- **The positive lift** (Eisert's notes, (5.11)). Let `Q` be an orthogonal projector commuting with a Hermitian
`Y` such that `Q Y Q ⪰ 0`. Then `X = cfc (max · 0) Y` (the positive part of `Y`) is positive semidefinite,
commutes with `Q`, and `Q X Q = Q Y Q`. -/
theorem exists_posSemidef_lift {Q Y : Mat} (hQQ : Q * Q = Q) (hY : Y.IsHermitian)
    (hc : Commute Q Y) (hpsd : (Q * Y * Q).PosSemidef) :
    (cfc (fun x : ℝ => max x 0) Y).PosSemidef ∧ Commute Q (cfc (fun x : ℝ => max x 0) Y) ∧
      Q * cfc (fun x : ℝ => max x 0) Y * Q = Q * Y * Q := by
  have hYsa : IsSelfAdjoint Y := hY
  have hQYQ : Q * Y * Q = Q * Y := by rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hQQ]
  have hQYsa : IsSelfAdjoint (Q * Y) := by rw [← hQYQ]; exact hpsd.isHermitian
  have hX : (cfc (fun x : ℝ => max x 0) Y).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (cfc_nonneg fun x _ => le_max_right x 0)
  have hcX : Commute Q (cfc (fun x : ℝ => max x 0) Y) := (hc.symm.cfc_real _).symm
  refine ⟨hX, hcX, ?_⟩
  have hXQ : Q * cfc (fun x : ℝ => max x 0) Y * Q = Q * cfc (fun x : ℝ => max x 0) Y := by
    rw [Matrix.mul_assoc, ← hcX.eq, ← Matrix.mul_assoc, hQQ]
  rw [hXQ, mul_cfc_eq_cfc_mul hQQ hc hYsa hQYsa _ (by simp), hQYQ]
  have hnn : 0 ≤ Q * Y := by rw [← hQYQ]; exact Matrix.nonneg_iff_posSemidef.2 hpsd
  calc cfc (fun x : ℝ => max x 0) (Q * Y) = cfc (fun x : ℝ => x) (Q * Y) :=
        cfc_congr fun x hx => max_eq_left (spectrum_nonneg_of_nonneg hnn hx)
    _ = Q * Y := cfc_id' ℝ (Q * Y) hQYsa

/-- Commuting positive semidefinite matrices have a positive semidefinite product. -/
theorem posSemidef_mul_of_commute {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) :
    (A * B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1
    (Commute.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) (Matrix.nonneg_iff_posSemidef.2 hB) h)

end Lift

/-! ## Positivity of sector weights -/

section Weights

/-- `re tr(P ρ) > 0` for a nonzero orthogonal projector `P` and `ρ ≻ 0`. -/
theorem re_trace_mul_pos_of_proj {P ρ : Mat} (hρ : ρ.PosDef) (hPh : Pᴴ = P) (hPP : P * P = P) (hP0 : P ≠ 0) :
    0 < (P * ρ).trace.re := by
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hPeq : Pᴴ * P = P := by rw [hPh, hPP]
  have hPpsd : P.PosSemidef := hPeq ▸ posSemidef_conjTranspose_mul_self P
  have h1 : 0 ≤ (P * (ρ - l • (1 : Mat))).trace.re := re_trace_mul_nonneg hPpsd hsub
  have htr0 : P.trace ≠ 0 := by
    rw [← hPeq]; exact fun h => hP0 (trace_conjTranspose_mul_self_eq_zero_iff.1 h)
  have htrnn : 0 ≤ P.trace := hPpsd.trace_nonneg
  have h2 : 0 < P.trace.re := by
    rcases (Complex.nonneg_iff.1 htrnn) with ⟨hre, him⟩
    refine lt_of_le_of_ne hre fun h => htr0 (Complex.ext ?_ ?_)
    · simpa using h.symm
    · simpa using him.symm
  have heq : (P * ρ).trace.re = (P * (ρ - l • (1 : Mat))).trace.re + l * P.trace.re := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, Complex.sub_re,
      Complex.real_smul, Complex.re_ofReal_mul]
    ring
  rw [heq]
  nlinarith

omit [DecidableEq ι] in
/-- A matrix whose image under a linear map is positive definite (on a nonempty index type) is nonzero. -/
theorem ne_zero_of_map_posDef [Nonempty ι] (Φ : Mat →ₗ[ℂ] Mat) {X : Mat} (h : (Φ X).PosDef) : X ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  have := h.trace_pos
  simp at this

end Weights

/-! ## Transport along a relabelling of the basis -/

section Transport

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The pull-back `Y ↦ (E (Y ∘ e⁻¹)) ∘ e` of a linear map on `Matrix ι ι ℂ` along `e : κ ≃ ι`. -/
def pullMap (e : κ ≃ ι) (E : Mat →ₗ[ℂ] Mat) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun Y := (E (Y.submatrix e.symm e.symm)).submatrix e e
  map_add' Y Z := by
    rw [show (Y + Z).submatrix e.symm e.symm = Y.submatrix e.symm e.symm + Z.submatrix e.symm e.symm from rfl,
      map_add]
    rfl
  map_smul' c Y := by
    rw [show (c • Y).submatrix e.symm e.symm = c • Y.submatrix e.symm e.symm from rfl, map_smul]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_apply (e : κ ≃ ι) (E : Mat →ₗ[ℂ] Mat) (Y : Matrix κ κ ℂ) :
    pullMap e E Y = (E (Y.submatrix e.symm e.symm)).submatrix e e := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem submatrix_mul_submatrix_equiv (e : κ ≃ ι) (A B : Mat) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e :=
  submatrix_mul_equiv A B e e e

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem submatrix_submatrix_symm (e : κ ≃ ι) (A : Mat) : (A.submatrix e e).submatrix e.symm e.symm = A := by
  simp [submatrix_submatrix]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem submatrix_symm_submatrix (e : κ ≃ ι) (Y : Matrix κ κ ℂ) :
    (Y.submatrix e.symm e.symm).submatrix e e = Y := by
  simp [submatrix_submatrix]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_submatrix_equiv' (e : κ ≃ ι) (A : Mat) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

/-- A conditional expectation pulls back to a conditional expectation. -/
theorem IsCondExp.pullMap (e : κ ≃ ι) {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) : IsCondExp (pullMap e E) where
  idem Y := by simp only [pullMap_apply, submatrix_submatrix_symm, hE.idem]
  map_one := by simp only [pullMap_apply, submatrix_one_equiv, hE.map_one]
  map_conjTranspose Y := by
    show (E (Yᴴ.submatrix e.symm e.symm)).submatrix e e = ((E (Y.submatrix e.symm e.symm)).submatrix e e)ᴴ
    rw [conjTranspose_submatrix, ← hE.map_conjTranspose, conjTranspose_submatrix]
  posSemidef Y hY := (hE.posSemidef _ (hY.submatrix _)).submatrix _
  mul_left A Y := by
    simp only [pullMap_apply]
    rw [← submatrix_mul_submatrix_equiv e.symm, submatrix_submatrix_symm, hE.mul_left,
      submatrix_mul_submatrix_equiv]
  mul_right Y B := by
    simp only [pullMap_apply]
    rw [← submatrix_mul_submatrix_equiv e.symm, submatrix_submatrix_symm, hE.mul_right,
      submatrix_mul_submatrix_equiv]
  trace_mul Y Z := by
    simp only [pullMap_apply]
    rw [← submatrix_symm_submatrix e Z, submatrix_mul_submatrix_equiv, trace_submatrix_equiv', hE.trace_mul,
      ← submatrix_symm_submatrix e Y, submatrix_submatrix_symm, submatrix_submatrix_symm,
      submatrix_mul_submatrix_equiv, trace_submatrix_equiv']

end Transport

end Rqc
