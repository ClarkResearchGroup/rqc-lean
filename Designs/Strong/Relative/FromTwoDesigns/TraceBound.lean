import Designs.ApproxDesign.TraceNorm
import Designs.Operational.AdditiveFromRelative
import RqcLean.Matrix.Basic
import RqcLean.Matrix.Functions.NegativePart
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.HilbertSchmidt.Projection

/-!
# Linear maps that are small in trace norm on states

`TraceBound D a`: the linear map `D` sends every state to a Hermitian matrix of trace norm at most `a`. An example is the
difference of two channels.

* The bounds multiply under composition (`TraceBound.comp`): write the output of the first map as `P - N` with positive
  semidefinite `P`, `N` whose traces add up to the trace norm.
* They give a bound in the Hilbert–Schmidt norm for all matrices (`TraceBound.hsN_le`):
  `‖D Z‖ ≤ 2 a √d ‖Z‖` for the dimension `d`. By polarization a matrix `v w†` is a combination of four matrices `u u†`, which
  gives `‖D (v w†)‖ ≤ a (‖v‖² + ‖w‖²)`. Take the columns of `Z` for `v` and basis vectors for `w`, add up, and choose the
  best multiple of `Z`.

## Main results

* `traceNorm_sub_le`, `exists_jordan`, `hsN_le_traceNorm_sq`: facts on the trace norm of Hermitian matrices;
* **`TraceBound.comp`**, **`TraceBound.hsN_le`**.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open ApproxDesign (traceNorm exists_sign_eq_traceNorm)
open Rqc (vecE)

variable {m κ : Type} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]

/-! ## The trace norm -/

theorem traceNorm_nonneg (A : Matrix m m ℂ) : 0 ≤ traceNorm A := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- `re tr (S A) ≤ ‖A‖₁` for a Hermitian unitary `S`. -/
theorem re_trace_sign_mul_le {A S : Matrix m m ℂ} (hA : A.IsHermitian) (hS : Sᴴ = S) (hS1 : S * S = 1) :
    (S * A).trace.re ≤ traceNorm A := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → Matrix m m ℂ, ∀ s, P s = ((1 / 2 : ℝ) : ℂ) • (1 + (s : ℂ) • S) := ⟨_, fun _ => rfl⟩
  have hP : ∀ s : ℝ, s * s = 1 → (P s).PosSemidef := fun s hs => by
    have h1 : P s = (P s)ᴴ * P s := by
      rw [hPdef, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hS]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_one, smul_mul_smul_comm, hS1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs]
      push_cast
      module
    rw [h1]
    exact posSemidef_conjTranspose_mul_self _
  have hsum : P 1 + P (-1) = 1 := by
    rw [hPdef, hPdef]
    push_cast
    module
  have hSP : S = P 1 - P (-1) := by
    rw [hPdef, hPdef]
    push_cast
    module
  have h := ApproxDesign.sum_abs_trace_le_traceNorm hA (M := fun b : Bool => cond b (P 1) (P (-1)))
    (fun b => by
      cases b
      exacts [hP _ (by norm_num), hP _ (by norm_num)]) (by
      rw [Fintype.sum_bool]
      exact hsum)
  rw [Fintype.sum_bool] at h
  have h1 := le_abs_self (P 1 * A).trace.re
  have h2 := neg_abs_le (P (-1) * A).trace.re
  rw [hSP, Matrix.sub_mul, trace_sub, Complex.sub_re]
  simp only [Bool.cond_true, Bool.cond_false] at h
  linarith only [h, h1, h2]

theorem traceNorm_sub_le {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨S, hS, hS1, h⟩ := exists_sign_eq_traceNorm (hA.sub hB)
  have h1 := re_trace_sign_mul_le hA hS hS1
  have h2 := re_trace_sign_mul_le (S := -S) hB (by rw [conjTranspose_neg, hS]) (by rw [neg_mul_neg, hS1])
  rw [Matrix.neg_mul, trace_neg, Complex.neg_re] at h2
  rw [← h, Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith only [h1, h2]

omit [Fintype m] [DecidableEq m] in
theorem isHermitian_real_smul (c : ℝ) {A : Matrix m m ℂ} (hA : A.IsHermitian) : ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem traceNorm_smul_le {c : ℝ} (hc : 0 ≤ c) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    traceNorm ((c : ℂ) • A) ≤ c * traceNorm A := by
  obtain ⟨S, hS, hS1, h⟩ := exists_sign_eq_traceNorm (isHermitian_real_smul c hA)
  rw [← h, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (re_trace_sign_mul_le hA hS hS1) hc

/-- The trace norm does not depend on the names of the indices (one inequality). -/
theorem traceNorm_le_submatrix (e : κ ≃ m) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    traceNorm A ≤ traceNorm (A.submatrix e e) := by
  obtain ⟨S, hS, hS1, h⟩ := exists_sign_eq_traceNorm hA
  have h1 := re_trace_sign_mul_le (A := A.submatrix e e) (S := S.submatrix e e) (hA.submatrix e)
    (by rw [conjTranspose_submatrix, hS]) (by rw [Matrix.submatrix_mul_equiv, hS1, submatrix_one_equiv])
  rwa [Matrix.submatrix_mul_equiv, Rqc.trace_submatrix_equiv, h] at h1

/-- A Hermitian matrix is a difference of positive semidefinite matrices whose traces add up to its trace norm. -/
theorem exists_jordan {A : Matrix m m ℂ} (hA : A.IsHermitian) : ∃ P N : Matrix m m ℂ, P.PosSemidef ∧ N.PosSemidef ∧
    A = P - N ∧ P.trace.re + N.trace.re = traceNorm A := by
  refine ⟨Rqc.matPosPart hA, Rqc.matNegPart hA, Rqc.posSemidef_matPosPart hA, Rqc.posSemidef_matNegPart hA,
    (Rqc.matPosPart_sub_matNegPart hA).symm, ?_⟩
  rw [Rqc.re_trace_matPosPart, Rqc.re_trace_matNegPart, ← Finset.sum_add_distrib,
    ApproxDesign.traceNorm_eq_sum_abs_eigenvalues hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total 0 (hA.eigenvalues i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add, abs_of_nonpos h]

/-- The Hilbert–Schmidt norm is at most the trace norm. -/
theorem hsN_le_traceNorm_sq (A : Matrix m m ℂ) : hsN A ≤ traceNorm A ^ 2 := by
  have h : hsN A = ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i) ^ 2 := by
    rw [hsN, (isHermitian_conjTranspose_mul_self A).trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)]
    exact Complex.ofReal_re _
  rw [h]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-! ## Linear maps -/

/-- `D` sends every state to a Hermitian matrix of trace norm at most `a`. -/
def TraceBound (D : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) (a : ℝ) : Prop :=
  ∀ X, X.PosSemidef → X.trace = 1 → (D X).IsHermitian ∧ traceNorm (D X) ≤ a

variable {D D' : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} {a b : ℝ}

/-- The bound for a positive semidefinite matrix of any trace. -/
theorem TraceBound.of_posSemidef (h : TraceBound D a) {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    (D X).IsHermitian ∧ traceNorm (D X) ≤ a * X.trace.re := by
  have h0 := Complex.le_def.1 hX.trace_nonneg
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = X.trace.re := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ h0.1
  have htr : X.trace = (t : ℂ) := Complex.ext (by rw [ht, Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact h0.2.symm)
  rw [← ht]
  rcases ht0.eq_or_lt with rfl | hpos
  · have hX0 : X = 0 := hX.trace_eq_zero_iff.1 (by rw [htr, Complex.ofReal_zero])
    have h1 : (0 : Matrix m m ℂ).IsHermitian := conjTranspose_zero
    have h2 := traceNorm_smul_le le_rfl h1
    rw [smul_zero, zero_mul] at h2
    rw [hX0, map_zero, mul_zero]
    exact ⟨h1, h2⟩
  · have hc : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_nonneg.2 ht0)
    obtain ⟨h1, h2⟩ := h (((t⁻¹ : ℝ) : ℂ) • X) (hX.smul hc) (by
      rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one])
    have e : D X = (t : ℂ) • D (((t⁻¹ : ℝ) : ℂ) • X) := by
      rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    rw [e, mul_comm a]
    exact ⟨isHermitian_real_smul t h1, (traceNorm_smul_le ht0 h1).trans (mul_le_mul_of_nonneg_left h2 ht0)⟩

/-- **The bounds multiply under composition.** -/
theorem TraceBound.comp (hb : 0 ≤ b) (h' : TraceBound D' b) (h : TraceBound D a) : TraceBound (D' ∘ₗ D) (b * a) := by
  intro X hX h1
  obtain ⟨hH, hle⟩ := h X hX h1
  obtain ⟨P, N, hP, hN, e, hs⟩ := exists_jordan hH
  obtain ⟨p1, p2⟩ := h'.of_posSemidef hP
  obtain ⟨n1, n2⟩ := h'.of_posSemidef hN
  have h2 := mul_le_mul_of_nonneg_left hle hb
  rw [← hs, mul_add] at h2
  rw [LinearMap.comp_apply, e, map_sub]
  exact ⟨p1.sub n1, (traceNorm_sub_le p1 n1).trans (by linarith only [p2, n2, h2])⟩

/-! ## The bound in the Hilbert–Schmidt norm -/

omit [DecidableEq m] in
theorem norm_sq_vecE_eq_hsN (X : Matrix m m ℂ) : ‖vecE X‖ ^ 2 = hsN X := Rqc.norm_sq_vecE X

omit [Fintype m] [DecidableEq m] in
/-- `4 v w†` is a combination of the four matrices `u u†` with `u = v ± w` and `u = v ± i w`. -/
theorem four_smul_vecMulVec (v w : m → ℂ) : (4 : ℂ) • vecMulVec v (star w) =
    vecMulVec (v + w) (star (v + w)) - vecMulVec (v - w) (star (v - w)) +
      Complex.I • (vecMulVec (v + Complex.I • w) (star (v + Complex.I • w)) -
        vecMulVec (v - Complex.I • w) (star (v - Complex.I • w))) := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.star_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
  linear_combination (2 * v x * (starRingEnd ℂ) (w y) - 2 * w x * (starRingEnd ℂ) (v y)) * Complex.I_mul_I

theorem TraceBound.norm_self_le (ha : 0 ≤ a) (h : TraceBound D a) (u : m → ℂ) :
    ‖vecE (D (vecMulVec u (star u)))‖ ≤ a * ∑ i, ‖u i‖ ^ 2 := by
  have h1 := (h.of_posSemidef (posSemidef_vecMulVec_self_star u)).2
  have e : (vecMulVec u (star u)).trace.re = ∑ i, ‖u i‖ ^ 2 := by
    rw [trace_vecMulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [e] at h1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ha (Finset.sum_nonneg fun _ _ => by positivity))
    two_ne_zero).1 ?_
  rw [norm_sq_vecE_eq_hsN]
  exact (hsN_le_traceNorm_sq _).trans (pow_le_pow_left₀ (traceNorm_nonneg _) h1 2)

omit [DecidableEq m] in
theorem sum_norm_sq_add_sub (v w : m → ℂ) :
    ∑ i, ‖(v + w) i‖ ^ 2 + ∑ i, ‖(v - w) i‖ ^ 2 = 2 * (∑ i, ‖v i‖ ^ 2 + ∑ i, ‖w i‖ ^ 2) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => parallelogram_law_with_norm ℝ (v i) (w i)

theorem TraceBound.norm_vecMulVec_le (ha : 0 ≤ a) (h : TraceBound D a) (v w : m → ℂ) :
    ‖vecE (D (vecMulVec v (star w)))‖ ≤ a * (∑ i, ‖v i‖ ^ 2 + ∑ i, ‖w i‖ ^ 2) := by
  have e := congrArg (fun M => ‖vecE (D M)‖) (four_smul_vecMulVec v w)
  simp only [map_smul, map_add, map_sub, norm_smul] at e
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at e
  have hw : ∑ i, ‖(Complex.I • w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
  have p1 := sum_norm_sq_add_sub v w
  have p2 := sum_norm_sq_add_sub v (Complex.I • w)
  rw [hw] at p2
  have t1 := h.norm_self_le ha (v + w)
  have t2 := h.norm_self_le ha (v - w)
  have t3 := h.norm_self_le ha (v + Complex.I • w)
  have t4 := h.norm_self_le ha (v - Complex.I • w)
  have q1 := congrArg (a * ·) p1
  have q2 := congrArg (a * ·) p2
  simp only [mul_add] at q1 q2 ⊢
  have s0 := norm_add_le (vecE (D (vecMulVec (v + w) (star (v + w)))) - vecE (D (vecMulVec (v - w) (star (v - w)))))
    (Complex.I • (vecE (D (vecMulVec (v + Complex.I • w) (star (v + Complex.I • w)))) -
      vecE (D (vecMulVec (v - Complex.I • w) (star (v - Complex.I • w))))))
  rw [norm_smul, Complex.norm_I, one_mul] at s0
  have s1 := norm_sub_le (vecE (D (vecMulVec (v + w) (star (v + w))))) (vecE (D (vecMulVec (v - w) (star (v - w)))))
  have s2 := norm_sub_le (vecE (D (vecMulVec (v + Complex.I • w) (star (v + Complex.I • w)))))
    (vecE (D (vecMulVec (v - Complex.I • w) (star (v - Complex.I • w)))))
  linarith only [e, s0, s1, s2, t1, t2, t3, t4, q1, q2]

theorem eq_sum_vecMulVec_single (Z : Matrix m m ℂ) :
    Z = ∑ j, vecMulVec (fun i => Z i j) (star (Pi.single j (1 : ℂ))) := by
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single y (fun j _ hj => by
    rw [vecMulVec_apply, Pi.star_apply, Pi.single_eq_of_ne hj.symm, star_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ y) h), vecMulVec_apply, Pi.star_apply, Pi.single_eq_same, star_one, mul_one]

/-- **The Hilbert–Schmidt norm**: `‖D Z‖² ≤ 4 a² d ‖Z‖²` for every matrix `Z` of dimension `d`. -/
theorem TraceBound.hsN_le (ha : 0 ≤ a) (h : TraceBound D a) (Z : Matrix m m ℂ) :
    hsN (D Z) ≤ 4 * a ^ 2 * Fintype.card m * hsN Z := by
  have h1 : ∀ Y : Matrix m m ℂ, ‖vecE (D Y)‖ ≤ a * (hsN Y + Fintype.card m) := fun Y => by
    have e : vecE (D Y) = ∑ j, vecE (D (vecMulVec (fun i => Y i j) (star (Pi.single j (1 : ℂ))))) := by
      conv_lhs => rw [eq_sum_vecMulVec_single Y, map_sum, map_sum]
    have h2 : ∀ j : m, ∑ i, ‖(Pi.single j (1 : ℂ) : m → ℂ) i‖ ^ 2 = 1 := fun j => by
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, norm_zero, zero_pow two_ne_zero])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, norm_one, one_pow]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h.norm_vecMulVec_le ha _ _).trans (le_of_eq ?_))
    simp only [h2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsN_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h3 := discrim_le_zero (a := a * hsN Z) (b := -‖vecE (D Z)‖) (c := a * Fintype.card m) fun s => by
    have h4 := h1 ((s : ℂ) • Z)
    rw [map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← norm_sq_vecE_eq_hsN, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_vecE_eq_hsN] at h4
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg (vecE (D Z)))
    nlinarith only [h4, h5]
  rw [discrim, neg_sq, norm_sq_vecE_eq_hsN] at h3
  linarith only [h3]

end StrongKDesign

end
