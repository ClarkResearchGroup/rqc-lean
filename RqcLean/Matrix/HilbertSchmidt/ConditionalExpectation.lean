import Mathlib.Algebra.Order.Chebyshev
import RqcLean.Channel.CondExp

/-!
# Hilbert–Schmidt forms of conditional expectations

On `Matrix ι ι ℂ` with the real Hilbert–Schmidt pairing `⟨X, Y⟩ = re tr(Xᴴ Y)`, a conditional expectation `E`
(`Rqc.IsCondExp`) is an orthogonal projection. This file proves the elementary facts about the norm, and Pythagoras,
contraction and comparison of the quadratic forms of `id − E`.

## Main definitions

* `hsN X = re tr(Xᴴ X)`, the squared Hilbert–Schmidt norm; `hsNorm X = √(hsN X)`;
* `hsF E X = re tr(Xᴴ (X − E X))`, the quadratic form of `id − E`.

## Main results

* `hsN_eq_sum`, `abs_re_trace_le` (Cauchy–Schwarz), `hsNorm_add_le` (triangle inequality),
  `IntervalProj.norm_trace_sq_le` (`|tr W|² ≤ N ‖W‖²`);
* for a CE `E`: `hsN_pythagoras` (`‖X‖² = ‖E X‖² + ‖X − E X‖²`), `hsF_eq` (`hsF E X = ‖X − E X‖²`),
  `hsF_nonneg`, `hsN_map_le`, `hsN_sub_map_le`, and `hsF_le_of_comp` (`F ∘ E = F ⇒ hsF E ≤ hsF F`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

section HS

variable {ι : Type*} [Fintype ι]

/-- The squared Hilbert–Schmidt norm `re tr(Xᴴ X)`. -/
def hsN (X : Matrix ι ι ℂ) : ℝ := (Xᴴ * X).trace.re

/-- The Hilbert–Schmidt norm `√(re tr(Xᴴ X))`. -/
def hsNorm (X : Matrix ι ι ℂ) : ℝ := Real.sqrt (hsN X)

/-- The quadratic form `re tr(Xᴴ (X − E X))` of `id − E`. -/
def hsF (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : ℝ := (Xᴴ * (X - E X)).trace.re

theorem re_trace_conjTranspose_mul_eq_sum {m : Type*} [Fintype m] (A B : Matrix m ι ℂ) :
    (Aᴴ * B).trace.re = ∑ i, ∑ j, (star (A j i) * B j i).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]

theorem hsN_eq_sum (X : Matrix ι ι ℂ) : hsN X = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
  rw [hsN, re_trace_conjTranspose_mul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem hsN_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsN X := by
  rw [hsN_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNorm_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

theorem hsNorm_sq (X : Matrix ι ι ℂ) : hsNorm X ^ 2 = hsN X := Real.sq_sqrt (hsN_nonneg X)

/-- **Cauchy–Schwarz** for the Hilbert–Schmidt pairing. -/
theorem abs_re_trace_le (A B : Matrix ι ι ℂ) : |(Aᴴ * B).trace.re| ≤ hsNorm A * hsNorm B := by
  rw [re_trace_conjTranspose_mul_eq_sum, hsNorm, hsNorm, hsN_eq_sum, hsN_eq_sum]
  simp only [← Fintype.sum_prod_type']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  calc |(star (A x.2 x.1) * B x.2 x.1).re| ≤ ‖star (A x.2 x.1) * B x.2 x.1‖ := Complex.abs_re_le_norm _
    _ = ‖A x.2 x.1‖ * ‖B x.2 x.1‖ := by rw [norm_mul, norm_star]

theorem hsN_add (A B : Matrix ι ι ℂ) : hsN (A + B) = hsN A + hsN B + 2 * (Aᴴ * B).trace.re := by
  have h : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := by
    rw [re_trace_conjTranspose_mul_eq_sum, re_trace_conjTranspose_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  simp only [hsN, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
  linarith

theorem hsN_neg (A : Matrix ι ι ℂ) : hsN (-A) = hsN A := by
  simp [hsN, conjTranspose_neg]

theorem hsN_sub_comm (A B : Matrix ι ι ℂ) : hsN (A - B) = hsN (B - A) := by
  rw [← neg_sub, hsN_neg]

/-- The triangle inequality for the Hilbert–Schmidt norm. -/
theorem hsNorm_add_le (A B : Matrix ι ι ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  have hc := le_abs_self (Aᴴ * B).trace.re
  have hcs := abs_re_trace_le A B
  have h2 : hsN (A + B) ≤ (hsNorm A + hsNorm B) ^ 2 := by
    rw [hsN_add, add_sq, hsNorm_sq, hsNorm_sq]
    nlinarith
  rw [hsNorm]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B), h2⟩

theorem hsNorm_le_of_hsN_le {A B : Matrix ι ι ℂ} (h : hsN A ≤ hsN B) : hsNorm A ≤ hsNorm B :=
  Real.sqrt_le_sqrt h

/-- `|tr W|² ≤ N ‖W‖²` for matrices of size `N`. -/
theorem IntervalProj.norm_trace_sq_le (W : Matrix ι ι ℂ) : ‖W.trace‖ ^ 2 ≤ Fintype.card ι * hsN W := by
  have h1 : ‖W.trace‖ ≤ ∑ i, ‖W i i‖ := norm_sum_le _ _
  have h2 : (∑ i, ‖W i i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖W i i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖W i i‖)
    simpa using this
  have h3 : ∑ i, ‖W i i‖ ^ 2 ≤ hsN W := by
    rw [hsN_eq_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => ‖W j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖W.trace‖ ^ 2 ≤ (∑ i, ‖W i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

/-- Convexity of the squared Hilbert–Schmidt norm: `‖Σ w_i X_i‖² ≤ Σ w_i ‖X_i‖²` for a probability vector `w`. -/
theorem hsN_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ] {w : κ → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (X : κ → Matrix ι ι ℂ) :
    hsN (∑ i, ((w i : ℝ) : ℂ) • X i) ≤ ∑ i, w i * hsN (X i) := by
  set Y := ∑ i, ((w i : ℝ) : ℂ) • X i with hY
  have h2 : ∀ i, (Yᴴ * X i).trace.re ≤ (hsN Y + hsN (X i)) / 2 := fun i => by
    have h := hsN_nonneg (Y + -X i)
    rw [hsN_add, hsN_neg, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
    linarith
  have h1 : hsN Y = ∑ i, w i * (Yᴴ * X i).trace.re := by
    conv_lhs => rw [hsN]
    nth_rewrite 2 [hY]
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum, smul_eq_mul,
      Complex.re_ofReal_mul]
  have h3 : hsN Y ≤ ∑ i, w i * ((hsN Y + hsN (X i)) / 2) :=
    h1.le.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hw0 i))
  have h4 : ∑ i, w i * ((hsN Y + hsN (X i)) / 2) = hsN Y / 2 + (∑ i, w i * hsN (X i)) / 2 := by
    calc _ = ∑ i, (w i * (hsN Y / 2) + w i * hsN (X i) / 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.sum_div]
  linarith

/-! ## Conditional expectations as orthogonal projections -/

variable [DecidableEq ι] {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

/-- `re tr((E X)ᴴ X) = re tr((E X)ᴴ (E X))`. -/
theorem re_trace_map_conjTranspose_mul (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) :
    ((E X)ᴴ * X).trace = ((E X)ᴴ * E X).trace := by
  rw [← hE.map_conjTranspose, hE.trace_mul, hE.trace_mul, hE.idem]

/-- **Pythagoras**: `‖X‖² = ‖E X‖² + ‖X − E X‖²`. -/
theorem hsN_pythagoras (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) :
    hsN X = hsN (E X) + hsN (X - E X) := by
  have h := hsN_add (E X) (X - E X)
  rw [add_sub_cancel] at h
  rw [h, Matrix.mul_sub, trace_sub, re_trace_map_conjTranspose_mul hE, sub_self, Complex.zero_re, mul_zero,
    add_zero]

/-- `hsF E X = ‖X − E X‖²`. -/
theorem hsF_eq (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) : hsF E X = hsN (X - E X) := by
  have h1 := hsN_pythagoras hE X
  have h2 : hsN (E X) = (Xᴴ * E X).trace.re := by
    rw [hsN, ← re_trace_map_conjTranspose_mul hE, ← hE.map_conjTranspose, hE.trace_mul]
  rw [hsF, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [hsN] at h1
  linarith

theorem hsF_nonneg (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) : 0 ≤ hsF E X := by
  rw [hsF_eq hE]
  exact hsN_nonneg _

theorem hsN_map_le (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) : hsN (E X) ≤ hsN X := by
  have := hsN_pythagoras hE X
  linarith [hsN_nonneg (X - E X)]

theorem hsN_sub_map_le (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) : hsN (X - E X) ≤ hsN X := by
  have := hsN_pythagoras hE X
  linarith [hsN_nonneg (E X)]

/-- `hsF E X = ‖X‖² − ‖E X‖²`. -/
theorem hsF_eq_sub (hE : Rqc.IsCondExp E) (X : Matrix ι ι ℂ) : hsF E X = hsN X - hsN (E X) := by
  rw [hsF_eq hE, hsN_pythagoras hE X]
  ring

/-- **Monotonicity**: if `F ∘ E = F` (the range of `F` lies in the range of `E`), then `hsF E X ≤ hsF F X`. -/
theorem hsF_le_of_comp (hE : Rqc.IsCondExp E) (hF : Rqc.IsCondExp F) (h : ∀ X, F (E X) = F X)
    (X : Matrix ι ι ℂ) : hsF E X ≤ hsF F X := by
  rw [hsF_eq_sub hE, hsF_eq_sub hF, ← h X]
  linarith [hsN_map_le hF (E X)]

end HS

end StrongKDesign
