import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Components
import RqcLean.Matrix.Positive.Factorization

/-!
# Families of evolved operators bound the components

`siteUnit B a b` is the product of the matrix units `|a_i⟩⟨b_i|`, minus their traces, over the sites `i ∈ B`. The components on
`B` of an operator are its partial traces against these operators. For the output of a circuit, the circuit can be moved to
the operators. For a positive semidefinite input with a reference, two operator inequalities for the family (`FamilyBound`)
then bound the component, whatever the size of the reference.

## Main results

* `sum_hsN_traceOut_mul_le`: the bound for a positive semidefinite matrix and a finite family of operators;
* `hsN_siteComp_eq`: the components as partial traces against `siteUnit`;
* **`compNorm_chanList_le`**: `FamilyBound` bounds the component on `B` of the output of a circuit.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-! ## A family of matrices between two copies of one matrix -/

namespace Ops

section Family

variable {m κ J : Type*} [Fintype m] [Fintype κ] [Fintype J]

theorem hsN_conjTranspose (X : Matrix m m ℂ) : hsN Xᴴ = hsN X := by
  unfold hsN
  rw [conjTranspose_conjTranspose, trace_mul_comm]

theorem hsN_transpose (X : Matrix m m ℂ) : hsN Xᵀ = hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum]
  exact Finset.sum_comm

variable [DecidableEq m]

theorem sum_hsN_mul_left_le (W : J → Matrix m m ℂ) {c : ℝ}
    (h : (c • (1 : Matrix m m ℂ) - ∑ j, (W j)ᴴ * W j).PosSemidef) (P : Matrix m m ℂ) :
    ∑ j, hsN (W j * P) ≤ c * hsN P := by
  have h1 := (Complex.nonneg_iff.1 (h.conjTranspose_mul_mul_same P).trace_nonneg).1
  have h2 : Pᴴ * (c • (1 : Matrix m m ℂ) - ∑ j, (W j)ᴴ * W j) * P =
      c • (Pᴴ * P) - ∑ j, (W j * P)ᴴ * (W j * P) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_sum,
      Matrix.sum_mul]
    refine congrArg (fun w => c • (Pᴴ * P) - w) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h2, trace_sub, trace_smul, trace_sum, Complex.sub_re, Complex.smul_re, Complex.re_sum, smul_eq_mul] at h1
  unfold hsN
  linarith only [h1]

theorem sum_hsN_mul_right_le (W : J → Matrix m m ℂ) {c : ℝ}
    (h : (c • (1 : Matrix m m ℂ) - ∑ j, W j * (W j)ᴴ).PosSemidef) (P : Matrix m m ℂ) :
    ∑ j, hsN (P * W j) ≤ c * hsN P := by
  have h1 := sum_hsN_mul_left_le (fun j => (W j)ᴴ) (c := c)
    (by simpa only [conjTranspose_conjTranspose] using h) Pᴴ
  rw [hsN_conjTranspose] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h1
  rw [← hsN_conjTranspose (P * W j), conjTranspose_mul]

omit [DecidableEq m] in
theorem two_mul_hsRe_le (A B : Matrix m m ℂ) : 2 * (Aᴴ * B).trace.re ≤ hsN A + hsN B := by
  have h := hsN_nonneg (A + -B)
  rw [hsN_add, hsN_neg, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith only [h]

/-- **Cauchy–Schwarz for a family** `W j` with `∑ W Wᴴ ≤ c` and `∑ Wᴴ W ≤ c`. -/
theorem sum_hsN_conj_le (K : Matrix m κ ℂ) (W : J → Matrix m m ℂ) {c : ℝ}
    (h1 : (c • (1 : Matrix m m ℂ) - ∑ j, W j * (W j)ᴴ).PosSemidef)
    (h2 : (c • (1 : Matrix m m ℂ) - ∑ j, (W j)ᴴ * W j).PosSemidef) :
    ∑ j, hsN (Kᴴ * W j * K) ≤ c * hsN (Kᴴ * K) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix m m ℂ, P = K * Kᴴ := ⟨_, rfl⟩
  have hPh : Pᴴ = P := by rw [hP, conjTranspose_mul, conjTranspose_conjTranspose]
  have e1 : ((Kᴴ * K)ᴴ * (Kᴴ * K)).trace = (Pᴴ * P).trace := by
    calc ((Kᴴ * K)ᴴ * (Kᴴ * K)).trace = (Kᴴ * (K * (Kᴴ * K))).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (K * (Kᴴ * K) * Kᴴ).trace := trace_mul_comm _ _
      _ = (Pᴴ * P).trace := by
          rw [hPh, hP]
          simp only [Matrix.mul_assoc]
  have e1' : hsN (Kᴴ * K) = hsN P := congrArg Complex.re e1
  have e2 : ∀ j, ((Kᴴ * W j * K)ᴴ * (Kᴴ * W j * K)).trace = ((W j * P)ᴴ * (P * W j)).trace := by
    intro j
    calc ((Kᴴ * W j * K)ᴴ * (Kᴴ * W j * K)).trace = (Kᴴ * ((W j)ᴴ * (P * (W j * K)))).trace := by
          rw [hP]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((W j)ᴴ * (P * (W j * K)) * Kᴴ).trace := trace_mul_comm _ _
      _ = ((W j)ᴴ * (P * W j) * P).trace := by
          rw [hP]
          simp only [Matrix.mul_assoc]
      _ = (P * ((W j)ᴴ * (P * W j))).trace := trace_mul_comm _ _
      _ = ((W j * P)ᴴ * (P * W j)).trace := by
          rw [conjTranspose_mul, hPh, Matrix.mul_assoc]
  have e3 : ∀ j, hsN (Kᴴ * W j * K) ≤ (hsN (W j * P) + hsN (P * W j)) / 2 := by
    intro j
    have h : hsN (Kᴴ * W j * K) = ((W j * P)ᴴ * (P * W j)).trace.re := congrArg Complex.re (e2 j)
    have h' := two_mul_hsRe_le (W j * P) (P * W j)
    linarith only [h, h']
  refine (Finset.sum_le_sum fun j _ => e3 j).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, e1']
  have h3 := sum_hsN_mul_left_le W h2 P
  have h4 := sum_hsN_mul_right_le W h1 P
  linarith only [h3, h4]

end Family

end Ops

open Ops

/-! ## Partial traces -/

/-- The trace over the first factor. -/
def traceOut {ι κ : Type*} [Fintype ι] (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun a b => ∑ x, X (x, a) (x, b)

namespace Ops

theorem traceOut_kron_mul_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (Z : Matrix (ι × κ) (ι × κ) ℂ) (a b : κ) :
    traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) a b = ∑ x, ∑ x', A x x' * Z (x', a) (x, b) := by
  show ∑ x, ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * Z) (x, a) (x, b) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [Matrix.kroneckerMap_apply]
  · intro a' _ ha'
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm ha')]
  · exact fun h => absurd (Finset.mem_univ a) h

end Ops

/-- **A family of operators against a positive semidefinite matrix.** -/
theorem sum_hsN_traceOut_mul_le {ι κ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]
    (O : J → Matrix ι ι ℂ) {c : ℝ} (h1 : (c • (1 : Matrix ι ι ℂ) - ∑ j, O j * (O j)ᴴ).PosSemidef)
    (h2 : (c • (1 : Matrix ι ι ℂ) - ∑ j, (O j)ᴴ * O j).PosSemidef) {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) :
    ∑ j, hsN (traceOut ((O j ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ c * hsN (traceOut Y) := by
  obtain ⟨y, hy⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hY
  obtain ⟨K, hK⟩ : ∃ K : Matrix ((ι × κ) × ι) κ ℂ, ∀ p b, K p b = star (y p.1 (p.2, b)) :=
    ⟨Matrix.of fun p b => star (y p.1 (p.2, b)), fun _ _ => rfl⟩
  have hAK : ∀ (A : Matrix ι ι ℂ) (r : ι × κ) (x : ι) (a : κ),
      (((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K) (r, x) a = ∑ x', A x x' * K (r, x') a := by
    intro A r x a
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun x' _ => ?_
      simp [Matrix.kroneckerMap_apply]
    · intro b _ hb
      refine Finset.sum_eq_zero fun x' _ => ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
    · exact fun h => absurd (Finset.mem_univ r) h
  have hYe : ∀ (x x' : ι) (a b : κ), Y (x', a) (x, b) = ∑ r, star (y r (x', a)) * y r (x, b) := fun x x' a b => by
    simp only [hy, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have key : ∀ A : Matrix ι ι ℂ, (traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * Y))ᵀ =
      Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ A) * K := by
    intro A
    ext b a
    rw [Matrix.transpose_apply, traceOut_kron_mul_apply, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hYe, hAK, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [hK, Matrix.conjTranspose_apply, star_star]
    ring
  have h0 : hsN (traceOut Y) = hsN (Kᴴ * K) := by
    have h := key 1
    simp only [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [← h, hsN_transpose]
  have h3 : ∀ B : J → Matrix ι ι ℂ, c • (1 : Matrix ((ι × κ) × ι) ((ι × κ) × ι) ℂ) -
      ∑ j, (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ B j =
        (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (c • (1 : Matrix ι ι ℂ) - ∑ j, B j) := by
    intro B
    ext ⟨r, x⟩ ⟨r', x'⟩
    by_cases h : r = r'
    · subst h
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  have hW1 : (c • (1 : Matrix ((ι × κ) × ι) ((ι × κ) × ι) ℂ) - ∑ j, ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j) *
      ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j)ᴴ).PosSemidef := by
    have e : ∀ j, ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j) * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j)ᴴ =
        (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (O j * (O j)ᴴ) := fun j => by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun j _ => e j, h3]
    exact PosSemidef.one.kronecker h1
  have hW2 : (c • (1 : Matrix ((ι × κ) × ι) ((ι × κ) × ι) ℂ) - ∑ j, ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j)ᴴ *
      ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j)).PosSemidef := by
    have e : ∀ j, ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j)ᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j) =
        (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ ((O j)ᴴ * O j) := fun j => by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun j _ => e j, h3]
    exact PosSemidef.one.kronecker h2
  have h : ∑ j, hsN (Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j) * K) ≤ c * hsN (Kᴴ * K) :=
    sum_hsN_conj_le K (fun j => (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ O j) hW1 hW2
  rw [h0]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  rw [← key, hsN_transpose]

/-! ## Blocks of the reference -/

namespace Ops

section Blocks

variable {P β γ : Type*}

/-- The block of `X` at the entry `(r, s)` of the reference. -/
def refBlock (X : Matrix (P × β) (P × β) ℂ) (r s : β) : Matrix (P × Unit) (P × Unit) ℂ :=
  Matrix.of fun x y => X (x.1, r) (y.1, s)

/-- An operator without its trivial reference. -/
def dropU (M : Matrix (P × Unit) (P × Unit) ℂ) : Matrix P P ℂ := M.submatrix (fun x => (x, ())) fun x => (x, ())

theorem dropU_kronOne (A : Matrix P P ℂ) : dropU (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) = A := by
  ext x y
  show A x y * (1 : Matrix Unit Unit ℂ) () () = A x y
  rw [Matrix.one_apply_eq, mul_one]

theorem kron_dropU (M : Matrix (P × Unit) (P × Unit) ℂ) : dropU M ⊗ₖ (1 : Matrix Unit Unit ℂ) = M := by
  ext x y
  have h : (1 : Matrix Unit Unit ℂ) x.2 y.2 = 1 := Matrix.one_apply_eq ()
  show M (x.1, ()) (y.1, ()) * (1 : Matrix Unit Unit ℂ) x.2 y.2 = M (x.1, ()) (y.1, ())
  rw [h, mul_one]

theorem dropU_conjTranspose (M : Matrix (P × Unit) (P × Unit) ℂ) : (dropU M)ᴴ = dropU Mᴴ := rfl

theorem dropU_sub_sum [DecidableEq P] {J : Type*} [Fintype J] (c : ℝ) (F : J → Matrix (P × Unit) (P × Unit) ℂ) :
    dropU (c • (1 : Matrix (P × Unit) (P × Unit) ℂ) - ∑ j, F j) = c • (1 : Matrix P P ℂ) - ∑ j, dropU (F j) := by
  ext x y
  simp [dropU, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply]

theorem traceOut_eq_trace [Fintype P] (X : Matrix (P × β) (P × β) ℂ) (r s : β) :
    traceOut X r s = (refBlock X r s).trace := by
  show ∑ x, X (x, r) (x, s) = ∑ p : P × Unit, X (p.1, r) (p.1, s)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_unique]

theorem dropU_mul [Fintype P] (M N : Matrix (P × Unit) (P × Unit) ℂ) : dropU (M * N) = dropU M * dropU N := by
  ext x y
  show ∑ p : P × Unit, M (x, ()) p * N p (y, ()) = ∑ z, M (x, ()) (z, ()) * N (z, ()) (y, ())
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun z _ => by rw [Fintype.sum_unique]

theorem traceOut_dropU_mul [Fintype P] [Fintype β] [DecidableEq β] (M : Matrix (P × Unit) (P × Unit) ℂ)
    (X : Matrix (P × β) (P × β) ℂ) (r s : β) :
    traceOut ((dropU M ⊗ₖ (1 : Matrix β β ℂ)) * X) r s = (M * refBlock X r s).trace := by
  rw [traceOut_kron_mul_apply]
  show ∑ x, ∑ x', M (x, ()) (x', ()) * X (x', r) (x, s) =
    ∑ p : P × Unit, ∑ p' : P × Unit, M p p' * X (p'.1, r) (p.1, s)
  have e : ∀ f : P × Unit → ℂ, ∑ p, f p = ∑ x, f (x, ()) := fun f => by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Fintype.sum_unique fun u : Unit => f (x, u)
  refine Eq.trans ?_ (e fun p => ∑ p' : P × Unit, M p p' * X (p'.1, r) (p.1, s)).symm
  exact Finset.sum_congr rfl fun x _ => (e fun p' => M (x, ()) p' * X (p'.1, r) (x, s)).symm

theorem traceOut_conj_kron [Fintype P] [Fintype β] [DecidableEq β] (A : Matrix P P ℂ) (X : Matrix (P × β) (P × β) ℂ)
    (r s : β) : traceOut ((Aᴴ ⊗ₖ (1 : Matrix β β ℂ)) * X) r s =
      ((A ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * refBlock X r s).trace := by
  have h : dropU ((A ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) = Aᴴ := congrArg conjTranspose (dropU_kronOne A)
  rw [← traceOut_dropU_mul, h]

theorem hsN_eq_sum_refBlock [Fintype P] [Fintype β] (X : Matrix (P × β) (P × β) ℂ) :
    hsN X = ∑ s, ∑ r, hsN (refBlock X r s) := by
  have h1 : ∀ r s, hsN (refBlock X r s) = ∑ y, ∑ x, ‖X (x, r) (y, s)‖ ^ 2 := fun r s => by
    rw [hsN_eq_sum]
    show ∑ p : P × Unit, ∑ p' : P × Unit, ‖X (p'.1, r) (p.1, s)‖ ^ 2 = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_unique, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_unique]
  simp only [h1]
  rw [hsN_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_)
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

variable [Fintype P] [Fintype β] [DecidableEq β]

theorem kronOne_mul_apply (A : Matrix P P ℂ) (X : Matrix (P × β) γ ℂ) (x : P) (r : β) (p : γ) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)) * X) (x, r) p = ∑ x', A x x' * X (x', r) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
  · exact fun h => absurd (Finset.mem_univ r) h

theorem mul_kronOne_apply (A : Matrix P P ℂ) (X : Matrix γ (P × β) ℂ) (p : γ) (y : P) (s : β) :
    (X * (A ⊗ₖ (1 : Matrix β β ℂ))) p (y, s) = ∑ y', X p (y', s) * A y' y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single s]
  · simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb]
  · exact fun h => absurd (Finset.mem_univ s) h

theorem refBlock_kronOne_mul (A : Matrix P P ℂ) (X : Matrix (P × β) (P × β) ℂ) (r s : β) :
    refBlock ((A ⊗ₖ (1 : Matrix β β ℂ)) * X) r s = (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) * refBlock X r s := by
  ext ⟨x, u⟩ y
  rw [kronOne_mul_apply]
  exact kronOne_mul_apply A X x r (y.1, s)

theorem refBlock_mul_kronOne (A : Matrix P P ℂ) (X : Matrix (P × β) (P × β) ℂ) (r s : β) :
    refBlock (X * (A ⊗ₖ (1 : Matrix β β ℂ))) r s = refBlock X r s * (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  ext x ⟨y, u⟩
  rw [mul_kronOne_apply]
  exact mul_kronOne_apply A X (x.1, r) y s

theorem refBlock_conj (A : Matrix P P ℂ) (X : Matrix (P × β) (P × β) ℂ) (r s : β) :
    refBlock ((A ⊗ₖ (1 : Matrix β β ℂ)) * X * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) r s =
      (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) * refBlock X r s * (A ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, conjTranspose_one, refBlock_mul_kronOne,
    refBlock_kronOne_mul]

end Blocks

end Ops

variable {n q t : ℕ}

namespace Ops

section Channels

variable {β : Type*}

theorem depol_apply (V : Finset (Fin n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ)
    (x y : PReg n q t 0 × β) :
    depol V X x y = if AgreeCells (Finset.univ ×ˢ V) x y then ((q : ℂ) ^ (n * t))⁻¹ * ∑ z : Fin t → Reg n q,
      X (putCells (Finset.univ ×ˢ V) z x) (putCells (Finset.univ ×ˢ V) z y) else 0 := rfl

theorem refBlock_depol (V : Finset (Fin n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) (r s : β) :
    refBlock (depol V X) r s = depol V (refBlock X r s) := by
  ext x y
  have h : AgreeCells (Finset.univ ×ˢ V) ((x.1, r) : PReg n q t 0 × β) (y.1, s) ↔
      AgreeCells (Finset.univ ×ˢ V) x y := Iff.rfl
  show depol V X (x.1, r) (y.1, s) = _
  rw [depol_apply, depol_apply]
  exact if_congr h rfl rfl

theorem siteComp_eq_sum (B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) :
    siteComp B X = ∑ S ∈ B.powerset, ((-1 : ℂ) ^ S.card) • depol (Bᶜ ∪ S) X := by
  simp only [siteComp, LinearMap.sum_apply, LinearMap.smul_apply]

theorem refBlock_siteComp (B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) (r s : β) :
    refBlock (siteComp B X) r s = siteComp B (refBlock X r s) := by
  ext x y
  show siteComp B X (x.1, r) (y.1, s) = _
  rw [siteComp_eq_sum, siteComp_eq_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply]
  exact congrArg (fun w => (-1 : ℂ) ^ S.card • w) (congrFun (congrFun (refBlock_depol (Bᶜ ∪ S) X r s) x) y)

variable [Fintype β] [DecidableEq β]

theorem siteComp_conjTranspose (hq : 1 ≤ q) (B : Finset (Fin n))
    (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) : siteComp B Xᴴ = (siteComp B X)ᴴ := by
  rw [siteComp_eq_sum, siteComp_eq_sum, conjTranspose_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [conjTranspose_smul, star_pow, star_neg, star_one, (isCondExp_depol hq (Bᶜ ∪ S)).map_conjTranspose]

theorem trace_siteComp_mul (hq : 1 ≤ q) (B : Finset (Fin n))
    (X Z : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) :
    (siteComp B X * Z).trace = (X * siteComp B Z).trace := by
  rw [siteComp_eq_sum, siteComp_eq_sum, Matrix.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, (isCondExp_depol hq (Bᶜ ∪ S)).trace_mul]

theorem gateCE_apply_entry (e : Edge n) (Z : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ)
    (x y : PReg n q t 0 × β) : gateCE t 0 β e Z x y = ∫ u : UG (Fin q × Fin q),
      ((parRep t 0 (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix β β ℂ)) * Z *
        (parRep t 0 (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix β β ℂ))ᴴ) x y
          ∂haar (Fin q × Fin q) := rfl

theorem refBlock_gateCE (e : Edge n) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) (r s : β) :
    refBlock (gateCE t 0 β e X) r s = gateCE t 0 Unit e (refBlock X r s) := by
  ext x y
  show gateCE t 0 β e X (x.1, r) (y.1, s) = _
  rw [gateCE_apply_entry, gateCE_apply_entry]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact congrFun (congrFun (refBlock_conj
    (parRep t 0 (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) X r s) x) y

theorem refBlock_chanList (l : List (Edge n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) (r s : β) :
    refBlock (chanList t 0 β l X) r s = chanList t 0 Unit l (refBlock X r s) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, chanList_cons, ih, refBlock_gateCE]

theorem conjTranspose_chanList (l : List (Edge n)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) :
    chanList t 0 β l Xᴴ = (chanList t 0 β l X)ᴴ := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, chanList_cons, (isCondExp_gateCE t 0 β e).map_conjTranspose, ih]

/-- The adjoint of the channel of a list is the channel of the reversed list. -/
theorem trace_chanList_reverse_mul (l : List (Edge n)) (M Z : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) :
    (chanList t 0 β l.reverse M * Z).trace = (M * chanList t 0 β l Z).trace := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih =>
    have h1 : chanList t 0 β (e :: l).reverse M = gateCE t 0 β e (chanList t 0 β l.reverse M) := by
      rw [List.reverse_cons]
      exact chanList_append t 0 β l.reverse [e] M
    rw [h1, (isCondExp_gateCE t 0 β e).trace_mul]
    exact ih _

omit [Fintype β] in
theorem permR_eq_kron (π : Equiv.Perm (Fin t)) :
    permR n q β π = dropU (permR n q Unit π) ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  show (if (y, s) = ((fun c => x.1 (π c), x.2), r) then (1 : ℂ) else 0) =
    (if (y, ()) = ((fun c => x.1 (π c), x.2), ()) then (1 : ℂ) else 0) * (1 : Matrix β β ℂ) r s
  by_cases h1 : y = (fun c => x.1 (π c), x.2)
  · by_cases h2 : s = r
    · subst h2
      simp [h1]
    · simp [h1, h2, Matrix.one_apply_ne (Ne.symm h2)]
  · simp [h1]

theorem refBlock_permR_mul (π : Equiv.Perm (Fin t)) (X : Matrix (PReg n q t 0 × β) (PReg n q t 0 × β) ℂ) (r s : β) :
    refBlock (permR n q β π * X) r s = permR n q Unit π * refBlock X r s := by
  rw [permR_eq_kron, refBlock_kronOne_mul, kron_dropU]

end Channels

/-! ## Products of operators on the single sites -/

section Products

/-- The values of all copies at the site `i`. -/
def sc (z : Fin t → Reg n q) (i : Fin n) : Fin t → Fin q := fun c => z c i

/-- The values of all copies at the site `i`, for a configuration with the trivial reference. -/
def col (x : PReg n q t 0 × Unit) (i : Fin n) : Fin t → Fin q := fun c => x.1.1 c i

/-- Configurations without the trivial factors. -/
def regEquiv : (Fin t → Reg n q) ≃ PReg n q t 0 × Unit where
  toFun z := ((z, fun i => i.elim0), ())
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv _ := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl

theorem sum_regU {M : Type*} [AddCommMonoid M] (F : PReg n q t 0 × Unit → M) :
    ∑ x, F x = ∑ z : Fin t → Reg n q, F (regEquiv z) :=
  (Equiv.sum_comp (regEquiv (n := n) (q := q) (t := t)) F).symm

theorem reg_ext {x y : PReg n q t 0 × Unit} (h : ∀ i, col x i = col y i) : x = y :=
  Prod.ext (Prod.ext (funext fun c => funext fun i => congrFun (h i) c) (Subsingleton.elim _ _)) rfl

theorem card_cols (q t : ℕ) : Fintype.card (Fin t → Fin q) = q ^ t := by
  simp only [Fintype.card_fun, Fintype.card_fin]

theorem card_reg (n q t : ℕ) : Fintype.card (PReg n q t 0 × Unit) = q ^ (t * n) := by
  rw [← Fintype.card_congr (regEquiv (n := n) (q := q) (t := t))]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm n t]

/-- A sum over configurations of a product over the sites. -/
theorem sum_cols {R : Type*} [CommSemiring R] (g : Fin n → (Fin t → Fin q) → R) :
    ∑ z : Fin t → Reg n q, ∏ i, g i (sc z i) = ∏ i, ∑ w, g i w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin t) (_ : Fin n) => Fin q) _ _ fun z => rfl

theorem prod_ite_const {R : Type*} [CommSemiring R] (V : Finset (Fin n)) (k : R) :
    ∏ i, (if i ∈ V then k else 1) = k ^ V.card := by
  have h1 : ∏ i ∈ V, (if i ∈ V then k else 1) = k ^ V.card :=
    (Finset.prod_congr rfl fun i hi => ite_eq_left hi).trans (Finset.prod_const k)
  have h2 : ∏ i ∈ Vᶜ, (if i ∈ V then k else 1) = 1 :=
    Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_compl.1 hi)
  rw [← Finset.prod_mul_prod_compl V, h1, h2, mul_one]

/-- The tensor product of the operators `f i` on the sites `i`. -/
def prodOp (f : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ :=
  Matrix.of fun x y => ∏ i, f i (col x i) (col y i)

theorem prodOp_apply (f : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) (x y : PReg n q t 0 × Unit) :
    prodOp f x y = ∏ i, f i (col x i) (col y i) := rfl

theorem prodOp_mul (f g : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    prodOp f * prodOp g = prodOp fun i => f i * g i := by
  ext x y
  rw [Matrix.mul_apply, sum_regU, prodOp_apply]
  simp only [Matrix.mul_apply]
  rw [← sum_cols fun i w => f i (col x i) w * g i w (col y i)]
  refine Finset.sum_congr rfl fun z _ => ?_
  show (∏ i, f i (col x i) (sc z i)) * (∏ i, g i (sc z i) (col y i)) = _
  exact Finset.prod_mul_distrib.symm

theorem prodOp_conjTranspose (f : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    (prodOp f)ᴴ = prodOp fun i => (f i)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp_apply, star_prod]

theorem prodOp_one : prodOp (n := n) (q := q) (t := t) (fun _ => 1) = 1 := by
  ext x y
  rw [prodOp_apply]
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    by_contra h0
    refine h (reg_ext fun i => ?_)
    by_contra hi
    exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi))

theorem agree_iff (V : Finset (Fin n)) (x y : PReg n q t 0 × Unit) :
    AgreeCells (Finset.univ ×ˢ V) x y ↔ ∀ i ∈ V, col x i = col y i := by
  constructor
  · intro h i hi
    funext c
    exact h (c, i) (Finset.mem_product.2 ⟨Finset.mem_univ c, hi⟩)
  · intro h p hp
    exact congrFun (h p.2 (Finset.mem_product.1 hp).2) p.1

theorem col_putCells (V : Finset (Fin n)) (z : Fin t → Reg n q) (x : PReg n q t 0 × Unit) (i : Fin n) :
    col (putCells (Finset.univ ×ˢ V) z x) i = if i ∈ V then sc z i else col x i := by
  by_cases hi : i ∈ V
  · rw [ite_eq_left hi]
    funext c
    exact ite_eq_left (Finset.mem_product.2 ⟨Finset.mem_univ c, hi⟩)
  · rw [ite_eq_right hi]
    funext c
    exact ite_eq_right fun h => hi (Finset.mem_product.1 h).2

theorem pow_cast_ne_zero (hq : 1 ≤ q) (k : ℕ) : ((q : ℂ) ^ k) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))

/-- Depolarizing sites of a tensor product. -/
theorem depol_prodOp (hq : 1 ≤ q) (V : Finset (Fin n)) (f : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    depol V (prodOp f) = prodOp fun i =>
      if i ∈ V then (((q : ℂ) ^ t)⁻¹ * (f i).trace) • (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) else f i := by
  have hq0 := pow_cast_ne_zero hq t
  ext x y
  have hs : ∑ z : Fin t → Reg n q, prodOp f (putCells (Finset.univ ×ˢ V) z x) (putCells (Finset.univ ×ˢ V) z y) =
      ∏ i, ∑ w, f i (if i ∈ V then w else col x i) (if i ∈ V then w else col y i) := by
    rw [← sum_cols fun i w => f i (if i ∈ V then w else col x i) (if i ∈ V then w else col y i)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [prodOp_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [col_putCells, col_putCells]
  have hi : ∀ i, ((q : ℂ) ^ t)⁻¹ * ∑ w, f i (if i ∈ V then w else col x i) (if i ∈ V then w else col y i) =
      if i ∈ V then ((q : ℂ) ^ t)⁻¹ * (f i).trace else f i (col x i) (col y i) := by
    intro i
    by_cases hi : i ∈ V
    · rw [ite_eq_left hi]
      refine congrArg (fun w => ((q : ℂ) ^ t)⁻¹ * w) (Finset.sum_congr rfl fun w _ => ?_)
      show f i (if i ∈ V then w else col x i) (if i ∈ V then w else col y i) = f i w w
      rw [ite_eq_left hi, ite_eq_left hi]
    · have h1 : ∑ w, f i (if i ∈ V then w else col x i) (if i ∈ V then w else col y i) =
          ∑ _w : Fin t → Fin q, f i (col x i) (col y i) := Finset.sum_congr rfl fun w _ => by
        rw [ite_eq_right hi, ite_eq_right hi]
      rw [ite_eq_right hi, h1, Finset.sum_const, Finset.card_univ, card_cols, nsmul_eq_mul, Nat.cast_pow,
        inv_mul_cancel_left₀ hq0]
  rw [depol_apply, prodOp_apply]
  by_cases ha : AgreeCells (Finset.univ ×ˢ V) x y
  · have hn : ((q : ℂ) ^ (n * t))⁻¹ = ∏ _i : Fin n, ((q : ℂ) ^ t)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_comm t n]
    rw [ite_eq_left ha, hs, hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hi i]
    by_cases hiV : i ∈ V
    · rw [ite_eq_left hiV, ite_eq_left hiV, Matrix.smul_apply, (agree_iff V x y).1 ha i hiV, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    · rw [ite_eq_right hiV, ite_eq_right hiV]
  · obtain ⟨i, hiV, hne⟩ : ∃ i, i ∈ V ∧ col x i ≠ col y i := by
      by_contra h
      refine ha ((agree_iff V x y).2 fun i hi => ?_)
      by_contra h'
      exact h ⟨i, hi, h'⟩
    rw [ite_eq_right ha]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [ite_eq_left hiV, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

/-- The matrix unit `|v⟩⟨w|` on one site. -/
def unitM (v w : Fin t → Fin q) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  Matrix.of fun x y => if x = v ∧ y = w then 1 else 0

theorem unitM_apply (v w x y : Fin t → Fin q) : unitM v w x y = if x = v ∧ y = w then 1 else 0 := rfl

theorem trace_unitM (v w : Fin t → Fin q) : (unitM v w).trace = if v = w then 1 else 0 := by
  show ∑ x, (if x = v ∧ x = w then (1 : ℂ) else 0) = _
  by_cases h : v = w
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single v]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · exact fun x _ hx => ite_eq_right fun h => hx h.1
    · exact fun h => absurd (Finset.mem_univ v) h
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h' => h (h'.1.symm.trans h'.2)

theorem trace_one_cols (q t : ℕ) : (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ).trace = (q : ℂ) ^ t := by
  rw [trace_one, card_cols, Nat.cast_pow]

/-- The operator `|a_i⟩⟨b_i|` on the sites of `B` and the identity off `B`, site by site. -/
def unitF (B : Finset (Fin n)) (a b : Fin t → Reg n q) (i : Fin n) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  if i ∈ B then unitM (sc a i) (sc b i) else 1

/-- The factors of `siteUnit`. -/
def siteF (B : Finset (Fin n)) (a b : Fin t → Reg n q) (i : Fin n) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  if i ∈ B then unitM (sc a i) (sc b i) - (((q : ℂ) ^ t)⁻¹ * if sc a i = sc b i then 1 else 0) •
    (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) else 1

/-- The expansion of a product of differences. -/
theorem sum_powerset_prod_ite (B : Finset (Fin n)) (F G : Fin n → ℂ) :
    ∑ S ∈ B.powerset, (-1 : ℂ) ^ S.card * ∏ i, (if i ∈ Bᶜ ∪ S then G i else F i) =
      ∏ i, if i ∈ B then F i - G i else G i := by
  have hR : ∏ i, (if i ∈ B then F i - G i else G i) = (∏ i ∈ B, (-G i + F i)) * ∏ i ∈ Bᶜ, G i := by
    rw [← Finset.prod_mul_prod_compl B]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) (Finset.prod_congr rfl fun i hi => ?_)
    · rw [ite_eq_left hi]
      ring
    · rw [ite_eq_right (Finset.mem_compl.1 hi)]
  rw [hR, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSB := Finset.mem_powerset.1 hS
  have h1 : ∏ i ∈ S, -G i = (-1) ^ S.card * ∏ i ∈ S, G i := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm
  have h3 : ∏ i ∈ B, (if i ∈ Bᶜ ∪ S then G i else F i) = (∏ i ∈ B \ S, F i) * ∏ i ∈ S, G i := by
    rw [← Finset.prod_sdiff hSB]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) (Finset.prod_congr rfl fun i hi => ?_)
    · have h4 := Finset.mem_sdiff.1 hi
      refine ite_eq_right fun h => ?_
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_compl.1 h h4.1
      · exact h4.2 h
    · exact ite_eq_left (Finset.mem_union_right _ hi)
  have h2 : ∏ i ∈ Bᶜ, (if i ∈ Bᶜ ∪ S then G i else F i) = ∏ i ∈ Bᶜ, G i :=
    Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_union_left _ hi)
  rw [← Finset.prod_mul_prod_compl B fun i => if i ∈ Bᶜ ∪ S then G i else F i, h1, h2, h3]
  ring

theorem siteComp_prodOp_unitF (hq : 1 ≤ q) (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    siteComp B (prodOp (unitF B a b)) = prodOp (siteF B a b) := by
  have hq0 := pow_cast_ne_zero hq t
  ext x y
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℂ, ∀ i, F i = unitF B a b i (col x i) (col y i) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin n → ℂ, ∀ i, G i = ((((q : ℂ) ^ t)⁻¹ * (unitF B a b i).trace) •
    (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ)) (col x i) (col y i) := ⟨_, fun _ => rfl⟩
  have h : ∀ S ∈ B.powerset, (((-1 : ℂ) ^ S.card) • depol (Bᶜ ∪ S) (prodOp (unitF B a b))) x y =
      (-1 : ℂ) ^ S.card * ∏ i, (if i ∈ Bᶜ ∪ S then G i else F i) := by
    intro S _
    rw [Matrix.smul_apply, depol_prodOp hq, smul_eq_mul, prodOp_apply]
    refine congrArg (fun w => (-1 : ℂ) ^ S.card * w) (Finset.prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ Bᶜ ∪ S
    · rw [ite_eq_left hi, ite_eq_left hi, hG]
    · rw [ite_eq_right hi, ite_eq_right hi, hF]
  rw [siteComp_eq_sum, Matrix.sum_apply, Finset.sum_congr rfl h, sum_powerset_prod_ite, prodOp_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · have h1 : unitF B a b i = unitM (sc a i) (sc b i) := ite_eq_left hi
    have h2 : siteF B a b i = unitM (sc a i) (sc b i) - (((q : ℂ) ^ t)⁻¹ * if sc a i = sc b i then 1 else 0) •
      (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) := ite_eq_left hi
    rw [ite_eq_left hi, hF, hG, h1, h2, trace_unitM, Matrix.sub_apply]
  · have h1 : unitF B a b i = 1 := ite_eq_right hi
    have h2 : siteF B a b i = 1 := ite_eq_right hi
    rw [ite_eq_right hi, hG, h1, h2, trace_one_cols, inv_mul_cancel₀ hq0, one_smul]

/-! ## A sum over all matrix units -/

theorem trace_prodOp_unitM_mul (a b : Fin t → Reg n q) (Z : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) :
    ((prodOp fun i => unitM (sc a i) (sc b i))ᴴ * Z).trace = Z (regEquiv a) (regEquiv b) := by
  rw [Rqc.trace_conjTranspose_mul_eq_sum, Finset.sum_eq_single (regEquiv a, regEquiv b)]
  · have h : prodOp (fun i => unitM (sc a i) (sc b i)) (regEquiv a) (regEquiv b) = 1 :=
      (prodOp_apply _ _ _).trans
        (Finset.prod_eq_one fun i _ => (unitM_apply _ _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩))
    show star (prodOp (fun i => unitM (sc a i) (sc b i)) (regEquiv a) (regEquiv b)) * Z (regEquiv a) (regEquiv b) =
      Z (regEquiv a) (regEquiv b)
    rw [h, star_one, one_mul]
  · intro p _ hp
    have h : prodOp (fun i => unitM (sc a i) (sc b i)) p.1 p.2 = 0 := by
      by_contra h0
      have h1 : ∀ i, col p.1 i = sc a i ∧ col p.2 i = sc b i := fun i => by
        by_contra hi
        exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))
      exact hp (Prod.ext (reg_ext fun i => (h1 i).1) (reg_ext fun i => (h1 i).2))
    rw [h, star_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The values of `b` on the sites of `B` and those of `a` off `B`. -/
def mixB (B : Finset (Fin n)) (a b : Fin t → Reg n q) : Fin t → Reg n q := fun c i => if i ∈ B then b c i else a c i

theorem sc_mixB_of_mem {B : Finset (Fin n)} (a b : Fin t → Reg n q) {i : Fin n} (hi : i ∈ B) :
    sc (mixB B a b) i = sc b i := funext fun _ => ite_eq_left hi

theorem sc_mixB_of_notMem {B : Finset (Fin n)} (a b : Fin t → Reg n q) {i : Fin n} (hi : i ∉ B) :
    sc (mixB B a b) i = sc a i := funext fun _ => ite_eq_right hi

theorem prodOp_unitF_eq (hq : 1 ≤ q) (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    prodOp (unitF B a b) = (((q : ℂ) ^ t) ^ Bᶜ.card) •
      depol Bᶜ (prodOp fun i => unitM (sc a i) (sc (mixB B a b) i)) := by
  have hq0 := pow_cast_ne_zero hq t
  ext x y
  rw [Matrix.smul_apply, depol_prodOp hq, smul_eq_mul, prodOp_apply, prodOp_apply, ← prod_ite_const Bᶜ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · have h' : i ∉ Bᶜ := fun h => Finset.mem_compl.1 h hi
    have h1 : unitF B a b i = unitM (sc a i) (sc b i) := ite_eq_left hi
    rw [ite_eq_right h', ite_eq_right h', one_mul, h1, sc_mixB_of_mem a b hi]
  · have h' : i ∈ Bᶜ := Finset.mem_compl.2 hi
    have h1 : unitF B a b i = 1 := ite_eq_right hi
    rw [ite_eq_left h', ite_eq_left h', h1, sc_mixB_of_notMem a b hi, trace_unitM, ite_eq_left rfl, mul_one,
      Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq0]

theorem ind_mixB (B : Finset (Fin n)) (a b c : Fin t → Reg n q) : (if mixB B a b = c then (1 : ℝ) else 0) =
    ∏ i, (if i ∈ B then (if sc b i = sc c i then 1 else 0) else if sc a i = sc c i then 1 else 0) := by
  by_cases h : mixB B a b = c
  · rw [ite_eq_left h]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi]
      exact ite_eq_left (by rw [← h, sc_mixB_of_mem a b hi])
    · rw [ite_eq_right hi]
      exact ite_eq_left (by rw [← h, sc_mixB_of_notMem a b hi])
  · rw [ite_eq_right h]
    by_contra h0
    apply h
    have h1 : ∀ i, sc (mixB B a b) i = sc c i := by
      intro i
      by_cases hi : i ∈ B
      · rw [sc_mixB_of_mem a b hi]
        by_contra h3
        exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_left hi, ite_eq_right h3])).symm
      · rw [sc_mixB_of_notMem a b hi]
        by_contra h3
        exact h0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi, ite_eq_right h3])).symm
    exact funext fun k => funext fun i => congrFun (h1 i) k

open Classical in
/-- The values of `b` off `B` do not matter in `mixB B a b`. -/
theorem sum_mixB (B : Finset (Fin n)) (a : Fin t → Reg n q) (F : (Fin t → Reg n q) → ℝ) :
    ∑ b, F (mixB B a b) = ((q : ℝ) ^ t) ^ Bᶜ.card * ∑ c, if ∀ i ∈ Bᶜ, sc a i = sc c i then F c else 0 := by
  have h2 : ∀ c : Fin t → Reg n q, ∑ b : Fin t → Reg n q, (if mixB B a b = c then (1 : ℝ) else 0) =
      if ∀ i ∈ Bᶜ, sc a i = sc c i then ((q : ℝ) ^ t) ^ Bᶜ.card else 0 := by
    intro c
    have h3 : ∀ i, ∑ w : Fin t → Fin q, (if i ∈ B then (if w = sc c i then (1 : ℝ) else 0) else
        if sc a i = sc c i then 1 else 0) = if i ∈ Bᶜ then (q : ℝ) ^ t * (if sc a i = sc c i then 1 else 0) else 1 := by
      intro i
      by_cases hi : i ∈ B
      · have h' : i ∉ Bᶜ := fun h => Finset.mem_compl.1 h hi
        rw [ite_eq_right h', Finset.sum_eq_single (sc c i)]
        · rw [ite_eq_left hi, ite_eq_left rfl]
        · intro w _ hw
          rw [ite_eq_left hi, ite_eq_right hw]
        · exact fun h => absurd (Finset.mem_univ _) h
      · have h' : i ∈ Bᶜ := Finset.mem_compl.2 hi
        rw [ite_eq_left h', Finset.sum_congr rfl fun w _ => ite_eq_right hi, Finset.sum_const, Finset.card_univ,
          card_cols, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl fun b _ => ind_mixB B a b c,
      sum_cols fun i w => if i ∈ B then (if w = sc c i then (1 : ℝ) else 0) else if sc a i = sc c i then 1 else 0,
      Finset.prod_congr rfl fun i _ => h3 i]
    by_cases h : ∀ i ∈ Bᶜ, sc a i = sc c i
    · rw [ite_eq_left h, ← prod_ite_const Bᶜ]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ Bᶜ
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (h i hi), mul_one]
      · rw [ite_eq_right hi, ite_eq_right hi]
    · rw [ite_eq_right h]
      obtain ⟨i, hi, hne⟩ : ∃ i, i ∈ Bᶜ ∧ sc a i ≠ sc c i := by
        by_contra h5
        refine h fun i hi => ?_
        by_contra h6
        exact h5 ⟨i, hi, h6⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_left hi, ite_eq_right hne, mul_zero]
  calc ∑ b, F (mixB B a b) = ∑ b, ∑ c, (if mixB B a b = c then (1 : ℝ) else 0) * F c := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single (mixB B a b)]
        · rw [ite_eq_left rfl, one_mul]
        · intro c _ hc
          rw [ite_eq_right (Ne.symm hc), zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = ∑ c, (∑ b, (if mixB B a b = c then (1 : ℝ) else 0)) * F c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [h2 c]
        by_cases h : ∀ i ∈ Bᶜ, sc a i = sc c i
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]

open Classical in
/-- **The squared norm of an operator on the sites of `B`** as a sum over the matrix units. -/
theorem sum_normSq_trace_unitF (hq : 1 ≤ q) (B : Finset (Fin n))
    {Z : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ} (hZ : depol Bᶜ Z = Z) :
    ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q, ‖((prodOp (unitF B a b))ᴴ * Z).trace‖ ^ 2 =
      (((q : ℝ) ^ t) ^ Bᶜ.card) ^ 3 * hsN Z := by
  have hE := isCondExp_depol (n := n) (t := t) (α := Unit) hq Bᶜ
  have h1 : ∀ a b : Fin t → Reg n q, ‖((prodOp (unitF B a b))ᴴ * Z).trace‖ ^ 2 =
      (((q : ℝ) ^ t) ^ Bᶜ.card) ^ 2 * ‖Z (regEquiv a) (regEquiv (mixB B a b))‖ ^ 2 := by
    intro a b
    have h2 : star (((q : ℂ) ^ t) ^ Bᶜ.card) = ((q : ℂ) ^ t) ^ Bᶜ.card := by
      rw [star_pow, star_pow, star_natCast]
    rw [prodOp_unitF_eq hq, conjTranspose_smul, h2, Matrix.smul_mul, trace_smul, ← hE.map_conjTranspose, hE.trace_mul,
      hZ, trace_prodOp_unitM_mul, smul_eq_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, mul_pow]
  have h3 : ∀ a c : Fin t → Reg n q, (if ∀ i ∈ Bᶜ, sc a i = sc c i then ‖Z (regEquiv a) (regEquiv c)‖ ^ 2 else 0) =
      ‖Z (regEquiv a) (regEquiv c)‖ ^ 2 := by
    intro a c
    by_cases h : ∀ i ∈ Bᶜ, sc a i = sc c i
    · exact ite_eq_left h
    · have h4 : Z (regEquiv a) (regEquiv c) = 0 := by
        have h5 := congrFun (congrFun hZ (regEquiv a)) (regEquiv c)
        rw [depol_apply, ite_eq_right fun h' => h ((agree_iff Bᶜ (regEquiv a) (regEquiv c)).1 h')] at h5
        exact h5.symm
      rw [ite_eq_right h, h4, norm_zero, zero_pow two_ne_zero]
  have h4 : hsN Z = ∑ a : Fin t → Reg n q, ∑ c : Fin t → Reg n q, ‖Z (regEquiv a) (regEquiv c)‖ ^ 2 := by
    rw [hsN_eq_sum, sum_regU]
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun c _ => sum_regU fun x => ‖Z x (regEquiv c)‖ ^ 2
  have h5 : ∀ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q, ‖((prodOp (unitF B a b))ᴴ * Z).trace‖ ^ 2 =
      (((q : ℝ) ^ t) ^ Bᶜ.card) ^ 3 * ∑ c : Fin t → Reg n q, ‖Z (regEquiv a) (regEquiv c)‖ ^ 2 := by
    intro a
    rw [Finset.sum_congr rfl fun b _ => h1 a b, ← Finset.mul_sum,
      sum_mixB B a fun c => ‖Z (regEquiv a) (regEquiv c)‖ ^ 2, Finset.sum_congr rfl fun c _ => h3 a c]
    ring
  rw [Finset.sum_congr rfl fun a _ => h5 a, ← Finset.mul_sum, ← h4]

/-! ## The operator after all sites are depolarized -/

theorem depol_univ_eq (M : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) :
    depol Finset.univ M = (((q : ℂ) ^ (n * t))⁻¹ * M.trace) •
      (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) := by
  ext x y
  have h1 : ∀ (z : Fin t → Reg n q) (x : PReg n q t 0 × Unit),
      putCells (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))) z x = regEquiv z := fun z x =>
    reg_ext fun i => (col_putCells Finset.univ z x i).trans (ite_eq_left (Finset.mem_univ i))
  have h2 : ∑ z : Fin t → Reg n q, M (putCells (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))) z x)
      (putCells (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))) z y) = M.trace := by
    refine Eq.trans ?_ (sum_regU fun p => M p p).symm
    exact Finset.sum_congr rfl fun z _ => by rw [h1 z x, h1 z y]
  rw [depol_apply, h2]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left ((agree_iff Finset.univ x x).2 fun _ _ => rfl), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · rw [ite_eq_right fun h => hxy (reg_ext fun i => (agree_iff Finset.univ x y).1 h i (Finset.mem_univ i)),
      Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero]

theorem hsN_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) :
    hsN (c • (1 : Matrix ι ι ℂ)) = Fintype.card ι * ‖c‖ ^ 2 := by
  have h : ∀ i : ι, ∑ j, ‖(c • (1 : Matrix ι ι ℂ)) j i‖ ^ 2 = ‖c‖ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [hsN_eq_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Products

end Ops

theorem hsN_traceOut_eq (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (traceOut Y) = (q : ℝ) ^ (t * n) * refNorm Y ^ 2 := by
  have hQ : ((q : ℝ) ^ (t * n)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have h : ∀ r s, hsN (refBlock (depol Finset.univ Y) r s) = ((q : ℝ) ^ (t * n))⁻¹ * ‖traceOut Y r s‖ ^ 2 := by
    intro r s
    rw [refBlock_depol, depol_univ_eq, hsN_smul_one, Ops.card_reg, ← traceOut_eq_trace, norm_mul, mul_pow, norm_inv,
      norm_pow, Complex.norm_natCast, mul_comm n t, Nat.cast_pow]
    have e : ∀ A v : ℝ, A ≠ 0 → A * (A⁻¹ ^ 2 * v) = A⁻¹ * v := fun A v hA => by
      rw [pow_two, mul_assoc, mul_inv_cancel_left₀ hA]
    exact e _ _ hQ
  have h2 : hsN (depol Finset.univ Y) = ((q : ℝ) ^ (t * n))⁻¹ * hsN (traceOut Y) := by
    rw [hsN_eq_sum_refBlock, hsN_eq_sum (traceOut Y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => h r s
  rw [refNorm, hsNorm_sq, h2, mul_inv_cancel_left₀ hQ]

/-! ## The operators -/

/-- The product over `i ∈ B` of `|a_i⟩⟨b_i| - δ(a_i, b_i) q^(-t)`, and the identity on the sites off `B`. -/
def siteUnit (B : Finset (Fin n)) (a b : Fin t → Reg n q) : Matrix (PReg n q t 0) (PReg n q t 0) ℂ :=
  Matrix.of fun x y => ∏ i, if i ∈ B then
      (if (∀ c, x.1 c i = a c i) ∧ ∀ c, y.1 c i = b c i then (1 : ℂ) else 0) -
        (if (∀ c, a c i = b c i) ∧ ∀ c, x.1 c i = y.1 c i then ((q : ℂ) ^ t)⁻¹ else 0)
    else if ∀ c, x.1 c i = y.1 c i then 1 else 0

namespace Ops

theorem siteUnit_kron_eq_prodOp (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    siteUnit B a b ⊗ₖ (1 : Matrix Unit Unit ℂ) = prodOp (siteF B a b) := by
  ext x y
  have h1 : (1 : Matrix Unit Unit ℂ) x.2 y.2 = 1 := Matrix.one_apply_eq ()
  show siteUnit B a b x.1 y.1 * (1 : Matrix Unit Unit ℂ) x.2 y.2 = ∏ i, siteF B a b i (col x i) (col y i)
  rw [h1, mul_one]
  unfold siteUnit
  rw [Matrix.of_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · have h2 : siteF B a b i = unitM (sc a i) (sc b i) - (((q : ℂ) ^ t)⁻¹ * if sc a i = sc b i then 1 else 0) •
      (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) := ite_eq_left hi
    have h3 : (if (∀ c, x.1.1 c i = a c i) ∧ ∀ c, y.1.1 c i = b c i then (1 : ℂ) else 0) =
        if col x i = sc a i ∧ col y i = sc b i then (1 : ℂ) else 0 :=
      if_congr (and_congr funext_iff.symm funext_iff.symm) rfl rfl
    have h4 : (if (∀ c, a c i = b c i) ∧ ∀ c, x.1.1 c i = y.1.1 c i then ((q : ℂ) ^ t)⁻¹ else 0) =
        if sc a i = sc b i ∧ col x i = col y i then ((q : ℂ) ^ t)⁻¹ else 0 :=
      if_congr (and_congr funext_iff.symm funext_iff.symm) rfl rfl
    rw [ite_eq_left hi, h2, Matrix.sub_apply, Matrix.smul_apply, unitM_apply, Matrix.one_apply, smul_eq_mul]
    refine congrArg₂ (· - ·) h3 (h4.trans ?_)
    by_cases h5 : sc a i = sc b i
    · by_cases h6 : col x i = col y i
      · rw [ite_eq_left ⟨h5, h6⟩, ite_eq_left h5, ite_eq_left h6, mul_one, mul_one]
      · rw [ite_eq_right fun h => h6 h.2, ite_eq_right h6, mul_zero]
    · rw [ite_eq_right fun h => h5 h.1, ite_eq_right h5, mul_zero, zero_mul]
  · have h2 : siteF B a b i = 1 := ite_eq_right hi
    rw [ite_eq_right hi, h2, Matrix.one_apply]
    exact if_congr funext_iff.symm rfl rfl

/-- `siteUnit B a b` is the component on `B` of the tensor product of the matrix units. -/
theorem siteUnit_kron_eq_siteComp (hq : 1 ≤ q) (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    siteUnit B a b ⊗ₖ (1 : Matrix Unit Unit ℂ) = siteComp B (prodOp (unitF B a b)) := by
  rw [siteUnit_kron_eq_prodOp, siteComp_prodOp_unitF hq]

theorem sum_four_comm {A R : Type*} [Fintype A] [Fintype R] (f : A → A → R → R → ℝ) :
    ∑ a, ∑ b, ∑ s, ∑ r, f a b s r = ∑ s, ∑ r, ∑ a, ∑ b, f a b s r := by
  calc ∑ a, ∑ b, ∑ s, ∑ r, f a b s r = ∑ p : A × A, ∑ o : R × R, f p.1 p.2 o.1 o.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ o : R × R, ∑ p : A × A, f p.1 p.2 o.1 o.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

end Ops

/-- The components as partial traces against `siteUnit`. The values of `a` and `b` off `B` do not matter. -/
theorem hsN_siteComp_eq (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] (B : Finset (Fin n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (siteComp B X) = ((q : ℝ) ^ (3 * t * (n - B.card)))⁻¹ *
      ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q,
        hsN (traceOut (((siteUnit B a b)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * X)) := by
  have hQ : ((q : ℝ) ^ (3 * t * (n - B.card))) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  have hQ' : (((q : ℝ) ^ t) ^ Bᶜ.card) ^ 3 = (q : ℝ) ^ (3 * t * (n - B.card)) := by
    rw [Finset.card_compl, Fintype.card_fin, ← pow_mul, ← pow_mul]
    exact congrArg (fun k => (q : ℝ) ^ k) (by ring)
  have h1 : ∀ a b : Fin t → Reg n q, hsN (traceOut (((siteUnit B a b)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * X)) =
      ∑ s, ∑ r, ‖((prodOp (unitF B a b))ᴴ * refBlock (siteComp B X) r s).trace‖ ^ 2 := by
    intro a b
    rw [hsN_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [traceOut_conj_kron, siteUnit_kron_eq_siteComp hq, ← siteComp_conjTranspose hq, trace_siteComp_mul hq,
      refBlock_siteComp]
  have h2 : ∀ r s, ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q,
      ‖((prodOp (unitF B a b))ᴴ * refBlock (siteComp B X) r s).trace‖ ^ 2 =
        (q : ℝ) ^ (3 * t * (n - B.card)) * hsN (refBlock (siteComp B X) r s) := by
    intro r s
    rw [← hQ']
    refine sum_normSq_trace_unitF hq B ?_
    rw [← refBlock_depol, depol_siteComp_of_disjoint hq disjoint_compl_right]
  have h3 : ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q,
      hsN (traceOut (((siteUnit B a b)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * X)) =
        (q : ℝ) ^ (3 * t * (n - B.card)) * hsN (siteComp B X) := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b, sum_four_comm,
      hsN_eq_sum_refBlock (siteComp B X), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => h2 r s
  rw [h3, inv_mul_cancel_left₀ hQ]

/-- The operator `siteUnit B a b` before the circuit `l`. -/
def evolvedUnit (l : List (Edge n)) (B : Finset (Fin n)) (a b : Fin t → Reg n q) :
    Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ :=
  chanList t 0 Unit l.reverse (siteUnit B a b ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- Both operator inequalities for the family. The factor `q^(2t (n - |B|))` counts the values of `a`, `b` off `B`. -/
def FamilyBound (q t : ℕ) (l : List (Edge n)) (B : Finset (Fin n)) (c : ℝ) : Prop :=
  ((c * (q : ℝ) ^ (2 * t * (n - B.card))) • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) -
      ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q, evolvedUnit l B a b * (evolvedUnit l B a b)ᴴ).PosSemidef ∧
    ((c * (q : ℝ) ^ (2 * t * (n - B.card))) • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) -
      ∑ a : Fin t → Reg n q, ∑ b : Fin t → Reg n q, (evolvedUnit l B a b)ᴴ * evolvedUnit l B a b).PosSemidef

/-- **The component on `B` of the output of a circuit.** -/
theorem compNorm_chanList_le (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] {l : List (Edge n)}
    {B : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c) (h : FamilyBound q t l B c) (π : Equiv.Perm (Fin t))
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) :
    compNorm π B (chanList t 0 α l Y) ≤ Real.sqrt (c * (q : ℝ) ^ (t * B.card)) * refNorm Y := by
  obtain ⟨hF1, hF2⟩ := h
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c * (q : ℝ) ^ (2 * t * (n - B.card)) := ⟨_, rfl⟩
  rw [← hc'] at hF1 hF2
  obtain ⟨V, hV⟩ : ∃ V : (Fin t → Reg n q) × (Fin t → Reg n q) →
      Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, ∀ p, V p = evolvedUnit l B p.1 p.2 := ⟨_, fun _ => rfl⟩
  have hF1' : (c' • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) - ∑ p, V p * (V p)ᴴ).PosSemidef := by
    rw [Fintype.sum_prod_type]
    simp only [hV]
    exact hF1
  have hF2' : (c' • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) - ∑ p, (V p)ᴴ * V p).PosSemidef := by
    rw [Fintype.sum_prod_type]
    simp only [hV]
    exact hF2
  obtain ⟨R, hR⟩ : ∃ R : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ, R = permR n q Unit π := ⟨_, rfl⟩
  have hR1 : Rᴴ * R = 1 := by
    rw [hR]
    exact permR_conjTranspose_mul_self π
  have hR2 : R * Rᴴ = 1 := by
    rw [hR]
    exact permR_mul_self_conjTranspose π
  -- the circuit and the permutation of the copies on the side of the operators
  have hO : ∀ p : (Fin t → Reg n q) × (Fin t → Reg n q),
      traceOut (((siteUnit B p.1 p.2)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * (permR n q α π * chanList t 0 α l Y)) =
        traceOut ((dropU ((V p)ᴴ * R) ⊗ₖ (1 : Matrix α α ℂ)) * Y) := by
    intro p
    ext r s
    have h1 : (V p)ᴴ = chanList t 0 Unit l.reverse (siteUnit B p.1 p.2 ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
      rw [hV, conjTranspose_chanList]
      rfl
    rw [traceOut_conj_kron, traceOut_dropU_mul, ← chanList_permR_mul, refBlock_chanList, refBlock_permR_mul, ← hR,
      Matrix.mul_assoc, h1, trace_chanList_reverse_mul]
  have hO1 : (c' • (1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) -
      ∑ p, dropU ((V p)ᴴ * R) * (dropU ((V p)ᴴ * R))ᴴ).PosSemidef := by
    have e : ∀ p, dropU ((V p)ᴴ * R) * (dropU ((V p)ᴴ * R))ᴴ = dropU ((V p)ᴴ * V p) := fun p => by
      rw [dropU_conjTranspose, ← dropU_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc R, hR2, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun p _ => e p, ← dropU_sub_sum]
    exact PosSemidef.submatrix hF2' _
  have hO2 : (c' • (1 : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) -
      ∑ p, (dropU ((V p)ᴴ * R))ᴴ * dropU ((V p)ᴴ * R)).PosSemidef := by
    have e : ∀ p, (dropU ((V p)ᴴ * R))ᴴ * dropU ((V p)ᴴ * R) = dropU (Rᴴ * (V p * (V p)ᴴ) * R) := fun p => by
      rw [dropU_conjTranspose, ← dropU_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have e2 : Rᴴ * (c' • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) - ∑ p, V p * (V p)ᴴ) * R =
        c' • (1 : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) - ∑ p, Rᴴ * (V p * (V p)ᴴ) * R := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR1, Matrix.mul_sum,
        Matrix.sum_mul]
    rw [Finset.sum_congr rfl fun p _ => e p, ← dropU_sub_sum, ← e2]
    exact PosSemidef.submatrix (hF1'.conjTranspose_mul_mul_same R) _
  have hmain := sum_hsN_traceOut_mul_le (fun p => dropU ((V p)ᴴ * R)) hO1 hO2 hY
  -- the powers of `q`
  have hw : B.card ≤ n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin n)
  obtain ⟨m, hm⟩ : ∃ m, m = n - B.card := ⟨_, rfl⟩
  have hbound : hsN (siteComp B (permR n q α π * chanList t 0 α l Y)) ≤ c * (q : ℝ) ^ (t * B.card) * refNorm Y ^ 2 := by
    rw [hsN_siteComp_eq hq, ← Fintype.sum_prod_type' (f := fun a b : Fin t → Reg n q =>
      hsN (traceOut (((siteUnit B a b)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * (permR n q α π * chanList t 0 α l Y)))),
      Finset.sum_congr rfl fun p _ => congrArg hsN (hO p)]
    rw [hsN_traceOut_eq hq Y, hc'] at hmain
    refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 (pow_nonneg hq0.le _))).trans_eq ?_
    have e1 : (q : ℝ) ^ (t * n) = (q : ℝ) ^ (t * m) * (q : ℝ) ^ (t * B.card) := by
      rw [← pow_add, ← mul_add]
      exact congrArg (fun k => (q : ℝ) ^ (t * k)) (by omega)
    have e2 : (q : ℝ) ^ (3 * t * m) = (q : ℝ) ^ (2 * t * m) * (q : ℝ) ^ (t * m) := by
      rw [← pow_add]
      exact congrArg (fun k => (q : ℝ) ^ k) (by ring)
    have h1 : (q : ℝ) ^ (2 * t * m) ≠ 0 := (pow_pos hq0 _).ne'
    have h2 : (q : ℝ) ^ (t * m) ≠ 0 := (pow_pos hq0 _).ne'
    have e3 : ∀ A D E r : ℝ, A ≠ 0 → D ≠ 0 → (A * D)⁻¹ * (c * A * (D * E * r)) = c * E * r := fun A D E r hA hD => by
      have e4 : c * A * (D * E * r) = A * D * (c * E * r) := by ring
      rw [e4, inv_mul_cancel_left₀ (mul_ne_zero hA hD)]
    rw [← hm, e1, e2]
    exact e3 _ _ _ _ h1 h2
  have hcq : 0 ≤ c * (q : ℝ) ^ (t * B.card) := mul_nonneg hc (pow_nonneg hq0.le _)
  have hr : 0 ≤ refNorm Y := hsNorm_nonneg _
  show Real.sqrt (hsN (siteComp B (permR n q α π * chanList t 0 α l Y))) ≤ _
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) hr, ?_⟩
  rw [mul_pow, Real.sq_sqrt hcq]
  exact hbound

end StrongKDesign.MatchWeak

end
