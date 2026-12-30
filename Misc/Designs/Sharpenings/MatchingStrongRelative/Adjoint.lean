import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import RqcLean.Haar.NegativeMoment
import RqcLean.Haar.Weingarten.SiteCasimir

/-!
# Two-qubit gates as rotations of `ℝ⁶`

The six antisymmetric unitary matrices `S a = (σ_a Y) ⊗ Y` and `S (3 + a) = i Y ⊗ (σ_a Y)`, `a < 3`, satisfy
`S a (S b)ᴴ + S b (S a)ᴴ = 2 δ_ab`. For `g ∈ SU(4)` the map `M ↦ g M gᵀ` acts on their real span as a rotation, and every
element of `SO(6)` occurs. The products `bivec a b = S a (S b)ᴴ`, `a ≠ b`, span the traceless matrices, and
those with `a, b < 3` are the matrices `i σ_c ⊗ 1`.

## Main results

* `bivec_add_swap`: `S a (S b)ᴴ + S b (S a)ᴴ = 2 δ_ab`; `halfPauli_eq_bivec`.
* **`exists_rotation`**: conjugation by a gate acts on the `bivec a b` through an orthogonal matrix `R` of `ℝ⁶`.
* **`exists_gate`**: every rotation of `ℝ⁶` comes from a gate.
* `adj3 g`: the `3 × 3` corner of the conjugation by `g`; **`adj3_eq_wedge`**: its entries are the `2 × 2` minors of the
  corner of the rotation.

## Proofs

* The entries of the matrices are Gaussian integers, and the identities between them are finite computations with
  `GaussianInt` (section "Tables").
* `exists_rotation`: let `C` be the matrix of `M ↦ g M gᵀ` in the basis `S a`. The relations above also hold for the
  matrices `g (S a) gᵀ`. Comparing coefficients gives `C = w C̄` for a number `w` of modulus one. For `z² = w` the matrix
  `z̄ C` is real and orthogonal, and the factor `z̄` cancels in the products `bivec a b`.
* `exists_gate`: by the theorem of Cartan and Dieudonné a rotation is a product of an even number of reflections
  (`rotation_induction`). If `S(v) = ∑ v_a S a` for a unit vector `v`, then `M ↦ S(v) Mᴴ S(v)ᵀ` maps `S a` to the
  combination given by the reflection in `v`. `exists_firstQubit` is the same argument with the Pauli matrices.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open Rqc (UGι haarι pauliMat halfPauli firstQubit)

/-- The index type of two qubits. -/
abbrev Two := Fin 2 × Fin 2

/-- The six antisymmetric matrices. -/
def antiSix (a : Fin 6) : Matrix Two Two ℂ :=
  if h : a.1 < 3 then (pauliMat ⟨a.1, h⟩ * pauliMat 1) ⊗ₖ pauliMat 1
  else Complex.I • (pauliMat 1 ⊗ₖ (pauliMat ⟨a.1 - 3, by have := a.2; omega⟩ * pauliMat 1))

/-- The product `S a (S b)ᴴ`. -/
def bivec (a b : Fin 6) : Matrix Two Two ℂ := antiSix a * (antiSix b)ᴴ

/-- The first three of the six indices. -/
def low (a : Fin 3) : Fin 6 := Fin.castLE (by norm_num) a

/-! ## Tables -/

section Tables

/-- The entries of the Pauli matrices as Gaussian integers. -/
def gPauli : Fin 3 → Fin 2 → Fin 2 → GaussianInt :=
  ![![![⟨0, 0⟩, ⟨1, 0⟩], ![⟨1, 0⟩, ⟨0, 0⟩]], ![![⟨0, 0⟩, ⟨0, -1⟩], ![⟨0, 1⟩, ⟨0, 0⟩]],
    ![![⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-1, 0⟩]]]

/-- The entries of `σ_a σ_y`. -/
def gPauliY (a : Fin 3) (i j : Fin 2) : GaussianInt := ∑ m, gPauli a i m * gPauli 1 m j

/-- The entries of `antiSix a`. -/
def gSix (a : Fin 6) (p q : Two) : GaussianInt :=
  if h : a.1 < 3 then gPauliY ⟨a.1, h⟩ p.1 q.1 * gPauli 1 p.2 q.2
  else (⟨0, 1⟩ : GaussianInt) * (gPauli 1 p.1 q.1 * gPauliY ⟨a.1 - 3, by have := a.2; omega⟩ p.2 q.2)

/-- The entries of `bivec a b`. -/
def gBivec (a b : Fin 6) (p q : Two) : GaussianInt := ∑ r, gSix a p r * star (gSix b q r)

theorem star_toComplex (z : GaussianInt) : star (GaussianInt.toComplex z) = GaussianInt.toComplex (star z) :=
  (GaussianInt.toComplex_star z).symm

theorem toComplex_I : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
  rw [GaussianInt.toComplex_def']
  simp

theorem toComplex_neg_I : GaussianInt.toComplex ⟨0, -1⟩ = -Complex.I := by
  rw [GaussianInt.toComplex_def']
  simp

theorem toComplex_ite (p : Prop) [Decidable p] : GaussianInt.toComplex (if p then 1 else 0) = (if p then 1 else 0 : ℂ) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h, map_one]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem pauliMat_apply (a : Fin 3) (i j : Fin 2) : pauliMat a i j = GaussianInt.toComplex (gPauli a i j) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Rqc.pauliMat, gPauli, GaussianInt.toComplex_def']

theorem pauliMat_mul_apply (a : Fin 3) (i j : Fin 2) : (pauliMat a * pauliMat 1) i j = GaussianInt.toComplex (gPauliY a i j) := by
  rw [Matrix.mul_apply, gPauliY, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, pauliMat_apply, pauliMat_apply]

theorem antiSix_apply (a : Fin 6) (p q : Two) : antiSix a p q = GaussianInt.toComplex (gSix a p q) := by
  by_cases h : a.1 < 3
  · have e : antiSix a = (pauliMat ⟨a.1, h⟩ * pauliMat 1) ⊗ₖ pauliMat 1 := by
      unfold antiSix
      exact dite_eq_left h
    have e2 : gSix a p q = gPauliY ⟨a.1, h⟩ p.1 q.1 * gPauli 1 p.2 q.2 := by
      unfold gSix
      exact dite_eq_left h
    rw [e, e2, Matrix.kroneckerMap_apply, map_mul, pauliMat_mul_apply, pauliMat_apply]
  · have h3 : a.1 - 3 < 3 := by
      have := a.2
      omega
    have e : antiSix a = Complex.I • (pauliMat 1 ⊗ₖ (pauliMat ⟨a.1 - 3, h3⟩ * pauliMat 1)) := by
      unfold antiSix
      exact dite_eq_right h
    have e2 : gSix a p q = (⟨0, 1⟩ : GaussianInt) * (gPauli 1 p.1 q.1 * gPauliY ⟨a.1 - 3, h3⟩ p.2 q.2) := by
      unfold gSix
      exact dite_eq_right h
    rw [e, e2, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, map_mul, map_mul, toComplex_I,
      pauliMat_mul_apply, pauliMat_apply]

theorem bivec_apply (a b : Fin 6) (p q : Two) : bivec a b p q = GaussianInt.toComplex (gBivec a b p q) := by
  rw [bivec, Matrix.mul_apply, gBivec, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_apply, antiSix_apply, antiSix_apply, star_toComplex, map_mul]

theorem table_transpose : ∀ (a : Fin 6) (p q : Two), gSix a q p = -gSix a p q := by decide +kernel

theorem table_swap : ∀ (a b : Fin 6) (p q : Two),
    gBivec a b p q + gBivec b a p q = (if a = b ∧ p = q then 1 + 1 else 0 : GaussianInt) := by decide +kernel

theorem table_self : ∀ (a : Fin 6) (p q : Two), gBivec a a p q = (if p = q then 1 else 0 : GaussianInt) := by decide +kernel

theorem table_swap' : ∀ (a b : Fin 6) (p q : Two), a ≠ b →
    ∑ r, star (gSix a r p) * gSix b r q = -∑ r, star (gSix b r p) * gSix a r q := by decide +kernel

theorem table_trace : ∀ a b : Fin 6, ∑ p, gBivec a b p p =
    (if a = b then 1 + 1 + 1 + 1 else 0 : GaussianInt) := by decide +kernel

theorem table_complete : ∀ p q r s : Two, ∑ c, gSix c p q * star (gSix c r s) =
    ((1 + 1) * ((if p = r ∧ q = s then 1 else 0) - (if q = r ∧ p = s then 1 else 0)) : GaussianInt) := by decide +kernel

theorem table_halfPauli : ∀ (a : Fin 3) (p q : Two), gPauli a p.1 q.1 * (if p.2 = q.2 then 1 else 0) =
    (⟨0, -1⟩ : GaussianInt) * gBivec (low (a + 1)) (low (a + 2)) p q := by decide +kernel

theorem table_pauli : ∀ (a b : Fin 3) (i j : Fin 2), ∑ m, gPauli a i m * gPauli b m j + ∑ m, gPauli b i m * gPauli a m j =
    (if a = b ∧ i = j then 1 + 1 else 0 : GaussianInt) := by decide +kernel

theorem table_low : ∀ a : Fin 3, low (a + 1) ≠ low (a + 2) := by decide +kernel

theorem table_other : ∀ a b c d : Fin 6, ∃ e : Fin 6, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by decide +kernel

/-- The number `2` as a matrix. -/
theorem two_matrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Prop) [Decidable P] (p q : ι) :
    (if P then (2 : Matrix ι ι ℂ) else 0) p q = (if P ∧ p = q then 1 + 1 else 0 : ℂ) := by
  have h2 : (2 : Matrix ι ι ℂ) = 1 + 1 := one_add_one_eq_two.symm
  by_cases h : P
  · rw [ite_eq_left h, h2, Matrix.add_apply, Matrix.one_apply]
    by_cases hp : p = q
    · rw [ite_eq_left hp, ite_eq_left (And.intro h hp)]
    · rw [ite_eq_right hp, ite_eq_right (not_and_of_not_right _ hp), add_zero]
  · rw [ite_eq_right h, ite_eq_right (not_and_of_not_left _ h), Matrix.zero_apply]

end Tables

theorem antiSix_transpose (a : Fin 6) : (antiSix a)ᵀ = -antiSix a := by
  ext p q
  rw [Matrix.transpose_apply, Matrix.neg_apply, antiSix_apply, antiSix_apply, table_transpose, map_neg]

theorem toComplex_ite_two (p : Prop) [Decidable p] :
    GaussianInt.toComplex (if p then 1 + 1 else 0) = (if p then 1 + 1 else 0 : ℂ) := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h, map_add, map_one]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem bivec_add_swap (a b : Fin 6) : bivec a b + bivec b a = if a = b then 2 else 0 := by
  ext p q
  rw [Matrix.add_apply, bivec_apply, bivec_apply, ← map_add, table_swap, toComplex_ite_two, two_matrix_apply]

theorem bivec_self (a : Fin 6) : bivec a a = 1 := by
  ext p q
  rw [bivec_apply, table_self, toComplex_ite, Matrix.one_apply]

theorem trace_bivec (a b : Fin 6) : (bivec a b).trace = if a = b then 4 else 0 := by
  have h : (bivec a b).trace = ∑ p, bivec a b p p := rfl
  rw [h]
  simp only [bivec_apply]
  rw [← map_sum, table_trace]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab, map_add, map_add, map_add, map_one]
    norm_num
  · rw [ite_eq_right hab, ite_eq_right hab, map_zero]

/-! ## The relations between the six matrices -/

theorem antiSix_mul_conjTranspose (a : Fin 6) : antiSix a * (antiSix a)ᴴ = 1 := bivec_self a

theorem conjTranspose_mul_antiSix (a : Fin 6) : (antiSix a)ᴴ * antiSix a = 1 :=
  mul_eq_one_comm.1 (antiSix_mul_conjTranspose a)

theorem antiSix_anti {a b : Fin 6} (h : a ≠ b) : antiSix a * (antiSix b)ᴴ = -(antiSix b * (antiSix a)ᴴ) := by
  have h1 : bivec a b + bivec b a = 0 := by rw [bivec_add_swap, ite_eq_right h]
  exact eq_neg_of_add_eq_zero_left h1

theorem conjTranspose_mul_antiSix_apply (a b : Fin 6) (p q : Two) :
    ((antiSix a)ᴴ * antiSix b) p q = GaussianInt.toComplex (∑ r, star (gSix a r p) * gSix b r q) := by
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_apply, antiSix_apply, antiSix_apply, star_toComplex, map_mul]

theorem antiSix_anti' {a b : Fin 6} (h : a ≠ b) : (antiSix a)ᴴ * antiSix b = -((antiSix b)ᴴ * antiSix a) := by
  ext p q
  rw [Matrix.neg_apply, conjTranspose_mul_antiSix_apply, conjTranspose_mul_antiSix_apply, table_swap' a b p q h, map_neg]

/-- Moving a factor through three others. -/
theorem move_three {p p' x x' y y' z z' : Matrix Two Two ℂ} (h1 : p * x = -(x' * p')) (h2 : p' * y = -(y' * p))
    (h3 : p * z = -(z' * p')) : p * x * y * z = -(x' * y' * z' * p') := by
  have e1 : p * x * y = x' * y' * p := by
    rw [h1, Matrix.neg_mul, Matrix.mul_assoc x' p' y, h2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc x' y' p]
  rw [e1, Matrix.mul_assoc (x' * y') p z, h3, Matrix.mul_neg, Matrix.mul_assoc (x' * y') z' p']

theorem move_four {p p' x x' y y' z z' w w' : Matrix Two Two ℂ} (h1 : p * x = -(x' * p')) (h2 : p' * y = -(y' * p))
    (h3 : p * z = -(z' * p')) (h4 : p' * w = -(w' * p)) : p * x * y * z * w = x' * y' * z' * w' * p := by
  rw [move_three h1 h2 h3, Matrix.neg_mul, Matrix.mul_assoc (x' * y' * z') p' w, h4, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc (x' * y' * z') w' p]

/-- For four different indices the trace vanishes. -/
theorem trace_four {a b c d : Fin 6} (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ).trace = 0 := by
  obtain ⟨e, hea, heb, hec, hed⟩ := table_other a b c d
  have h1 : (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ).trace =
      -((antiSix b)ᴴ * antiSix a * (antiSix c)ᴴ * antiSix d).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.trace_neg,
      ← move_three (antiSix_anti' hbd.symm) (antiSix_anti had.symm) (antiSix_anti' hcd.symm)]
    simp only [Matrix.mul_assoc]
  have h2 : (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ).trace =
      ((antiSix b)ᴴ * antiSix a * (antiSix c)ᴴ * antiSix d).trace := by
    have h3 := move_four (antiSix_anti' heb) (antiSix_anti hea) (antiSix_anti' hec) (antiSix_anti hed)
    calc (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ).trace
        = (antiSix e * (antiSix e)ᴴ * (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ)).trace := by
          rw [antiSix_mul_conjTranspose, Matrix.one_mul]
      _ = (antiSix e * ((antiSix e)ᴴ * antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((antiSix b)ᴴ * antiSix a * (antiSix c)ᴴ * antiSix d * (antiSix e)ᴴ * antiSix e).trace := by
          rw [h3, Matrix.trace_mul_comm]
      _ = ((antiSix b)ᴴ * antiSix a * (antiSix c)ᴴ * antiSix d).trace := by
          rw [Matrix.mul_assoc ((antiSix b)ᴴ * antiSix a * (antiSix c)ᴴ * antiSix d), conjTranspose_mul_antiSix,
            Matrix.mul_one]
  linear_combination (h1 + h2) / 2

/-- `trace_bivec_mul` without the condition on the second pair. -/
theorem trace_bivec_mul_of_ne {a b : Fin 6} (h : a ≠ b) (c d : Fin 6) :
    ((bivec a b)ᴴ * bivec c d).trace =
      4 * ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) := by
  have e0 : (bivec a b)ᴴ * bivec c d = antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix d)ᴴ := by
    rw [bivec, bivec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e0]
  by_cases hac : a = c
  · subst hac
    have h2 : ¬(a = d ∧ b = a) := fun x => h x.2.symm
    have e1 : antiSix b * (antiSix a)ᴴ * antiSix a * (antiSix d)ᴴ = bivec b d := by
      rw [Matrix.mul_assoc (antiSix b), conjTranspose_mul_antiSix, Matrix.mul_one, bivec]
    rw [e1, trace_bivec, ite_eq_right h2]
    by_cases hbd : b = d
    · rw [ite_eq_left hbd, ite_eq_left (show a = a ∧ b = d from ⟨rfl, hbd⟩)]
      norm_num
    · rw [ite_eq_right hbd, ite_eq_right (not_and_of_not_right _ hbd)]
      norm_num
  rw [ite_eq_right (not_and_of_not_left _ hac)]
  by_cases hbd : b = d
  · subst hbd
    have h2 : ¬(a = b ∧ b = c) := fun x => h x.1
    have e1 : (antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix b)ᴴ).trace = (bivec c a).trace := by
      rw [Matrix.trace_mul_comm, bivec, Matrix.trace_mul_comm (antiSix c)]
      congr 1
      calc (antiSix b)ᴴ * (antiSix b * (antiSix a)ᴴ * antiSix c)
          = (antiSix b)ᴴ * antiSix b * ((antiSix a)ᴴ * antiSix c) := by simp only [Matrix.mul_assoc]
        _ = (antiSix a)ᴴ * antiSix c := by rw [conjTranspose_mul_antiSix, Matrix.one_mul]
    rw [e1, trace_bivec, ite_eq_right h2, ite_eq_right (Ne.symm hac)]
    norm_num
  by_cases had : a = d
  · subst had
    have e1 : antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix a)ᴴ = -bivec b c := by
      calc antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix a)ᴴ
          = antiSix b * ((antiSix a)ᴴ * antiSix c) * (antiSix a)ᴴ := by simp only [Matrix.mul_assoc]
        _ = -(antiSix b * ((antiSix c)ᴴ * antiSix a) * (antiSix a)ᴴ) := by
          rw [antiSix_anti' hac, Matrix.mul_neg, Matrix.neg_mul]
        _ = -(antiSix b * (antiSix c)ᴴ * (antiSix a * (antiSix a)ᴴ)) := by simp only [Matrix.mul_assoc]
        _ = -bivec b c := by rw [antiSix_mul_conjTranspose, Matrix.mul_one, bivec]
    rw [e1, Matrix.trace_neg, trace_bivec]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc, ite_eq_left (show a = a ∧ b = c from ⟨rfl, hbc⟩)]
      norm_num
    · rw [ite_eq_right hbc, ite_eq_right (not_and_of_not_right _ hbc)]
      norm_num
  rw [ite_eq_right (not_and_of_not_left _ had), sub_zero, mul_zero]
  by_cases hbc : b = c
  · subst hbc
    have e1 : antiSix b * (antiSix a)ᴴ * antiSix b * (antiSix d)ᴴ = -bivec a d := by
      calc antiSix b * (antiSix a)ᴴ * antiSix b * (antiSix d)ᴴ
          = antiSix b * ((antiSix a)ᴴ * antiSix b) * (antiSix d)ᴴ := by simp only [Matrix.mul_assoc]
        _ = -(antiSix b * ((antiSix b)ᴴ * antiSix a) * (antiSix d)ᴴ) := by
          rw [antiSix_anti' h, Matrix.mul_neg, Matrix.neg_mul]
        _ = -(antiSix b * (antiSix b)ᴴ * (antiSix a * (antiSix d)ᴴ)) := by simp only [Matrix.mul_assoc]
        _ = -bivec a d := by rw [antiSix_mul_conjTranspose, Matrix.one_mul, bivec]
    rw [e1, Matrix.trace_neg, trace_bivec, ite_eq_right had, neg_zero]
  by_cases hcd : c = d
  · subst hcd
    have e1 : antiSix b * (antiSix a)ᴴ * antiSix c * (antiSix c)ᴴ = bivec b a := by
      rw [Matrix.mul_assoc (antiSix b * (antiSix a)ᴴ), antiSix_mul_conjTranspose, Matrix.mul_one, bivec]
    rw [e1, trace_bivec, ite_eq_right h.symm]
  exact trace_four had hbd hcd

/-- The matrices `bivec a b` with `a < b` are orthogonal, and each has the squared norm `4`. -/
theorem trace_bivec_mul (a b c d : Fin 6) (h : a ≠ b) (h' : c ≠ d) :
    ((bivec a b)ᴴ * bivec c d).trace =
      4 * ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) :=
  have _ := h'
  trace_bivec_mul_of_ne h c d

theorem mul_four_ite_sub (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] (x : ℂ) :
    x * (4 * ((if p ∧ q then 1 else 0) - (if r ∧ s then 1 else 0))) =
      (if q then (if p then 4 * x else 0) else 0) - (if r then (if s then 4 * x else 0) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp only [hp, hq, hr, hs, and_self, and_true, and_false, ↓reduceIte] <;> ring

/-- The coefficient of `bivec a b` in a combination. -/
theorem trace_bivec_mul_sum {a b : Fin 6} (h : a ≠ b) (X : Fin 6 → Fin 6 → ℂ) :
    ((bivec a b)ᴴ * ∑ c, ∑ d, X c d • bivec c d).trace = 4 * (X a b - X b a) := by
  have e : ((bivec a b)ᴴ * ∑ c, ∑ d, X c d • bivec c d).trace = ∑ c, ∑ d, X c d *
      (4 * ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0))) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_bivec_mul_of_ne h]
  rw [e]
  simp only [mul_four_ite_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- `σ_a ⊗ 1 / 2` is the product of the two other matrices of the first three, up to `-i/2`. -/
theorem halfPauli_eq_bivec (a : Fin 3) : halfPauli a = (-Complex.I / 2) • bivec (low (a + 1)) (low (a + 2)) := by
  ext p q
  have h1 : halfPauli a p q = (1 / 2 : ℂ) * (pauliMat a p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2) := rfl
  have h := congrArg (⇑GaussianInt.toComplex) (table_halfPauli a p q)
  rw [map_mul, map_mul, toComplex_ite, toComplex_neg_I, ← pauliMat_apply, ← bivec_apply] at h
  rw [h1, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * h

/-- An antisymmetric matrix is a combination of the six matrices. -/
theorem eq_sum_antiSix {M : Matrix Two Two ℂ} (hM : Mᵀ = -M) :
    M = ∑ c, (((antiSix c)ᴴ * M).trace / 4) • antiSix c := by
  have htab : ∀ p q r s : Two, ∑ c, antiSix c p q * star (antiSix c r s) =
      2 * ((if p = r ∧ q = s then 1 else 0) - (if q = r ∧ p = s then 1 else 0)) := by
    intro p q r s
    have h := congrArg (⇑GaussianInt.toComplex) (table_complete p q r s)
    rw [map_sum, map_mul, map_sub, toComplex_ite, toComplex_ite, map_add, map_one, one_add_one_eq_two] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [antiSix_apply, antiSix_apply, star_toComplex, map_mul]
  have htr : ∀ c, ((antiSix c)ᴴ * M).trace = ∑ s, ∑ r, star (antiSix c r s) * M r s := fun c => rfl
  ext p q
  have hpq : M q p = -M p q := by
    have h := congrFun (congrFun hM p) q
    exact h
  have e : (∑ c, (((antiSix c)ᴴ * M).trace / 4) • antiSix c) p q =
      ∑ s, ∑ r, (M r s / 8) * (4 * ((if p = r ∧ q = s then 1 else 0) - (if q = r ∧ p = s then 1 else 0))) := by
    rw [Matrix.sum_apply]
    calc ∑ c, ((((antiSix c)ᴴ * M).trace / 4) • antiSix c) p q
        = ∑ c, ∑ s, ∑ r, M r s / 4 * (antiSix c p q * star (antiSix c r s)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, htr, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s, ∑ r, ∑ c, M r s / 4 * (antiSix c p q * star (antiSix c r s)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, htab]
          ring
  have hite : ∀ (P Q P' Q' : Prop) [Decidable P] [Decidable Q] [Decidable P'] [Decidable Q'] (x : ℂ),
      x * (4 * ((if P ∧ Q then 1 else 0) - (if P' ∧ Q' then 1 else 0))) =
        (if P then (if Q then 4 * x else 0) else 0) - (if P' then (if Q' then 4 * x else 0) else 0) := by
    intro P Q P' Q' _ _ _ _ x
    rw [mul_four_ite_sub]
    by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte]
  rw [e]
  simp only [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hpq]
  ring

/-! ## Gates and orthogonal maps -/

/-- If `M ↦ g M gᵀ` has the matrix `C` in the basis of the six matrices, then conjugation by `g` acts on the products
`bivec a b` through `C`. -/
theorem conj_bivec_of {g : UGι Two} {C : Fin 6 → Fin 6 → ℂ}
    (h : ∀ a, (g : Matrix Two Two ℂ) * antiSix a * (g : Matrix Two Two ℂ)ᵀ = ∑ c, C c a • antiSix c) (a b : Fin 6) :
    (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ = ∑ c, ∑ d, (C c a * star (C d b)) • bivec c d := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix Two Two ℂ, G = (g : Matrix Two Two ℂ) := ⟨_, rfl⟩
  have hU : Gᵀ * (Gᵀ)ᴴ = 1 := by
    rw [hG]
    exact Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (Matrix.transpose_mem_unitaryGroup_iff.mpr g.2)
  rw [← hG] at h ⊢
  calc G * bivec a b * Gᴴ = G * antiSix a * 1 * ((antiSix b)ᴴ * Gᴴ) := by
        rw [Matrix.mul_one, bivec]
        simp only [Matrix.mul_assoc]
    _ = G * antiSix a * (Gᵀ * (Gᵀ)ᴴ) * ((antiSix b)ᴴ * Gᴴ) := by rw [hU]
    _ = G * antiSix a * Gᵀ * (G * antiSix b * Gᵀ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = ∑ c, ∑ d, (C c a * star (C d b)) • bivec c d := by
        rw [h a, h b, Matrix.conjTranspose_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, bivec]

/-- **Conjugation by a gate is an orthogonal map of `ℝ⁶`.** Its determinant is `1`, but this is not needed. -/
theorem exists_rotation (g : UGι Two) : ∃ R : Matrix (Fin 6) (Fin 6) ℝ, R * Rᵀ = 1 ∧
    ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d := by
  obtain ⟨C, hC⟩ : ∃ C : Fin 6 → Fin 6 → ℂ, ∀ a,
      (g : Matrix Two Two ℂ) * antiSix a * (g : Matrix Two Two ℂ)ᵀ = ∑ c, C c a • antiSix c := by
    refine ⟨fun c a => ((antiSix c)ᴴ * ((g : Matrix Two Two ℂ) * antiSix a * (g : Matrix Two Two ℂ)ᵀ)).trace / 4,
      fun a => eq_sum_antiSix ?_⟩
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, antiSix_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have hconj := conj_bivec_of hC
  have hU : (g : Matrix Two Two ℂ) * (g : Matrix Two Two ℂ)ᴴ = 1 := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup g.2
  have hU' : (g : Matrix Two Two ℂ)ᴴ * (g : Matrix Two Two ℂ) = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup g.2
  -- the columns of `C` are orthonormal
  have hortho : ∀ a b, ∑ c, C c a * star (C c b) = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg Matrix.trace (hconj a b)
    have hl : ((g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ).trace = if a = b then 4 else 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, trace_bivec]
    have hr : (∑ c, ∑ d, (C c a * star (C d b)) • bivec c d).trace = 4 * ∑ c, C c a * star (C c b) := by
      rw [Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.trace_sum]
      simp only [Matrix.trace_smul, trace_bivec, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      ring
    rw [hl, hr] at h
    by_cases hab : a = b
    · rw [ite_eq_left hab] at h ⊢
      linear_combination (-1 / 4 : ℂ) * h
    · rw [ite_eq_right hab] at h ⊢
      linear_combination (-1 / 4 : ℂ) * h
  -- the relations of the six matrices for their images
  have hK : ∀ a b c d, C c a * star (C d b) + C c b * star (C d a) = C d a * star (C c b) + C d b * star (C c a) := by
    intro a b c d
    by_cases hcd : c = d
    · subst hcd
      ring
    have hsum : (g : Matrix Two Two ℂ) * (bivec a b + bivec b a) * (g : Matrix Two Two ℂ)ᴴ =
        ∑ c, ∑ d, (C c a * star (C d b) + C c b * star (C d a)) • bivec c d := by
      rw [Matrix.mul_add, Matrix.add_mul, hconj a b, hconj b a, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => (add_smul _ _ _).symm
    have htr0 : ((bivec c d)ᴴ).trace = 0 := by
      rw [Matrix.trace_conjTranspose, trace_bivec, ite_eq_right hcd, star_zero]
    have hzero : ((bivec c d)ᴴ * ((g : Matrix Two Two ℂ) * (bivec a b + bivec b a) * (g : Matrix Two Two ℂ)ᴴ)).trace =
        0 := by
      rw [bivec_add_swap]
      by_cases hab : a = b
      · have h2 : (2 : Matrix Two Two ℂ) = 1 + 1 := one_add_one_eq_two.symm
        rw [ite_eq_left hab, h2, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hU, Matrix.mul_add, Matrix.mul_one,
          Matrix.trace_add, htr0, add_zero]
      · rw [ite_eq_right hab, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    have h4 : ((bivec c d)ᴴ * ∑ c, ∑ d, (C c a * star (C d b) + C c b * star (C d a)) • bivec c d).trace =
        4 * ((C c a * star (C d b) + C c b * star (C d a)) - (C d a * star (C c b) + C d b * star (C c a))) :=
      trace_bivec_mul_sum hcd fun c d => C c a * star (C d b) + C c b * star (C d a)
    rw [hsum, h4] at hzero
    linear_combination (1 / 4 : ℂ) * hzero
  obtain ⟨W, hW⟩ : ∃ W : Fin 6 → Fin 6 → ℂ, ∀ e a, W e a = ∑ d, C d e * C d a := ⟨fun e a => ∑ d, C d e * C d a,
    fun _ _ => rfl⟩
  have h2 : ∀ a b c e, C c a * (if e = b then 1 else 0) + C c b * (if e = a then 1 else 0) =
      star (C c b) * W e a + star (C c a) * W e b := by
    intro a b c e
    calc C c a * (if e = b then 1 else 0) + C c b * (if e = a then 1 else 0)
        = ∑ d, C d e * (C c a * star (C d b) + C c b * star (C d a)) := by
          rw [← hortho e b, ← hortho e a, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ d, C d e * (C d a * star (C c b) + C d b * star (C c a)) :=
          Finset.sum_congr rfl fun d _ => by rw [hK a b c d]
      _ = star (C c b) * W e a + star (C c a) * W e b := by
          rw [hW e a, hW e b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∀ a b e f, W f a * (if e = b then 1 else 0) + W f b * (if e = a then 1 else 0) =
      (if f = b then 1 else 0) * W e a + (if f = a then 1 else 0) * W e b := by
    intro a b e f
    calc W f a * (if e = b then 1 else 0) + W f b * (if e = a then 1 else 0)
        = ∑ c, C c f * (C c a * (if e = b then 1 else 0) + C c b * (if e = a then 1 else 0)) := by
          rw [hW f a, hW f b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c, C c f * (star (C c b) * W e a + star (C c a) * W e b) :=
          Finset.sum_congr rfl fun c _ => by rw [h2 a b c e]
      _ = (if f = b then 1 else 0) * W e a + (if f = a then 1 else 0) * W e b := by
          rw [← hortho f b, ← hortho f a, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ => by ring
  -- `CᵀC` is a multiple `w` of the identity
  have hWb : ∀ e a b, b ≠ e → b ≠ a → W e a = W b b * (if e = a then 1 else 0) := by
    intro e a b hbe hba
    have h := h3 a b e b
    rw [ite_eq_right (Ne.symm hbe), ite_eq_left (rfl : b = b), ite_eq_right hba] at h
    linear_combination -h
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = W 0 0 := ⟨_, rfl⟩
  have hWw : ∀ e a, W e a = w * (if e = a then 1 else 0) := by
    intro e a
    obtain ⟨b, hbe, hba, hb0, -⟩ := table_other e a 0 0
    have h0 := hWb 0 0 b hb0 hb0
    rw [ite_eq_left (rfl : (0 : Fin 6) = 0), mul_one] at h0
    rw [hWb e a b hbe hba, hw, h0]
  have hCw : ∀ c a, C c a = w * star (C c a) := by
    intro c a
    obtain ⟨b, hba, -, -, -⟩ := table_other a a a a
    have h := h2 a b c b
    rw [hWw b a, hWw b b, ite_eq_left (rfl : b = b), ite_eq_right hba] at h
    linear_combination h
  -- `w` has modulus one
  have hw1 : ‖w‖ = 1 := by
    obtain ⟨c, hc⟩ : ∃ c, C c 0 ≠ 0 := by
      by_contra hne
      have hall : ∀ c, C c 0 = 0 := fun c => by
        by_contra h0
        exact hne ⟨c, h0⟩
      have hs : ∑ c, C c 0 * star (C c 0) = 0 := Finset.sum_eq_zero fun c _ => by rw [hall c, zero_mul]
      have h := hortho 0 0
      rw [ite_eq_left (rfl : (0 : Fin 6) = 0), hs] at h
      exact zero_ne_one h
    have h := congrArg norm (hCw c 0)
    rw [norm_mul, norm_star] at h
    have hpos : ‖C c 0‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    refine mul_right_cancel₀ hpos ?_
    rw [one_mul]
    exact h.symm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hzz : star z * z = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, hw1]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, h, Complex.ofReal_one]
  have hreal : ∀ c a, star (star z * C c a) = star z * C c a := by
    intro c a
    calc star (star z * C c a) = z * star (C c a) := by rw [star_mul', star_star]
      _ = star z * z * (z * star (C c a)) := by rw [hzz, one_mul]
      _ = star z * (w * star (C c a)) := by
          rw [← hz]
          ring
      _ = star z * C c a := by rw [← hCw c a]
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin 6) (Fin 6) ℝ, ∀ c a, ((R c a : ℝ) : ℂ) = star z * C c a :=
    ⟨fun c a => (star z * C c a).re, fun c a => (Complex.conj_eq_iff_re (z := star z * C c a)).1 (hreal c a)⟩
  have hRR : ∀ a b c d, ((R c a * R d b : ℝ) : ℂ) = C c a * star (C d b) := by
    intro a b c d
    have h5 : ((R d b : ℝ) : ℂ) = z * star (C d b) := by
      rw [hR d b, ← hreal d b, star_mul', star_star]
    rw [Complex.ofReal_mul, hR c a, h5]
    linear_combination (C c a * star (C d b)) * hzz
  refine ⟨R, mul_eq_one_comm.1 ?_, fun a b => ?_⟩
  · ext a b
    apply Complex.ofReal_injective
    have h : ((Rᵀ * R) a b : ℝ) = ∑ c, R c a * R c b := rfl
    rw [h, Complex.ofReal_sum]
    simp only [hRR]
    rw [hortho a b, Matrix.one_apply]
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left hab, Complex.ofReal_one]
    · rw [ite_eq_right hab, ite_eq_right hab, Complex.ofReal_zero]
  · rw [hconj a b]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hRR]

/-! ## Rotations as products of reflections -/

section Reflections

variable {m : ℕ}

/-- The matrix of the reflection in the unit vector `v`. -/
def reflMat (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.vecMulVec (fun i => -2 * v i) v

theorem reflMat_mul_apply (v : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (reflMat v * R) i j = R i j - 2 * (∑ d, v d * R d j) * v i := by
  have h : (Matrix.vecMulVec (fun i => -2 * v i) v * R) i j = -2 * v i * ∑ d, v d * R d j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.vecMulVec_apply]
    ring
  rw [reflMat, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, h]
  ring

theorem det_reflMat {v : Fin m → ℝ} (hv : v ⬝ᵥ v = 1) : (reflMat v).det = -1 := by
  have h : v ⬝ᵥ (fun i => -2 * v i) = -2 * (v ⬝ᵥ v) := by
    simp only [dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [reflMat, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, h, hv]
  norm_num

theorem real_inner_eq_sum (x y : EuclideanSpace ℝ (Fin m)) : inner ℝ x y = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i, y i * star (x i) = ∑ i, x i * y i
  exact Finset.sum_congr rfl fun i _ => by rw [star_trivial, mul_comm]

theorem reflection_apply_coord (v x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ((Submodule.span ℝ {v}).orthogonal.reflection x) i = x i - 2 * (inner ℝ v x / ‖v‖ ^ 2) * v i := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  rw [two_smul ℕ]
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The matrix of an isometry. -/
def isoMat (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => φ (EuclideanSpace.single j 1) i

theorem isoMat_one : isoMat (1 : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) = 1 := by
  ext i j
  change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m)) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
  rw [PiLp.single_apply, Matrix.one_apply]

theorem isoMat_reflection_zero (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    isoMat ((Submodule.span ℝ {(0 : EuclideanSpace ℝ (Fin m))}).orthogonal.reflection * φ) = isoMat φ := by
  ext i j
  change ((Submodule.span ℝ {(0 : EuclideanSpace ℝ (Fin m))}).orthogonal.reflection
    (φ (EuclideanSpace.single j 1))) i = φ (EuclideanSpace.single j 1) i
  rw [reflection_apply_coord, PiLp.zero_apply, mul_zero, sub_zero]

theorem exists_isoMat_reflection {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0)
    (φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ u : Fin m → ℝ, u ⬝ᵥ u = 1 ∧
      isoMat ((Submodule.span ℝ {v}).orthogonal.reflection * φ) = reflMat u * isoMat φ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨fun i => v i / ‖v‖, ?_, ?_⟩
  · have h1 : ∑ i, v i * v i = ‖v‖ ^ 2 :=
      (real_inner_eq_sum v v).symm.trans (real_inner_self_eq_norm_sq v)
    have h2 : (fun i => v i / ‖v‖) ⬝ᵥ (fun i => v i / ‖v‖) = (∑ i, v i * v i) / ‖v‖ ^ 2 := by
      simp only [dotProduct]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h1, div_self (pow_ne_zero 2 hn)]
  · ext i j
    have h1 : isoMat ((Submodule.span ℝ {v}).orthogonal.reflection * φ) i j =
        isoMat φ i j - 2 * ((∑ d, v d * isoMat φ d j) / ‖v‖ ^ 2) * v i := by
      change ((Submodule.span ℝ {v}).orthogonal.reflection (φ (EuclideanSpace.single j 1))) i = _
      rw [reflection_apply_coord, real_inner_eq_sum]
      rfl
    have h2 : ∑ d, v d / ‖v‖ * isoMat φ d j = (∑ d, v d * isoMat φ d j) / ‖v‖ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [h1, reflMat_mul_apply, h2]
    ring

/-- A product of reflections of either parity. -/
theorem reflections_induction {P Q : Matrix (Fin m) (Fin m) ℝ → Prop} (h1 : P 1)
    (hPQ : ∀ (R : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), v ⬝ᵥ v = 1 → P R → Q (reflMat v * R))
    (hQP : ∀ (R : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), v ⬝ᵥ v = 1 → Q R → P (reflMat v * R))
    (l : List (EuclideanSpace ℝ (Fin m))) : ∀ φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      φ = (l.map fun v => (Submodule.span ℝ {v}).orthogonal.reflection).prod →
        ((isoMat φ).det = 1 ∧ P (isoMat φ)) ∨ ((isoMat φ).det = -1 ∧ Q (isoMat φ)) := by
  induction l with
  | nil =>
    intro φ hφ
    rw [List.map_nil, List.prod_nil] at hφ
    rw [hφ, isoMat_one]
    exact Or.inl ⟨Matrix.det_one, h1⟩
  | cons v l ih =>
    intro φ hφ
    rw [List.map_cons, List.prod_cons] at hφ
    have h := ih _ rfl
    rw [hφ]
    by_cases hv : v = 0
    · subst hv
      rw [isoMat_reflection_zero]
      exact h
    · obtain ⟨u, hu, he⟩ := exists_isoMat_reflection hv
        (l.map fun v => (Submodule.span ℝ {v}).orthogonal.reflection).prod
      rw [he, Matrix.det_mul, det_reflMat hu]
      rcases h with ⟨hd, hP⟩ | ⟨hd, hQ⟩
      · exact Or.inr ⟨by rw [hd, mul_one], hPQ _ u hu hP⟩
      · exact Or.inl ⟨by rw [hd]; norm_num, hQP _ u hu hQ⟩

/-- **Induction over an even number of reflections**, for the rotations of `ℝ^m`. -/
theorem rotation_induction {P Q : Matrix (Fin m) (Fin m) ℝ → Prop} (h1 : P 1)
    (hPQ : ∀ (R : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), v ⬝ᵥ v = 1 → P R → Q (reflMat v * R))
    (hQP : ∀ (R : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), v ⬝ᵥ v = 1 → Q R → P (reflMat v * R))
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) : P R := by
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin m),
      inner ℝ (Matrix.toEuclideanLin R x) (Matrix.toEuclideanLin R y) = inner ℝ x y := by
    intro x y
    rw [real_inner_eq_sum, real_inner_eq_sum]
    change (R *ᵥ WithLp.ofLp x) ⬝ᵥ (R *ᵥ WithLp.ofLp y) = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m), isoMat φ = R := by
    refine ⟨((Matrix.toEuclideanLin R).isometryOfInner hinner).toLinearIsometryEquiv rfl, ?_⟩
    ext i j
    exact congrFun (Matrix.mulVec_single_one R j) i
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have h := reflections_induction h1 hPQ hQP l φ hl
  rw [hφ, hdet] at h
  rcases h with h | h
  · exact h.2
  · exact absurd h.1 (by norm_num)

theorem sum_reflection (r v b : Fin m → ℂ) :
    ∑ c, r c * (b c - 2 * v c * ∑ d, v d * b d) = ∑ c, (r c - 2 * (∑ d, v d * r d) * v c) * b c := by
  have h1 : ∀ t : ℂ, ∑ c, r c * (b c - 2 * v c * t) = ∑ c, r c * b c - 2 * (∑ c, v c * r c) * t := by
    intro t
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ t : ℂ, ∑ c, (r c - 2 * t * v c) * b c = ∑ c, r c * b c - 2 * t * ∑ c, v c * b c := by
    intro t
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h1, h2]

/-- The reflection in `v`, applied to a family of matrices. -/
theorem sum_smul_reflection {ι : Type*} (B : Fin m → Matrix ι ι ℂ) (v : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (a : Fin m) : ∑ c, ((R c a : ℝ) : ℂ) • (B c - (2 * (v c : ℂ)) • ∑ d, (v d : ℂ) • B d) =
      ∑ c, (((reflMat v * R) c a : ℝ) : ℂ) • B c := by
  have hcast : ∀ c, (((reflMat v * R) c a : ℝ) : ℂ) =
      (R c a : ℂ) - 2 * (∑ d, (v d : ℂ) * (R d a : ℂ)) * (v c : ℂ) := by
    intro c
    rw [reflMat_mul_apply]
    push_cast
    ring
  ext i j
  have h := sum_reflection (fun c => (R c a : ℂ)) (fun c => (v c : ℂ)) (fun c => B c i j)
  simp only [hcast, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  exact h

end Reflections

/-! ## Every rotation comes from a gate -/

/-- `S(v) = ∑ v_c S c`. -/
def sixOf (v : Fin 6 → ℝ) : Matrix Two Two ℂ := ∑ c, (v c : ℂ) • antiSix c

theorem conjTranspose_sixOf (v : Fin 6 → ℝ) : (sixOf v)ᴴ = ∑ c, (v c : ℂ) • (antiSix c)ᴴ := by
  rw [sixOf, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

theorem transpose_sixOf (v : Fin 6 → ℝ) : (sixOf v)ᵀ = -sixOf v := by
  rw [sixOf, Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.transpose_smul, antiSix_transpose, smul_neg]

theorem two_eq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] : (2 : Matrix ι ι ℂ) = (2 : ℂ) • 1 := by
  rw [two_smul, one_add_one_eq_two]

theorem sixOf_clifford (v : Fin 6 → ℝ) (c : Fin 6) :
    sixOf v * (antiSix c)ᴴ + antiSix c * (sixOf v)ᴴ = (2 * (v c : ℂ)) • 1 := by
  rw [conjTranspose_sixOf, sixOf, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  have h : ∀ d, (v d : ℂ) • antiSix d * (antiSix c)ᴴ + antiSix c * ((v d : ℂ) • (antiSix d)ᴴ) =
      if c = d then (2 * (v d : ℂ)) • (1 : Matrix Two Two ℂ) else 0 := by
    intro d
    have h1 : (v d : ℂ) • antiSix d * (antiSix c)ᴴ + antiSix c * ((v d : ℂ) • (antiSix d)ᴴ) =
        (v d : ℂ) • (bivec d c + bivec c d) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, bivec, bivec]
    rw [h1, bivec_add_swap]
    by_cases hcd : c = d
    · rw [ite_eq_left hcd.symm, ite_eq_left hcd, two_eq_smul_one, smul_smul, mul_comm (v d : ℂ) 2]
    · rw [ite_eq_right (Ne.symm hcd), ite_eq_right hcd, smul_zero]
  simp only [h]
  rw [Fintype.sum_ite_eq]

theorem sixOf_mul_conjTranspose {v : Fin 6 → ℝ} (hv : v ⬝ᵥ v = 1) : sixOf v * (sixOf v)ᴴ = 1 := by
  have e1 : sixOf v * (sixOf v)ᴴ = ∑ c, (v c : ℂ) • (sixOf v * (antiSix c)ᴴ) := by
    rw [conjTranspose_sixOf, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Matrix.mul_smul _ _ _
  have e2 : sixOf v * (sixOf v)ᴴ = ∑ c, (v c : ℂ) • (antiSix c * (sixOf v)ᴴ) := by
    obtain ⟨N, hN⟩ : ∃ N : Matrix Two Two ℂ, N = (sixOf v)ᴴ := ⟨_, rfl⟩
    rw [← hN, sixOf, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Matrix.smul_mul _ _ _
  have hvC : ∑ c, (v c : ℂ) * (2 * (v c : ℂ)) = 2 := by
    have h : ∑ c, v c * v c = 1 := hv
    have h' : ∑ c, (v c : ℂ) * (v c : ℂ) = 1 := by exact_mod_cast h
    calc ∑ c, (v c : ℂ) * (2 * (v c : ℂ)) = 2 * ∑ c, (v c : ℂ) * (v c : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = 2 := by rw [h', mul_one]
  have h3 : (2 : ℂ) • (sixOf v * (sixOf v)ᴴ) = (2 : ℂ) • 1 := by
    calc (2 : ℂ) • (sixOf v * (sixOf v)ᴴ)
        = ∑ c, (v c : ℂ) • (sixOf v * (antiSix c)ᴴ) + ∑ c, (v c : ℂ) • (antiSix c * (sixOf v)ᴴ) := by
          rw [← e1, ← e2, two_smul]
      _ = ∑ c, ((v c : ℂ) * (2 * (v c : ℂ))) • (1 : Matrix Two Two ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← smul_add, sixOf_clifford, smul_smul]
      _ = (2 : ℂ) • 1 := by rw [← Finset.sum_smul, hvC]
  exact smul_right_injective (Matrix Two Two ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) h3

theorem sixOf_mem {v : Fin 6 → ℝ} (hv : v ⬝ᵥ v = 1) : sixOf v ∈ Matrix.unitaryGroup Two ℂ :=
  Rqc.mem_unitaryGroup_iff_mul_conjTranspose.mpr (sixOf_mul_conjTranspose hv)

/-- `M ↦ S(v) Mᴴ S(v)ᵀ` is the reflection in `v`. -/
theorem sixOf_reflection {v : Fin 6 → ℝ} (hv : v ⬝ᵥ v = 1) (c : Fin 6) :
    sixOf v * (antiSix c)ᴴ * (sixOf v)ᵀ = antiSix c - (2 * (v c : ℂ)) • sixOf v := by
  have h1 : sixOf v * (antiSix c)ᴴ = (2 * (v c : ℂ)) • 1 - antiSix c * (sixOf v)ᴴ :=
    eq_sub_of_add_eq (sixOf_clifford v c)
  have h2 : (sixOf v)ᴴ * sixOf v = 1 := mul_eq_one_comm.1 (sixOf_mul_conjTranspose hv)
  rw [transpose_sixOf, h1, Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc (antiSix c), h2, Matrix.mul_one, neg_sub]

/-- One more reflection. -/
theorem sixOf_step {v : Fin 6 → ℝ} (hv : v ⬝ᵥ v = 1) {R : Matrix (Fin 6) (Fin 6) ℝ} {G X : Matrix Two Two ℂ} {a : Fin 6}
    (h : G * X * Gᵀ = ∑ c, ((R c a : ℝ) : ℂ) • antiSix c) :
    sixOf v * (Gᵀ)ᴴ * Xᴴ * (sixOf v * (Gᵀ)ᴴ)ᵀ = ∑ c, (((reflMat v * R) c a : ℝ) : ℂ) • antiSix c := by
  have e : ((Gᵀ)ᴴ)ᵀ = Gᴴ := rfl
  calc sixOf v * (Gᵀ)ᴴ * Xᴴ * (sixOf v * (Gᵀ)ᴴ)ᵀ = sixOf v * (G * X * Gᵀ)ᴴ * (sixOf v)ᵀ := by
        rw [Matrix.transpose_mul, e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = ∑ c, ((R c a : ℝ) : ℂ) • (sixOf v * (antiSix c)ᴴ * (sixOf v)ᵀ) := by
        rw [h, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ c, ((R c a : ℝ) : ℂ) • (antiSix c - (2 * (v c : ℂ)) • ∑ d, (v d : ℂ) • antiSix d) :=
        Finset.sum_congr rfl fun c _ => by rw [sixOf_reflection hv, sixOf]
    _ = ∑ c, (((reflMat v * R) c a : ℝ) : ℂ) • antiSix c := sum_smul_reflection antiSix v R a

/-- The gate of the next step. -/
theorem sixOf_mul_mem {v : Fin 6 → ℝ} (hv : v ⬝ᵥ v = 1) (g : UGι Two) :
    sixOf v * ((g : Matrix Two Two ℂ)ᵀ)ᴴ ∈ Matrix.unitaryGroup Two ℂ :=
  mul_mem (sixOf_mem hv) (Rqc.conjTranspose_mem_unitaryGroup (Matrix.transpose_mem_unitaryGroup_iff.mpr g.2))

/-- The identity matrix has the coefficients of the identity map. -/
theorem sum_one_smul {m : ℕ} {ι : Type*} (B : Fin m → Matrix ι ι ℂ) (a : Fin m) :
    ∑ c, (((1 : Matrix (Fin m) (Fin m) ℝ) c a : ℝ) : ℂ) • B c = B a := by
  rw [Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq, Complex.ofReal_one, one_smul]
  · intro c _ hc
    rw [Matrix.one_apply_ne hc, Complex.ofReal_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem exists_gate_antiSix {R : Matrix (Fin 6) (Fin 6) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ g : UGι Two, ∀ a, (g : Matrix Two Two ℂ) * antiSix a * (g : Matrix Two Two ℂ)ᵀ =
      ∑ c, ((R c a : ℝ) : ℂ) • antiSix c := by
  refine rotation_induction
    (P := fun R => ∃ g : UGι Two, ∀ a, (g : Matrix Two Two ℂ) * antiSix a * (g : Matrix Two Two ℂ)ᵀ =
      ∑ c, ((R c a : ℝ) : ℂ) • antiSix c)
    (Q := fun R => ∃ g : UGι Two, ∀ a, (g : Matrix Two Two ℂ) * (antiSix a)ᴴ * (g : Matrix Two Two ℂ)ᵀ =
      ∑ c, ((R c a : ℝ) : ℂ) • antiSix c) ?_ ?_ ?_ hR hdet
  · refine ⟨1, fun a => ?_⟩
    rw [sum_one_smul, Matrix.UnitaryGroup.one_val, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · rintro R v hv ⟨g, hg⟩
    exact ⟨⟨sixOf v * ((g : Matrix Two Two ℂ)ᵀ)ᴴ, sixOf_mul_mem hv g⟩, fun a => sixOf_step hv (hg a)⟩
  · rintro R v hv ⟨g, hg⟩
    refine ⟨⟨sixOf v * ((g : Matrix Two Two ℂ)ᵀ)ᴴ, sixOf_mul_mem hv g⟩, fun a => ?_⟩
    have h := sixOf_step hv (hg a)
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h

/-- **Every rotation of `ℝ⁶` comes from a gate.** -/
theorem exists_gate {R : Matrix (Fin 6) (Fin 6) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ g : UGι Two, ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d := by
  obtain ⟨g, hg⟩ := exists_gate_antiSix hR hdet
  refine ⟨g, fun a b => ?_⟩
  rw [conj_bivec_of (C := fun c a => ((R c a : ℝ) : ℂ)) hg a b]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]

/-! ## Minors -/

/-- The matrix of `2 × 2` minors: the action of `M` on pairs of coordinates, where the pair `(a + 1, a + 2)` has the index
`a`. -/
def wedge (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => M (a + 1) (b + 1) * M (a + 2) (b + 2) - M (a + 1) (b + 2) * M (a + 2) (b + 1)

theorem wedge_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    wedge M a b = M (a + 1) (b + 1) * M (a + 2) (b + 2) - M (a + 1) (b + 2) * M (a + 2) (b + 1) := rfl

/-- The minors of a product of a `3 × 6` and a `6 × 3` matrix, as a sum over all pairs of the six indices. -/
theorem wedge_mul_submatrix (A : Matrix (Fin 3) (Fin 6) ℝ) (B : Matrix (Fin 6) (Fin 3) ℝ) (a b : Fin 3) :
    wedge (A * B) a b = ∑ c, ∑ d, (A (a + 1) c * A (a + 2) d - A (a + 1) d * A (a + 2) c) *
      (B c (b + 1) * B d (b + 2)) := by
  rw [wedge_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
    mul_comm (∑ d, A (a + 1) d * B d (b + 2)), Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem fin_three_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a
  decide

theorem wedge_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) : wedge (A * B) = wedge A * wedge B := by
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h02 : (0 : Fin 3) + 2 = 2 := by decide
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h12 : (1 : Fin 3) + 2 = 0 := by decide
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  have h22 : (2 : Fin 3) + 2 = 1 := by decide
  ext a b
  have e : (wedge A * wedge B) a b = ∑ c, wedge A a c * wedge B c b := rfl
  rw [e, Fin.sum_univ_three]
  simp only [wedge_apply, h01, h02, h11, h12, h21, h22, Matrix.mul_apply, Fin.sum_univ_three]
  rcases fin_three_cases a with rfl | rfl | rfl <;> rcases fin_three_cases b with rfl | rfl | rfl <;>
    simp only [h01, h02, h11, h12, h21, h22] <;> ring

/-! ## The corner of the conjugation -/

/-- The part on the first qubit of the conjugation by `g`: `g e_b gᴴ` has the component `adj3 g a b` along
`e_a = (σ_a ⊗ 1)/2`. -/
def adj3 (g : UGι Two) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (halfPauli a * (g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ).trace.re

theorem adj3_apply (g : UGι Two) (a b : Fin 3) :
    adj3 g a b = (halfPauli a * (g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ).trace.re := rfl

theorem continuous_adj3 (a b : Fin 3) : Continuous fun g : UGι Two => adj3 g a b :=
  Rqc.continuous_re_trace_gate (halfPauli a) (halfPauli b)

open scoped ComplexOrder in
theorem trace_mul_self_nonneg {Z : Matrix Two Two ℂ} (hZ : Z.IsHermitian) : 0 ≤ (Z * Z).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq] at h
  exact (Complex.nonneg_iff.mp h).1

theorem abs_adj3_le (g : UGι Two) (a b : Fin 3) : |adj3 g a b| ≤ 1 := by
  have hE := Rqc.Weingarten.isTracelessFamily_halfPauli
  obtain ⟨X, hX⟩ : ∃ X : Matrix Two Two ℂ, X = halfPauli a := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix Two Two ℂ,
    Y = (g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ := ⟨_, rfl⟩
  have hXh : X.IsHermitian := by
    rw [hX]
    exact hE.isHermitian a
  have hYh : Y.IsHermitian := by
    rw [hY]
    exact (hE.conj g).isHermitian b
  have hXX : (X * X).trace.re = 1 := by
    rw [hX, hE.trace_mul a a, ite_eq_left (rfl : a = a), Complex.one_re]
  have hYY : (Y * Y).trace.re = 1 := by
    have h := (hE.conj g).trace_mul b b
    rw [ite_eq_left (rfl : b = b)] at h
    rw [hY]
    exact (congrArg Complex.re h).trans Complex.one_re
  have hXY : (X * Y).trace.re = adj3 g a b := by
    rw [adj3_apply, hX, hY]
    simp only [Matrix.mul_assoc]
  have hYX : (Y * X).trace.re = adj3 g a b := by rw [Matrix.trace_mul_comm, hXY]
  have h1 := trace_mul_self_nonneg (hXh.add hYh)
  have h2 := trace_mul_self_nonneg (hXh.sub hYh)
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, Complex.add_re, hXX, hYY, hXY, hYX] at h1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, hXX, hYY, hXY, hYX] at h2
  rw [abs_le]
  constructor
  · linarith only [h1]
  · linarith only [h2]

/-- **The corner of the conjugation consists of the minors of the corner of the rotation.** -/
theorem adj3_eq_wedge {g : UGι Two} {R : Matrix (Fin 6) (Fin 6) ℝ}
    (h : ∀ a b, (g : Matrix Two Two ℂ) * bivec a b * (g : Matrix Two Two ℂ)ᴴ =
      ∑ c, ∑ d, ((R c a * R d b : ℝ) : ℂ) • bivec c d) : adj3 g = wedge (R.submatrix low low) := by
  ext a b
  obtain ⟨G, hG⟩ : ∃ G : Matrix Two Two ℂ, G = (g : Matrix Two Two ℂ) := ⟨_, rfl⟩
  have hr : wedge (R.submatrix low low) a b = R (low (a + 1)) (low (b + 1)) * R (low (a + 2)) (low (b + 2)) -
      R (low (a + 1)) (low (b + 2)) * R (low (a + 2)) (low (b + 1)) := rfl
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = -Complex.I / 2 := ⟨_, rfl⟩
  have hks : star k = Complex.I / 2 := by
    rw [hk]
    simp
  have hkk : star k * k = 1 / 4 := by
    rw [hks, hk]
    linear_combination (-1 / 4 : ℂ) * Complex.I_mul_I
  have hb : halfPauli b = k • bivec (low (b + 1)) (low (b + 2)) := by rw [hk, halfPauli_eq_bivec]
  have ha : halfPauli a = star k • (bivec (low (a + 1)) (low (a + 2)))ᴴ :=
    (Rqc.Weingarten.isTracelessFamily_halfPauli.isHermitian a).eq.symm.trans
      (by rw [halfPauli_eq_bivec, Matrix.conjTranspose_smul, hk])
  have h1 := h (low (b + 1)) (low (b + 2))
  rw [← hG] at h1
  have e : halfPauli a * G * halfPauli b * Gᴴ =
      (star k * k) • ((bivec (low (a + 1)) (low (a + 2)))ᴴ * (G * bivec (low (b + 1)) (low (b + 2)) * Gᴴ)) := by
    rw [ha, hb, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
  have t : ((bivec (low (a + 1)) (low (a + 2)))ᴴ *
      ∑ c, ∑ d, ((R c (low (b + 1)) * R d (low (b + 2)) : ℝ) : ℂ) • bivec c d).trace =
      4 * (((R (low (a + 1)) (low (b + 1)) * R (low (a + 2)) (low (b + 2)) : ℝ) : ℂ) -
        ((R (low (a + 2)) (low (b + 1)) * R (low (a + 1)) (low (b + 2)) : ℝ) : ℂ)) :=
    trace_bivec_mul_sum (table_low a) fun c d => ((R c (low (b + 1)) * R d (low (b + 2)) : ℝ) : ℂ)
  have e2 : ∀ x y : ℝ, (1 / 4 : ℂ) * (4 * ((x : ℂ) - (y : ℂ))) = ((x - y : ℝ) : ℂ) := by
    intro x y
    rw [Complex.ofReal_sub]
    ring
  rw [hr, adj3_apply, ← hG, e, h1, Matrix.trace_smul, t, smul_eq_mul, hkk, e2, Complex.ofReal_re]
  ring

theorem adj3_inv (g : UGι Two) : adj3 g⁻¹ = (adj3 g)ᵀ := by
  ext a b
  rw [Matrix.transpose_apply, adj3_apply, adj3_apply, Rqc.coe_inv_unitaryGroup, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc (halfPauli a * (g : Matrix Two Two ℂ)ᴴ), Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The components of `g e_b gᴴ`, if it is a combination of the three matrices. -/
theorem adj3_of_conj {g : UGι Two} {b : Fin 3} {x : Fin 3 → ℝ}
    (h : (g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ = ∑ c, (x c : ℂ) • halfPauli c) (a : Fin 3) :
    adj3 g a b = x a := by
  have e : halfPauli a * (g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ =
      halfPauli a * ((g : Matrix Two Two ℂ) * halfPauli b * (g : Matrix Two Two ℂ)ᴴ) := by
    simp only [Matrix.mul_assoc]
  have h1 : ∀ c, (halfPauli a * (x c : ℂ) • halfPauli c).trace = if a = c then (x c : ℂ) else 0 := by
    intro c
    rw [Matrix.mul_smul, Matrix.trace_smul, Rqc.Weingarten.isTracelessFamily_halfPauli.trace_mul a c, smul_eq_mul]
    by_cases hac : a = c
    · rw [ite_eq_left hac, ite_eq_left hac, mul_one]
    · rw [ite_eq_right hac, ite_eq_right hac, mul_zero]
  rw [adj3_apply, e, h, Matrix.mul_sum, Matrix.trace_sum]
  simp only [h1]
  rw [Fintype.sum_ite_eq, Complex.ofReal_re]

/-- Conjugation by a gate on the first qubit. -/
theorem conj_firstQubit {V : Rqc.UG 2} {X : Matrix (Fin 2) (Fin 2) ℂ} {x : Fin 3 → ℂ}
    {Y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (h : (V : Matrix (Fin 2) (Fin 2) ℂ) * X * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = ∑ c, x c • Y c) (k : ℂ) :
    (firstQubit V : Matrix Two Two ℂ) * (k • (X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * (firstQubit V : Matrix Two Two ℂ)ᴴ =
      ∑ c, x c • (k • (Y c ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have e : (firstQubit V : Matrix Two Two ℂ) = (V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [e, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, h]
  ext p q
  rw [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

theorem exists_conj_firstQubit (V : Rqc.UG 2) (b : Fin 3) : ∃ x : Fin 3 → ℝ,
    (firstQubit V : Matrix Two Two ℂ) * halfPauli b * (firstQubit V : Matrix Two Two ℂ)ᴴ = ∑ c, (x c : ℂ) • halfPauli c := by
  have hT := Rqc.Weingarten.isTracelessBasis_pauliMat
  have h := Rqc.Weingarten.conj_eq_sum_siteCoef V hT hT.toIsTracelessFamily b
  have h2 := conj_firstQubit h ((((√(Fintype.card (Fin 2) : ℝ))⁻¹ : ℝ) : ℂ))
  have e : ∀ c : Fin 3, ((((√(Fintype.card (Fin 2) : ℝ))⁻¹ : ℝ) : ℂ)) •
      (((((√2)⁻¹ : ℝ) : ℂ) • pauliMat c) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = halfPauli c :=
    fun c => Rqc.Weingarten.siteEmb_pauliMat c
  simp only [e] at h2
  exact ⟨_, h2⟩

theorem adj3_mul_firstQubit (V : Rqc.UG 2) (g : UGι Two) : adj3 (g * firstQubit V) = adj3 g * adj3 (firstQubit V) := by
  ext a b
  obtain ⟨x, hx⟩ := exists_conj_firstQubit V b
  have hc := adj3_of_conj hx
  have e : halfPauli a * ((g * firstQubit V : UGι Two) : Matrix Two Two ℂ) * halfPauli b *
      ((g * firstQubit V : UGι Two) : Matrix Two Two ℂ)ᴴ =
      ∑ c, (x c : ℂ) • (halfPauli a * (g : Matrix Two Two ℂ) * halfPauli c * (g : Matrix Two Two ℂ)ᴴ) := by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul]
    calc halfPauli a * ((g : Matrix Two Two ℂ) * (firstQubit V : Matrix Two Two ℂ)) * halfPauli b *
          ((firstQubit V : Matrix Two Two ℂ)ᴴ * (g : Matrix Two Two ℂ)ᴴ)
        = halfPauli a * (g : Matrix Two Two ℂ) *
            ((firstQubit V : Matrix Two Two ℂ) * halfPauli b * (firstQubit V : Matrix Two Two ℂ)ᴴ) *
            (g : Matrix Two Two ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hx, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [adj3_apply, e, Matrix.trace_sum, Complex.re_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hc c, adj3_apply, mul_comm]

/-- A gate on the first qubit alone acts on the three matrices by a rotation. -/
theorem adj3_firstQubit_mul (V : Rqc.UG 2) (g : UGι Two) : adj3 (firstQubit V * g) = adj3 (firstQubit V) * adj3 g := by
  have h1 : firstQubit V⁻¹ = (firstQubit V)⁻¹ := by
    apply Subtype.ext
    change ((V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((V : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  calc adj3 (firstQubit V * g) = (adj3 (g⁻¹ * firstQubit V⁻¹))ᵀ := by
        rw [h1, ← _root_.mul_inv_rev, adj3_inv, Matrix.transpose_transpose]
    _ = (adj3 g⁻¹ * adj3 (firstQubit V⁻¹))ᵀ := by rw [adj3_mul_firstQubit]
    _ = adj3 (firstQubit V) * adj3 g := by
        rw [Matrix.transpose_mul, h1, adj3_inv, adj3_inv, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-! ## Every rotation of `ℝ³` comes from a gate on one qubit -/

theorem pauliMat_conjTranspose (a : Fin 3) : (pauliMat a)ᴴ = pauliMat a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [Rqc.pauliMat]

theorem pauliMat_anticomm (a b : Fin 3) : pauliMat a * pauliMat b + pauliMat b * pauliMat a = if a = b then 2 else 0 := by
  have h : ∀ (a b : Fin 3) (i j : Fin 2), (pauliMat a * pauliMat b) i j =
      GaussianInt.toComplex (∑ m, gPauli a i m * gPauli b m j) := by
    intro a b i j
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, pauliMat_apply, pauliMat_apply]
  ext i j
  rw [Matrix.add_apply, h, h, ← map_add, table_pauli, toComplex_ite_two, two_matrix_apply]

/-- `σ(v) = ∑ v_c σ_c`. -/
def pauliOf (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ∑ c, (v c : ℂ) • pauliMat c

theorem conjTranspose_pauliOf (v : Fin 3 → ℝ) : (pauliOf v)ᴴ = pauliOf v := by
  rw [pauliOf, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauliMat_conjTranspose]

theorem pauliOf_clifford (v : Fin 3 → ℝ) (c : Fin 3) :
    pauliOf v * pauliMat c + pauliMat c * pauliOf v = (2 * (v c : ℂ)) • 1 := by
  rw [pauliOf, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  have h : ∀ d, (v d : ℂ) • pauliMat d * pauliMat c + pauliMat c * ((v d : ℂ) • pauliMat d) =
      if c = d then (2 * (v d : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
    intro d
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, pauliMat_anticomm]
    by_cases hcd : c = d
    · rw [ite_eq_left hcd.symm, ite_eq_left hcd, two_eq_smul_one, smul_smul, mul_comm (v d : ℂ) 2]
    · rw [ite_eq_right (Ne.symm hcd), ite_eq_right hcd, smul_zero]
  simp only [h]
  rw [Fintype.sum_ite_eq]

theorem pauliOf_mul_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : pauliOf v * pauliOf v = 1 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N = pauliOf v := ⟨_, rfl⟩
  have hN' : N = ∑ c, (v c : ℂ) • pauliMat c := hN
  have e1 : N * N = ∑ c, (v c : ℂ) • (N * pauliMat c) := by
    calc N * N = N * ∑ c, (v c : ℂ) • pauliMat c := by rw [← hN']
      _ = _ := by
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun c _ => Matrix.mul_smul _ _ _
  have e2 : N * N = ∑ c, (v c : ℂ) • (pauliMat c * N) := by
    calc N * N = (∑ c, (v c : ℂ) • pauliMat c) * N := by rw [← hN']
      _ = _ := by
          rw [Matrix.sum_mul]
          exact Finset.sum_congr rfl fun c _ => Matrix.smul_mul _ _ _
  have hvC : ∑ c, (v c : ℂ) * (2 * (v c : ℂ)) = 2 := by
    have h : ∑ c, v c * v c = 1 := hv
    have h' : ∑ c, (v c : ℂ) * (v c : ℂ) = 1 := by exact_mod_cast h
    calc ∑ c, (v c : ℂ) * (2 * (v c : ℂ)) = 2 * ∑ c, (v c : ℂ) * (v c : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = 2 := by rw [h', mul_one]
  have h3 : (2 : ℂ) • (N * N) = (2 : ℂ) • 1 := by
    calc (2 : ℂ) • (N * N) = ∑ c, (v c : ℂ) • (N * pauliMat c) + ∑ c, (v c : ℂ) • (pauliMat c * N) := by
          rw [← e1, ← e2, two_smul]
      _ = ∑ c, ((v c : ℂ) * (2 * (v c : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← smul_add, hN, pauliOf_clifford, smul_smul]
      _ = (2 : ℂ) • 1 := by rw [← Finset.sum_smul, hvC]
  rw [← hN]
  exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) h3

theorem pauliOf_mem {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : pauliOf v ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_pauliOf]
  exact pauliOf_mul_self hv

/-- Conjugation by `σ(v)` is minus the reflection in `v`. -/
theorem pauliOf_reflection {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (c : Fin 3) :
    pauliOf v * pauliMat c * pauliOf v = -(pauliMat c - (2 * (v c : ℂ)) • pauliOf v) := by
  have h1 : pauliOf v * pauliMat c = (2 * (v c : ℂ)) • 1 - pauliMat c * pauliOf v :=
    eq_sub_of_add_eq (pauliOf_clifford v c)
  rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc (pauliMat c), pauliOf_mul_self hv,
    Matrix.mul_one, neg_sub]

/-- One more reflection. -/
theorem pauliOf_step {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {R : Matrix (Fin 3) (Fin 3) ℝ} {G X : Matrix (Fin 2) (Fin 2) ℂ}
    {a : Fin 3} (h : G * X * Gᴴ = ∑ c, ((R c a : ℝ) : ℂ) • pauliMat c) :
    pauliOf v * G * X * (pauliOf v * G)ᴴ = -∑ c, (((reflMat v * R) c a : ℝ) : ℂ) • pauliMat c := by
  calc pauliOf v * G * X * (pauliOf v * G)ᴴ = pauliOf v * (G * X * Gᴴ) * pauliOf v := by
        rw [Matrix.conjTranspose_mul, conjTranspose_pauliOf]
        simp only [Matrix.mul_assoc]
    _ = ∑ c, ((R c a : ℝ) : ℂ) • (pauliOf v * pauliMat c * pauliOf v) := by
        rw [h, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = -∑ c, ((R c a : ℝ) : ℂ) • (pauliMat c - (2 * (v c : ℂ)) • ∑ d, (v d : ℂ) • pauliMat d) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pauliOf_reflection hv, smul_neg, pauliOf]
    _ = -∑ c, (((reflMat v * R) c a : ℝ) : ℂ) • pauliMat c := by rw [sum_smul_reflection pauliMat v R a]

theorem exists_gate_pauliMat {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ V : Rqc.UG 2, ∀ a, (V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat a * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ c, ((R c a : ℝ) : ℂ) • pauliMat c := by
  refine rotation_induction
    (P := fun R => ∃ V : Rqc.UG 2, ∀ a, (V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat a * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ c, ((R c a : ℝ) : ℂ) • pauliMat c)
    (Q := fun R => ∃ V : Rqc.UG 2, ∀ a,
      (V : Matrix (Fin 2) (Fin 2) ℂ) * (-pauliMat a) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        ∑ c, ((R c a : ℝ) : ℂ) • pauliMat c) ?_ ?_ ?_ hR hdet
  · refine ⟨1, fun a => ?_⟩
    rw [sum_one_smul, Matrix.UnitaryGroup.one_val, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · rintro R v hv ⟨V, hV⟩
    refine ⟨⟨pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ), mul_mem (pauliOf_mem hv) V.2⟩, fun a => ?_⟩
    have h := pauliOf_step hv (hV a)
    change pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ) * (-pauliMat a) *
      (pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
    rw [Matrix.mul_neg, Matrix.neg_mul, h, neg_neg]
  · rintro R v hv ⟨V, hV⟩
    refine ⟨⟨pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ), mul_mem (pauliOf_mem hv) V.2⟩, fun a => ?_⟩
    have h := pauliOf_step hv (hV a)
    change pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat a *
      (pauliOf v * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
    rw [Matrix.mul_neg, Matrix.neg_mul] at h
    exact neg_injective h

/-- **Every rotation of `ℝ³` comes from a gate on one qubit.** -/
theorem exists_firstQubit {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ V : Rqc.UG 2, adj3 (firstQubit V) = R := by
  obtain ⟨V, hV⟩ := exists_gate_pauliMat hR hdet
  refine ⟨V, ?_⟩
  ext a b
  exact adj3_of_conj (x := fun c => R c b) (conj_firstQubit (hV b) (1 / 2 : ℂ)) a

end StrongKDesign.MatchingStrongRelative

end
