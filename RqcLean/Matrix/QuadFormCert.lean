import Mathlib

/-!
# Integer certificates for the positivity of a quadratic form

Let `M` be a symmetric integer matrix. If `E = S M - D C Cᵀ` is diagonally dominant for some integers `S > 0`, `D ≥ 0`
and some integer matrix `C`, then `M` is positive semidefinite. This file contains a checker for this condition that is
written with recursions on lists, so that the kernel can evaluate it, and the proof that it is sound.

A certificate is a list of rows `(i, r)`, where `i : ι` is the name of a row of `M : ι → ι → ℤ` and `r` is the
corresponding row of `C`. Rows of different length are compared as if the shorter one ended in zeros, so a triangular
matrix `C` can be given without its zeros.

## Main results

* `QuadCert.check M S D C`: the test that `∑ T, |E R T| ≤ 2 E R R` for every row `R` of the certificate `C`;
* `QuadCert.sum_nonneg_of_check`: the quadratic form of `M` is nonnegative on the rows named in the certificate;
* `QuadCert.bilin_nonneg_of_check`: a bilinear form `Φ` with `Φ (v i) (v j) = M i j` satisfies `0 ≤ Φ w w` for all `w`
  in the span of the vectors `v i`.
-/

namespace Rqc.QuadCert

/-- The sum of the products of the entries of two lists. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

variable {ι : Type*}

/-- The entry of `S M - D C Cᵀ` for two rows of the certificate. -/
def err (M : ι → ι → ℤ) (S D : ℤ) (R T : ι × List ℤ) : ℤ := S * M R.1 T.1 - D * dot R.2 T.2

/-- The sum of the absolute values of the entries `err M S D R T` over the rows `T` in a list. -/
def absRow (M : ι → ι → ℤ) (S D : ℤ) (R : ι × List ℤ) : List (ι × List ℤ) → ℕ
  | [] => 0
  | T :: l => (err M S D R T).natAbs + absRow M S D R l

/-- The certificate `C` proves that the matrix `M` is positive semidefinite: `S M - D C Cᵀ` is diagonally dominant. -/
def check (M : ι → ι → ℤ) (S D : ℤ) (C : List (ι × List ℤ)) : Bool :=
  C.all fun R => decide ((absRow M S D R C : ℤ) ≤ 2 * err M S D R R)

theorem dot_eq_sum (l m : List ℤ) (K : ℕ) (h : l.length ≤ K) :
    dot l m = ∑ k ∈ Finset.range K, l.getD k 0 * m.getD k 0 := by
  induction l generalizing m K with
  | nil => simp [dot]
  | cons a l ih =>
    cases m with
    | nil => simp [dot]
    | cons b m =>
      obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at h; omega⟩
      rw [Finset.sum_range_succ', dot, ih m K (by simpa using h)]
      simp [add_comm]

theorem absRow_eq_sum (M : ι → ι → ℤ) (S D : ℤ) (R : ι × List ℤ) (C : List (ι × List ℤ)) :
    (absRow M S D R C : ℝ) = ∑ j : Fin C.length, |(err M S D R C[j] : ℝ)| := by
  induction C with
  | nil => simp [absRow]
  | cons T l ih =>
    rw [absRow, Nat.cast_add, ih]
    simp [Fin.sum_univ_succ, Nat.cast_natAbs]

/-- A diagonally dominant symmetric matrix is positive semidefinite. -/
theorem sum_nonneg_of_dominant {m : ℕ} {E : Fin m → Fin m → ℝ} (hE : ∀ i j, E i j = E j i)
    (h : ∀ i, ∑ j, |E i j| ≤ 2 * E i i) (x : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * E i j := by
  have h1 : ∑ i, ∑ j, |E i j| * x i ^ 2 ≤ ∑ i, 2 * E i i * x i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have h2 : ∑ i, ∑ j, |E i j| * x j ^ 2 = ∑ i, ∑ j, |E i j| * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hE]
  have h3 : ∑ i, 2 * E i i * x i ^ 2 - ∑ i, ∑ j, (|E i j| * x i ^ 2 + |E i j| * x j ^ 2) / 2
      ≤ ∑ i, ∑ j, x i * x j * E i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : 2 * E i i * x i ^ 2 = ∑ j, if j = i then 2 * E i i * x i ^ 2 else 0 := by simp
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · subst hj
      nlinarith only [mul_nonneg (sub_nonneg.2 (le_abs_self (E j j))) (sq_nonneg (x j))]
    · rcases abs_cases (E i j) with ⟨ha, h0⟩ | ⟨ha, h0⟩
      · rw [ha]
        nlinarith only [mul_nonneg h0 (sq_nonneg (x i + x j))]
      · rw [ha]
        nlinarith only [mul_nonneg (neg_nonneg.2 h0.le) (sq_nonneg (x i - x j))]
  have h4 : ∑ i, ∑ j, (|E i j| * x i ^ 2 + |E i j| * x j ^ 2) / 2 = ∑ i, ∑ j, |E i j| * x i ^ 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h2]
    ring
  rw [h4] at h3
  linarith

/-- The form `∑ i j, x i x j dot (r i) (r j)` is a sum of squares. -/
theorem sum_dot_nonneg {m : ℕ} (r : Fin m → List ℤ) (x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (dot (r i) (r j) : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, (r i).length ≤ K :=
    ⟨Finset.univ.sup fun i => (r i).length, fun i => Finset.le_sup (f := fun i => (r i).length) (Finset.mem_univ i)⟩
  have h : ∑ i, ∑ j, x i * x j * (dot (r i) (r j) : ℝ)
      = ∑ k ∈ Finset.range K, (∑ i, x i * ((r i).getD k 0 : ℝ)) ^ 2 := by
    have e : ∀ i j, x i * x j * (dot (r i) (r j) : ℝ)
        = ∑ k ∈ Finset.range K, (x i * ((r i).getD k 0 : ℝ)) * (x j * ((r j).getD k 0 : ℝ)) := by
      intro i j
      rw [dot_eq_sum _ _ K (hK i), Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    simp only [e, sq, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- If the checker accepts the certificate, the quadratic form of `M` is nonnegative. -/
theorem sum_nonneg_of_check {M : ι → ι → ℤ} {S D : ℤ} {C : List (ι × List ℤ)} (hS : 0 < S) (hD : 0 ≤ D)
    (h : check M S D C = true)
    (hM : ∀ i j : Fin C.length, M C[i].1 C[j].1 = M C[j].1 C[i].1) (x : Fin C.length → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (M C[i].1 C[j].1 : ℝ) := by
  have hdot : ∀ l m : List ℤ, dot l m = dot m l := by
    intro l
    induction l with
    | nil => intro m; cases m <;> rfl
    | cons a l ih => intro m; cases m with
      | nil => rfl
      | cons b m => rw [dot, dot, ih, mul_comm]
  have h1 := sum_nonneg_of_dominant (E := fun i j => (err M S D C[i] C[j] : ℝ))
    (fun i j => by simp only [err]; rw [hM i j, hdot]) (fun i => by
      rw [← absRow_eq_sum]
      have h2 := List.all_eq_true.1 h C[i] (List.getElem_mem _)
      rw [decide_eq_true_eq] at h2
      exact_mod_cast h2) x
  have h2 := sum_dot_nonneg (fun i : Fin C.length => C[i].2) x
  have h3 : ∑ i, ∑ j, x i * x j * (err M S D C[i] C[j] : ℝ) = S * ∑ i, ∑ j, x i * x j * (M C[i].1 C[j].1 : ℝ)
      - D * ∑ i, ∑ j, x i * x j * (dot C[i].2 C[j].2 : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [err]; push_cast; ring
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  have h4 := mul_nonneg hD' h2
  exact nonneg_of_mul_nonneg_right (by linarith) hS'

/-- If a certificate for the Gram matrix `M i j = Φ (v i) (v j)` of a symmetric bilinear form is accepted, then `Φ` is
nonnegative on the span of the vectors `v i`. -/
theorem bilin_nonneg_of_check {W : Type*} [AddCommGroup W] [Module ℝ W] (Φ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hΦ : ∀ x y, Φ x y = Φ y x) (v : ι → W) {M : ι → ι → ℤ} {S D : ℤ} {C : List (ι × List ℤ)} (hS : 0 < S)
    (hD : 0 ≤ D) (h : check M S D C = true) (hM : ∀ R ∈ C, ∀ T ∈ C, Φ (v R.1) (v T.1) = M R.1 T.1) {w : W}
    (hw : w ∈ Submodule.span ℝ {x | ∃ R ∈ C, x = v R.1}) : 0 ≤ Φ w w := by
  have hr : {x | ∃ R ∈ C, x = v R.1} = Set.range fun i : Fin C.length => v C[i].1 := by
    ext x
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨C[i], List.getElem_mem _, rfl⟩
  rw [hr, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨x, rfl⟩ := hw
  have hm : ∀ i : Fin C.length, C[i] ∈ C := fun i => List.getElem_mem _
  have h1 := sum_nonneg_of_check hS hD h (fun i j => by
    have := hM _ (hm i) _ (hm j)
    rw [hΦ, hM _ (hm j) _ (hm i)] at this
    exact_mod_cast this.symm) x
  refine h1.trans_eq ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM _ (hm _) _ (hm _)]
  ring

end Rqc.QuadCert
