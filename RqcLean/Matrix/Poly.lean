import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix polynomials in a real parameter

* `Rqc.addSmulPowCoeff X M n k`: the coefficient of `tᵏ` in `(X + t M)ⁿ`; `Rqc.add_smul_pow` (binomial-type expansion),
  `Rqc.trace_coef_one`, `Rqc.trace_coef_two`;
* `Rqc.IsPolyMat f N`: `t ↦ f t` is a matrix polynomial of degree `≤ N` (with closure properties `add`, `smul`,
  `mul`, `pow`, `trace_eq`, …);
* `Rqc.coeff_bound` (coefficients of a bounded polynomial) and the tail bounds `Rqc.poly_tail_le`,
  `Rqc.trace_re_tail_le`, `Rqc.trace_re_add_smul_pow_tail_le`.

Mathlib only.
-/

noncomputable section

namespace Rqc

section
open Finset Matrix

/-- **Coefficient bound for polynomials bounded on `[0, R]`.** -/
theorem coeff_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℂ) (R M : ℝ), 0 < R →
    (∀ s : ℝ, 0 ≤ s → s ≤ R → ‖∑ k ∈ range (n + 1), c k * (s : ℂ) ^ k‖ ≤ M) →
    ∀ k ≤ n, ‖c k‖ * R ^ k ≤ K * M := by
  set x : Fin (n + 1) → ℂ := fun j => ((j : ℝ) / (n + 1) : ℝ)
  set V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde x
  have hx : Function.Injective x := by
    intro i j hij
    simp only [x, Complex.ofReal_inj] at hij
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' this] at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]; exact det_vandermonde_ne_zero_iff.mpr hx
  refine ⟨∑ k, ∑ j, ‖V⁻¹ k j‖, sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro c R M hR hp k hk
  set b : Fin (n + 1) → ℂ := fun k => c k * (R : ℂ) ^ (k : ℕ)
  set h : Fin (n + 1) → ℂ := fun j => ∑ k ∈ range (n + 1), c k * ((R * ((j : ℝ) / (n + 1)) : ℝ) : ℂ) ^ k
  have hVb : V *ᵥ b = h := by
    ext j
    simp only [V, b, h, mulVec, dotProduct, vandermonde_apply, x]
    rw [← Fin.sum_univ_eq_sum_range (fun k => c k * ((R * ((j : ℝ) / (n + 1)) : ℝ) : ℂ) ^ k)]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hb : b = V⁻¹ *ᵥ h := by
    rw [← hVb, mulVec_mulVec, nonsing_inv_mul V hdet, one_mulVec]
  have hM : ∀ j, ‖h j‖ ≤ M := by
    intro j
    have hj : (j : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.lt_succ_iff.mp j.2 |>.trans (Nat.le_succ n)
    exact hp _ (by positivity) (by nlinarith [show (0 : ℝ) ≤ (j : ℝ) / (n + 1) by positivity])
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set kk : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hbk : ‖c k‖ * R ^ k = ‖b kk‖ := by
    simp only [b, kk, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [hbk, hb]
  calc ‖(V⁻¹ *ᵥ h) kk‖ = ‖∑ j, V⁻¹ kk j * h j‖ := rfl
    _ ≤ ∑ j, ‖V⁻¹ kk j‖ * ‖h j‖ := (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).le)
    _ ≤ ∑ j, ‖V⁻¹ kk j‖ * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _)
    _ = (∑ j, ‖V⁻¹ kk j‖) * M := (sum_mul _ _ _).symm
    _ ≤ (∑ k, ∑ j, ‖V⁻¹ k j‖) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0
        exact single_le_sum (f := fun k => ∑ j, ‖V⁻¹ k j‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
          (mem_univ kk)

end

section
open Finset Matrix Polynomial

/-! ## Coefficients of `(X + sM)ⁿ` -/

section Coef

variable {R : Type*} [Semiring R]

/-- The `sᵏ`-coefficient of `(X + sM)ⁿ` (sum of the words with `n - k` letters `X` and `k` letters `M`). -/
def addSmulPowCoeff (X M : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => Rqc.addSmulPowCoeff X M n 0 * X
  | n + 1, k + 1 => Rqc.addSmulPowCoeff X M n (k + 1) * X + Rqc.addSmulPowCoeff X M n k * M

variable (X M : R)

@[simp] lemma coef_zero_zero : Rqc.addSmulPowCoeff X M 0 0 = 1 := rfl
@[simp] lemma coef_zero_succ (k : ℕ) : Rqc.addSmulPowCoeff X M 0 (k + 1) = 0 := rfl
lemma coef_succ_zero (n : ℕ) : Rqc.addSmulPowCoeff X M (n + 1) 0 = Rqc.addSmulPowCoeff X M n 0 * X := rfl
lemma coef_succ_succ (n k : ℕ) :
    Rqc.addSmulPowCoeff X M (n + 1) (k + 1) = Rqc.addSmulPowCoeff X M n (k + 1) * X + Rqc.addSmulPowCoeff X M n k * M := rfl

/-- `coef n 0 = Xⁿ`. -/
@[simp] lemma coef_zero_right (n : ℕ) : Rqc.addSmulPowCoeff X M n 0 = X ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [coef_succ_zero, ih, pow_succ]

lemma coef_eq_zero_of_lt {n k : ℕ} (h : n < k) : Rqc.addSmulPowCoeff X M n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [coef_succ_succ, ih (by omega), ih (by omega), zero_mul, zero_mul, add_zero]

/-- Position of the last `M`: `coef n (k+1) = ∑_{j<n} coef j k * M * X^{n-1-j}`. -/
lemma coef_succ (n k : ℕ) :
    Rqc.addSmulPowCoeff X M n (k + 1) = ∑ j ∈ range n, Rqc.addSmulPowCoeff X M j k * M * X ^ (n - 1 - j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coef_succ_succ, ih, sum_mul, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mul_one]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n - j by omega]

end Coef

section Expansion

variable {R : Type*} [Semiring R] [Algebra ℂ R]

/-- **Expansion**: `(X + s • M)ⁿ = ∑_{k ≤ n} sᵏ • coef n k`. -/
theorem add_smul_pow (X M : R) (s : ℂ) (n : ℕ) :
    (X + s • M) ^ n = ∑ k ∈ range (n + 1), s ^ k • Rqc.addSmulPowCoeff X M n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ range (n + 2), s ^ k • (Rqc.addSmulPowCoeff X M n k * X) =
        ∑ k ∈ range (n + 1), s ^ k • (Rqc.addSmulPowCoeff X M n k * X) := by
      rw [sum_range_succ, coef_eq_zero_of_lt X M (by omega : n < n + 1), zero_mul, smul_zero,
        add_zero]
    rw [sum_range_succ'] at h1
    have h2 : ∀ k, (s ^ k • Rqc.addSmulPowCoeff X M n k) * (X + s • M) =
        s ^ k • (Rqc.addSmulPowCoeff X M n k * X) + s ^ (k + 1) • (Rqc.addSmulPowCoeff X M n k * M) := by
      intro k
      rw [smul_mul_assoc, mul_add, mul_smul_comm, smul_add, smul_smul, pow_succ]
    rw [pow_succ, ih, sum_mul, sum_range_succ' (fun k => s ^ k • Rqc.addSmulPowCoeff X M (n + 1) k)]
    simp only [h2, coef_succ_succ, coef_succ_zero, smul_add, sum_add_distrib]
    rw [← h1]
    abel

end Expansion

/-! ## Traces of the first two coefficients -/

section TraceCoef

variable {m : Type*} [Fintype m] [DecidableEq m] (X M : Matrix m m ℂ)

/-- **First coefficient**: `tr coef n 1 = n tr(Xⁿ⁻¹ M)`. -/
theorem trace_coef_one (n : ℕ) : trace (Rqc.addSmulPowCoeff X M n 1) = n * trace (X ^ (n - 1) * M) := by
  rw [coef_succ, trace_sum]
  have : ∀ j ∈ range n, trace (Rqc.addSmulPowCoeff X M j 0 * M * X ^ (n - 1 - j)) = trace (X ^ (n - 1) * M) := by
    intro j hj
    have hj := mem_range.mp hj
    rw [coef_zero_right, trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
      show n - 1 - j + j = n - 1 by omega]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

lemma sum_range_sum_range (g : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range n, ∑ b ∈ range j, g b = ∑ b ∈ range n, ((n - 1 - b : ℕ) : ℂ) * g b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun b => ((n + 1 - 1 - b : ℕ) : ℂ) * g b),
      Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.mp hb
    rw [show n - b = (n - 1 - b) + 1 by omega]
    push_cast; ring

/-- `tr(Xᵃ M Xᵇ M)` is symmetric in `a, b`. -/
lemma trace_XMXM_comm (a b : ℕ) :
    trace (X ^ a * M * X ^ b * M) = trace (X ^ b * M * X ^ a * M) := by
  rw [Matrix.mul_assoc (X ^ a * M), trace_mul_comm, ← Matrix.mul_assoc]

lemma trace_coef_two_aux (n : ℕ) :
    trace (Rqc.addSmulPowCoeff X M n 2) = ∑ j ∈ range n, ∑ b ∈ range j, trace (X ^ (n - 2 - b) * M * X ^ b * M) := by
  rw [coef_succ, trace_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [coef_succ, ← sum_range_reflect, sum_mul, sum_mul, trace_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_range.mp hb
  rw [coef_zero_right, show j - 1 - (j - 1 - b) = b by omega, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_add, show n - 1 - j + (j - 1 - b) = n - 2 - b by omega]

/-- **Second coefficient** (division-free form of `tr coef n 2 = (n/2) ∑_{a+b=n-2} tr(Xᵃ M Xᵇ M)`). -/
theorem trace_coef_two (n : ℕ) :
    2 * trace (Rqc.addSmulPowCoeff X M n 2) = n * ∑ a ∈ range (n - 1), trace (X ^ a * M * X ^ (n - 2 - a) * M) := by
  rw [trace_coef_two_aux, sum_range_sum_range]
  rcases n with _ | n
  · simp
  set T : ℕ → ℂ := fun a => trace (X ^ a * M * X ^ (n - 1 - a) * M) with hT
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  simp only [show n + 1 - 2 = n - 1 by omega]
  -- `A = ∑ (n-b) T(n-1-b)`; symmetry and reflection give `A = ∑ (b+1) T b`, `A = ∑ (n-b) T b`.
  have hsym : ∀ b ∈ range n, ((n - b : ℕ) : ℂ) * trace (X ^ (n - 1 - b) * M * X ^ b * M) =
      ((n - b : ℕ) : ℂ) * T b := by
    intro b hb
    have hb := mem_range.mp hb
    rw [hT, trace_XMXM_comm]
  have hrefl : ∑ b ∈ range n, ((n - b : ℕ) : ℂ) * trace (X ^ (n - 1 - b) * M * X ^ b * M) =
      ∑ b ∈ range n, ((b + 1 : ℕ) : ℂ) * T b := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.mp hb
    rw [hT, show n - (n - 1 - b) = b + 1 by omega, show n - 1 - (n - 1 - b) = b by omega]
  rw [two_mul]
  nth_rewrite 1 [sum_congr rfl hsym]
  rw [hrefl, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_range.mp hb
  rw [← add_mul, ← Nat.cast_add, show n - b + (b + 1) = n + 1 by omega]

end TraceCoef

/-! ## Polynomial matrix functions -/

section PolyMat

variable {m : Type*}

/-- `f` is a matrix polynomial of degree `≤ N` in the real parameter `s`. -/
def IsPolyMat (N : ℕ) (f : ℝ → Matrix m m ℂ) : Prop :=
  ∃ C : ℕ → Matrix m m ℂ, ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k

namespace IsPolyMat

variable {N N' : ℕ} {f g : ℝ → Matrix m m ℂ}

/-- The constant coefficient is `f 0`. -/
lemma coeff_zero_eq {C : ℕ → Matrix m m ℂ}
    (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k) : C 0 = f 0 := by
  rw [hf 0, sum_range_succ']
  simp

lemma const (N : ℕ) (A : Matrix m m ℂ) : IsPolyMat N (fun _ => A) :=
  ⟨fun k => if k = 0 then A else 0, fun s => by simp⟩

/-- `s ↦ s • A` (complex scalar). -/
lemma smul_id (A : Matrix m m ℂ) : IsPolyMat 1 (fun s => (s : ℂ) • A) :=
  ⟨fun k => if k = 1 then A else 0, fun s => by simp⟩

/-- `s ↦ s • A` (real scalar). -/
lemma smul_id_real (A : Matrix m m ℂ) : IsPolyMat 1 (fun s => s • A) := by
  have : (fun s : ℝ => s • A) = fun s : ℝ => (s : ℂ) • A := by
    funext s; ext i j; simp [Complex.real_smul]
  rw [this]; exact smul_id A

lemma add (hf : IsPolyMat N f) (hg : IsPolyMat N g) : IsPolyMat N (fun s => f s + g s) := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨fun k => C k + D k, fun s => by simp only [hC, hD, smul_add, sum_add_distrib]⟩

lemma smul (c : ℂ) (hf : IsPolyMat N f) : IsPolyMat N (fun s => c • f s) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨fun k => c • C k, fun s => by simp only [hC, smul_sum, smul_comm c]⟩

lemma neg (hf : IsPolyMat N f) : IsPolyMat N (fun s => -f s) := by
  simpa only [neg_one_smul] using hf.smul (-1)

lemma sub (hf : IsPolyMat N f) (hg : IsPolyMat N g) : IsPolyMat N (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} (t : Finset ι) {F : ι → ℝ → Matrix m m ℂ} (h : ∀ i ∈ t, IsPolyMat N (F i)) :
    IsPolyMat N (fun s => ∑ i ∈ t, F i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const N (0 : Matrix m m ℂ)
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i t)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Image under a `ℂ`-linear map. -/
lemma map {m' : Type*} (L : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) (hf : IsPolyMat N f) :
    IsPolyMat N (fun s => L (f s)) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨fun k => L (C k), fun s => by simp only [hC, map_sum, map_smul]⟩

variable [Fintype m]

/-- Trace of a poly-matrix with given coefficients. -/
lemma trace_eq {C : ℕ → Matrix m m ℂ} (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k)
    (s : ℝ) : trace (f s) = ∑ k ∈ range (N + 1), trace (C k) * (s : ℂ) ^ k := by
  rw [hf, trace_sum]
  simp only [trace_smul, smul_eq_mul, mul_comm]

lemma trace_re_eq {C : ℕ → Matrix m m ℂ}
    (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k) (s : ℝ) :
    (trace (f s)).re = ∑ k ∈ range (N + 1), (trace (C k)).re * s ^ k := by
  rw [trace_eq hf, Complex.re_sum]
  exact sum_congr rfl fun k _ => by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- **Trace**: a scalar polynomial, in the form used by `coeff_bound`. -/
lemma exists_trace_eq (hf : IsPolyMat N f) :
    ∃ c : ℕ → ℂ, ∀ s : ℝ, trace (f s) = ∑ k ∈ range (N + 1), c k * (s : ℂ) ^ k := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨fun k => trace (C k), trace_eq hC⟩

lemma exists_trace_re_eq (hf : IsPolyMat N f) :
    ∃ c : ℕ → ℝ, ∀ s : ℝ, (trace (f s)).re = ∑ k ∈ range (N + 1), c k * s ^ k := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨fun k => (trace (C k)).re, trace_re_eq hC⟩

variable [DecidableEq m]

lemma mul_smul_one_pow (A : Matrix m m ℂ) (c : ℂ) (k : ℕ) :
    A * (c • (1 : Matrix m m ℂ)) ^ k = c ^ k • A := by
  rw [smul_pow, one_pow, mul_smul_comm, mul_one]

/-- Equivalent form through `Polynomial (Matrix m m ℂ)` evaluated at the central element `s • 1`. -/
lemma iff_poly : IsPolyMat N f ↔ ∃ p : (Matrix m m ℂ)[X], p.natDegree ≤ N ∧
    ∀ s : ℝ, f s = p.eval ((s : ℂ) • (1 : Matrix m m ℂ)) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨∑ k ∈ range (N + 1), monomial k (C k), ?_, fun s => ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
    · rw [hC, eval_finsetSum]
      exact sum_congr rfl fun k _ => by rw [eval_monomial, mul_smul_one_pow]
  · rintro ⟨p, hp, hf⟩
    refine ⟨p.coeff, fun s => ?_⟩
    rw [hf, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    exact sum_congr rfl fun k _ => mul_smul_one_pow _ _ _

lemma mono (h : N ≤ N') (hf : IsPolyMat N f) : IsPolyMat N' f := by
  obtain ⟨p, hp, hf⟩ := iff_poly.mp hf
  exact iff_poly.mpr ⟨p, hp.trans h, hf⟩

/-- **Products** (degrees add). -/
lemma mul (hf : IsPolyMat N f) (hg : IsPolyMat N' g) : IsPolyMat (N + N') (fun s => f s * g s) := by
  obtain ⟨p, hp, hf⟩ := iff_poly.mp hf
  obtain ⟨q, hq, hg⟩ := iff_poly.mp hg
  refine iff_poly.mpr ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq), fun s => ?_⟩
  rw [hf, hg]
  exact (eval₂_mul_noncomm _ _ fun k => (Commute.one_right _).smul_right _).symm

lemma const_mul (A : Matrix m m ℂ) (hf : IsPolyMat N f) : IsPolyMat N (fun s => A * f s) := by
  simpa only [zero_add] using (const 0 A).mul hf

lemma mul_const (A : Matrix m m ℂ) (hf : IsPolyMat N f) : IsPolyMat N (fun s => f s * A) :=
  (hf.mul (const 0 A) :)

/-- **Powers**: degree `n N`. -/
lemma pow (hf : IsPolyMat N f) (n : ℕ) : IsPolyMat (n * N) (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using const 0 (1 : Matrix m m ℂ)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using ih.mul hf

end IsPolyMat

/-- `s ↦ (X + sM)ⁿ` is a poly-matrix of degree `n` with coefficients `coef X M n`. -/
lemma isPolyMat_add_smul_pow [Fintype m] [DecidableEq m] (X M : Matrix m m ℂ) (n : ℕ) :
    IsPolyMat n (fun s => (X + (s : ℂ) • M) ^ n) :=
  ⟨Rqc.addSmulPowCoeff X M n, fun s => add_smul_pow X M s n⟩

end PolyMat

/-! ## Tails (application of `coeff_bound`) -/

section Tail

/-- **Tail bound.** If `|∑_{k≤N} c_k sᵏ| ≤ M` on `[0, R]` with `R ≥ 1`, then the remainder at `s = 1` after the
first `j ≤ N + 1` coefficients is `≤ K M R⁻ʲ`, with `K` depending on `N` only. -/
theorem poly_tail_le (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℂ) (R M : ℝ), 1 ≤ R →
    (∀ s : ℝ, 0 ≤ s → s ≤ R → ‖∑ k ∈ range (N + 1), c k * (s : ℂ) ^ k‖ ≤ M) →
    ∀ j ≤ N + 1, ‖∑ k ∈ range (N + 1), c k - ∑ k ∈ range j, c k‖ ≤ K * M / R ^ j := by
  obtain ⟨K, hK, hb⟩ := coeff_bound N
  refine ⟨(N + 1) * K, by positivity, fun c R M hR hp j hj => ?_⟩
  have hR0 : 0 < R := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hp 0 le_rfl hR0.le)
  have hck : ∀ k ∈ Ico j (N + 1), ‖c k‖ ≤ K * M / R ^ j := by
    intro k hk
    obtain ⟨hjk, hkN⟩ := mem_Ico.mp hk
    rw [le_div_iff₀ (by positivity)]
    calc ‖c k‖ * R ^ j ≤ ‖c k‖ * R ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hjk) (norm_nonneg _)
      _ ≤ K * M := hb c R M hR0 hp k (by omega)
  have hcard : ((N + 1 - j : ℕ) : ℝ) ≤ N + 1 := by
    have : N + 1 - j ≤ N + 1 := Nat.sub_le _ _
    exact_mod_cast this
  rw [← sum_Ico_eq_sub _ hj]
  calc ‖∑ k ∈ Ico j (N + 1), c k‖ ≤ ∑ k ∈ Ico j (N + 1), ‖c k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Ico j (N + 1), K * M / R ^ j := sum_le_sum hck
    _ = ((N + 1 - j : ℕ) : ℝ) * (K * M / R ^ j) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (N + 1) * (K * M / R ^ j) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (N + 1) * K * M / R ^ j := by ring

/-- The constant of `poly_tail_le` (depends on `N` only). -/
def polyTailConst (N : ℕ) : ℝ := (poly_tail_le N).choose

lemma polyTailConst_nonneg (N : ℕ) : 0 ≤ polyTailConst N := (poly_tail_le N).choose_spec.1

/-- `poly_tail_le` with the explicit constant `polyTailConst N`. -/
theorem poly_tail_le' {N : ℕ} (c : ℕ → ℂ) {R M : ℝ} (hR : 1 ≤ R)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ R → ‖∑ k ∈ range (N + 1), c k * (s : ℂ) ^ k‖ ≤ M) {j : ℕ}
    (hj : j ≤ N + 1) :
    ‖∑ k ∈ range (N + 1), c k - ∑ k ∈ range j, c k‖ ≤ polyTailConst N * M / R ^ j :=
  (poly_tail_le N).choose_spec.2 c R M hR hp j hj

/-- Real-coefficient form of `poly_tail_le'`. -/
theorem poly_tail_le_real {N : ℕ} (c : ℕ → ℝ) {R M : ℝ} (hR : 1 ≤ R)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ R → |∑ k ∈ range (N + 1), c k * s ^ k| ≤ M) {j : ℕ}
    (hj : j ≤ N + 1) :
    |∑ k ∈ range (N + 1), c k - ∑ k ∈ range j, c k| ≤ polyTailConst N * M / R ^ j := by
  have h := poly_tail_le' (fun k => (c k : ℂ)) hR (fun s hs hsR => by
    have e : (∑ k ∈ range (N + 1), (c k : ℂ) * (s : ℂ) ^ k) =
        ((∑ k ∈ range (N + 1), c k * s ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hp s hs hsR) hj
  have e : (∑ k ∈ range (N + 1), (c k : ℂ) - ∑ k ∈ range j, (c k : ℂ)) =
      ((∑ k ∈ range (N + 1), c k - ∑ k ∈ range j, c k : ℝ) : ℂ) := by push_cast; rfl
  rwa [e, Complex.norm_real, Real.norm_eq_abs] at h

/-- The constant of `coeff_bound` (depends on `N` only). -/
def polyCoeffConst (N : ℕ) : ℝ := (coeff_bound N).choose

lemma polyCoeffConst_nonneg (N : ℕ) : 0 ≤ polyCoeffConst N := (coeff_bound N).choose_spec.1

variable {m : Type*} [Fintype m]

/-- **Single coefficient of a trace.** `|Re tr f| ≤ M` on `[0,R]` ⇒ `|Re tr C_k| Rᵏ ≤ K_N M`. -/
theorem trace_re_coeff_le {N : ℕ} {f : ℝ → Matrix m m ℂ} {C : ℕ → Matrix m m ℂ}
    (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k) {R M : ℝ} (hR : 0 < R)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ R → |(trace (f s)).re| ≤ M) {k : ℕ} (hk : k ≤ N) :
    |(trace (C k)).re| * R ^ k ≤ polyCoeffConst N * M := by
  have h := (coeff_bound N).choose_spec.2 (fun k => ((trace (C k)).re : ℂ)) R M hR (fun s hs hsR => by
    have e : (∑ k ∈ range (N + 1), ((trace (C k)).re : ℂ) * (s : ℂ) ^ k) =
        ((trace (f s)).re : ℂ) := by rw [Rqc.IsPolyMat.trace_re_eq hf]; push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hb s hs hsR) k hk
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-- **Tail of a trace polynomial** (real part). -/
theorem trace_re_tail_le {N : ℕ} {f : ℝ → Matrix m m ℂ} {C : ℕ → Matrix m m ℂ}
    (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k) {R M : ℝ} (hR : 1 ≤ R)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ R → |(trace (f s)).re| ≤ M) {j : ℕ} (hj : j ≤ N + 1) :
    |(trace (f 1)).re - ∑ k ∈ range j, (trace (C k)).re| ≤ polyTailConst N * M / R ^ j := by
  have h := poly_tail_le_real (fun k => (trace (C k)).re) hR
    (fun s hs hsR => by rw [← Rqc.IsPolyMat.trace_re_eq hf]; exact hb s hs hsR) hj
  rwa [Rqc.IsPolyMat.trace_re_eq hf, sum_congr rfl fun k _ => by rw [one_pow, mul_one]]

/-- **Tail of a trace polynomial** (complex trace). -/
theorem trace_tail_le {N : ℕ} {f : ℝ → Matrix m m ℂ} {C : ℕ → Matrix m m ℂ}
    (hf : ∀ s : ℝ, f s = ∑ k ∈ range (N + 1), (s : ℂ) ^ k • C k) {R M : ℝ} (hR : 1 ≤ R)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ R → ‖trace (f s)‖ ≤ M) {j : ℕ} (hj : j ≤ N + 1) :
    ‖trace (f 1) - ∑ k ∈ range j, trace (C k)‖ ≤ polyTailConst N * M / R ^ j := by
  have h := poly_tail_le' (fun k => trace (C k)) hR
    (fun s hs hsR => by rw [← Rqc.IsPolyMat.trace_eq hf]; exact hb s hs hsR) hj
  rwa [Rqc.IsPolyMat.trace_eq hf, sum_congr rfl fun k _ => by rw [Complex.ofReal_one, one_pow, mul_one]]

/-- **First-order remainder of a poly-matrix trace**: `|Re tr f(1) − Re tr f(0)| ≤ K_N M / R`. -/
theorem IsPolyMat.trace_re_sub_le {N : ℕ} {f : ℝ → Matrix m m ℂ} (hf : IsPolyMat N f) {R M : ℝ}
    (hR : 1 ≤ R) (hb : ∀ s : ℝ, 0 ≤ s → s ≤ R → |(trace (f s)).re| ≤ M) :
    |(trace (f 1)).re - (trace (f 0)).re| ≤ polyTailConst N * M / R := by
  obtain ⟨C, hC⟩ := hf
  have h := trace_re_tail_le hC hR hb (j := 1) (by omega)
  rwa [sum_range_one, Rqc.IsPolyMat.coeff_zero_eq hC, pow_one] at h

/-- **Tail for `(X + sM)ⁿ`**, every `j`: if `|Re tr (X + sM)ⁿ| ≤ B` on `[0, R]`, `R ≥ 1`, then
`|Re tr (X + M)ⁿ − ∑_{k<j} Re tr coef n k| ≤ K_n B R⁻ʲ`. -/
theorem trace_re_add_smul_pow_tail_le [DecidableEq m] (X M : Matrix m m ℂ) (n : ℕ) {R B : ℝ} (hR : 1 ≤ R)
    (hb : ∀ s : ℝ, 0 ≤ s → s ≤ R → |(trace ((X + (s : ℂ) • M) ^ n)).re| ≤ B) (j : ℕ) :
    |(trace ((X + M) ^ n)).re - ∑ k ∈ range j, (trace (Rqc.addSmulPowCoeff X M n k)).re| ≤
      polyTailConst n * B / R ^ j := by
  have hf : ∀ s : ℝ, (fun s : ℝ => (X + (s : ℂ) • M) ^ n) s =
      ∑ k ∈ range (n + 1), (s : ℂ) ^ k • Rqc.addSmulPowCoeff X M n k := fun s => add_smul_pow X M s n
  have h1 : (X + ((1 : ℝ) : ℂ) • M) ^ n = (X + M) ^ n := by simp
  rcases le_or_gt j (n + 1) with hj | hj
  · have h := trace_re_tail_le hf hR hb hj
    rwa [h1] at h
  · have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 le_rfl (by linarith))
    have hzero : ∑ k ∈ range j, (trace (Rqc.addSmulPowCoeff X M n k)).re =
        ∑ k ∈ range (n + 1), (trace (Rqc.addSmulPowCoeff X M n k)).re := by
      rw [← sum_range_add_sum_Ico _ hj.le, add_eq_left]
      exact sum_eq_zero fun k hk => by
        rw [coef_eq_zero_of_lt X M (mem_Ico.mp hk).1, trace_zero, Complex.zero_re]
    have he := Rqc.IsPolyMat.trace_re_eq hf 1
    rw [h1] at he
    rw [hzero, he, sum_congr rfl fun k _ => by rw [one_pow, mul_one], sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (polyTailConst_nonneg n) hB) (by positivity)

end Tail

end

end Rqc

end
