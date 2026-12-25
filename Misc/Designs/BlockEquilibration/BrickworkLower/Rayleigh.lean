import Mathlib

/-!
# A Bessel-type lower bound for alternating products of projections

For a weight `ω ≥ 0` on a finite type, `wInner ω f g = ∑ ω f g` and `WAdj ω A` says that `A` is self-adjoint for it.

* `wInner_alt_nonneg`: if `A`, `B` are self-adjoint and idempotent, then `⟨f, A (B A)^P f⟩ ≥ 0`.
* `wAdj_alt`: `A (B A)^P` is self-adjoint if `A` and `B` are.
* `wInner_bessel`: if `K` is self-adjoint with `⟨f, K f⟩ ≥ 0` for all `f`, and `e i` (`i ∈ s`) are orthogonal
  eigenfunctions with eigenvalues `lam i`, then `∑ lam i ⟨f, e i⟩² / ⟨e i, e i⟩ ≤ ⟨f, K f⟩`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {X : Type*} [Fintype X]

/-- `∑ ω f g`. -/
def wInner (ω f g : X → ℝ) : ℝ := ∑ x, ω x * f x * g x

/-- `A` is self-adjoint for `wInner ω`. -/
def WAdj (ω : X → ℝ) (A : Matrix X X ℝ) : Prop := ∀ x y, ω x * A x y = ω y * A y x

theorem wInner_comm (ω f g : X → ℝ) : wInner ω f g = wInner ω g f :=
  Finset.sum_congr rfl fun x _ => by ring

theorem wInner_add_right (ω f g h : X → ℝ) : wInner ω f (g + h) = wInner ω f g + wInner ω f h := by
  simp only [wInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem wInner_smul_right (ω f g : X → ℝ) (c : ℝ) : wInner ω f (c • g) = c * wInner ω f g := by
  simp only [wInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem wInner_sum_right {ι : Type*} (ω f : X → ℝ) (s : Finset ι) (g : ι → X → ℝ) :
    wInner ω f (∑ i ∈ s, g i) = ∑ i ∈ s, wInner ω f (g i) := by
  simp only [wInner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem wInner_mulVec {ω : X → ℝ} {A : Matrix X X ℝ} (hA : WAdj ω A) (f g : X → ℝ) :
    wInner ω (A.mulVec f) g = wInner ω f (A.mulVec g) := by
  simp only [wInner, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  linear_combination (f y * g x) * hA x y

theorem wInner_self_nonneg {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (f : X → ℝ) : 0 ≤ wInner ω f f :=
  Finset.sum_nonneg fun x _ => by
    rw [mul_assoc]; exact mul_nonneg (hω x) (mul_self_nonneg _)

/-- Eigenfunctions of a self-adjoint matrix with different eigenvalues are orthogonal. -/
theorem wInner_eq_zero_of_eigen {ω : X → ℝ} {A : Matrix X X ℝ} (hA : WAdj ω A) {f g : X → ℝ} {a b : ℝ}
    (hf : A.mulVec f = a • f) (hg : A.mulVec g = b • g) (hab : a ≠ b) : wInner ω f g = 0 := by
  have h := wInner_mulVec hA f g
  rw [hf, hg, wInner_smul_right, wInner_comm, wInner_smul_right, wInner_comm ω g f] at h
  have h2 : (a - b) * wInner ω f g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hab)

variable [DecidableEq X]

theorem wAdj_sandwich {ω : X → ℝ} {A C : Matrix X X ℝ} (hA : WAdj ω A) (hC : WAdj ω C) :
    WAdj ω (A * C * A) := by
  have key : ∀ B : Matrix X X ℝ, WAdj ω B ↔ Matrix.diagonal ω * B = B.transpose * Matrix.diagonal ω := by
    intro B
    constructor
    · intro h
      ext x y
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h x y, mul_comm]
    · intro h x y
      have := congrFun (congrFun h x) y
      simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] using this
  rw [key] at hA hC ⊢
  calc Matrix.diagonal ω * (A * C * A) = (Matrix.diagonal ω * A) * C * A := by simp only [mul_assoc]
    _ = A.transpose * (Matrix.diagonal ω * C) * A := by rw [hA]; simp only [mul_assoc]
    _ = A.transpose * C.transpose * (Matrix.diagonal ω * A) := by rw [hC]; simp only [mul_assoc]
    _ = (A * C * A).transpose * Matrix.diagonal ω := by
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [mul_assoc]

private theorem alt_succ (A B : Matrix X X ℝ) (P : ℕ) :
    A * (B * A) ^ (P + 1) = A * (B * (A * B) ^ P) * A := by
  rw [pow_succ, ← mul_pow_mul]; simp only [mul_assoc]

theorem wAdj_alt {ω : X → ℝ} (P : ℕ) :
    ∀ {A B : Matrix X X ℝ}, WAdj ω A → WAdj ω B → WAdj ω (A * (B * A) ^ P) := by
  induction P with
  | zero => intro A B hA _; simpa using hA
  | succ P ih => intro A B hA hB; rw [alt_succ]; exact wAdj_sandwich hA (ih hB hA)

theorem wInner_alt_nonneg {ω : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (P : ℕ) :
    ∀ {A B : Matrix X X ℝ}, WAdj ω A → WAdj ω B → A * A = A → B * B = B → ∀ f : X → ℝ,
      0 ≤ wInner ω f ((A * (B * A) ^ P).mulVec f) := by
  induction P with
  | zero =>
    intro A B hA _ hAA _ f
    rw [pow_zero, mul_one, ← hAA, ← Matrix.mulVec_mulVec, ← wInner_mulVec hA]
    exact wInner_self_nonneg hω _
  | succ P ih =>
    intro A B hA hB hAA hBB f
    rw [alt_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← wInner_mulVec hA]
    exact ih hB hA hBB hAA _

omit [DecidableEq X] in
theorem wInner_bessel {ι : Type*} {ω : X → ℝ} {K : Matrix X X ℝ} (hK : WAdj ω K)
    (hpos : ∀ f, 0 ≤ wInner ω f (K.mulVec f)) (e : ι → X → ℝ) (lam : ι → ℝ) (s : Finset ι)
    (heig : ∀ i ∈ s, K.mulVec (e i) = lam i • e i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → wInner ω (e i) (e j) = 0)
    (hN : ∀ i ∈ s, 0 < wInner ω (e i) (e i)) (f : X → ℝ) :
    ∑ i ∈ s, lam i * (wInner ω f (e i) ^ 2 / wInner ω (e i) (e i)) ≤ wInner ω f (K.mulVec f) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hpos f
  | insert a s ha ih =>
    have hNa := hN a (mem_insert_self a s)
    have hea := heig a (mem_insert_self a s)
    set N := wInner ω (e a) (e a) with hNdef
    set p := wInner ω f (e a) with hp
    set h : X → ℝ := f + (-(p / N)) • e a with hh
    have h1 : ∀ i ∈ s, wInner ω h (e i) = wInner ω f (e i) := by
      intro i hi
      have hne : a ≠ i := fun hai => ha (hai ▸ hi)
      rw [hh, wInner_comm, wInner_add_right, wInner_smul_right, wInner_comm ω (e i) (e a),
        horth a (mem_insert_self a s) i (mem_insert_of_mem hi) hne, wInner_comm ω (e i) f]
      ring
    have h3 : wInner ω (e a) (K.mulVec f) = lam a * p := by
      rw [← wInner_mulVec hK, hea, wInner_comm, wInner_smul_right]
    have h2 : wInner ω h (K.mulVec h) = wInner ω f (K.mulVec f) - lam a * (p ^ 2 / N) := by
      have hKh : K.mulVec h = K.mulVec f + (-(p / N) * lam a) • e a := by
        rw [hh, Matrix.mulVec_add, Matrix.mulVec_smul, hea, smul_smul]
      rw [hKh, wInner_add_right, wInner_smul_right, wInner_comm ω h, wInner_comm ω h, hh,
        wInner_add_right, wInner_add_right, wInner_smul_right, wInner_smul_right,
        wInner_comm ω (K.mulVec f) (e a), h3, wInner_comm ω (K.mulVec f) f, wInner_comm ω (e a) f,
        ← hp, ← hNdef]
      field_simp
      ring
    have h4 := ih (fun i hi => heig i (mem_insert_of_mem hi))
      (fun i hi j hj => horth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi => hN i (mem_insert_of_mem hi)) h
    rw [Finset.sum_insert ha]
    rw [Finset.sum_congr rfl fun i hi => by rw [h1 i hi], h2] at h4
    linarith

end BlockEquilibration
