import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Two overlapping tensor factors generate all matrices as a Lie algebra

On `ℂ^α ⊗ ℂ^β ⊗ ℂ^γ` with `dim ℂ^β ≥ 2`, a complex subspace of matrices that is closed under commutators and contains
all `M ⊗ 1` (`M` on `α × β`) and all `1 ⊗ M` (`M` on `β × γ`) contains every matrix.

Proof with matrix units `e`: for `κ ≠ κ'`, `[e_ij ⊗ e_κκ ⊗ 1, 1 ⊗ e_κκ' ⊗ e_mn] = e_ij ⊗ e_κκ' ⊗ e_mn`; commutators of
two such units `[e_xz, e_zy] = e_xy` give the other off-diagonal units `e_xy`; then `[e_xy, e_yx] = e_xx − e_yy`, and
the identity is in the subspace.

## Main results

* `single_mem_of_ne_mid`: matrix units whose middle indices differ belong to such a subspace;
* **`mem_of_lie_overlap`**: every matrix does.
-/

open Matrix

namespace Rqc.Weingarten

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- the matrix units that change the middle factor, from the two overlapping factors -/
theorem single_mem_of_ne_mid (L : Submodule ℂ (Matrix (α × β × γ) (α × β × γ) ℂ))
    (hL : ∀ M ∈ L, ∀ N ∈ L, M * N - N * M ∈ L)
    (hAB : ∀ M : Matrix (α × β) (α × β) ℂ, (Matrix.of fun x y : α × β × γ =>
      M (x.1, x.2.1) (y.1, y.2.1) * if x.2.2 = y.2.2 then 1 else 0) ∈ L)
    (hBC : ∀ M : Matrix (β × γ) (β × γ) ℂ, (Matrix.of fun x y : α × β × γ =>
      M x.2 y.2 * if x.1 = y.1 then 1 else 0) ∈ L) (x y : α × β × γ) (h : x.2.1 ≠ y.2.1) :
    Matrix.single x y (1 : ℂ) ∈ L := by
  obtain ⟨i, a, m⟩ := x
  obtain ⟨j, b, n⟩ := y
  have hab : a ≠ b := h
  have key := hL _ (hAB (Matrix.single (i, a) (j, a) 1)) _ (hBC (Matrix.single (a, m) (b, n) 1))
  convert key using 1
  ext ⟨i₁, a₁, m₁⟩ ⟨i₂, a₂, m₂⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq,
    Fintype.sum_prod_type]
  have h2 : ∀ (z₁ : α) (z₂ : β) (z₃ : γ),
      ((if (a = a₁ ∧ m = m₁) ∧ b = z₂ ∧ n = z₃ then (1 : ℂ) else 0) * (if i₁ = z₁ then 1 else 0)) *
        ((if (i = z₁ ∧ a = z₂) ∧ j = i₂ ∧ a = a₂ then (1 : ℂ) else 0) * (if z₃ = m₂ then 1 else 0)) = 0 := by
    intro z₁ z₂ z₃
    by_cases hz : b = z₂
    · have hz' : a ≠ z₂ := fun h' => hab (h'.trans hz.symm)
      simp [hz']
    · simp [hz]
  simp only [h2, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single a, Finset.sum_eq_single m₁]
  · by_cases h1 : i = i₁ <;> by_cases h2 : a = a₁ <;> by_cases h3 : m = m₁ <;> by_cases h4 : j = i₂ <;>
      by_cases h5 : b = a₂ <;> by_cases h6 : n = m₂ <;> simp [h1, h2, h3, h4, h5, h6]
  · intro z _ hz
    simp [hz.symm]
  · simp
  · intro z _ hz
    simp [hz.symm]
  · simp
  · intro z _ hz
    simp [hz.symm]
  · simp

/-- **Two overlapping tensor factors generate all matrices as a Lie algebra**, if the common factor has dimension at
least two. -/
theorem mem_of_lie_overlap (hβ : 1 < Fintype.card β) (L : Submodule ℂ (Matrix (α × β × γ) (α × β × γ) ℂ))
    (hL : ∀ M ∈ L, ∀ N ∈ L, M * N - N * M ∈ L)
    (hAB : ∀ M : Matrix (α × β) (α × β) ℂ, (Matrix.of fun x y : α × β × γ =>
      M (x.1, x.2.1) (y.1, y.2.1) * if x.2.2 = y.2.2 then 1 else 0) ∈ L)
    (hBC : ∀ M : Matrix (β × γ) (β × γ) ℂ, (Matrix.of fun x y : α × β × γ =>
      M x.2 y.2 * if x.1 = y.1 then 1 else 0) ∈ L) (M : Matrix (α × β × γ) (α × β × γ) ℂ) : M ∈ L := by
  have hmid := single_mem_of_ne_mid L hL hAB hBC
  have hoff : ∀ x y : α × β × γ, x ≠ y → Matrix.single x y (1 : ℂ) ∈ L := by
    intro x y hxy
    by_cases h : x.2.1 = y.2.1
    · obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hβ x.2.1
      have h1 := hmid x (x.1, b, x.2.2) hb.symm
      have h2 := hmid (x.1, b, x.2.2) y (fun h' => hb (h'.trans h.symm))
      have h3 := hL _ h1 _ h2
      rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hxy.symm, sub_zero, one_mul] at h3
    · exact hmid x y h
  have hone : (1 : Matrix (α × β × γ) (α × β × γ) ℂ) ∈ L := by
    convert hAB 1 using 1
    ext ⟨i, a, m⟩ ⟨j, b, n⟩
    by_cases h1 : i = j <;> by_cases h2 : a = b <;> by_cases h3 : m = n <;> simp [Matrix.one_apply, h1, h2, h3]
  have hdiff : ∀ x y : α × β × γ, Matrix.single x x (1 : ℂ) - Matrix.single y y 1 ∈ L := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · have h3 := hL _ (hoff x y hxy) _ (hoff y x (Ne.symm hxy))
      rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h3
  have hdiag : ∀ x : α × β × γ, Matrix.single x x (1 : ℂ) ∈ L := by
    intro x
    have h1 : (Fintype.card (α × β × γ) : ℂ) • Matrix.single x x (1 : ℂ) =
        1 + ∑ y, (Matrix.single x x (1 : ℂ) - Matrix.single y y 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Matrix.sum_single_one, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      abel
    have : Nonempty (α × β × γ) := ⟨x⟩
    have hc : (Fintype.card (α × β × γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine (L.smul_mem_iff hc).1 ?_
    rw [h1]
    exact L.add_mem hone (L.sum_mem fun y _ => hdiff x y)
  have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  rw [hM]
  refine L.sum_mem fun a _ => L.sum_mem fun b _ => L.smul_mem _ ?_
  by_cases hab : a = b
  · subst hab
    exact hdiag a
  · exact hoff a b hab

end Rqc.Weingarten
