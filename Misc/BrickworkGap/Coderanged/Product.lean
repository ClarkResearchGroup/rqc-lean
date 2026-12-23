import BrickworkGap.Coderanged.Statement

/-!
# Theorem 34 of arXiv 2411.13739: multi-site (tensor product) bookkeeping

This file relates the `N`-site objects of `Statement.lean` to the single-site ones. It defines the
Kronecker product `piKron` of matrices over `N` sites and proves the identities needed to apply the
abstract linear-algebra argument (family `permStateN q t`, matrix `piKron fun i => (W i)ᵀ`) to the
definitions in `Statement.lean`:

* inner products of product states factor, so the `N`-site Gram matrix is the Kronecker product of
  the single-site Gram matrices (`gram_permStateN`);
* `Xmat1 = gram1 * Wᵀ` and `XmatN = Gram * piKron (Wᵀ)` (`Xmat1_eq`, `XmatN_eq_gram_mul`);
* the co-basis is `cobasisN σ = ∑_τ (Wᵀ)^{⊗N}_{τσ} |τ⟩` (`cobasisN_eq`);
* the Penrose equations for the single-site `W` give `X² = X` and `Xᴴ = X`, on one site and on `N`
  sites (Lemma 59, claim 1), and `G (⊗ᵢ (Wᵢ)ᵀ) G = G`.

These serve Lemma 59 (L1611–1621) and Theorem 34 (L693–704, proof L1600–1670).
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

/-! ### Kronecker product over `N` sites -/

/-- Kronecker product over `N` sites. -/
def piKron {N : ℕ} {κ : Type*} (A : Fin N → Matrix κ κ ℂ) : Matrix (Fin N → κ) (Fin N → κ) ℂ :=
  Matrix.of fun σ τ => ∏ i, A i (σ i) (τ i)

section PiKron

variable {N : ℕ} {κ : Type*}

@[simp] theorem piKron_apply (A : Fin N → Matrix κ κ ℂ) (σ τ : Fin N → κ) :
    piKron A σ τ = ∏ i, A i (σ i) (τ i) := rfl

/-- The Kronecker product is multiplicative. -/
theorem piKron_mul [Fintype κ] (A B : Fin N → Matrix κ κ ℂ) :
    piKron A * piKron B = piKron fun i => A i * B i := by
  ext σ τ
  simp only [Matrix.mul_apply, piKron_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i (r : κ) => A i (σ i) r * B i r (τ i)).symm

theorem piKron_conjTranspose (A : Fin N → Matrix κ κ ℂ) :
    (piKron A)ᴴ = piKron fun i => (A i)ᴴ := by
  ext σ τ
  simp [Matrix.conjTranspose_apply]

theorem piKron_transpose (A : Fin N → Matrix κ κ ℂ) :
    (piKron A)ᵀ = piKron fun i => (A i)ᵀ := by
  ext σ τ
  simp

theorem piKron_one [DecidableEq κ] : piKron (fun _ : Fin N => (1 : Matrix κ κ ℂ)) = 1 := by
  ext σ τ
  rw [piKron_apply]
  by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

end PiKron

/-! ### Single-site Gram matrix is symmetric -/

theorem star_permState (q t : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    star (permState q t σ x) = permState q t σ x := by
  unfold permState
  dsimp only
  split_ifs <;> simp

theorem gram1_apply (q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 q t σ τ = ∑ x, permState q t σ x * permState q t τ x := by
  simp only [gram1, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  congr 1
  exact star_permState q t σ x

/-- The single-site Gram matrix is symmetric (the permutation states have real entries). -/
theorem gram1_transpose (q t : ℕ) : (gram1 q t)ᵀ = gram1 q t := by
  ext σ τ
  simp only [Matrix.transpose_apply, gram1_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-! ### Product states and the multi-site Gram matrix -/

/-- Inner products of product states factor over the sites. -/
theorem inner_prodState {N : ℕ} {q : Fin N → ℕ} {t : ℕ}
    (u v : (i : Fin N) → EuclideanSpace ℂ (Site (q i) t)) :
    inner ℂ (prodState u) (prodState v) = ∏ i, inner ℂ (u i) (v i) := by
  have h : ∀ x : Cfg q t, inner ℂ ((prodState u) x) ((prodState v) x) =
      ∏ i, inner ℂ (u i (x i)) (v i (x i)) := by
    intro x
    simp [prodState, map_prod, Finset.prod_mul_distrib]
  simp only [PiLp.inner_apply, h]
  exact (Fintype.prod_sum fun i (y : Site (q i) t) => inner ℂ (u i y) (v i y)).symm

/-- The `N`-site Gram matrix is the Kronecker product of the single-site Gram matrices. -/
theorem gram_permStateN {N : ℕ} (q : Fin N → ℕ) (t : ℕ) :
    Matrix.gram ℂ (permStateN q t) = piKron fun i => gram1 (q i) t := by
  ext σ τ
  simp only [Matrix.gram_apply, permStateN, inner_prodState, piKron_apply, gram1]

/-! ### The matrices `X` -/

/-- `X = G Wᵀ`, since `X_{στ} = ⟨σ|τ̃⟩ = ∑_ρ W_{τρ} ⟨σ|ρ⟩`. -/
theorem Xmat1_eq (q t : ℕ) (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    Xmat1 q t W = gram1 q t * Wᵀ := by
  ext σ τ
  simp only [Xmat1, cobasis1, Matrix.of_apply, inner_sum, inner_smul_right, Matrix.mul_apply,
    gram1, Matrix.gram_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _

section MultiSite

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ} {W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ}

/-- `X(q⃗, t)` is the Kronecker product of the single-site `X`. -/
theorem XmatN_eq_piKron : XmatN q t W = piKron fun i => Xmat1 (q i) t (W i) := rfl

/-- `X(q⃗, t) = G · (⊗ᵢ (Wᵢ)ᵀ)`, where `G` is the Gram matrix of the product permutation states. -/
theorem XmatN_eq_gram_mul :
    XmatN q t W = Matrix.gram ℂ (permStateN q t) * piKron (fun i => (W i)ᵀ) := by
  rw [XmatN_eq_piKron, gram_permStateN, piKron_mul]
  simp only [Xmat1_eq]

/-- The co-basis in terms of the permutation states: `|σ̃⟩ = ∑_τ (⊗ᵢ (Wᵢ)ᵀ)_{τσ} |τ⟩`. -/
theorem cobasisN_eq (σ : Fin N → Perm (Fin t)) :
    cobasisN q t W σ = ∑ τ, piKron (fun i => (W i)ᵀ) τ σ • permStateN q t τ := by
  ext x
  simp only [cobasisN, prodState, cobasis1, permStateN, piKron_apply, Matrix.transpose_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum (fun i (τ : Perm (Fin t)) =>
    W i (σ i) τ * (permState (q i) t τ).ofLp (x i))]
  simp_rw [Finset.prod_mul_distrib]

/-- Co-basis states lie in the span of the permutation states. -/
theorem cobasisN_mem_permSpan (σ : Fin N → Perm (Fin t)) :
    cobasisN q t W σ ∈ permSpan q t := by
  rw [cobasisN_eq]
  exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩)

end MultiSite

/-! ### Consequences of the Penrose equations -/

section Penrose

variable {q t : ℕ} {W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ}

/-- The first Penrose equation, transposed: `G Wᵀ G = G`. -/
theorem gram1_mul_transpose_mul_gram1 (hW : IsWeingarten q t W) :
    gram1 q t * Wᵀ * gram1 q t = gram1 q t := by
  have h := congrArg Matrix.transpose hW.1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, gram1_transpose] at h
  rw [← Matrix.mul_assoc] at h
  exact h

/-- `X² = X` for a single site (Lemma 59, claim 1, `N = 1`). -/
theorem Xmat1_mul_self (hW : IsWeingarten q t W) : Xmat1 q t W * Xmat1 q t W = Xmat1 q t W := by
  rw [Xmat1_eq]
  calc gram1 q t * Wᵀ * (gram1 q t * Wᵀ) = (gram1 q t * Wᵀ * gram1 q t) * Wᵀ := by
        simp only [Matrix.mul_assoc]
    _ = gram1 q t * Wᵀ := by rw [gram1_mul_transpose_mul_gram1 hW]

/-- `Xᴴ = X` for a single site (Lemma 59, claim 1, `N = 1`). -/
theorem Xmat1_conjTranspose (hW : IsWeingarten q t W) : (Xmat1 q t W)ᴴ = Xmat1 q t W := by
  rw [Xmat1_eq]
  have hA : (gram1 q t * Wᵀ)ᵀ = W * gram1 q t := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, gram1_transpose]
  apply Matrix.transpose_injective
  rw [← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, hA]
  exact hW.2.2.2

/-- If the Gram matrix is invertible and `W = G⁻¹`, then `X = 1`. -/
theorem Xmat1_eq_one_of_inv (h : IsUnit (gram1 q t)) : Xmat1 q t (gram1 q t)⁻¹ = 1 := by
  rw [Xmat1_eq, Matrix.transpose_nonsing_inv, gram1_transpose]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

end Penrose

section MultiSitePenrose

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ} {W : Fin N → Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ}

/-- `G (⊗ᵢ (Wᵢ)ᵀ) G = G`: the first Penrose equation for the `N`-site Gram matrix. -/
theorem gram_mul_piKron_mul_gram (hW : ∀ i, IsWeingarten (q i) t (W i)) :
    Matrix.gram ℂ (permStateN q t) * piKron (fun i => (W i)ᵀ) * Matrix.gram ℂ (permStateN q t) =
      Matrix.gram ℂ (permStateN q t) := by
  rw [gram_permStateN, piKron_mul, piKron_mul]
  congr 1
  funext i
  exact gram1_mul_transpose_mul_gram1 (hW i)

/-- `X² = X` on `N` sites. -/
theorem XmatN_mul_self (hW : ∀ i, IsWeingarten (q i) t (W i)) :
    XmatN q t W * XmatN q t W = XmatN q t W := by
  rw [XmatN_eq_piKron, piKron_mul]
  congr 1
  funext i
  exact Xmat1_mul_self (hW i)

/-- `Xᴴ = X` on `N` sites. -/
theorem XmatN_conjTranspose (hW : ∀ i, IsWeingarten (q i) t (W i)) :
    (XmatN q t W)ᴴ = XmatN q t W := by
  rw [XmatN_eq_piKron, piKron_conjTranspose]
  congr 1
  funext i
  exact Xmat1_conjTranspose (hW i)

end MultiSitePenrose

end BrickworkGap
