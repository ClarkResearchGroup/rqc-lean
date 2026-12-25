import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters
import Designs.TwoCopies.ConnectedBlocks.TwoCopyTwirl

/-!
# Operators on two copies of `n` qudits

Two copies are indexed sitewise: `W n q = Fin n → Fin q × Fin q`. `prodOp` is the tensor product of
site operators. `Qop x = ⊗ₖ Π^{x k}`, with `Π^±` the symmetric and antisymmetric projectors of one
site, are orthogonal projectors summing to the identity.
-/

open Matrix Finset

noncomputable section

namespace BlockEquilibration

variable {n q : ℕ}

/-- Index of one site in two copies. -/
abbrev Dbl (q : ℕ) := Fin q × Fin q
/-- Index of `n` sites in two copies. -/
abbrev W (n q : ℕ) := Fin n → Dbl q
/-- Operators on one site of two copies. -/
abbrev SiteOp (q : ℕ) := Matrix (Dbl q) (Dbl q) ℂ
/-- Operators on two copies. -/
abbrev Op (n q : ℕ) := Matrix (W n q) (W n q) ℂ

/-- Tensor product of site operators. -/
def prodOp (X : Fin n → SiteOp q) : Op n q := fun f g => ∏ k, X k (f k) (g k)

/-- The swap of one site. -/
def siteSwap (q : ℕ) : SiteOp q := swapIdx (Fin q)

/-- `Π^±`, with `true` for the symmetric projector. -/
def siteProj (q : ℕ) (b : Bool) : SiteOp q := (1 / 2 : ℂ) • (1 + (spin b : ℂ) • siteSwap q)

/-- `Q_x = ⊗ₖ Π^{x k}`. -/
def Qop (x : Config n) : Op n q := prodOp fun k => siteProj q (x k)

/-- `C ⊗ C` in the sitewise index. -/
def dbl (C : Matrix (Basis n q) (Basis n q) ℂ) : Op n q := fun f g =>
  C (fun k => (f k).1) (fun k => (g k).1) * C (fun k => (f k).2) (fun k => (g k).2)

/-- The two indexings of two copies. -/
def dblEquiv : Basis n q × Basis n q ≃ W n q where
  toFun p k := (p.1 k, p.2 k)
  invFun f := (fun k => (f k).1, fun k => (f k).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coefficient `tr(Q_τ Z) / tr Q_τ`. -/
def qCoeff (τ : Config n) (Z : Op n q) : ℂ := (Qop τ * Z).trace / (Qop (q := q) τ).trace

theorem dbl_eq_reindex (C : Matrix (Basis n q) (Basis n q) ℂ) :
    (C.kronecker C).submatrix dblEquiv.symm dblEquiv.symm = dbl C := rfl

theorem dbl_mul (C D : Matrix (Basis n q) (Basis n q) ℂ) : dbl (C * D) = dbl C * dbl D := by
  rw [← dbl_eq_reindex, ← dbl_eq_reindex, ← dbl_eq_reindex, Matrix.submatrix_mul_equiv]
  congr 1
  exact Matrix.mul_kronecker_mul C D C D

theorem dbl_conjTranspose (C : Matrix (Basis n q) (Basis n q) ℂ) : dbl Cᴴ = (dbl C)ᴴ := by
  ext f g
  simp [dbl, Matrix.conjTranspose_apply]

theorem dbl_one : dbl (1 : Matrix (Basis n q) (Basis n q) ℂ) = 1 := by
  ext f g
  simp only [dbl, Matrix.one_apply, funext_iff, Prod.ext_iff, forall_and]
  split_ifs <;> simp_all

private theorem prodOp_single_apply (f g a b : W n q) :
    prodOp (fun k => Matrix.single (f k) (g k) (1 : ℂ)) a b = if f = a ∧ g = b then 1 else 0 := by
  simp only [prodOp, Matrix.single_apply, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ,
    true_imp_iff, funext_iff, forall_and]

/-- Every operator is a combination of products. -/
theorem op_span (Z : Op n q) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (X : ι → Fin n → SiteOp q), Z = ∑ i, c i • prodOp (X i) := by
  refine ⟨W n q × W n q, inferInstance, fun p => Z p.1 p.2,
    fun p k => Matrix.single (p.1 k) (p.2 k) 1, ?_⟩
  ext a b
  simp [Matrix.sum_apply, prodOp_single_apply, Fintype.sum_prod_type, ite_and]

/-- Linear maps agreeing on products are equal. -/
theorem linearMap_ext_prodOp {F : Type*} [AddCommGroup F] [Module ℂ F]
    {L L' : Op n q →ₗ[ℂ] F} (h : ∀ X, L (prodOp X) = L' (prodOp X)) : L = L' := by
  ext1 Z
  obtain ⟨ι, _, c, X, rfl⟩ := op_span Z
  simp [map_sum, h]

theorem prodOp_mul (X Y : Fin n → SiteOp q) : prodOp X * prodOp Y = prodOp (fun k => X k * Y k) := by
  ext f g
  simp only [Matrix.mul_apply, prodOp, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem prodOp_trace (X : Fin n → SiteOp q) : (prodOp X).trace = ∏ k, (X k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, prodOp]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The tensor product of identities. -/
theorem prodOp_one : prodOp (fun _ => (1 : SiteOp q)) = (1 : Op n q) := by
  ext f g
  simp only [prodOp, Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ,
    true_imp_iff, funext_iff]

private theorem siteSwap_apply (a b : Dbl q) :
    siteSwap q a b = if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := rfl

theorem siteSwap_mul_self : siteSwap q * siteSwap q = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2, a.1)]
  · simp [siteSwap_apply, Matrix.one_apply, Prod.ext_iff, and_comm]
  · rintro ⟨c, d⟩ - hne
    have : ¬ (a.1 = d ∧ a.2 = c) := by
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    simp [siteSwap_apply, this]
  · simp

theorem siteSwap_trace : (siteSwap q).trace = q := by
  simp only [Matrix.trace, Matrix.diag_apply, siteSwap_apply, Fintype.sum_prod_type]
  simp [eq_comm, and_self, Finset.sum_ite_eq]

theorem siteOne_trace : (1 : SiteOp q).trace = (q : ℂ) ^ 2 := by
  simp [Matrix.trace_one, sq]

private theorem sum_prodOp (A : Fin n → Bool → SiteOp q) :
    ∑ x : Config n, prodOp (fun k => A k (x k)) = prodOp fun k => ∑ b, A k b := by
  ext f g
  simp only [Matrix.sum_apply, prodOp]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem prod_smul_prodOp (c : Fin n → ℂ) (X : Fin n → SiteOp q) :
    (∏ k, c k) • prodOp X = prodOp fun k => c k • X k := by
  ext f g
  simp [prodOp, Finset.prod_mul_distrib]

/-- The two site projectors add up to the identity. -/
theorem sum_siteProj : ∑ b, siteProj q b = 1 := by
  simp only [Fintype.sum_bool, siteProj, spin, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  module

private theorem sum_spin_siteProj : ∑ b, (spin b : ℂ) • siteProj q b = siteSwap q := by
  simp only [Fintype.sum_bool, siteProj, spin, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  module

/-- `∑ₓ χ_T(x) Q_x` is the product of swaps on `T`. -/
theorem sum_char_Qop (T : Finset (Fin n)) :
    ∑ x : Config n, (charF T x : ℂ) • Qop (q := q) x =
      prodOp fun k => if k ∈ T then siteSwap q else 1 := by
  have h : ∀ x : Config n, (charF T x : ℂ) • Qop (q := q) x =
      prodOp fun k => (if k ∈ T then (spin (x k) : ℂ) else 1) • siteProj q (x k) := by
    intro x
    rw [Qop, ← prod_smul_prodOp]
    congr 1
    simp only [charF, Complex.ofReal_prod]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h]
  rw [sum_prodOp (fun k b => (if k ∈ T then (spin b : ℂ) else 1) • siteProj q b)]
  congr 1
  funext k
  by_cases hk : k ∈ T
  · simpa [hk] using sum_spin_siteProj
  · simpa [hk] using sum_siteProj

theorem sum_Qop : ∑ x : Config n, Qop (q := q) x = 1 := by
  simp only [Qop]
  rw [sum_prodOp (fun _ b => siteProj q b)]
  simp only [sum_siteProj, prodOp_one]

private theorem siteProj_trace (b : Bool) :
    (siteProj q b).trace = (q : ℂ) ^ 2 * (((1 + spin b / (q : ℝ)) / 2 : ℝ) : ℂ) := by
  have hq : (q : ℂ) = 0 ∨ (q : ℂ) ≠ 0 := eq_or_ne _ _
  simp only [siteProj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, siteOne_trace,
    siteSwap_trace, smul_eq_mul]
  push_cast
  rcases hq with h | h
  · simp [h]
  · field_simp

theorem Qop_trace (x : Config n) : (Qop (q := q) x).trace = (q : ℂ) ^ (2 * n) * piWeight q x := by
  rw [Qop, prodOp_trace, piWeight, Complex.ofReal_prod]
  simp only [siteProj_trace]
  rw [Finset.prod_mul_distrib]
  simp [pow_mul]

theorem Qop_trace_ne (hq : 2 ≤ q) (x : Config n) : (Qop (q := q) x).trace ≠ 0 := by
  rw [Qop_trace]
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq
  have h0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (pow_ne_zero _ h0) (Complex.ofReal_ne_zero.mpr (piWeight_pos h1 x).ne')

private theorem siteProj_mul (b b' : Bool) :
    siteProj q b * siteProj q b' = if b = b' then siteProj q b else 0 := by
  have hS := siteSwap_mul_self (q := q)
  cases b <;> cases b' <;>
    simp only [siteProj, spin, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hS, ite_true, Bool.false_eq_true, ite_false, reduceCtorEq] <;>
    push_cast <;> module

theorem Qop_mul (x y : Config n) : Qop (q := q) x * Qop y = if x = y then Qop x else 0 := by
  rw [Qop, Qop, prodOp_mul]
  simp only [siteProj_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    ext f g
    exact Finset.prod_eq_zero (mem_univ k) (by simp [hk])

private theorem siteSwap_conjTranspose : (siteSwap q)ᴴ = siteSwap q := by
  ext a b
  simp only [Matrix.conjTranspose_apply, siteSwap_apply]
  by_cases h : a.1 = b.2 ∧ a.2 = b.1
  · simp [h]
  · have h' : ¬ (b.1 = a.2 ∧ b.2 = a.1) := fun h'' => h ⟨h''.2.symm, h''.1.symm⟩
    simp [h, h']

/-- The site projectors are Hermitian. -/
theorem siteProj_conjTranspose (b : Bool) : (siteProj q b)ᴴ = siteProj q b := by
  simp [siteProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, siteSwap_conjTranspose]

theorem Qop_isHermitian (x : Config n) : (Qop (q := q) x).IsHermitian := by
  ext f g
  simp only [Matrix.conjTranspose_apply, Qop, prodOp]
  rw [star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Matrix.conjTranspose_apply, siteProj_conjTranspose]

/-- The swap of all sites is `∑ₓ χ(x) Q_x`. -/
theorem sum_parity_Qop : ∑ x : Config n, (parity x : ℂ) • Qop (q := q) x =
    prodOp fun _ => siteSwap q := by
  simpa [charF, parity] using sum_char_Qop (n := n) (q := q) Finset.univ

/-- `dbl`-index form of the global swap. -/
theorem swapIdx_basis_eq : (swapIdx (Basis n q)).submatrix dblEquiv.symm dblEquiv.symm =
    prodOp (n := n) fun _ => siteSwap q := by
  ext f g
  simp only [Matrix.submatrix_apply, swapIdx, Matrix.of_apply, dblEquiv, Equiv.coe_fn_symm_mk,
    prodOp, siteSwap_apply, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, true_imp_iff,
    funext_iff, forall_and]

end BlockEquilibration
