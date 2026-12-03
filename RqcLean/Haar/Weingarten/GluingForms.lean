import RqcLean.Haar.Weingarten.CycleSum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quadratic-form comparison of the Haar twirl and the "Gaussian" approximate twirl

Fix a finite index type `κ` with `D = card κ ≥ 1` and `k ≤ D`.  On `(Fin k → κ) × (Fin k → κ)` (the index set of
Choi matrices of maps on `(ℂ^κ)^{⊗k}`, input first) consider

* `haarChoiW κ k`, the Weingarten form of the Choi matrix of the degree-`k` Haar twirl,
  `((i, a), (j, b)) ↦ Σ_{σ, τ} [b = a ∘ τ] [j = i ∘ σ] Wg D k τ σ`;
* `approxChoi κ k`, the Choi matrix of the approximate twirl `Φ_a(X) = D^{-k} Σ_σ tr (P_σ† X) P_σ`,
  `((i, a), (j, b)) ↦ D^{-k} Σ_σ [(j, b) = (i ∘ σ, a ∘ σ)]`.

The main results compare their quadratic forms (`qform M x = Σ_{u, v} x̄_u M_{uv} x_v`) with the Gershgorin constant
`γ = γ(D, k) = Π_{j<k} (1 + j/D) - 1` of `Weingarten/CycleSum`:

* `re_qform_approxChoi_le` (`γ ≤ 1`):  `re ⟨x, J_a x⟩ ≤ (1 + γ) re ⟨x, J_H x⟩`;
* `re_qform_haarChoiW_le` (`γ ≤ 1`):  `(1 - γ) re ⟨x, J_H x⟩ ≤ re ⟨x, J_a x⟩`.

These are the two halves of Lemma 1 of Schuster–Haferkamp–Huang (arXiv 2407.07754), proved here without the
Weingarten absolute-sum identity, through the Gram matrix and Gershgorin.

## Proof

Both matrices are invariant under the simultaneous permutation `(i, a) ↦ (i ∘ π, a ∘ π)` of the copies, on either
side (`haarChoiW_left`, `haarChoiW_right`, `approxChoi_left`, `approxChoi_right`), so their quadratic forms at `x`
are `(k!)⁻²` times the forms at the symmetrization `y = Σ_π x ∘ (π, π)` (`qform_symmVec`).  For symmetric `y`,
`⟨y, J_a y⟩ = k! D^{-k} ‖y‖²` and `⟨y, J_H y⟩ = k! ⟨y, z⟩` with `z = Σ_ρ Wg(ρ, 1) y(·, · ∘ ρ)`.  Since `gram · Wg = 1`,
`y = Σ_μ gram(μ, 1) z(·, · ∘ μ) = D^k (z + e)`, where `e` collects the off-diagonal Gram entries and
`‖e‖ ≤ γ ‖z‖` by the triangle inequality (each `z(·, · ∘ μ)` has the norm of `z`, and the off-diagonal entries of a
row of `gram / D^k` sum to `γ`).  The two inequalities are then the elementary facts
`‖z + e‖² ≤ (1 + γ) re ⟨z + e, z⟩` and `(1 - γ) re ⟨z + e, z⟩ ≤ ‖z + e‖²` for `‖e‖ ≤ γ ‖z‖`, `γ ≤ 1`
(`sq_norm_add_le_re_inner`, `re_inner_le_sq_norm_add`).

## Main results

* `sq_norm_add_le_re_inner`, `re_inner_le_sq_norm_add` (abstract inner-product inequalities);
* `qform`, `qform_eq_dotProduct`, `symmVec`, `symmVec_act`, `qform_symmVec` (symmetrization);
* `pairAct`, `haarChoiW`, `approxChoi` and their invariance; `qform_haarChoiW_of_symm`,
  `qform_approxChoi_of_symm`;
* `re_qform_approxChoi_le`, `re_qform_haarChoiW_le`.
-/

open Equiv Equiv.Perm Finset
open scoped InnerProductSpace ComplexConjugate

namespace Rqc.Weingarten

/-! ## Two inequalities in a complex inner product space -/

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem re_inner_add_left_self (z e : V) :
    RCLike.re ⟪z + e, z⟫_ℂ = ‖z‖ ^ 2 + RCLike.re ⟪z, e⟫_ℂ := by
  rw [inner_add_left, map_add, inner_self_eq_norm_sq, inner_re_symm]

/-- If `‖e‖ ≤ γ ‖z‖` with `γ ≤ 1`, then `‖z + e‖² ≤ (1 + γ) re ⟨z + e, z⟩`. -/
theorem sq_norm_add_le_re_inner {z e : V} {γ : ℝ} (hγ1 : γ ≤ 1) (he : ‖e‖ ≤ γ * ‖z‖) :
    ‖z + e‖ ^ 2 ≤ (1 + γ) * RCLike.re ⟪z + e, z⟫_ℂ := by
  have h1 := norm_add_sq (𝕜 := ℂ) z e
  have h3 : |RCLike.re ⟪z, e⟫_ℂ| ≤ ‖z‖ * ‖e‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm z e)
  rw [h1, re_inner_add_left_self]
  have hs := norm_nonneg z
  have ht := norm_nonneg e
  have hR := abs_le.mp h3
  have p1 : 0 ≤ (γ * ‖z‖ - ‖e‖) * (‖z‖ + ‖e‖) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 - γ) * (‖z‖ * ‖e‖ - RCLike.re ⟪z, e⟫_ℂ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [p1, p2]

/-- If `‖e‖ ≤ γ ‖z‖` with `0 ≤ γ ≤ 1`, then `(1 - γ) re ⟨z + e, z⟩ ≤ ‖z + e‖²`. -/
theorem re_inner_le_sq_norm_add {z e : V} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (he : ‖e‖ ≤ γ * ‖z‖) :
    (1 - γ) * RCLike.re ⟪z + e, z⟫_ℂ ≤ ‖z + e‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := ℂ) z e
  have h3 : |RCLike.re ⟪z, e⟫_ℂ| ≤ ‖z‖ * ‖e‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm z e)
  rw [h1, re_inner_add_left_self]
  have hs := norm_nonneg z
  have ht := norm_nonneg e
  have hR := abs_le.mp h3
  have hγs : γ * ‖z‖ ≤ ‖z‖ := by nlinarith
  have p1 : 0 ≤ (γ * ‖z‖ - ‖e‖) * (‖z‖ - ‖e‖) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 + γ) * (RCLike.re ⟪z, e⟫_ℂ + ‖z‖ * ‖e‖) := mul_nonneg (by linarith) (by linarith)
  nlinarith [p1, p2]

end Abstract

/-! ## Quadratic forms and symmetrization -/

section Sym

variable {X : Type*}

variable {k : ℕ}

/-- the symmetrization `y = Σ_π x ∘ act π` of a vector under an action of `S_k` by bijections of the index set -/
def symmVec (act : Perm (Fin k) → X ≃ X) (x : X → ℂ) : X → ℂ := fun u => ∑ π, x (act π u)

/-- the symmetrization is invariant -/
theorem symmVec_act (act : Perm (Fin k) → X ≃ X) (hact : ∀ π ρ u, act π (act ρ u) = act (ρ * π) u)
    (x : X → ℂ) (ρ : Perm (Fin k)) (u : X) : symmVec act x (act ρ u) = symmVec act x u := by
  simp only [symmVec, hact]
  exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun π => rfl

variable [Fintype X]

/-- the sesquilinear form `⟨x, M y⟩ = Σ_{u, v} x̄_u M_{uv} y_v` -/
def bform (M : Matrix X X ℂ) (x y : X → ℂ) : ℂ := ∑ u, ∑ v, star (x u) * M u v * y v

/-- the quadratic form `⟨x, M x⟩ = Σ_{u, v} x̄_u M_{uv} x_v` -/
def qform (M : Matrix X X ℂ) (x : X → ℂ) : ℂ := bform M x x

theorem bform_eq_dotProduct (M : Matrix X X ℂ) (x y : X → ℂ) :
    bform M x y = dotProduct (star x) (M.mulVec y) := by
  simp only [bform, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

theorem qform_eq_dotProduct (M : Matrix X X ℂ) (x : X → ℂ) :
    qform M x = dotProduct (star x) (M.mulVec x) := bform_eq_dotProduct M x x

theorem qform_eq_sum_mul (M : Matrix X X ℂ) (x : X → ℂ) :
    qform M x = ∑ u, star (x u) * ∑ v, M u v * x v := by
  simp only [qform, bform, Finset.mul_sum, mul_assoc]

/-- the quadratic form of an invariant matrix at the symmetrization is `(k!)²` times its value -/
theorem qform_symmVec (act : Perm (Fin k) → X ≃ X) (M : Matrix X X ℂ)
    (hL : ∀ π u v, M (act π u) v = M u v) (hR : ∀ π u v, M u (act π v) = M u v) (x : X → ℂ) :
    qform M (symmVec act x) = ((Nat.factorial k : ℕ) : ℂ) ^ 2 * qform M x := by
  have hterm : ∀ π π' : Perm (Fin k),
      bform M (fun u => x (act π u)) (fun v => x (act π' v)) = qform M x := by
    intro π π'
    rw [qform, bform, bform]
    refine Fintype.sum_equiv (act π) _ _ fun u => ?_
    refine Fintype.sum_equiv (act π') _ _ fun v => ?_
    rw [← hL π u v, ← hR π' (act π u) v]
  have hsum : symmVec act x = ∑ π, fun u => x (act π u) := by
    funext u
    simp [symmVec, Finset.sum_apply]
  rw [qform, hsum, bform_eq_dotProduct, star_sum, Matrix.mulVec_sum, sum_dotProduct]
  simp only [dotProduct_sum, ← bform_eq_dotProduct, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

end Sym

/-! ## The two Choi matrices on one region -/

section Region

variable (κ : Type*) {k : ℕ}

/-- the simultaneous permutation of the copies, `(i, a) ↦ (i ∘ π, a ∘ π)` -/
def pairAct (π : Perm (Fin k)) : (Fin k → κ) × (Fin k → κ) ≃ (Fin k → κ) × (Fin k → κ) where
  toFun u := (u.1 ∘ π, u.2 ∘ π)
  invFun u := (u.1 ∘ π.symm, u.2 ∘ π.symm)
  left_inv u := by ext m <;> simp
  right_inv u := by ext m <;> simp

@[simp] theorem pairAct_apply (π : Perm (Fin k)) (u : (Fin k → κ) × (Fin k → κ)) :
    pairAct κ π u = (u.1 ∘ π, u.2 ∘ π) := rfl

theorem pairAct_pairAct (π ρ : Perm (Fin k)) (u : (Fin k → κ) × (Fin k → κ)) :
    pairAct κ π (pairAct κ ρ u) = pairAct κ (ρ * π) u := rfl

/-- the output permutation `(i, a) ↦ (i, a ∘ ρ)` -/
def outAct (ρ : Perm (Fin k)) : (Fin k → κ) × (Fin k → κ) ≃ (Fin k → κ) × (Fin k → κ) where
  toFun u := (u.1, u.2 ∘ ρ)
  invFun u := (u.1, u.2 ∘ ρ.symm)
  left_inv u := by ext m <;> simp
  right_inv u := by ext m <;> simp

@[simp] theorem outAct_apply (ρ : Perm (Fin k)) (u : (Fin k → κ) × (Fin k → κ)) :
    outAct κ ρ u = (u.1, u.2 ∘ ρ) := rfl

@[simp] theorem outAct_one (u : (Fin k → κ) × (Fin k → κ)) : outAct κ (1 : Perm (Fin k)) u = u := rfl

theorem comp_perm_eq_iff {β : Type*} (f g : Fin k → β) (π : Perm (Fin k)) :
    f ∘ ⇑π = g ↔ f = g ∘ ⇑(π⁻¹) := by
  constructor
  · rintro rfl; funext m; simp
  · rintro rfl; funext m; simp

variable [Fintype κ] [DecidableEq κ]

/-- the Weingarten form of the Choi matrix of the degree-`k` Haar twirl on `(ℂ^κ)^{⊗k}`:
`((i, a), (j, b)) ↦ Σ_{σ, τ} [b = a ∘ τ] [j = i ∘ σ] Wg D k τ σ`, `D = card κ` -/
noncomputable def haarChoiW (k : ℕ) :
    Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ :=
  Matrix.of fun u v => ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k),
    (if v.2 = u.2 ∘ ⇑τ then 1 else 0) * (if v.1 = u.1 ∘ ⇑σ then 1 else 0) * Wg (Fintype.card κ) k τ σ

/-- the Choi matrix of the approximate twirl `Φ_a(X) = D^{-k} Σ_σ tr (P_σ† X) P_σ`:
`((i, a), (j, b)) ↦ D^{-k} Σ_σ [(j, b) = (i ∘ σ, a ∘ σ)]` -/
noncomputable def approxChoi (k : ℕ) :
    Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ :=
  Matrix.of fun u v => ((Fintype.card κ : ℂ) ^ k)⁻¹ * ∑ σ : Perm (Fin k), if v = pairAct κ σ u then 1 else 0

variable {κ}

theorem haarChoiW_left (π : Perm (Fin k)) (u v : (Fin k → κ) × (Fin k → κ)) :
    haarChoiW κ k (pairAct κ π u) v = haarChoiW κ k u v := by
  simp only [haarChoiW, Matrix.of_apply, pairAct_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, Wg_mul_left]
  rfl

theorem haarChoiW_right (π : Perm (Fin k)) (u v : (Fin k → κ) × (Fin k → κ)) :
    haarChoiW κ k u (pairAct κ π v) = haarChoiW κ k u v := by
  simp only [haarChoiW, Matrix.of_apply, pairAct_apply]
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun τ => ?_
  show _ = ((if v.2 = u.2 ∘ ⇑(τ * π⁻¹) then 1 else 0) * (if v.1 = u.1 ∘ ⇑(σ * π⁻¹) then 1 else 0)) *
    Wg (Fintype.card κ) k (τ * π⁻¹) (σ * π⁻¹)
  rw [Wg_mul_right π⁻¹ τ σ]
  simp only [comp_perm_eq_iff, Perm.coe_mul, Function.comp_assoc]
  congr 1

theorem approxChoi_left (π : Perm (Fin k)) (u v : (Fin k → κ) × (Fin k → κ)) :
    approxChoi κ k (pairAct κ π u) v = approxChoi κ k u v := by
  simp only [approxChoi, Matrix.of_apply, pairAct_pairAct]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => rfl

theorem approxChoi_right (π : Perm (Fin k)) (u v : (Fin k → κ) × (Fin k → κ)) :
    approxChoi κ k u (pairAct κ π v) = approxChoi κ k u v := by
  simp only [approxChoi, Matrix.of_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight]
  congr 1
  apply propext
  constructor
  · intro h
    rw [← pairAct_pairAct, ← h, pairAct_pairAct, mul_inv_cancel]
    rfl
  · intro h
    rw [h, pairAct_pairAct, inv_mul_cancel_right]

/-! ### Quadratic forms at symmetric vectors -/

/-- collapsing the sum over the column index against the indicators of `haarChoiW` -/
theorem sum_haarChoiW_mul (u : (Fin k → κ) × (Fin k → κ)) (y : (Fin k → κ) × (Fin k → κ) → ℂ) :
    ∑ v, haarChoiW κ k u v * y v
      = ∑ σ : Perm (Fin k), ∑ τ : Perm (Fin k), Wg (Fintype.card κ) k τ σ * y (u.1 ∘ ⇑σ, u.2 ∘ ⇑τ) := by
  simp only [haarChoiW, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (u.1 ∘ ⇑σ, u.2 ∘ ⇑τ)]
  · simp only [ite_true]; ring
  · intro v _ hv
    by_cases h2 : v.2 = u.2 ∘ ⇑τ
    · have h1 : v.1 ≠ u.1 ∘ ⇑σ := fun h1 => hv (Prod.ext h1 h2)
      simp [h1]
    · simp [h2]
  · simp

/-- the vector `z = Σ_ρ Wg(ρ, 1) y(·, · ∘ ρ)` -/
noncomputable def wgVec (κ : Type*) [Fintype κ] (y : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (Fin k → κ) × (Fin k → κ) → ℂ :=
  fun u => ∑ ρ : Perm (Fin k), Wg (Fintype.card κ) k ρ 1 * y (outAct κ ρ u)

/-- at a symmetric vector, `⟨y, J_H y⟩ = k! ⟨y, z⟩` -/
theorem qform_haarChoiW_of_symm (y : (Fin k → κ) × (Fin k → κ) → ℂ)
    (hy : ∀ π u, y (pairAct κ π u) = y u) :
    qform (haarChoiW κ k) y = ((Nat.factorial k : ℕ) : ℂ) * ∑ u, star (y u) * wgVec κ y u := by
  rw [qform_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_haarChoiW_mul, mul_left_comm]
  congr 1
  have h : ∀ σ τ : Perm (Fin k), Wg (Fintype.card κ) k τ σ * y (u.1 ∘ ⇑σ, u.2 ∘ ⇑τ)
      = Wg (Fintype.card κ) k (τ * σ⁻¹) 1 * y (outAct κ (τ * σ⁻¹) u) := by
    intro σ τ
    rw [Wg_apply_eq_Wg_one_right, ← hy σ⁻¹]
    congr 2
    simp only [pairAct_apply, outAct_apply, Perm.coe_mul]
    ext m
    · simp
    · rfl
  simp only [h]
  have h2 : ∀ σ : Perm (Fin k), ∑ τ : Perm (Fin k), Wg (Fintype.card κ) k (τ * σ⁻¹) 1 * y (outAct κ (τ * σ⁻¹) u)
      = ∑ ρ : Perm (Fin k), Wg (Fintype.card κ) k ρ 1 * y (outAct κ ρ u) := fun σ =>
    Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => rfl
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, wgVec]

/-- collapsing the sum over the column index against the indicators of `approxChoi` -/
theorem sum_approxChoi_mul (u : (Fin k → κ) × (Fin k → κ)) (y : (Fin k → κ) × (Fin k → κ) → ℂ) :
    ∑ v, approxChoi κ k u v * y v = ((Fintype.card κ : ℂ) ^ k)⁻¹ * ∑ σ : Perm (Fin k), y (pairAct κ σ u) := by
  simp only [approxChoi, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- at a symmetric vector, `⟨y, J_a y⟩ = k! D^{-k} Σ_u ȳ_u y_u` -/
theorem qform_approxChoi_of_symm (y : (Fin k → κ) × (Fin k → κ) → ℂ)
    (hy : ∀ π u, y (pairAct κ π u) = y u) :
    qform (approxChoi κ k) y
      = ((Nat.factorial k : ℕ) : ℂ) * ((Fintype.card κ : ℂ) ^ k)⁻¹ * ∑ u, star (y u) * y u := by
  rw [qform_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [sum_approxChoi_mul, hy, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### The Gram decomposition `y = D^k (z + e)` -/

omit [DecidableEq κ] in
theorem card_pos_of_nonempty [Nonempty κ] : 0 < Fintype.card κ := Fintype.card_pos

variable [Nonempty κ]

omit [DecidableEq κ] [Nonempty κ] in
/-- `Σ_μ gram(μ, 1) z(·, · ∘ μ) = y` for `z = Σ_ρ Wg(ρ, 1) y(·, · ∘ ρ)` (`gram · Wg = 1`, `k ≤ D`) -/
theorem sum_gram_wgVec (hk : k ≤ Fintype.card κ) (y : (Fin k → κ) × (Fin k → κ) → ℂ)
    (u : (Fin k → κ) × (Fin k → κ)) :
    ∑ μ : Perm (Fin k), gram (Fintype.card κ) k μ 1 * wgVec κ y (outAct κ μ u) = y u := by
  simp only [wgVec, Finset.mul_sum]
  have h1 : ∀ μ : Perm (Fin k), ∑ ρ : Perm (Fin k),
      gram (Fintype.card κ) k μ 1 * (Wg (Fintype.card κ) k ρ 1 * y (outAct κ ρ (outAct κ μ u)))
      = ∑ ν : Perm (Fin k), gram (Fintype.card κ) k 1 μ * Wg (Fintype.card κ) k μ ν * y (outAct κ ν u) := by
    intro μ
    refine Fintype.sum_equiv (Equiv.mulLeft μ) _ _ fun ρ => ?_
    show _ = gram (Fintype.card κ) k 1 μ * Wg (Fintype.card κ) k μ (μ * ρ) * y (outAct κ (μ * ρ) u)
    rw [gram_symm, ← Wg_mul_left μ ρ 1, mul_one, Wg_symm (d := Fintype.card κ) (μ * ρ) μ, mul_assoc]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ ν : Perm (Fin k), ∑ μ : Perm (Fin k),
      gram (Fintype.card κ) k 1 μ * Wg (Fintype.card κ) k μ ν * y (outAct κ ν u)
      = (gram (Fintype.card κ) k * Wg (Fintype.card κ) k) 1 ν * y (outAct κ ν u) := by
    intro ν
    rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [h2, gram_mul_Wg_of_le hk, Matrix.one_apply]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro ν _ hν
    simp [Ne.symm hν]
  · simp

/-- the off-diagonal part `e = Σ_{μ ≠ 1} (gram(μ, 1) / D^k) z(·, · ∘ μ)` -/
noncomputable def offVec (κ : Type*) [Fintype κ] (z : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (Fin k → κ) × (Fin k → κ) → ℂ :=
  fun u => ∑ μ ∈ Finset.univ.erase (1 : Perm (Fin k)),
    ((((Fintype.card κ : ℝ) ^ numCycles μ⁻¹ / (Fintype.card κ : ℝ) ^ k : ℝ) : ℂ)) * z (outAct κ μ u)

omit [DecidableEq κ] in
/-- `y = D^k (z + e)` -/
theorem eq_smul_add_offVec (hk : k ≤ Fintype.card κ) (y : (Fin k → κ) × (Fin k → κ) → ℂ)
    (u : (Fin k → κ) × (Fin k → κ)) :
    y u = (Fintype.card κ : ℂ) ^ k * (wgVec κ y u + offVec κ (wgVec κ y) u) := by
  have hD : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_nonempty (κ := κ)).ne'
  rw [← sum_gram_wgVec hk y u, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), offVec, mul_add,
    Finset.mul_sum]
  congr 1
  · rw [gram_apply_one, inv_one, numCycles_one, outAct_one]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [gram_apply_one]
    push_cast
    field_simp

/-- permuting the coordinates does not change the `L²` norm -/
theorem norm_toLp_comp_equiv {Y : Type*} [Fintype Y] (e : Y ≃ Y) (f : Y → ℂ) :
    ‖(WithLp.toLp 2 (f ∘ e) : EuclideanSpace ℂ Y)‖ = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ Y)‖ := by
  have h : ‖(WithLp.toLp 2 (f ∘ e) : EuclideanSpace ℂ Y)‖ ^ 2 = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ Y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e _ _ fun u => rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [DecidableEq κ] in
/-- `‖e‖ ≤ γ ‖z‖` -/
theorem norm_offVec_le (z : (Fin k → κ) × (Fin k → κ) → ℂ) :
    ‖(WithLp.toLp 2 (offVec κ z) : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))‖
      ≤ glueGamma (Fintype.card κ) k * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))‖ := by
  have hD : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (card_pos_of_nonempty (κ := κ))
  have hsum : (WithLp.toLp 2 (offVec κ z) : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))
      = ∑ μ ∈ Finset.univ.erase (1 : Perm (Fin k)),
          (((((Fintype.card κ : ℝ) ^ numCycles μ⁻¹ / (Fintype.card κ : ℝ) ^ k : ℝ) : ℂ)) •
            (WithLp.toLp 2 (z ∘ outAct κ μ) : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))) := by
    ext u
    simp [offVec, WithLp.ofLp_sum]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, norm_toLp_comp_equiv, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
  have h1 : ∀ μ : Perm (Fin k), |(Fintype.card κ : ℝ) ^ numCycles μ⁻¹ / (Fintype.card κ : ℝ) ^ k|
      = (Fintype.card κ : ℝ) ^ numCycles μ⁻¹ / (Fintype.card κ : ℝ) ^ k :=
    fun μ => abs_of_nonneg (by positivity)
  simp only [h1]
  rw [← Finset.sum_div, sum_ne_one_gram_eq (card_pos_of_nonempty (κ := κ)) k]
  field_simp

/-! ### The comparison -/

/-- the sum `Σ_u ȳ_u z_u` is the `EuclideanSpace` inner product -/
theorem sum_star_mul_eq_inner {Y : Type*} [Fintype Y] (y z : Y → ℂ) :
    ∑ u, star (y u) * z u = ⟪(WithLp.toLp 2 y : EuclideanSpace ℂ Y), WithLp.toLp 2 z⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

omit [DecidableEq κ] in
/-- with `z = wgVec y` and `e = offVec z`: `Σ ȳ y = D^{2k} ‖z + e‖²` and `Σ ȳ z = D^k ⟨z + e, z⟩` -/
theorem symm_identities (hk : k ≤ Fintype.card κ) (y : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (∑ u, star (y u) * y u).re = ((Fintype.card κ : ℝ) ^ k) ^ 2 *
        ‖(WithLp.toLp 2 (wgVec κ y) + WithLp.toLp 2 (offVec κ (wgVec κ y)) :
          EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))‖ ^ 2 ∧
      ∑ u, star (y u) * wgVec κ y u = (((Fintype.card κ : ℝ) ^ k : ℝ) : ℂ) *
        ⟪(WithLp.toLp 2 (wgVec κ y) + WithLp.toLp 2 (offVec κ (wgVec κ y)) :
          EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ))), WithLp.toLp 2 (wgVec κ y)⟫_ℂ := by
  set Z : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)) := WithLp.toLp 2 (wgVec κ y)
  set E : EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)) := WithLp.toLp 2 (offVec κ (wgVec κ y))
  have hY : (WithLp.toLp 2 y : EuclideanSpace ℂ _) = (((Fintype.card κ : ℝ) ^ k : ℝ) : ℂ) • (Z + E) := by
    ext u
    simp only [PiLp.smul_apply, PiLp.add_apply, Z, E, smul_eq_mul]
    rw [eq_smul_add_offVec hk y u]
    push_cast
    ring
  constructor
  · rw [sum_star_mul_eq_inner, ← RCLike.re_to_complex, inner_self_eq_norm_sq, hY, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  · rw [sum_star_mul_eq_inner, hY, inner_smul_left, Complex.conj_ofReal]

/-- the two quadratic forms in terms of `z` and `e` (after symmetrization) -/
theorem re_qform_identities (hk : k ≤ Fintype.card κ) (x : (Fin k → κ) × (Fin k → κ) → ℂ) :
    ((Nat.factorial k : ℝ) ^ 2 * (qform (approxChoi κ k) x).re
        = (Nat.factorial k : ℝ) * (Fintype.card κ : ℝ) ^ k *
          ‖(WithLp.toLp 2 (wgVec κ (symmVec (pairAct κ) x)) +
              WithLp.toLp 2 (offVec κ (wgVec κ (symmVec (pairAct κ) x))) :
            EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ)))‖ ^ 2) ∧
      ((Nat.factorial k : ℝ) ^ 2 * (qform (haarChoiW κ k) x).re
        = (Nat.factorial k : ℝ) * (Fintype.card κ : ℝ) ^ k *
          RCLike.re ⟪(WithLp.toLp 2 (wgVec κ (symmVec (pairAct κ) x)) +
              WithLp.toLp 2 (offVec κ (wgVec κ (symmVec (pairAct κ) x))) :
            EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ))),
            WithLp.toLp 2 (wgVec κ (symmVec (pairAct κ) x))⟫_ℂ) := by
  set y := symmVec (pairAct κ) x
  have hact : ∀ (π ρ : Perm (Fin k)) (u : (Fin k → κ) × (Fin k → κ)),
      pairAct κ π (pairAct κ ρ u) = pairAct κ (ρ * π) u := fun π ρ u => pairAct_pairAct κ π ρ u
  have hy : ∀ π u, y (pairAct κ π u) = y u := symmVec_act (pairAct κ) hact x
  obtain ⟨h1, h2⟩ := symm_identities hk y
  have hD : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_nonempty (κ := κ)).ne'
  have e2 : ((Nat.factorial k : ℕ) : ℂ) ^ 2 = (((Nat.factorial k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  constructor
  · have hA := qform_symmVec (pairAct κ) (approxChoi κ k) approxChoi_left approxChoi_right x
    rw [qform_approxChoi_of_symm y hy] at hA
    have e1 : ((Nat.factorial k : ℕ) : ℂ) * ((Fintype.card κ : ℂ) ^ k)⁻¹
        = (((Nat.factorial k : ℝ) * ((Fintype.card κ : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2] at hA
    have hA' := congrArg Complex.re hA
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1] at hA'
    rw [← hA']
    field_simp
  · have hH := qform_symmVec (pairAct κ) (haarChoiW κ k) haarChoiW_left haarChoiW_right x
    rw [qform_haarChoiW_of_symm y hy, h2] at hH
    have e3 : ((Nat.factorial k : ℕ) : ℂ) * ((((Fintype.card κ : ℝ) ^ k : ℝ) : ℂ) *
        ⟪(WithLp.toLp 2 (wgVec κ y) + WithLp.toLp 2 (offVec κ (wgVec κ y)) :
          EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ))), WithLp.toLp 2 (wgVec κ y)⟫_ℂ)
        = (((Nat.factorial k : ℝ) * (Fintype.card κ : ℝ) ^ k : ℝ) : ℂ) *
        ⟪(WithLp.toLp 2 (wgVec κ y) + WithLp.toLp 2 (offVec κ (wgVec κ y)) :
          EuclideanSpace ℂ ((Fin k → κ) × (Fin k → κ))), WithLp.toLp 2 (wgVec κ y)⟫_ℂ := by
      push_cast; ring
    rw [e3, e2] at hH
    have hH' := congrArg Complex.re hH
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hH'
    rw [← hH', RCLike.re_to_complex]

/-- **The Haar twirl dominates the approximate twirl** (SHH Lemma 1, lower half, via Gram/Gershgorin):
for `k ≤ D = card κ` and `γ(D, k) ≤ 1`, `re ⟨x, J_a x⟩ ≤ (1 + γ) re ⟨x, J_H x⟩`. -/
theorem re_qform_approxChoi_le (hk : k ≤ Fintype.card κ) (hγ : glueGamma (Fintype.card κ) k ≤ 1)
    (x : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (qform (approxChoi κ k) x).re ≤ (1 + glueGamma (Fintype.card κ) k) * (qform (haarChoiW κ k) x).re := by
  obtain ⟨h1, h2⟩ := re_qform_identities hk x
  have hineq := sq_norm_add_le_re_inner hγ (norm_offVec_le (κ := κ) (wgVec κ (symmVec (pairAct κ) x)))
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hD : (0 : ℝ) < (Fintype.card κ : ℝ) ^ k := by
    have := card_pos_of_nonempty (κ := κ); positivity
  have hc : 0 < (Nat.factorial k : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  rw [h1, mul_left_comm, h2]
  have := mul_le_mul_of_nonneg_left hineq (le_of_lt (mul_pos hf hD))
  linarith

/-- **The approximate twirl dominates the Haar twirl** (SHH Lemma 1, upper half, via Gram/Gershgorin):
for `k ≤ D = card κ` and `γ(D, k) ≤ 1`, `(1 - γ) re ⟨x, J_H x⟩ ≤ re ⟨x, J_a x⟩`. -/
theorem re_qform_haarChoiW_le (hk : k ≤ Fintype.card κ) (hγ : glueGamma (Fintype.card κ) k ≤ 1)
    (x : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (1 - glueGamma (Fintype.card κ) k) * (qform (haarChoiW κ k) x).re ≤ (qform (approxChoi κ k) x).re := by
  obtain ⟨h1, h2⟩ := re_qform_identities hk x
  have hineq := re_inner_le_sq_norm_add (glueGamma_nonneg _ k) hγ
    (norm_offVec_le (κ := κ) (wgVec κ (symmVec (pairAct κ) x)))
  have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hD : (0 : ℝ) < (Fintype.card κ : ℝ) ^ k := by
    have := card_pos_of_nonempty (κ := κ); positivity
  have hc : 0 < (Nat.factorial k : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hc
  rw [h1, mul_left_comm, h2]
  have := mul_le_mul_of_nonneg_left hineq (le_of_lt (mul_pos hf hD))
  linarith

end Region

end Rqc.Weingarten
