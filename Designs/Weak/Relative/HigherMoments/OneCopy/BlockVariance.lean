import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.Weingarten.SiteCasimir

/-!
# The variance of the Casimir operator of a part of an averaged block

A register consists of a region `σ` and a block `κ = γ × (μ × ν)`: `γ` is one site, `μ` the rest of the part of the
block that belongs to the region, `ν` one more site. Let `Y` be a unit vector that is invariant under all unitaries on
the block, and an eigenvector of the Casimir operator `V` of the whole register, with eigenvalue `v`, and of that of
`σ`. The Casimir operator `V_a` of `σ × γ × μ` has a distribution in `Y`. This file proves that its variance is at most
`43 |γ|⁶ v² / D²` with `D = |γ| |μ|`, and that its mean is at least `(1 - 1/D²) v`. The constant does not depend on `μ`,
on `σ`, or on the representation.

## Main results

* `exists_bilin_eq_trace`: a bilinear form on matrices that is invariant under conjugation by unitaries is
  `a tr h tr k + b tr (h k)`;
* `LieAction.pairB h k = ∑_u ρ(u ⊗ h) ρ(uᴴ ⊗ k)`, over the matrix units `u` of the region; all Casimir operators here
  are values or sums of values of it (`casOn_refl_eq_pairB`, `casOn_blockHat`, `cas_eq_sum_pairB`);
* `LieAction.sum_norm_pairB_sq_le`: `∑_{g, g'} ‖pairB g g'ᴴ Y‖² ≤ c² + 2 |κ| |σ| s c` over matrix units of the block;
* `LieAction.norm_sq_offDiag_le`: `‖F Y‖² ≤ 43 c² / M²` for `F = pairB f fᴴ`, `f = e₀₁ ⊗ 1` and `M = |μ × ν|`;
* **`LieAction.exists_mean_variance_le`**: the bound of the variance.

## Proof idea

The vectors `Y`, `F Y` and `V_a Y` are invariant under the unitaries on all or a part of the block. By
`exists_bilin_eq_trace` each of the forms `⟨Z, pairB h k Y⟩` has two parameters, and comparing its values at the
identity and at the matrix units expresses the variance by `⟨F Y, V_a Y⟩`, and this by `‖F Y‖²` and the square of the
mean. For `‖F Y‖` the terms of `F` with different phases are orthogonal, and by permutation symmetry they are as small
as the average over all matrix units.
-/

open Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

namespace Rqc.Weingarten

/-! ## Matrix units and traces -/

section Units

variable {δ δ₁ δ₂ : Type*} [Fintype δ] [DecidableEq δ] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]

theorem trace_single_one (i j : δ) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases h : i = j
  · rw [h, ite_eq_left rfl]
    exact Matrix.trace_single_eq_same j 1
  · rw [ite_eq_right h]
    exact Matrix.trace_single_eq_of_ne i j 1 h

theorem trace_single_mul_single_one (i j : δ) : (Matrix.single i j (1 : ℂ) * Matrix.single j i 1).trace = 1 := by
  rw [Matrix.trace_single_mul, one_smul, Matrix.single_apply_same]

omit [DecidableEq δ] [DecidableEq δ₁] in
theorem trace_embFst (f : δ ≃ δ₁ × δ₂) (M : Matrix δ₁ δ₁ ℂ) :
    (embFst f M).trace = M.trace * Fintype.card δ₂ := by
  have h : (embFst f M).trace = (M ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)).trace :=
    f.sum_comp fun x => (M ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) x x
  rw [h, Matrix.trace_kronecker, Matrix.trace_one]

/-- The values of `a tr h tr k + b tr (h k)` at the matrix units, summed. -/
theorem sum_units_form (a b : ℂ) :
    ∑ i : δ, ∑ j : δ, (a * ((Matrix.single i j (1 : ℂ)).trace * (Matrix.single j i (1 : ℂ)).trace) +
      b * (Matrix.single i j (1 : ℂ) * Matrix.single j i 1).trace) =
      a * Fintype.card δ + b * (Fintype.card δ : ℂ) ^ 2 := by
  have e : ∀ i j : δ, a * ((Matrix.single i j (1 : ℂ)).trace * (Matrix.single j i (1 : ℂ)).trace) +
      b * (Matrix.single i j (1 : ℂ) * Matrix.single j i 1).trace = (if i = j then a else 0) + b := fun i j => by
    rw [trace_single_mul_single_one, trace_single_one, trace_single_one]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq δ] in
/-- The same for the matrix units of a tensor factor. -/
theorem sum_units_form_embFst (f : δ ≃ δ₁ × δ₂) (a b : ℂ) :
    ∑ i : δ₁, ∑ j : δ₁, (a * ((embFst f (Matrix.single i j (1 : ℂ))).trace *
        (embFst f (Matrix.single j i (1 : ℂ))).trace) +
      b * (embFst f (Matrix.single i j (1 : ℂ)) * embFst f (Matrix.single j i 1)).trace) =
      a * (Fintype.card δ₁ * (Fintype.card δ₂ : ℂ) ^ 2) + b * ((Fintype.card δ₁ : ℂ) ^ 2 * Fintype.card δ₂) := by
  have h := sum_units_form (δ := δ₁) (a * (Fintype.card δ₂ : ℂ) ^ 2) (b * Fintype.card δ₂)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) (h.trans (by ring))
  rw [← embFst_mul, trace_embFst, trace_embFst, trace_embFst]
  ring

omit [Fintype δ₁] [Fintype δ₂] in
theorem single_prod_eq_kronecker (x y : δ₁ × δ₂) :
    Matrix.single x y (1 : ℂ) = Matrix.single x.1 y.1 1 ⊗ₖ Matrix.single x.2 y.2 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [Matrix.single_apply, Matrix.kronecker_apply, Prod.mk.injEq]
  by_cases h1 : x1 = a <;> by_cases h2 : x2 = b <;> by_cases h3 : y1 = a' <;> by_cases h4 : y2 = b' <;>
    simp [h1, h2, h3, h4]

theorem one_eq_sum_single : (1 : Matrix δ δ ℂ) = ∑ m, Matrix.single m m 1 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases h : i = j
    · rw [h, Matrix.one_apply_eq, Matrix.single_apply_same]
    · rw [Matrix.one_apply_ne h, Matrix.single_apply, ite_eq_right fun h' => h h'.2]
  · intro m _ hm
    rw [Matrix.single_apply, ite_eq_right fun h' => hm h'.1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem single_mul_single_one (i j k l : δ) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l 1 = if j = k then Matrix.single i l 1 else 0 := by
  by_cases h : j = k
  · rw [h, ite_eq_left rfl, Matrix.single_mul_single_same, one_mul]
  · rw [ite_eq_right h, Matrix.single_mul_single_of_ne _ _ _ _ h]

theorem sum_single_mul_single :
    ∑ g : δ × δ, Matrix.single g.1 g.2 (1 : ℂ) * Matrix.single g.2 g.1 1 = (Fintype.card δ : ℂ) • 1 := by
  simp only [Fintype.sum_prod_type, single_mul_single_one, ite_true, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, ← one_eq_sum_single, Nat.cast_smul_eq_nsmul]

theorem sum_single_mul_single' :
    ∑ g : δ × δ, Matrix.single g.2 g.1 (1 : ℂ) * Matrix.single g.1 g.2 1 = (Fintype.card δ : ℂ) • 1 := by
  rw [← sum_single_mul_single, ← (Equiv.prodComm δ δ).sum_comp]
  rfl

/-- Reordering a sum over four variables. -/
theorem sum_four_comm {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M] (F : A → B → A → B → M) :
    ∑ a, ∑ i, ∑ a', ∑ j, F a i a' j = ∑ i, ∑ j, ∑ a, ∑ a', F a i a' j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a, ∑ a', ∑ j, F a i a' j = ∑ a, ∑ j, ∑ a', F a i a' j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ a', F a i a' j := Finset.sum_comm

/-- A sum of nonnegative terms over the image of an injective map is at most the full sum. -/
theorem sum_comp_le_of_injective {A B : Type*} [Fintype A] [Fintype B] {j : A → B} (hj : Function.Injective j)
    {f : B → ℝ} (hf : ∀ b, 0 ≤ f b) : ∑ a, f (j a) ≤ ∑ b, f b := by
  have h : ∑ a, f (j a) = ∑ b ∈ Finset.univ.map ⟨j, hj⟩, f b := by
    rw [Finset.sum_map]
    rfl
  rw [h]
  exact Finset.sum_le_univ_sum_of_nonneg hf

end Units

/-! ## Invariant bilinear forms -/

/-- **Invariant bilinear forms.** A bilinear form on the matrices of size at least `2` that is invariant under
conjugation by unitaries is a combination of `tr h tr k` and `tr (h k)`. -/
theorem exists_bilin_eq_trace {δ : Type*} [Fintype δ] [DecidableEq δ] (hδ : 2 ≤ Fintype.card δ)
    (φ : Matrix δ δ ℂ →ₗ[ℂ] Matrix δ δ ℂ →ₗ[ℂ] ℂ)
    (hφ : ∀ (w : Matrix.unitaryGroup δ ℂ) (h k : Matrix δ δ ℂ),
      φ ((w : Matrix δ δ ℂ) * h * (w : Matrix δ δ ℂ)ᴴ) ((w : Matrix δ δ ℂ) * k * (w : Matrix δ δ ℂ)ᴴ) = φ h k) :
    ∃ a b : ℂ, ∀ h k, φ h k = a * (h.trace * k.trace) + b * (h * k).trace := by
  -- the form as the pairing with a matrix `T`
  let T : Matrix (δ × δ) (δ × δ) ℂ :=
    Matrix.of fun q p => φ (Matrix.single p.1 q.1 1) (Matrix.single p.2 q.2 1)
  have hT : ∀ h k, φ h k = (T * (h ⊗ₖ k)).trace := fun h k => by
    have e1 : φ h k = ∑ i, ∑ j, ∑ m, ∑ n, h i j * (k m n * φ (Matrix.single i j 1) (Matrix.single m n 1)) := by
      have eh : h = ∑ i, ∑ j, h i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single h]
        simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      have ek : k = ∑ i, ∑ j, k i j • Matrix.single i j (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single k]
        simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      have e4 : φ h = ∑ i, ∑ j, h i j • φ (Matrix.single i j 1) := by
        conv_lhs => rw [eh]
        simp only [map_sum, map_smul]
      have e5 : ∀ ψ : Matrix δ δ ℂ →ₗ[ℂ] ℂ, ψ k = ∑ m, ∑ n, k m n * ψ (Matrix.single m n 1) := fun ψ => by
        conv_lhs => rw [ek]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [e4, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul, e5, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    have e2 : (T * (h ⊗ₖ k)).trace = ∑ j, ∑ n, ∑ i, ∑ m,
        φ (Matrix.single i j 1) (Matrix.single m n 1) * (h i j * k m n) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
      rfl
    rw [e1, e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e3 : ∀ i, ∑ m, ∑ n, h i j * (k m n * φ (Matrix.single i j 1) (Matrix.single m n 1)) =
        ∑ n, ∑ m, φ (Matrix.single i j 1) (Matrix.single m n 1) * (h i j * k m n) := fun i => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
    simp only [e3]
    exact Finset.sum_comm
  have hinv : ∀ V : UGι δ, ((V : Matrix δ δ ℂ) ⊗ₖ (V : Matrix δ δ ℂ)) * T *
      ((V : Matrix δ δ ℂ) ⊗ₖ (V : Matrix δ δ ℂ))ᴴ = T := fun V => by
    -- `T` is determined by its values on the matrices `h ⊗ k`
    have key : ∀ h k : Matrix δ δ ℂ, (((V : Matrix δ δ ℂ) ⊗ₖ (V : Matrix δ δ ℂ)) * T *
        ((V : Matrix δ δ ℂ) ⊗ₖ (V : Matrix δ δ ℂ))ᴴ * (h ⊗ₖ k)).trace = (T * (h ⊗ₖ k)).trace := fun h k => by
      have h1 := hφ (star V) h k
      rw [hT, hT, coe_star_unitaryGroup, Matrix.conjTranspose_conjTranspose] at h1
      rw [← h1, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
        Matrix.mul_assoc (_ * T), Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    ext q p
    have h1 := key (Matrix.single p.1 q.1 1) (Matrix.single p.2 q.2 1)
    rw [← single_prod_eq_kronecker, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul, Matrix.trace_mul_comm,
      Matrix.trace_single_mul, one_smul] at h1
    exact h1
  obtain ⟨x, y, hxy⟩ := eq_of_invariantι T hinv hδ
  refine ⟨x, y, fun h k => ?_⟩
  rw [hT, hxy, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_kronecker, twirl2op_trace_swapOp_mul_kronecker, smul_eq_mul, smul_eq_mul]

namespace LieAction

variable {σ κ κ₁ κ₂ H : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
  [Fintype κ₂] [DecidableEq κ₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-! ## The bilinear operator of a region -/

/-- `h ↦ A ⊗ h` -/
def kronL (A : Matrix σ σ ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix (σ × κ) (σ × κ) ℂ where
  toFun h := A ⊗ₖ h
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_smul' _ _ := Matrix.kronecker_smul _ _ _

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
theorem kronL_apply (A : Matrix σ σ ℂ) (h : Matrix κ κ ℂ) : kronL A h = A ⊗ₖ h := rfl

variable (P : LieAction (σ × κ) H)

/-- `∑_u ρ(u ⊗ h) ρ(uᴴ ⊗ k)`, where `u` runs over the matrix units of the region `σ`. -/
def pairB : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ →ₗ[ℂ] (H →L[ℂ] H) :=
  ∑ u : σ × σ, P.rhoMul.compl₁₂ (kronL (Matrix.single u.1 u.2 1)) (kronL (Matrix.single u.2 u.1 1))

theorem pairB_apply (h k : Matrix κ κ ℂ) : P.pairB h k = ∑ u : σ × σ,
    P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ h) * P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ k) := by
  rw [pairB, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem pairB_eq_quadS (h k : Matrix κ κ ℂ) : P.pairB h k = P.quadS 1 h kᴴ := by
  rw [pairB_apply, quadS, inv_one, Complex.ofReal_one, one_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← P.map_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one,
    Matrix.conjTranspose_conjTranspose]

theorem commute_pairB_cas (h k : Matrix κ κ ℂ) : Commute (P.pairB h k) P.cas := by
  rw [pairB_eq_quadS]
  exact P.commute_quadS_cas 1 h kᴴ

/-- Conjugation by a unitary on the block conjugates both arguments. -/
theorem conj_pairB (w : Matrix.unitaryGroup κ ℂ) (h k : Matrix κ κ ℂ) :
    (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) * P.pairB h k *
      star (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) =
    P.pairB ((w : Matrix κ κ ℂ) * h * (w : Matrix κ κ ℂ)ᴴ) ((w : Matrix κ κ ℂ) * k * (w : Matrix κ κ ℂ)ᴴ) := by
  rw [pairB_eq_quadS, conj_quadS, pairB_eq_quadS]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem casOn_refl_eq_pairB : P.casOn (Equiv.refl (σ × κ)) = P.pairB 1 1 := by
  rw [casOn_eq_sum, pairB_apply, Fintype.sum_prod_type]
  rfl

/-- The region together with a tensor factor of the block, as a tensor factor of the register. -/
def blockHat (σ : Type*) (f : κ ≃ κ₁ × κ₂) : σ × κ ≃ (σ × κ₁) × κ₂ :=
  ((Equiv.refl σ).prodCongr f).trans (Equiv.prodAssoc σ κ₁ κ₂).symm

omit [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq σ] in
theorem embFst_blockHat (f : κ ≃ κ₁ × κ₂) (A : Matrix σ σ ℂ) (K : Matrix κ₁ κ₁ ℂ) :
    embFst (blockHat σ f) (A ⊗ₖ K) = A ⊗ₖ embFst f K := by
  ext x y
  exact mul_assoc (A x.1 y.1) _ _

theorem casOn_blockHat (f : κ ≃ κ₁ × κ₂) : P.casOn (blockHat σ f) =
    ∑ i : κ₁, ∑ j : κ₁, P.pairB (embFst f (Matrix.single i j 1)) (embFst f (Matrix.single j i 1)) := by
  rw [casOn_eq_sum]
  simp only [single_prod_eq_kronecker, embFst_blockHat, pairB_apply, Fintype.sum_prod_type]
  exact sum_four_comm fun a i a' j => P.rho (Matrix.single a a' (1 : ℂ) ⊗ₖ embFst f (Matrix.single i j 1)) *
    P.rho (Matrix.single a' a (1 : ℂ) ⊗ₖ embFst f (Matrix.single j i 1))

theorem cas_eq_sum_pairB :
    P.cas = ∑ i : κ, ∑ j : κ, P.pairB (Matrix.single i j 1) (Matrix.single j i 1) := by
  rw [cas]
  simp only [single_prod_eq_kronecker, pairB_apply, Fintype.sum_prod_type]
  exact sum_four_comm fun a i a' j => P.rho (Matrix.single a a' (1 : ℂ) ⊗ₖ Matrix.single i j 1) *
    P.rho (Matrix.single a' a (1 : ℂ) ⊗ₖ Matrix.single j i 1)

/-- The Casimir operator of the region commutes with the unitaries on the block. -/
theorem commute_R_block_casOn_refl (w : Matrix.unitaryGroup κ ℂ) :
    Commute (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) (P.casOn (Equiv.refl (σ × κ))) :=
  P.commute_R_embSnd_casOn _ w

/-- The Casimir operator of the region and a factor of the block commutes with the unitaries on that factor. -/
theorem commute_R_block_casOn_blockHat (f : κ ≃ κ₁ × κ₂) (w : Matrix.unitaryGroup κ₁ ℂ) :
    Commute (P.R (embSndU (Equiv.refl (σ × κ)) (embFstU f w)) : H →L[ℂ] H) (P.casOn (blockHat σ f)) := by
  have h : embSndU (Equiv.refl (σ × κ)) (embFstU f w) =
      embFstU (blockHat σ f) (embSndU (Equiv.refl (σ × κ₁)) w) :=
    Subtype.ext (embFst_blockHat f 1 (w : Matrix κ₁ κ₁ ℂ)).symm
  rw [h]
  exact P.commute_R_embFst_casOn _ _

/-! ## Fixed vectors and forms -/

omit [FiniteDimensional ℂ H] in
theorem star_apply_of_fixed (u : unitary (H →L[ℂ] H)) {x : H} (h : (u : H →L[ℂ] H) x = x) :
    star (u : H →L[ℂ] H) x = x := by
  calc star (u : H →L[ℂ] H) x = star (u : H →L[ℂ] H) ((u : H →L[ℂ] H) x) := by rw [h]
    _ = (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) x := rfl
    _ = x := by
      rw [Unitary.coe_star_mul_self]
      rfl

omit [FiniteDimensional ℂ H] in
theorem inner_unitary_apply (u : unitary (H →L[ℂ] H)) (x y : H) :
    ⟪(u : H →L[ℂ] H) x, (u : H →L[ℂ] H) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  change ⟪x, (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) y⟫_ℂ = _
  rw [Unitary.coe_star_mul_self]
  rfl

omit [FiniteDimensional ℂ H] in
theorem norm_unitary_apply (u : unitary (H →L[ℂ] H)) (x : H) : ‖(u : H →L[ℂ] H) x‖ = ‖x‖ := by
  have h := inner_unitary_apply u x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖(u : H →L[ℂ] H) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- On a vector that is fixed by a unitary on the block, conjugating both arguments is applying the unitary. -/
theorem pairB_conj_apply {w : Matrix.unitaryGroup κ ℂ} {Y : H}
    (hY : (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) Y = Y) (h k : Matrix κ κ ℂ) :
    P.pairB ((w : Matrix κ κ ℂ) * h * (w : Matrix κ κ ℂ)ᴴ) ((w : Matrix κ κ ℂ) * k * (w : Matrix κ κ ℂ)ᴴ) Y =
      (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) (P.pairB h k Y) := by
  rw [← conj_pairB, mul_apply_eq_comp, mul_apply_eq_comp, star_apply_of_fixed _ hY]

/-- **The forms `⟨Z, pairB h k Y⟩`.** Let `L r` and `L' r` be linear maps from matrices on `δ` to matrices on the block
that turn conjugation by `w` into conjugation by the unitary `Lu w`, and let `Z` and `Y` be fixed by all `Lu w`. Then
the sum of `⟨Z, pairB (L r h) (L' r k) Y⟩` over `r` is `a tr h tr k + b tr (h k)`. -/
theorem exists_form {δ ρ : Type*} [Fintype δ] [DecidableEq δ] [Fintype ρ] (hδ : 2 ≤ Fintype.card δ) {Z Y : H}
    (L L' : ρ → Matrix δ δ ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Lu : Matrix.unitaryGroup δ ℂ → Matrix.unitaryGroup κ ℂ)
    (hL : ∀ r (w : Matrix.unitaryGroup δ ℂ) h, L r ((w : Matrix δ δ ℂ) * h * (w : Matrix δ δ ℂ)ᴴ) =
      (Lu w : Matrix κ κ ℂ) * L r h * (Lu w : Matrix κ κ ℂ)ᴴ)
    (hL' : ∀ r (w : Matrix.unitaryGroup δ ℂ) h, L' r ((w : Matrix δ δ ℂ) * h * (w : Matrix δ δ ℂ)ᴴ) =
      (Lu w : Matrix κ κ ℂ) * L' r h * (Lu w : Matrix κ κ ℂ)ᴴ)
    (hZ : ∀ w, (P.R (embSndU (Equiv.refl (σ × κ)) (Lu w)) : H →L[ℂ] H) Z = Z)
    (hY : ∀ w, (P.R (embSndU (Equiv.refl (σ × κ)) (Lu w)) : H →L[ℂ] H) Y = Y) :
    ∃ a b : ℂ, ∀ h k, ∑ r, ⟪Z, P.pairB (L r h) (L' r k) Y⟫_ℂ = a * (h.trace * k.trace) + b * (h * k).trace := by
  let φ : Matrix δ δ ℂ →ₗ[ℂ] Matrix δ δ ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun h k => ∑ r, ⟪Z, P.pairB (L r h) (L' r k) Y⟫_ℂ)
      (fun h h' k => by
        simp only [map_add, LinearMap.add_apply, _root_.add_apply, inner_add_right, Finset.sum_add_distrib])
      (fun c h k => by
        simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, inner_smul_right, Finset.mul_sum, smul_eq_mul])
      (fun h k k' => by
        simp only [map_add, _root_.add_apply, inner_add_right, Finset.sum_add_distrib])
      (fun c h k => by
        simp only [map_smul, _root_.smul_apply, inner_smul_right, Finset.mul_sum, smul_eq_mul])
  have hφ : ∀ h k, φ h k = ∑ r, ⟪Z, P.pairB (L r h) (L' r k) Y⟫_ℂ := fun h k => rfl
  obtain ⟨a, b, hab⟩ := exists_bilin_eq_trace hδ φ fun w h k => by
    rw [hφ, hφ]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hL, hL', P.pairB_conj_apply (hY w)]
    conv_lhs => rw [← hZ w]
    exact inner_unitary_apply _ _ _
  exact ⟨a, b, fun h k => (hφ h k).symm.trans (hab h k)⟩

omit [FiniteDimensional ℂ H] in
/-- An operator that commutes with a unitary maps the fixed vectors of the unitary to fixed vectors. -/
theorem fixed_apply_of_commute {T : H →L[ℂ] H} {u : unitary (H →L[ℂ] H)} (h : Commute (u : H →L[ℂ] H) T) {x : H}
    (hx : (u : H →L[ℂ] H) x = x) : (u : H →L[ℂ] H) (T x) = T x := by
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp, hx]

/-! ## The Casimir operator of the region and a part of the block, minus its part on the region -/

/-- The Casimir operator of `σ × κ₁` minus `1/|κ₁|` times that of `σ`. -/
def blockT (f : κ ≃ κ₁ × κ₂) : H →L[ℂ] H :=
  P.casOn (blockHat σ f) - (Fintype.card κ₁ : ℂ)⁻¹ • P.casOn (Equiv.refl (σ × κ))

theorem blockT_apply (f : κ ≃ κ₁ × κ₂) (x : H) : P.blockT f x =
    P.casOn (blockHat σ f) x - (Fintype.card κ₁ : ℂ)⁻¹ • P.casOn (Equiv.refl (σ × κ)) x := rfl

theorem fixed_blockT_apply (f : κ ≃ κ₁ × κ₂) {Y : H} (w : Matrix.unitaryGroup κ₁ ℂ)
    (hY : (P.R (embSndU (Equiv.refl (σ × κ)) (embFstU f w)) : H →L[ℂ] H) Y = Y) :
    (P.R (embSndU (Equiv.refl (σ × κ)) (embFstU f w)) : H →L[ℂ] H) (P.blockT f Y) = P.blockT f Y :=
  fixed_apply_of_commute ((P.commute_R_block_casOn_blockHat f w).sub_right
    ((P.commute_R_block_casOn_refl _).smul_right _)) hY

/-- `tr(h₀ h₀ᴴ) ‖T Y‖² = (|κ₁|² - 1) ⟨T Y, pairB (h₀ ⊗ 1) (h₀ ⊗ 1)ᴴ Y⟩` for traceless `h₀`. -/
theorem trace_mul_inner_blockT (hκ : 2 ≤ Fintype.card κ₁) (f : κ ≃ κ₁ × κ₂) {Y : H}
    (hY : ∀ w, (P.R (embSndU (Equiv.refl (σ × κ)) w) : H →L[ℂ] H) Y = Y) {h₀ : Matrix κ₁ κ₁ ℂ} (h0 : h₀.trace = 0) :
    (h₀ * h₀ᴴ).trace * ⟪P.blockT f Y, P.blockT f Y⟫_ℂ =
      ((Fintype.card κ₁ : ℂ) ^ 2 - 1) * ⟪P.blockT f Y, P.pairB (embFst f h₀) (embFst f h₀)ᴴ Y⟫_ℂ := by
  obtain ⟨a, b, hab⟩ := P.exists_form (ρ := Unit) hκ (Z := P.blockT f Y) (Y := Y) (fun _ => embFst f)
    (fun _ => embFst f) (embFstU f) (fun _ w h => by rw [embFst_mul, embFst_mul, embFst_conjTranspose]; rfl)
    (fun _ w h => by rw [embFst_mul, embFst_mul, embFst_conjTranspose]; rfl)
    (fun w => P.fixed_blockT_apply f w (hY _)) (fun w => hY _)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hab
  have hd : (Fintype.card κ₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e1 : ⟪P.blockT f Y, P.casOn (blockHat σ f) Y⟫_ℂ =
      a * Fintype.card κ₁ + b * (Fintype.card κ₁ : ℂ) ^ 2 := by
    rw [casOn_blockHat, ← sum_units_form]
    simp only [_root_.sum_apply, inner_sum, hab]
  have e2 : ⟪P.blockT f Y, P.casOn (Equiv.refl (σ × κ)) Y⟫_ℂ =
      a * (Fintype.card κ₁ : ℂ) ^ 2 + b * Fintype.card κ₁ := by
    have h := hab 1 1
    rw [embFst_one, ← casOn_refl_eq_pairB, Matrix.mul_one, Matrix.trace_one] at h
    rw [h]
    ring
  have e3 := hab h₀ h₀ᴴ
  rw [embFst_conjTranspose, h0, zero_mul, mul_zero, zero_add] at e3
  have e4 : ⟪P.blockT f Y, P.blockT f Y⟫_ℂ = b * ((Fintype.card κ₁ : ℂ) ^ 2 - 1) := by
    conv_lhs => rw [P.blockT_apply f Y, inner_sub_right, inner_smul_right, ← P.blockT_apply f Y]
    rw [e1, e2]
    field_simp
    ring
  rw [e3, e4]
  ring

/-! ## The sum over all pairs of matrix units of the block -/

/-- `⟨φ, C φ⟩` is the sum of the squared norms of the images of `φ` under the matrix units. -/
theorem re_inner_cas {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : LieAction ι H) (φ : H) :
    (⟪φ, Q.cas φ⟫_ℂ).re = ∑ r : ι × ι, ‖Q.rho (Matrix.single r.1 r.2 1) φ‖ ^ 2 := by
  have h1 : ∀ a b : ι, ⟪φ, (Q.rho (Matrix.single a b 1) * Q.rho (Matrix.single b a 1)) φ⟫_ℂ =
      ((‖Q.rho (Matrix.single b a 1) φ‖ ^ 2 : ℝ) : ℂ) := fun a b => by
    rw [mul_apply_eq_comp, ← Q.inner_rho_conjTranspose, Matrix.conjTranspose_single, star_one,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [cas, _root_.sum_apply, inner_sum, h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem re_inner_casOn_refl (φ : H) : (⟪φ, P.casOn (Equiv.refl (σ × κ)) φ⟫_ℂ).re =
    ∑ r : σ × σ, ‖P.rho (Matrix.single r.1 r.2 (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) φ‖ ^ 2 :=
  (P.restrict (Equiv.refl (σ × κ))).re_inner_cas φ

/-- A sum over the matrix units of a product, as a double sum. -/
theorem sum_units_prod {M : Type*} [AddCommMonoid M] (f : Matrix (σ × κ) (σ × κ) ℂ → M) :
    ∑ r : (σ × κ) × (σ × κ), f (Matrix.single r.1 r.2 1) =
      ∑ u : σ × σ, ∑ g : κ × κ, f (Matrix.single u.1 u.2 1 ⊗ₖ Matrix.single g.1 g.2 1) := by
  simp only [Fintype.sum_prod_type, single_prod_eq_kronecker]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem sum_norm_units_sq {c : ℝ} {φ : H} (hφ : P.cas φ = (c : ℂ) • φ) :
    ∑ u : σ × σ, ∑ g : κ × κ, ‖P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) φ‖ ^ 2 =
      c * ‖φ‖ ^ 2 := by
  rw [← P.sum_norm_rho_single_sq hφ, sum_units_prod fun X => ‖P.rho X φ‖ ^ 2]
  exact (Equiv.prodComm σ σ).sum_comp fun u =>
    ∑ g : κ × κ, ‖P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) φ‖ ^ 2

theorem sum_norm_units_sq' {c : ℝ} {φ : H} (hφ : P.cas φ = (c : ℂ) • φ) :
    ∑ u : σ × σ, ∑ g : κ × κ, ‖P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) φ‖ ^ 2 =
      c * ‖φ‖ ^ 2 := by
  rw [← P.sum_norm_units_sq hφ]
  exact Finset.sum_congr rfl fun u _ => (Equiv.prodComm κ κ).sum_comp fun g =>
    ‖P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) φ‖ ^ 2

/-- Exchanging the two operators in an inner product costs a commutator. -/
theorem inner_rho_rho_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : LieAction ι H) (X X' : Matrix ι ι ℂ) (x y : H) :
    ⟪Q.rho X x, Q.rho X' y⟫_ℂ = ⟪Q.rho X'ᴴ x, Q.rho Xᴴ y⟫_ℂ + ⟪x, Q.rho (Xᴴ * X' - X' * Xᴴ) y⟫_ℂ := by
  have h1 : ⟪Q.rho X x, Q.rho X' y⟫_ℂ = ⟪x, Q.rho Xᴴ (Q.rho X' y)⟫_ℂ := by
    rw [← Q.inner_rho_conjTranspose Xᴴ, Matrix.conjTranspose_conjTranspose]
  rw [h1, Q.inner_rho_conjTranspose X', Q.map_lie, ← inner_add_right]
  congr 1
  rw [_root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, add_sub_cancel]

/-- The exchange summed over the matrix units of the block: the commutator acts on the region only. -/
theorem sum_inner_swap (u u' : σ × σ) (x y : H) :
    ∑ g : κ × κ, ⟪P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) x,
        P.rho (Matrix.single u'.1 u'.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) y⟫_ℂ =
      ∑ g : κ × κ, ⟪P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) x,
        P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) y⟫_ℂ +
      (Fintype.card κ : ℂ) * (⟪x, P.rho ((Matrix.single u.2 u.1 (1 : ℂ) * Matrix.single u'.1 u'.2 1) ⊗ₖ
          (1 : Matrix κ κ ℂ)) y⟫_ℂ -
        ⟪x, P.rho ((Matrix.single u'.1 u'.2 (1 : ℂ) * Matrix.single u.2 u.1 1) ⊗ₖ (1 : Matrix κ κ ℂ)) y⟫_ℂ) := by
  have h : ∀ g : κ × κ, ⟪P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) x,
        P.rho (Matrix.single u'.1 u'.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) y⟫_ℂ =
      ⟪P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) x,
        P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) y⟫_ℂ +
      (⟪x, P.rho (kronL (Matrix.single u.2 u.1 (1 : ℂ) * Matrix.single u'.1 u'.2 1)
          (Matrix.single g.2 g.1 1 * Matrix.single g.1 g.2 1)) y⟫_ℂ -
        ⟪x, P.rho (kronL (Matrix.single u'.1 u'.2 (1 : ℂ) * Matrix.single u.2 u.1 1)
          (Matrix.single g.1 g.2 1 * Matrix.single g.2 g.1 1)) y⟫_ℂ) := fun g => by
    rw [P.inner_rho_rho_swap]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
      map_sub, _root_.sub_apply, inner_sub_right, kronL_apply]
  have h1 : ∀ (A : Matrix σ σ ℂ) (B : κ × κ → Matrix κ κ ℂ), ∑ g, B g = (Fintype.card κ : ℂ) • 1 →
      ∑ g, ⟪x, P.rho (kronL A (B g)) y⟫_ℂ = (Fintype.card κ : ℂ) * ⟪x, P.rho (A ⊗ₖ (1 : Matrix κ κ ℂ)) y⟫_ℂ :=
    fun A B hB => by
      rw [← inner_sum, ← _root_.sum_apply, ← map_sum, ← map_sum, hB, map_smul, map_smul, _root_.smul_apply,
        inner_smul_right, kronL_apply]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1 _ _ sum_single_mul_single', h1 _ _ sum_single_mul_single, mul_sub]

omit [FiniteDimensional ℂ H] [CompleteSpace H] [DecidableEq σ] in
/-- The arithmetic-geometric mean inequality for a matrix of operators with small columns. -/
theorem sum_re_inner_le_of_columns {C : Type*} [Fintype C] {s : ℝ} (hs : 0 < s) (x : C → σ → H)
    (T : σ → σ → H →L[ℂ] H)
    (hT : ∀ c b', ∑ b, ‖T b b' (x c b')‖ ^ 2 ≤ Fintype.card σ * s ^ 2 * ‖x c b'‖ ^ 2) :
    ∑ c, ∑ b, ∑ b', (⟪x c b, T b b' (x c b')⟫_ℂ).re ≤ Fintype.card σ * s * ∑ c, ∑ b, ‖x c b‖ ^ 2 := by
  have key : ∀ y z : H, (⟪y, z⟫_ℂ).re ≤ s / 2 * ‖y‖ ^ 2 + 1 / (2 * s) * ‖z‖ ^ 2 := fun y z => by
    have h1 : (⟪y, z⟫_ℂ).re ≤ ‖y‖ * ‖z‖ := re_inner_le_norm (𝕜 := ℂ) y z
    have h2 : s / 2 * ‖y‖ ^ 2 + 1 / (2 * s) * ‖z‖ ^ 2 - ‖y‖ * ‖z‖ = 1 / (2 * s) * (s * ‖y‖ - ‖z‖) ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ 1 / (2 * s) * (s * ‖y‖ - ‖z‖) ^ 2 := by positivity
    linarith only [h1, h2, h3]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  calc ∑ b, ∑ b', (⟪x c b, T b b' (x c b')⟫_ℂ).re
      ≤ ∑ b, ∑ b', (s / 2 * ‖x c b‖ ^ 2 + 1 / (2 * s) * ‖T b b' (x c b')‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => key _ _
    _ = Fintype.card σ * (s / 2) * ∑ b, ‖x c b‖ ^ 2 + 1 / (2 * s) * ∑ b', ∑ b, ‖T b b' (x c b')‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun b b' => ‖T b b' (x c b')‖ ^ 2)]
        ring
    _ ≤ Fintype.card σ * (s / 2) * ∑ b, ‖x c b‖ ^ 2 +
          1 / (2 * s) * ∑ b', Fintype.card σ * s ^ 2 * ‖x c b'‖ ^ 2 := by
        gcongr with b' _
        exact hT c b'
    _ = Fintype.card σ * s * ∑ b, ‖x c b‖ ^ 2 := by
        rw [← Finset.mul_sum]
        field_simp
        ring

/-- **The sum over all pairs of matrix units.** Let the Casimir operator of the region be at most `|σ| s²` on the
eigenspace of the Casimir operator of everything with eigenvalue `c`. -/
theorem sum_norm_pairB_sq_le {c s : ℝ} (hs : 0 < s) {Y : H} (hY : P.cas Y = (c : ℂ) • Y)
    (hlow : ∀ ψ, P.cas ψ = (c : ℂ) • ψ →
      (⟪ψ, P.casOn (Equiv.refl (σ × κ)) ψ⟫_ℂ).re ≤ Fintype.card σ * s ^ 2 * ‖ψ‖ ^ 2) :
    ∑ g' : κ × κ, ∑ g : κ × κ, ‖P.pairB (Matrix.single g.1 g.2 1) (Matrix.single g'.1 g'.2 1) Y‖ ^ 2 ≤
      (c ^ 2 + 2 * Fintype.card κ * Fintype.card σ * s * c) * ‖Y‖ ^ 2 := by
  let y : κ × κ → σ × σ → H := fun g' u => P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g'.1 g'.2 1) Y
  have hy : ∀ g' u, P.cas (y g' u) = (c : ℂ) • y g' u := fun g' u => P.cas_rho_apply _ hY
  have hysum : ∑ g', ∑ u, ‖y g' u‖ ^ 2 = c * ‖Y‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact P.sum_norm_units_sq hY
  -- the operators of the region have small rows and columns on these vectors
  have hrow : ∀ g' u, ∑ r : σ × σ, ‖P.rho (Matrix.single r.1 r.2 (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u)‖ ^ 2 ≤
      Fintype.card σ * s ^ 2 * ‖y g' u‖ ^ 2 := fun g' u => by
    rw [← re_inner_casOn_refl]
    exact hlow _ (hy g' u)
  have hcol1 : ∀ g' u b', ∑ b, ‖P.rho (Matrix.single b b' (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u)‖ ^ 2 ≤
      Fintype.card σ * s ^ 2 * ‖y g' u‖ ^ 2 := fun g' u b' =>
    (sum_comp_le_of_injective (j := fun b : σ => (b, b')) (fun _ _ h => (Prod.mk.inj h).1)
      (f := fun r => ‖P.rho (Matrix.single r.1 r.2 (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u)‖ ^ 2)
      fun _ => by positivity).trans (hrow g' u)
  have hcol2 : ∀ g' u b', ∑ b, ‖P.rho (Matrix.single b' b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u)‖ ^ 2 ≤
      Fintype.card σ * s ^ 2 * ‖y g' u‖ ^ 2 := fun g' u b' =>
    (sum_comp_le_of_injective (j := fun b : σ => (b', b)) (fun _ _ h => (Prod.mk.inj h).2)
      (f := fun r => ‖P.rho (Matrix.single r.1 r.2 (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u)‖ ^ 2)
      fun _ => by positivity).trans (hrow g' u)
  -- expansion of the squared norms
  let m : κ × κ → σ × σ → σ × σ → κ × κ → ℝ := fun g' u u' g =>
    (⟪P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u),
      P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u')⟫_ℂ).re
  let k₁ : κ × κ → σ × σ → σ × σ → ℝ := fun g' u u' => (⟪y g' u,
    P.rho ((Matrix.single u.2 u.1 (1 : ℂ) * Matrix.single u'.1 u'.2 1) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u')⟫_ℂ).re
  let k₂ : κ × κ → σ × σ → σ × σ → ℝ := fun g' u u' => (⟪y g' u,
    P.rho ((Matrix.single u'.1 u'.2 (1 : ℂ) * Matrix.single u.2 u.1 1) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' u')⟫_ℂ).re
  have hexp : ∀ g' : κ × κ, ∑ g : κ × κ, ‖P.pairB (Matrix.single g.1 g.2 1) (Matrix.single g'.1 g'.2 1) Y‖ ^ 2 =
      ∑ u, ∑ u', ∑ g, m g' u u' g + Fintype.card κ * (∑ u, ∑ u', k₁ g' u u' - ∑ u, ∑ u', k₂ g' u u') := fun g' => by
    have e1 : ∀ g : κ × κ, ‖P.pairB (Matrix.single g.1 g.2 1) (Matrix.single g'.1 g'.2 1) Y‖ ^ 2 =
        ∑ u, ∑ u', (⟪P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) (y g' u),
          P.rho (Matrix.single u'.1 u'.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) (y g' u')⟫_ℂ).re := fun g => by
      have e2 : P.pairB (Matrix.single g.1 g.2 1) (Matrix.single g'.1 g'.2 1) Y =
          ∑ u : σ × σ, P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) (y g' u) := by
        rw [pairB_apply, _root_.sum_apply]
        rfl
      have e3 : ∀ z : H, ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := fun z => by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [e3, e2, sum_inner, Complex.re_sum]
      simp only [inner_sum, Complex.re_sum]
    simp only [e1]
    rw [Finset.sum_comm]
    have e4 : ∀ u u' : σ × σ, ∑ g : κ × κ,
        (⟪P.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) (y g' u),
          P.rho (Matrix.single u'.1 u'.2 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) (y g' u')⟫_ℂ).re =
        ∑ g, m g' u u' g + Fintype.card κ * (k₁ g' u u' - k₂ g' u u') := fun u u' => by
      have h := congrArg Complex.re (P.sum_inner_swap u u' (y g' u) (y g' u'))
      rw [Complex.re_sum, Complex.add_re, Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
        Complex.sub_re] at h
      exact h
    calc _ = ∑ u, ∑ u', (∑ g, m g' u u' g + Fintype.card κ * (k₁ g' u u' - k₂ g' u u')) :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u' _ => e4 u u'
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  -- the main term
  have hmain : ∀ g', ∑ u, ∑ u', ∑ g, m g' u u' g ≤ c * ∑ u, ‖y g' u‖ ^ 2 := fun g' => by
    let N : σ × σ → σ × σ → κ × κ → ℝ := fun u u' g =>
      ‖P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u)‖ ^ 2
    have hN : ∀ u, ∑ u', ∑ g, N u u' g = c * ‖y g' u‖ ^ 2 := fun u => P.sum_norm_units_sq' (hy g' u)
    calc ∑ u, ∑ u', ∑ g, m g' u u' g ≤ ∑ u, ∑ u', ∑ g, (1 / 2 * N u u' g + 1 / 2 * N u' u g) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => Finset.sum_le_sum fun g _ => by
            have h1 := re_inner_le_norm (𝕜 := ℂ)
              (P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u))
              (P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u'))
            refine h1.trans ?_
            have h2 := sq_nonneg (‖P.rho (Matrix.single u'.2 u'.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u)‖ -
              ‖P.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.2 g.1 1) (y g' u')‖)
            simp only [N]
            nlinarith only [h2]
      _ = 1 / 2 * ∑ u, ∑ u', ∑ g, N u u' g + 1 / 2 * ∑ u', ∑ u, ∑ g, N u' u g := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun u u' => ∑ g, N u' u g)]
      _ = c * ∑ u, ‖y g' u‖ ^ 2 := by
          simp only [hN, ← Finset.mul_sum]
          ring
  -- the two commutator terms
  have hk1 : ∑ g', ∑ u, ∑ u', k₁ g' u u' ≤ Fintype.card σ * s * (c * ‖Y‖ ^ 2) := by
    have h := sum_re_inner_le_of_columns (C := (κ × κ) × σ) hs (fun p b => y p.1 (p.2, b))
      (fun b b' => P.rho (Matrix.single b b' (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))) fun p b' => hcol1 p.1 (p.2, b') b'
    rw [← hysum]
    refine le_of_eq_of_le ?_ (h.trans_eq (by simp only [Fintype.sum_prod_type]))
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun g' _ => (Fintype.sum_prod_type _).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Fintype.sum_prod_type _).trans ?_
    refine (Finset.sum_eq_single a (fun a' _ ha => Finset.sum_eq_zero fun b' _ => ?_)
      fun h' => absurd (Finset.mem_univ _) h').trans (Finset.sum_congr rfl fun b' _ => ?_)
    · have e : Matrix.single b a (1 : ℂ) * Matrix.single a' b' 1 = 0 :=
        Matrix.single_mul_single_of_ne _ _ _ _ ha.symm _
      exact (congrArg (fun E : Matrix σ σ ℂ =>
        (⟪y g' (a, b), P.rho (E ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' (a', b'))⟫_ℂ).re) e).trans (by
          simp only [Matrix.zero_kronecker, map_zero, _root_.zero_apply, inner_zero_right, Complex.zero_re])
    · have e : Matrix.single b a (1 : ℂ) * Matrix.single a b' 1 = Matrix.single b b' 1 := by
        rw [Matrix.single_mul_single_same, one_mul]
      exact congrArg (fun E : Matrix σ σ ℂ =>
        (⟪y g' (a, b), P.rho (E ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' (a, b'))⟫_ℂ).re) e
  have hk2 : -∑ g', ∑ u, ∑ u', k₂ g' u u' ≤ Fintype.card σ * s * (c * ‖Y‖ ^ 2) := by
    have h := sum_re_inner_le_of_columns (C := (κ × κ) × σ) hs (fun p a => y p.1 (a, p.2))
      (fun a a' => -P.rho (Matrix.single a' a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))) fun p a' => by
        simp only [_root_.neg_apply, norm_neg]
        exact hcol2 p.1 (a', p.2) a'
    have e1 : ∀ g', ∑ u, ∑ u', k₂ g' u u' = ∑ b, ∑ a, ∑ a',
        (⟪y g' (a, b), P.rho (Matrix.single a' a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' (a', b))⟫_ℂ).re := fun g' => by
      refine ((Fintype.sum_prod_type _).trans Finset.sum_comm).trans ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type _).trans ?_
      refine Finset.sum_congr rfl fun a' _ => (Finset.sum_eq_single b (fun b' _ hb => ?_)
        fun h' => absurd (Finset.mem_univ _) h').trans ?_
      · have e : Matrix.single a' b' (1 : ℂ) * Matrix.single b a 1 = 0 :=
          Matrix.single_mul_single_of_ne _ _ _ _ hb _
        exact (congrArg (fun E : Matrix σ σ ℂ =>
          (⟪y g' (a, b), P.rho (E ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' (a', b'))⟫_ℂ).re) e).trans (by
            simp only [Matrix.zero_kronecker, map_zero, _root_.zero_apply, inner_zero_right, Complex.zero_re])
      · have e : Matrix.single a' b (1 : ℂ) * Matrix.single b a 1 = Matrix.single a' a 1 := by
          rw [Matrix.single_mul_single_same, one_mul]
        exact congrArg (fun E : Matrix σ σ ℂ =>
          (⟪y g' (a, b), P.rho (E ⊗ₖ (1 : Matrix κ κ ℂ)) (y g' (a', b))⟫_ℂ).re) e
    have e2 : ∑ p : (κ × κ) × σ, ∑ a, ‖y p.1 (a, p.2)‖ ^ 2 = ∑ g', ∑ u, ‖y g' u‖ ^ 2 :=
      (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun g' _ =>
        Finset.sum_comm.trans (Fintype.sum_prod_type fun u => ‖y g' u‖ ^ 2).symm)
    rw [e2, hysum] at h
    refine le_of_eq_of_le ?_ h
    simp only [e1, _root_.neg_apply, inner_neg_right, Complex.neg_re, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Fintype.sum_prod_type (fun p : (κ × κ) × σ => ∑ a, ∑ a', (⟪y p.1 (a, p.2),
      P.rho (Matrix.single a' a (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) (y p.1 (a', p.2))⟫_ℂ).re)).symm
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ g', ∑ u, ∑ u', ∑ g, m g' u u' g ≤ c * (c * ‖Y‖ ^ 2) := by
    rw [← hysum, Finset.mul_sum]
    exact Finset.sum_le_sum fun g' _ => hmain g'
  have h2 : (Fintype.card κ : ℝ) * (∑ g', ∑ u, ∑ u', k₁ g' u u' - ∑ g', ∑ u, ∑ u', k₂ g' u u') ≤
      Fintype.card κ * (2 * (Fintype.card σ * s * (c * ‖Y‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith only [hk1, hk2]) (Nat.cast_nonneg _)
  refine (add_le_add h1 h2).trans_eq ?_
  ring

/-! ## Conjugation of matrix units by permutations and phases -/

omit [Fintype σ] [DecidableEq σ] in
theorem permU_conj_single (π : Equiv.Perm κ) (a b : κ) :
    (permU π.symm : Matrix κ κ ℂ) * Matrix.single a b 1 * (permU π.symm : Matrix κ κ ℂ)ᴴ =
      Matrix.single (π a) (π b) 1 := by
  ext i j
  have h : ((permU π.symm : Matrix κ κ ℂ) * Matrix.single a b 1 * (permU π.symm : Matrix κ κ ℂ)ᴴ :
      Matrix κ κ ℂ) i j =
      Matrix.single a b (1 : ℂ) (π.symm i) (π.symm j) := by
    simp only [permU, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
      PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [h, Matrix.single_apply, Matrix.single_apply]
  simp only [Equiv.eq_symm_apply]

theorem phaseU_conj_single (k a b : κ) :
    (phaseU k : Matrix κ κ ℂ) * Matrix.single a b 1 * (phaseU k : Matrix κ κ ℂ)ᴴ =
      ((if a = k then Complex.I else 1) * star (if b = k then Complex.I else 1)) • Matrix.single a b 1 := by
  ext i j
  have h : ((phaseU k : Matrix κ κ ℂ) * Matrix.single a b 1 * (phaseU k : Matrix κ κ ℂ)ᴴ :
      Matrix κ κ ℂ) i j =
      (if i = k then Complex.I else 1) * Matrix.single a b (1 : ℂ) i j * star (if j = k then Complex.I else 1) := by
    simp only [phaseU, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  rw [h, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hij : a = i ∧ b = j
  · rw [ite_eq_left hij, hij.1, hij.2]
    ring
  · rw [ite_eq_right hij]
    ring

omit [FiniteDimensional ℂ H] in
/-- Eigenvectors of a unitary with different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_phases (u : unitary (H →L[ℂ] H)) {x y : H} {a b : ℂ} (hx : (u : H →L[ℂ] H) x = a • x)
    (hy : (u : H →L[ℂ] H) y = b • y) (hab : star a * b ≠ 1) : ⟪x, y⟫_ℂ = 0 := by
  have h := inner_unitary_apply u x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have h1 : (star a * b - 1) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hab)

section OffDiag

variable {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] (Q : LieAction (σ × (γ × δ)) H)
  (g₀ g₁ : γ)

/-- `pairB f fᴴ` for `f = e₀₁ ⊗ 1` on a block `γ × δ`. -/
def offDiag : H →L[ℂ] H :=
  Q.pairB (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix δ δ ℂ)) (Matrix.single g₁ g₀ (1 : ℂ) ⊗ₖ (1 : Matrix δ δ ℂ))

omit [Fintype σ] [DecidableEq σ] in
theorem kronL_conj (A : Matrix γ γ ℂ) (w : Matrix.unitaryGroup δ ℂ) (h : Matrix δ δ ℂ) :
    kronL A ((w : Matrix δ δ ℂ) * h * (w : Matrix δ δ ℂ)ᴴ) =
      (embSndU (Equiv.refl (γ × δ)) w : Matrix (γ × δ) (γ × δ) ℂ) * kronL A h *
        (embSndU (Equiv.refl (γ × δ)) w : Matrix (γ × δ) (γ × δ) ℂ)ᴴ := by
  rw [coe_embSndU, embSnd_refl, kronL_apply, kronL_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {Y : H}

/-- `offDiag Y` is invariant under the unitaries on `δ`. -/
theorem fixed_offDiag_apply (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) w) : H →L[ℂ] H) Y = Y)
    (w : Matrix.unitaryGroup δ ℂ) :
    (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) (embSndU (Equiv.refl (γ × δ)) w)) : H →L[ℂ] H) (Q.offDiag g₀ g₁ Y) =
      Q.offDiag g₀ g₁ Y := by
  have h : ∀ A : Matrix γ γ ℂ, (embSndU (Equiv.refl (γ × δ)) w : Matrix (γ × δ) (γ × δ) ℂ) * (A ⊗ₖ (1 : Matrix δ δ ℂ)) *
      (embSndU (Equiv.refl (γ × δ)) w : Matrix (γ × δ) (γ × δ) ℂ)ᴴ = A ⊗ₖ (1 : Matrix δ δ ℂ) := fun A => by
    have h1 := kronL_conj A w 1
    rw [Matrix.mul_one, mul_conjTranspose_self_of_mem_unitaryGroup w.2] at h1
    exact h1.symm
  rw [offDiag, ← Q.pairB_conj_apply (hY _), h, h]

/-- the part of `offDiag Y` with fixed diagonal matrix units on `δ` -/
def offDiagPart (Y : H) (m n : δ) : H :=
  Q.pairB (Matrix.single (g₀, m) (g₁, m) 1) (Matrix.single (g₁, n) (g₀, n) 1) Y

omit [Fintype σ] [DecidableEq σ] [Fintype γ] [Fintype δ] in
theorem single_kronecker_single_one (a b : γ) (m n : δ) :
    Matrix.single a b (1 : ℂ) ⊗ₖ Matrix.single m n (1 : ℂ) = Matrix.single (a, m) (b, n) 1 :=
  (single_prod_eq_kronecker (a, m) (b, n)).symm

theorem offDiag_apply_eq_sum (Y : H) : Q.offDiag g₀ g₁ Y = ∑ m, ∑ n, Q.offDiagPart g₀ g₁ Y m n := by
  have h : ∀ a b : γ, Matrix.single a b (1 : ℂ) ⊗ₖ (1 : Matrix δ δ ℂ) = ∑ m, Matrix.single (a, m) (b, m) 1 :=
    fun a b => by
    rw [← kronL_apply, one_eq_sum_single, map_sum]
    exact Finset.sum_congr rfl fun m _ => single_kronecker_single_one a b m m
  rw [offDiag, h, h]
  simp only [map_sum, LinearMap.sum_apply, _root_.sum_apply]
  exact Finset.sum_comm

variable {g₀ g₁}

/-- The parts with different matrix units are orthogonal to a part with `m ≠ n`. -/
theorem inner_offDiagPart_eq_zero (hg : g₀ ≠ g₁)
    (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) w) : H →L[ℂ] H) Y = Y) {m n m' n' : δ} (hmn : m ≠ n)
    (h : ¬ (m' = m ∧ n' = n)) : ⟪Q.offDiagPart g₀ g₁ Y m' n', Q.offDiagPart g₀ g₁ Y m n⟫_ℂ = 0 := by
  have hphase : ∀ (k p r : δ), (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) (phaseU (g₀, k))) : H →L[ℂ] H)
      (Q.offDiagPart g₀ g₁ Y p r) = ((if p = k then Complex.I else 1) * star (if r = k then Complex.I else 1)) •
        Q.offDiagPart g₀ g₁ Y p r := fun k p r => by
    rw [offDiagPart, ← Q.pairB_conj_apply (hY _), phaseU_conj_single, phaseU_conj_single, map_smul, map_smul,
      LinearMap.smul_apply, _root_.smul_apply, _root_.smul_apply, smul_smul]
    have h1 : ∀ x : δ, (((g₁, x) : γ × δ) = (g₀, k)) = False := fun x =>
      eq_false fun h' => hg (Prod.mk.inj h').1.symm
    have h2 : ∀ x : δ, (((g₀, x) : γ × δ) = (g₀, k)) = (x = k) := fun x =>
      propext ⟨fun h' => (Prod.mk.inj h').2, fun h' => by rw [h']⟩
    simp only [h1, h2, ite_false, star_one, mul_one, one_mul]
    rw [mul_comm]
  by_cases hm : m' = m
  · have hn : n' ≠ n := fun h' => h ⟨hm, h'⟩
    refine inner_eq_zero_of_phases _ (hphase n m' n') (hphase n m n) ?_
    rw [hm, ite_eq_right hmn, ite_eq_right hn, ite_eq_left rfl]
    simp [Complex.ext_iff]
  · refine inner_eq_zero_of_phases _ (hphase m m' n') (hphase m m n) ?_
    rw [ite_eq_right hm, ite_eq_left rfl, ite_eq_right hmn.symm]
    by_cases hn : n' = m
    · rw [ite_eq_left hn]
      simp [Complex.ext_iff]
      norm_num
    · rw [ite_eq_right hn]
      simp [Complex.ext_iff]

theorem inner_offDiag_offDiagPart (hg : g₀ ≠ g₁)
    (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) w) : H →L[ℂ] H) Y = Y) {m n : δ} (hmn : m ≠ n) :
    ⟪Q.offDiag g₀ g₁ Y, Q.offDiagPart g₀ g₁ Y m n⟫_ℂ = ((‖Q.offDiagPart g₀ g₁ Y m n‖ ^ 2 : ℝ) : ℂ) := by
  rw [offDiag_apply_eq_sum, sum_inner, Finset.sum_eq_single m]
  · rw [sum_inner, Finset.sum_eq_single n]
    · rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    · exact fun n' _ hn => Q.inner_offDiagPart_eq_zero hg hY hmn fun h => hn h.2
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro m' _ hm
    rw [sum_inner]
    exact Finset.sum_eq_zero fun n' _ => Q.inner_offDiagPart_eq_zero hg hY hmn fun h => hm h.1
  · exact fun h => absurd (Finset.mem_univ _) h

/-- By permutation symmetry, all pairs of matrix units of the same kind give the same norm. -/
theorem norm_pairB_eq_offDiagPart (hg : g₀ ≠ g₁)
    (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) w) : H →L[ℂ] H) Y = Y) {m n p r p' r' : δ} (hmn : m ≠ n)
    (hpr : p ≠ r) (hpr' : p' ≠ r') :
    ‖Q.pairB (Matrix.single (g₀, p) (g₁, p') 1) (Matrix.single (g₁, r') (g₀, r) 1) Y‖ =
      ‖Q.offDiagPart g₀ g₁ Y m n‖ := by
  obtain ⟨π₀, h1, h2⟩ := exists_perm_pair hmn hpr
  obtain ⟨π₁, h3, h4⟩ := exists_perm_pair hmn hpr'
  let π : Equiv.Perm (γ × δ) := Equiv.prodShear (Equiv.refl γ) fun g => if g = g₀ then π₀ else π₁
  have e0 : ∀ x, π (g₀, x) = (g₀, π₀ x) := fun x => by
    show (g₀, (if g₀ = g₀ then π₀ else π₁) x) = _
    rw [ite_eq_left rfl]
  have e1 : ∀ x, π (g₁, x) = (g₁, π₁ x) := fun x => by
    show (g₁, (if g₁ = g₀ then π₀ else π₁) x) = _
    rw [ite_eq_right hg.symm]
  have h := Q.pairB_conj_apply (hY (permU π.symm)) (Matrix.single (g₀, m) (g₁, m) 1) (Matrix.single (g₁, n) (g₀, n) 1)
  rw [permU_conj_single, permU_conj_single, e0, e0, e1, e1, h1, h2, h3, h4] at h
  rw [h, norm_unitary_apply]
  rfl

/-- **The off-diagonal part is small**: `‖offDiag Y‖² ≤ 43 c² / |δ|²`. -/
theorem norm_sq_offDiag_le (hg : g₀ ≠ g₁) (hδ : 2 ≤ Fintype.card δ) (hY1 : ‖Y‖ = 1)
    (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × δ))) w) : H →L[ℂ] H) Y = Y) {c : ℝ} (hc : 0 < c)
    (hcas : Q.cas Y = (c : ℂ) • Y)
    (hS : ∑ g' : (γ × δ) × (γ × δ), ∑ g : (γ × δ) × (γ × δ),
      ‖Q.pairB (Matrix.single g.1 g.2 1) (Matrix.single g'.1 g'.2 1) Y‖ ^ 2 ≤ 7 * c ^ 2) :
    ‖Q.offDiag g₀ g₁ Y‖ ^ 2 * (Fintype.card δ : ℝ) ^ 2 ≤ 43 * c ^ 2 := by
  obtain ⟨m, n, hmn⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card δ)
  set M : ℝ := (Fintype.card δ : ℝ) with hMdef
  have hM : 2 ≤ M := by
    rw [hMdef]
    exact_mod_cast hδ
  set F : H := Q.offDiag g₀ g₁ Y with hF
  set x : ℝ := ‖Q.offDiagPart g₀ g₁ Y m n‖ ^ 2 with hx
  -- the form `⟨F Y, pairB (e₀₁ ⊗ h) (e₁₀ ⊗ k) Y⟩`
  obtain ⟨a, b, hab⟩ := Q.exists_form (ρ := Unit) hδ (Z := F) (Y := Y) (fun _ => kronL (Matrix.single g₀ g₁ 1))
    (fun _ => kronL (Matrix.single g₁ g₀ 1)) (embSndU (Equiv.refl (γ × δ))) (fun _ w h => kronL_conj _ w h)
    (fun _ w h => kronL_conj _ w h) (Q.fixed_offDiag_apply g₀ g₁ hY) (fun w => hY _)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hab
  have ha : a = (x : ℂ) := by
    have h := hab (Matrix.single m m 1) (Matrix.single n n 1)
    rw [kronL_apply, kronL_apply, single_kronecker_single_one, single_kronecker_single_one, trace_single_one,
      trace_single_one, ite_eq_left rfl, ite_eq_left rfl, Matrix.single_mul_single_of_ne _ _ _ _ hmn, Matrix.trace_zero,
      mul_zero, add_zero, mul_one, mul_one] at h
    exact h.symm.trans (Q.inner_offDiag_offDiagPart hg hY hmn)
  have h1 : ((‖F‖ ^ 2 : ℝ) : ℂ) = a * (M : ℂ) ^ 2 + b * M := by
    have h := hab 1 1
    rw [Matrix.mul_one, Matrix.trace_one] at h
    have h' : ⟪F, F⟫_ℂ = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h']
    refine h.trans ?_
    rw [hMdef]
    push_cast
    ring
  -- the sum over the matrix units
  let W : ℝ := ∑ i : δ, ∑ j : δ, (⟪F, Q.pairB (Matrix.single (g₀, i) (g₁, j) 1) (Matrix.single (g₁, j) (g₀, i) 1)
      Y⟫_ℂ).re
  have h2 : W = (a * M + b * (M : ℂ) ^ 2).re := by
    have h := sum_units_form (δ := δ) a b
    rw [hMdef, Complex.ofReal_natCast, ← h]
    simp only [W, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hab, kronL_apply, kronL_apply, single_kronecker_single_one, single_kronecker_single_one]
  have hFcas : Q.cas F = (c : ℂ) • F := by
    have h := congrArg (fun T : H →L[ℂ] H => T Y) (Q.commute_pairB_cas
      (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix δ δ ℂ)) (Matrix.single g₁ g₀ (1 : ℂ) ⊗ₖ (1 : Matrix δ δ ℂ))).eq
    simp only [mul_apply_eq_comp, hcas, map_smul] at h
    exact h.symm
  -- a part of the matrix units of everything
  have hpart : ∀ φ : H, Q.cas φ = (c : ℂ) • φ → ∑ i : δ, ∑ j : δ, ∑ u : σ × σ,
      ‖Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1) φ‖ ^ 2 ≤ c * ‖φ‖ ^ 2 := fun φ hφ => by
    rw [← Q.sum_norm_units_sq hφ, ← Fintype.sum_prod_type fun p : δ × δ => ∑ u : σ × σ,
      ‖Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, p.2) (g₀, p.1) 1) φ‖ ^ 2, Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    exact sum_comp_le_of_injective (j := fun p : δ × δ => (((g₁, p.2) : γ × δ), ((g₀, p.1) : γ × δ)))
      (fun p p' h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).1).2)
      (f := fun g => ‖Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single g.1 g.2 1) φ‖ ^ 2) fun _ => by positivity
  have h3 : W ≤ M / (2 * c) * (c * ‖F‖ ^ 2) + c / (2 * M) * (c * ‖Y‖ ^ 2) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hpart F hFcas) (by positivity))
      (mul_le_mul_of_nonneg_left (hpart Y hcas) (by positivity)))
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, W]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [pairB_apply, _root_.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have e : ⟪F, (Q.rho (Matrix.single u.1 u.2 (1 : ℂ) ⊗ₖ Matrix.single (g₀, i) (g₁, j) 1) *
        Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1)) Y⟫_ℂ =
        ⟪Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1) F,
          Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1) Y⟫_ℂ := by
      rw [mul_apply_eq_comp, ← Q.inner_rho_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_one]
    rw [e]
    refine (re_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    set y₁ := ‖Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1) F‖
    set y₂ := ‖Q.rho (Matrix.single u.2 u.1 (1 : ℂ) ⊗ₖ Matrix.single (g₁, j) (g₀, i) 1) Y‖
    have h4 : M / (2 * c) * y₁ ^ 2 + c / (2 * M) * y₂ ^ 2 - y₁ * y₂ = 1 / (2 * c * M) * (M * y₁ - c * y₂) ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ 1 / (2 * c * M) * (M * y₁ - c * y₂) ^ 2 := by positivity
    linarith only [h4, h5]
  -- the number of pairs of matrix units of the same kind
  have h4 : ((M ^ 2 - M) ^ 2) * x ≤ 7 * c ^ 2 := by
    let A := ↥(Finset.univ : Finset δ).offDiag
    have hA : (Fintype.card A : ℝ) = M ^ 2 - M := by
      rw [Fintype.card_coe, Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, sq]
    let f : ((γ × δ) × (γ × δ)) × ((γ × δ) × (γ × δ)) → ℝ := fun p =>
      ‖Q.pairB (Matrix.single p.2.1 p.2.2 1) (Matrix.single p.1.1 p.1.2 1) Y‖ ^ 2
    let j : A × A → ((γ × δ) × (γ × δ)) × ((γ × δ) × (γ × δ)) := fun p =>
      (((g₁, p.2.1.2), (g₀, p.1.1.2)), ((g₀, p.1.1.1), (g₁, p.2.1.1)))
    have hj : Function.Injective j := by
      rintro ⟨⟨⟨p, r⟩, hp⟩, ⟨⟨p', r'⟩, hp'⟩⟩ ⟨⟨⟨s, t⟩, hs⟩, ⟨⟨s', t'⟩, hs'⟩⟩ h
      simp only [j, Prod.mk.injEq, true_and] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      rfl
    have h5 := (sum_comp_le_of_injective hj (f := f) fun _ => by positivity).trans
      ((Fintype.sum_prod_type f).trans_le hS)
    have h6 : ∀ p : A × A, f (j p) = x := fun p => by
      have hp := (Finset.mem_offDiag.1 p.1.2).2.2
      have hp' := (Finset.mem_offDiag.1 p.2.2).2.2
      exact congrArg (· ^ 2) (Q.norm_pairB_eq_offDiagPart hg hY hmn hp hp')
    simp only [h6, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, hA] at h5
    linarith only [h5]
  -- conclusion
  have hx0 : 0 ≤ x := by positivity
  have h1r : ‖F‖ ^ 2 = x * M ^ 2 + b.re * M := by
    have h := congrArg Complex.re h1
    rw [ha, Complex.ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
      mul_comm b,
      Complex.re_ofReal_mul] at h
    linarith only [h]
  have h2r : W = x * M + b.re * M ^ 2 := by
    rw [h2, ha, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, mul_comm b,
      Complex.re_ofReal_mul]
    ring
  have h3r : 2 * M * W ≤ M ^ 2 * ‖F‖ ^ 2 + c ^ 2 := by
    rw [hY1] at h3
    have h := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * M)
    refine h.trans_eq ?_
    field_simp
  -- `M W = x M² + (‖F‖² - x M²) M²`
  have h5 : ‖F‖ ^ 2 * M ^ 2 ≤ 2 * x * M ^ 2 * (M ^ 2 - 1) + c ^ 2 := by
    have h6 : M * W = x * M ^ 2 + (‖F‖ ^ 2 - x * M ^ 2) * M ^ 2 := by
      rw [h1r, h2r]
      ring
    linarith only [h3r, h6]
  have h6 : x * M ^ 2 * (M ^ 2 - 1) ≤ 3 * ((M ^ 2 - M) ^ 2 * x) := by
    have h7 : 0 ≤ x * M ^ 2 * (M - 1) * (2 * M - 4) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith only [hM])) (by linarith only [hM])
    linarith only [h7]
  linarith only [h4, h5, h6]

end OffDiag

/-! ## The variance -/

/-- the arithmetic of the variance bound: `x = |γ|`, `y = |μ|`, `z = |ν|` -/
theorem variance_arith {x y z A G B X t : ℝ} (hx : 1 < x) (hy : 1 ≤ y) (hz : 1 < z) (hB : 0 ≤ B)
    (h1 : A * ((y * z) ^ 2 - 1) = G * (y * (z ^ 2 - 1)) + y * z * t * (z * (t * ((x * y * z) ^ 2 - 1)) * (y ^ 2 - 1)))
    (h2 : y * X = ((x * y) ^ 2 - 1) * A) (hG : G ≤ (x ^ 2 - 1) * B) :
    X - (z * ((x * y) ^ 2 - 1) * t) ^ 2 ≤ x ^ 4 * B := by
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith only [hx]
  have hz2 : 0 < z ^ 2 - 1 := by nlinarith only [hz]
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hP : 0 < (y * z) ^ 2 - 1 := by
    rw [mul_pow]
    nlinarith only [hy2, hz2]
  have hQ : 0 < (x * y) ^ 2 - 1 := by
    rw [mul_pow]
    nlinarith only [hy2, hx2]
  -- multiply by `y (M² - 1)`
  have h3 : X * ((y * z) ^ 2 - 1) = ((x * y) ^ 2 - 1) * G * (z ^ 2 - 1) +
      ((x * y) ^ 2 - 1) * z ^ 2 * t ^ 2 * ((x * y * z) ^ 2 - 1) * (y ^ 2 - 1) := by
    have hy0 : y ≠ 0 := by linarith only [hy]
    refine mul_left_cancel₀ hy0 ?_
    calc y * (X * ((y * z) ^ 2 - 1)) = ((x * y) ^ 2 - 1) * (A * ((y * z) ^ 2 - 1)) := by
          rw [← mul_assoc, h2]
          ring
      _ = _ := by
          rw [h1]
          ring
  have h4 : (X - (z * ((x * y) ^ 2 - 1) * t) ^ 2) * ((y * z) ^ 2 - 1) = ((x * y) ^ 2 - 1) * (z ^ 2 - 1) * G -
      ((x * y) ^ 2 - 1) * z ^ 2 * t ^ 2 * ((x ^ 2 - 1) * (y ^ 2 * (z ^ 2 - 1))) := by
    rw [sub_mul, h3]
    ring
  have h5 : 0 ≤ ((x * y) ^ 2 - 1) * z ^ 2 * t ^ 2 * ((x ^ 2 - 1) * (y ^ 2 * (z ^ 2 - 1))) := by positivity
  have h6 : ((x * y) ^ 2 - 1) * (z ^ 2 - 1) * G ≤ ((x * y) ^ 2 - 1) * (z ^ 2 - 1) * ((x ^ 2 - 1) * B) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have h7 : ((x * y) ^ 2 - 1) * (z ^ 2 - 1) ≤ x ^ 2 * ((y * z) ^ 2 - 1) := by
    have h8 : 0 ≤ x ^ 2 * (y ^ 2 - 1) := mul_nonneg (by positivity) (by linarith only [hy2])
    have h9 : x ^ 2 * ((y * z) ^ 2 - 1) - ((x * y) ^ 2 - 1) * (z ^ 2 - 1) = x ^ 2 * (y ^ 2 - 1) + (z ^ 2 - 1) := by ring
    linarith only [h8, h9, hz2]
  have h8 : ((x * y) ^ 2 - 1) * (z ^ 2 - 1) * ((x ^ 2 - 1) * B) ≤ x ^ 2 * ((y * z) ^ 2 - 1) * (x ^ 2 * B) :=
    mul_le_mul h7 (mul_le_mul_of_nonneg_right (by linarith only) hB) (by positivity) (by positivity)
  refine le_of_mul_le_mul_right ?_ hP
  calc _ = _ := h4
    _ ≤ x ^ 2 * ((y * z) ^ 2 - 1) * (x ^ 2 * B) := by linarith only [h5, h6, h8]
    _ = _ := by ring

section Variance

variable {γ μ ν : Type*} [Fintype γ] [DecidableEq γ] [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  (Q : LieAction (σ × (γ × (μ × ν))) H)

/-- The part `γ × μ` of the block `γ × (μ × ν)`. -/
def blockFst (γ μ ν : Type*) : γ × (μ × ν) ≃ (γ × μ) × ν := (Equiv.prodAssoc γ μ ν).symm

omit [Fintype σ] [DecidableEq σ] [Fintype γ] [DecidableEq γ] [Fintype μ] [DecidableEq μ] [Fintype ν] in
theorem embFst_blockFst (A : Matrix γ γ ℂ) (B : Matrix μ μ ℂ) :
    embFst (blockFst γ μ ν) (A ⊗ₖ B) = A ⊗ₖ (B ⊗ₖ (1 : Matrix ν ν ℂ)) := by
  ext x y
  exact mul_assoc (A x.1 y.1) _ _

/-- the variance and the mean, before the bound of `offDiag` is inserted -/
theorem exists_mean_variance_aux [Nonempty μ] (hγ : 2 ≤ Fintype.card γ) (hν : 2 ≤ Fintype.card ν) {g₀ g₁ : γ}
    (hg : g₀ ≠ g₁) {Y : H} (hY1 : ‖Y‖ = 1)
    (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × (μ × ν)))) w) : H →L[ℂ] H) Y = Y) {c c₀ : ℝ}
    (hcas : Q.cas Y = (c : ℂ) • Y) (hc₀ : Q.casOn (Equiv.refl (σ × (γ × (μ × ν)))) Y = (c₀ : ℂ) • Y) :
    ∃ t : ℝ, t * ((Fintype.card γ * Fintype.card μ * Fintype.card ν : ℝ) ^ 2 - 1) =
        c - c₀ / (Fintype.card γ * Fintype.card μ * Fintype.card ν) ∧
      ‖Q.casOn (blockHat σ (blockFst γ μ ν)) Y -
          (((Fintype.card ν * ((Fintype.card γ * Fintype.card μ : ℝ) ^ 2 - 1) * t +
            c₀ / (Fintype.card γ * Fintype.card μ) : ℝ) : ℝ) : ℂ) • Y‖ ^ 2 ≤
        (Fintype.card γ : ℝ) ^ 4 * ‖Q.offDiag g₀ g₁ Y‖ ^ 2 := by
  set x : ℝ := (Fintype.card γ : ℝ) with hxdef
  set y : ℝ := (Fintype.card μ : ℝ) with hydef
  set z : ℝ := (Fintype.card ν : ℝ) with hzdef
  have hx : 1 < x := hxdef ▸ Nat.one_lt_cast.2 hγ
  have hy : 1 ≤ y := hydef ▸ Nat.one_le_cast.2 Fintype.card_pos
  have hz : 1 < z := hzdef ▸ Nat.one_lt_cast.2 hν
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hz0 : 0 < z := by linarith only [hz]
  have hxC : (x : ℂ) = Fintype.card γ := by rw [hxdef, Complex.ofReal_natCast]
  have hyC : (y : ℂ) = Fintype.card μ := by rw [hydef, Complex.ofReal_natCast]
  have hzC : (z : ℂ) = Fintype.card ν := by rw [hzdef, Complex.ofReal_natCast]
  have hx0C : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
  have hy0C : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
  have hz0C : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
  have hδcard : 2 ≤ Fintype.card (μ × ν) := by
    rw [Fintype.card_prod]
    exact hν.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hγμ : 2 ≤ Fintype.card (γ × μ) := by
    rw [Fintype.card_prod]
    exact hγ.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hκ : 2 ≤ Fintype.card (γ × (μ × ν)) := by
    rw [Fintype.card_prod]
    exact hγ.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hself : ∀ v : H, ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  set F : H := Q.offDiag g₀ g₁ Y with hF
  set Ta : H := Q.blockT (blockFst γ μ ν) Y with hTa
  set Tc : H := Q.blockT (Equiv.refl (γ × (μ × ν))) Y with hTc
  set N2 : ℝ := (x * y * z) ^ 2 - 1 with hN2
  have hN2pos : 0 < N2 := by
    have h1 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx.le hy
    have h2 : 1 < x * y * z := by nlinarith only [h1, hz]
    nlinarith only [h2]
  -- the form `⟨Y, pairB h k Y⟩`
  obtain ⟨a₁, b₁, h₁⟩ := Q.exists_form (ρ := Unit) hκ (Z := Y) (Y := Y) (fun _ => LinearMap.id)
      (fun _ => LinearMap.id) id
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun w => hY w) (fun w => hY w)
  simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.id_apply] at h₁
  have e1 : (c₀ : ℂ) = a₁ * (x * y * z) ^ 2 + b₁ * (x * y * z) := by
    have h := h₁ 1 1
    rw [← casOn_refl_eq_pairB, hc₀, inner_smul_right, hself, hY1, Matrix.mul_one, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_prod, one_pow, Complex.ofReal_one, mul_one] at h
    rw [h, hxC, hyC, hzC]
    push_cast
    ring
  have e2 : (c : ℂ) = a₁ * (x * y * z) + b₁ * (x * y * z) ^ 2 := by
    have h : ⟪Y, Q.cas Y⟫_ℂ = a₁ * Fintype.card (γ × (μ × ν)) + b₁ * (Fintype.card (γ × (μ × ν)) : ℂ) ^ 2 := by
      rw [cas_eq_sum_pairB, ← sum_units_form]
      simp only [_root_.sum_apply, inner_sum, h₁]
    rw [hcas, inner_smul_right, hself, hY1, Fintype.card_prod, Fintype.card_prod, one_pow, Complex.ofReal_one,
      mul_one] at h
    rw [h, hxC, hyC, hzC]
    push_cast
    ring
  have e3 : ⟪Y, F⟫_ℂ = b₁ * (y * z) := by
    have h := h₁ (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix (μ × ν) (μ × ν) ℂ))
      (Matrix.single g₁ g₀ (1 : ℂ) ⊗ₖ (1 : Matrix (μ × ν) (μ × ν) ℂ))
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_single_mul_single_one, trace_single_one, ite_eq_right hg, zero_mul, zero_mul, mul_zero, zero_add, one_mul,
        Matrix.one_mul,
      Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, ← hyC, ← hzC] at h
    exact h
  have e4 : ⟪Y, Q.casOn (blockHat σ (blockFst γ μ ν)) Y⟫_ℂ = a₁ * (x * y * z ^ 2) + b₁ * ((x * y) ^ 2 * z) := by
    have h := sum_units_form_embFst (blockFst γ μ ν) a₁ b₁
    rw [Fintype.card_prod, Nat.cast_mul, ← hxC, ← hyC, ← hzC] at h
    rw [casOn_blockHat, ← h]
    simp only [_root_.sum_apply, inner_sum, h₁]
  -- `b₁` is real
  let t : ℝ := (c - c₀ / (x * y * z)) / N2
  have ht : t * N2 = c - c₀ / (x * y * z) := div_mul_cancel₀ _ hN2pos.ne'
  have hb₁ : b₁ = (t : ℂ) := by
    have h : b₁ * (N2 : ℂ) = (t : ℂ) * (N2 : ℂ) := by
      rw [← Complex.ofReal_mul, ht, hN2]
      push_cast
      rw [e1, e2]
      field_simp
      ring
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hN2pos.ne') h
  -- the form `∑ ⟨F Y, pairB (e_ij ⊗ h) (e_ji ⊗ k) Y⟩`
  obtain ⟨a₂, b₂, h₂⟩ := Q.exists_form (ρ := γ × γ) hδcard (Z := F) (Y := Y) (fun r => kronL (Matrix.single r.1 r.2 1))
    (fun r => kronL (Matrix.single r.2 r.1 1)) (embSndU (Equiv.refl (γ × (μ × ν)))) (fun _ w h => kronL_conj _ w h)
    (fun _ w h => kronL_conj _ w h) (Q.fixed_offDiag_apply g₀ g₁ hY) (fun w => hY _)
  have hg0 : ⟪F, Y⟫_ℂ = ((y * z * t : ℝ) : ℂ) := by
    rw [← inner_conj_symm, e3, hb₁, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.conj_ofReal]
    congr 1
    ring
  have f1 : ⟪F, Q.casOn (blockHat σ (Equiv.refl (γ × (μ × ν)))) Y⟫_ℂ = a₂ * (y * z) ^ 2 + b₂ * (y * z) := by
    have h := h₂ 1 1
    rw [Matrix.mul_one, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, ← hyC, ← hzC] at h
    rw [casOn_blockHat, sq, ← h, Fintype.sum_prod_type]
    simp only [_root_.sum_apply, inner_sum]
    rfl
  have f2 : ⟪F, Q.casOn (blockHat σ (blockFst γ μ ν)) Y⟫_ℂ = a₂ * (y * z ^ 2) + b₂ * (y ^ 2 * z) := by
    have h := sum_units_form_embFst (Equiv.refl (μ × ν)) a₂ b₂
    rw [← hyC, ← hzC] at h
    rw [casOn_blockHat, ← h]
    simp only [← h₂, Fintype.sum_prod_type, _root_.sum_apply, inner_sum]
    refine (sum_four_comm fun i m j m' => ⟪F, Q.pairB (embFst (blockFst γ μ ν) (Matrix.single (i, m) (j, m') 1))
      (embFst (blockFst γ μ ν) (Matrix.single (j, m') (i, m) 1)) Y⟫_ℂ).trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [← single_kronecker_single_one, ← single_kronecker_single_one, embFst_blockFst, embFst_blockFst]
    rfl
  have f3 : (c : ℂ) * ((y * z * t : ℝ) : ℂ) = a₂ * (y * z) + b₂ * (y * z) ^ 2 := by
    have h := sum_units_form (δ := μ × ν) a₂ b₂
    rw [Fintype.card_prod, Nat.cast_mul, ← hyC, ← hzC] at h
    rw [← hg0, ← inner_smul_right, ← hcas, ← h, cas_eq_sum_pairB]
    simp only [← h₂, Fintype.sum_prod_type (α₁ := γ) (α₂ := γ), Fintype.sum_prod_type (α₁ := γ) (α₂ := μ × ν),
      _root_.sum_apply, inner_sum]
    refine (sum_four_comm fun i m j m' => ⟪F, Q.pairB (Matrix.single (i, m) (j, m') 1)
      (Matrix.single (j, m') (i, m) 1) Y⟫_ℂ).trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [← single_kronecker_single_one i j m m', ← single_kronecker_single_one j i m' m]
    rfl
  -- the two values of the trace identity
  have hfa : embFst (blockFst γ μ ν) (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix μ μ ℂ)) =
      Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix (μ × ν) (μ × ν) ℂ) := by
    rw [embFst_blockFst, Matrix.one_kronecker_one]
  have hstar₁ : (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix μ μ ℂ))ᴴ =
      Matrix.single g₁ g₀ (1 : ℂ) ⊗ₖ (1 : Matrix μ μ ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one]
  have hstar : (Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix (μ × ν) (μ × ν) ℂ))ᴴ =
      Matrix.single g₁ g₀ (1 : ℂ) ⊗ₖ (1 : Matrix (μ × ν) (μ × ν) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_one]
  have k1 : (y : ℂ) * ((‖Ta‖ ^ 2 : ℝ) : ℂ) = ((x * y : ℂ) ^ 2 - 1) * ⟪Ta, F⟫_ℂ := by
    have h := Q.trace_mul_inner_blockT hγμ (blockFst γ μ ν) hY (h₀ := Matrix.single g₀ g₁ (1 : ℂ) ⊗ₖ (1 : Matrix μ μ ℂ))
      (by rw [Matrix.trace_kronecker, trace_single_one, ite_eq_right hg, zero_mul])
    rw [hfa, hstar₁, hstar, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_single_mul_single_one, one_mul,
      Matrix.one_mul, Matrix.trace_one, hself, Fintype.card_prod, Nat.cast_mul, ← hxC, ← hyC] at h
    exact h
  have k2 : ((‖Tc‖ ^ 2 : ℝ) : ℂ) = ((x : ℂ) ^ 2 - 1) * ⟪Tc, F⟫_ℂ := by
    have h := Q.trace_mul_inner_blockT hγ (Equiv.refl (γ × (μ × ν))) hY (h₀ := Matrix.single g₀ g₁ (1 : ℂ))
      (by rw [trace_single_one, ite_eq_right hg])
    rw [Matrix.conjTranspose_single, star_one, trace_single_mul_single_one, one_mul, hself, ← hxC, embFst_refl,
      hstar] at h
    exact h
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith only [hx]
  have hxy2 : 0 < (x * y) ^ 2 - 1 := by
    have h1 : 1 < x * y := by nlinarith only [hx, hy]
    nlinarith only [h1]
  let A : ℝ := y * ‖Ta‖ ^ 2 / ((x * y) ^ 2 - 1)
  let G : ℝ := ‖Tc‖ ^ 2 / (x ^ 2 - 1)
  have hA : ⟪F, Ta⟫_ℂ = (A : ℂ) := by
    have h : ⟪Ta, F⟫_ℂ = (A : ℂ) := by
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hxy2.ne') ?_
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hxy2.ne', Complex.ofReal_mul, k1]
      push_cast
      ring
    rw [← inner_conj_symm, h, Complex.conj_ofReal]
  have hGre : ⟪Tc, F⟫_ℂ = (G : ℂ) := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx2.ne') ?_
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hx2.ne', k2]
    push_cast
    ring
  have hG : ⟪F, Tc⟫_ℂ = (G : ℂ) := by rw [← inner_conj_symm, hGre, Complex.conj_ofReal]
  have hGle : G ≤ (x ^ 2 - 1) * ‖F‖ ^ 2 := by
    have h1 : G ≤ ‖Tc‖ * ‖F‖ := by
      have h := re_inner_le_norm (𝕜 := ℂ) Tc F
      rw [hGre] at h
      exact h
    have h2 : G * (x ^ 2 - 1) = ‖Tc‖ ^ 2 := div_mul_cancel₀ _ hx2.ne'
    have h3 : ‖Tc‖ ^ 2 ≤ ((x ^ 2 - 1) * ‖F‖) ^ 2 := by
      have h4 : ‖Tc‖ ^ 2 ≤ (x ^ 2 - 1) * (‖Tc‖ * ‖F‖) := by
        rw [← h2, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 hx2.le
      nlinarith only [h4, sq_nonneg (‖Tc‖ - (x ^ 2 - 1) * ‖F‖)]
    refine le_of_mul_le_mul_right ?_ hx2
    rw [h2]
    linarith only [h3]
  -- the inner products in terms of the two parameters
  have l1 : (A : ℂ) = a₂ * (y * z ^ 2) + b₂ * (y ^ 2 * z) - c₀ / (x * y) * (y * z * t) := by
    rw [← hA, hTa, blockT_apply, inner_sub_right, f2, inner_smul_right, hc₀, inner_smul_right, hg0, Fintype.card_prod,
      Nat.cast_mul, ← hxC, ← hyC]
    push_cast
    ring
  have l2 : (G : ℂ) = a₂ * (y * z) ^ 2 + b₂ * (y * z) - c₀ / x * (y * z * t) := by
    rw [← hG, hTc, blockT_apply, inner_sub_right, f1, inner_smul_right, hc₀, inner_smul_right, hg0, ← hxC]
    push_cast
    ring
  have l3 : A * ((y * z) ^ 2 - 1) =
      G * (y * (z ^ 2 - 1)) + y * z * t * (z * (t * ((x * y * z) ^ 2 - 1)) * (y ^ 2 - 1)) := by
    have h3 : (t : ℂ) * ((x * y * z) ^ 2 - 1) = c - c₀ / (x * y * z) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) ht
      rw [hN2] at h
      push_cast at h
      exact h
    have h : ((A * ((y * z) ^ 2 - 1) : ℝ) : ℂ) =
        ((G * (y * (z ^ 2 - 1)) + y * z * t * (z * (t * ((x * y * z) ^ 2 - 1)) * (y ^ 2 - 1)) : ℝ) : ℂ) := by
      push_cast
      push_cast at f3
      rw [h3, l1, l2]
      have h4 : (c : ℂ) * (y * z * t) = a₂ * (y * z) + b₂ * (y * z) ^ 2 := f3
      have h5 : ∀ r : ℂ, y * z * t * (z * (c - r) * ((y : ℂ) ^ 2 - 1)) =
          z * ((y : ℂ) ^ 2 - 1) * ((c : ℂ) * (y * z * t)) - y * z * t * (z * r * ((y : ℂ) ^ 2 - 1)) := fun r => by ring
      rw [h5, h4]
      field_simp
      ring
    exact Complex.ofReal_injective h
  have l4 : y * ‖Ta‖ ^ 2 = ((x * y) ^ 2 - 1) * A := (mul_div_cancel₀ _ hxy2.ne').symm
  have l5 := variance_arith hx hy hz (sq_nonneg ‖F‖) l3 l4 hGle
  -- the mean
  have l6 : ⟪Y, Ta⟫_ℂ = ((z * ((x * y) ^ 2 - 1) * t : ℝ) : ℂ) := by
    rw [hTa, blockT_apply, inner_sub_right, e4, inner_smul_right, hc₀, inner_smul_right, hself, hY1, Fintype.card_prod,
      Nat.cast_mul, ← hxC, ← hyC, e1, hb₁]
    push_cast
    field_simp
    ring
  refine ⟨t, ht, ?_⟩
  set m : ℝ := z * ((x * y) ^ 2 - 1) * t with hm
  have l7 : Q.casOn (blockHat σ (blockFst γ μ ν)) Y - (((m + c₀ / (x * y) : ℝ) : ℝ) : ℂ) • Y = Ta - (m : ℂ) • Y := by
    rw [hTa, blockT_apply, hc₀, smul_smul, Fintype.card_prod, Nat.cast_mul, ← hxC, ← hyC, sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  rw [l7]
  have l8 : ‖Ta - (m : ℂ) • Y‖ ^ 2 = ‖Ta‖ ^ 2 - m ^ 2 := by
    have h : ⟪Ta, Y⟫_ℂ = (m : ℂ) := by rw [← inner_conj_symm, l6, Complex.conj_ofReal]
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, h, RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      norm_smul, hY1, Complex.norm_real, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [l8]
  exact l5

/-- **The mean and the variance of the Casimir operator of a part of an averaged block.** Let `Y` be a unit vector that
is invariant under the unitaries on the block `γ × μ × ν`, with eigenvalue `c` for the Casimir operator of everything
and `c₀` for that of `σ`. Let the Casimir operator of `σ` be at most `|σ| s²` on the eigenspace of the Casimir operator
of everything with eigenvalue `c`, where `|κ| |σ| s ≤ 3 c`. Then in `Y` the Casimir operator of `σ × γ × μ` has mean at
least `(1 - 1/D²) c / |ν|`, with `D = |γ| |μ|`, and variance at most `43 |γ|⁴ c² / |μ × ν|²`. -/
theorem exists_mean_variance_le [Nonempty μ] (hγ : 2 ≤ Fintype.card γ) (hν : 2 ≤ Fintype.card ν) {Y : H}
    (hY1 : ‖Y‖ = 1) (hY : ∀ w, (Q.R (embSndU (Equiv.refl (σ × (γ × (μ × ν)))) w) : H →L[ℂ] H) Y = Y) {c c₀ s : ℝ}
    (hc : 0 < c) (h₀ : 0 ≤ c₀) (hs : 0 < s) (hcas : Q.cas Y = (c : ℂ) • Y)
    (hc₀ : Q.casOn (Equiv.refl (σ × (γ × (μ × ν)))) Y = (c₀ : ℂ) • Y)
    (hlow : ∀ ψ, Q.cas ψ = (c : ℂ) • ψ → (⟪ψ, Q.casOn (Equiv.refl (σ × (γ × (μ × ν)))) ψ⟫_ℂ).re ≤
      Fintype.card σ * s ^ 2 * ‖ψ‖ ^ 2)
    (hsc : (Fintype.card (γ × (μ × ν)) : ℝ) * Fintype.card σ * s ≤ 3 * c) :
    ∃ m : ℝ, (1 - 1 / (Fintype.card γ * Fintype.card μ : ℝ) ^ 2) * (c / Fintype.card ν) ≤ m ∧
      ‖Q.casOn (blockHat σ (blockFst γ μ ν)) Y - (m : ℂ) • Y‖ ^ 2 ≤
        43 * (Fintype.card γ : ℝ) ^ 4 * c ^ 2 / (Fintype.card μ * Fintype.card ν : ℝ) ^ 2 := by
  obtain ⟨g₀, g₁, hg⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card γ)
  obtain ⟨t, ht, hvar⟩ := Q.exists_mean_variance_aux hγ hν hg hY1 hY hcas hc₀
  have hδcard : 2 ≤ Fintype.card (μ × ν) := by
    rw [Fintype.card_prod]
    exact hν.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hF := Q.norm_sq_offDiag_le hg hδcard hY1 hY hc hcas (by
    refine (Q.sum_norm_pairB_sq_le hs hcas hlow).trans ?_
    rw [hY1]
    have h := mul_le_mul_of_nonneg_right hsc hc.le
    linarith only [h])
  rw [Fintype.card_prod, Nat.cast_mul] at hF
  set x : ℝ := (Fintype.card γ : ℝ) with hxdef
  set y : ℝ := (Fintype.card μ : ℝ) with hydef
  set z : ℝ := (Fintype.card ν : ℝ) with hzdef
  have hx : 1 < x := hxdef ▸ Nat.one_lt_cast.2 hγ
  have hy : 1 ≤ y := hydef ▸ Nat.one_le_cast.2 Fintype.card_pos
  have hz : 1 < z := hzdef ▸ Nat.one_lt_cast.2 hν
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hz0 : 0 < z := by linarith only [hz]
  refine ⟨z * ((x * y) ^ 2 - 1) * t + c₀ / (x * y), ?_, hvar.trans ?_⟩
  · have hD : 1 < x * y := by nlinarith only [hx, hy]
    have hN : 1 < x * y * z := by nlinarith only [hD, hz]
    have hD2 : 0 < (x * y) ^ 2 - 1 := by nlinarith only [hD]
    have hN2 : 0 < (x * y * z) ^ 2 - 1 := by nlinarith only [hN]
    have h1 : t = (c - c₀ / (x * y * z)) / ((x * y * z) ^ 2 - 1) := by
      rw [← ht, mul_div_cancel_right₀ _ hN2.ne']
    have h2 : z * ((x * y) ^ 2 - 1) * t + c₀ / (x * y) - (1 - 1 / (x * y) ^ 2) * (c / z) =
        c * ((x * y) ^ 2 - 1) / ((x * y * z) ^ 2 * z * ((x * y * z) ^ 2 - 1)) * z ^ 2 +
        c₀ / (x * y) * (((x * y * z) ^ 2 - (x * y) ^ 2) / ((x * y * z) ^ 2 - 1)) := by
      rw [h1]
      have hu0 : x * y ≠ 0 := by positivity
      have hz0' : z ≠ 0 := hz0.ne'
      obtain ⟨u, hu⟩ : ∃ u, u = x * y := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, w = (u * z) ^ 2 - 1 := ⟨_, rfl⟩
      have hw0 : w ≠ 0 := by
        rw [hw, hu]
        exact hN2.ne'
      rw [← hu] at hu0
      rw [← hu, ← hw]
      field_simp
      rw [hw]
      ring
    have h3 : 0 ≤ (x * y * z) ^ 2 - (x * y) ^ 2 := by
      have h4 : (x * y * z) ^ 2 - (x * y) ^ 2 = (x * y) ^ 2 * (z ^ 2 - 1) := by ring
      rw [h4]
      exact mul_nonneg (by positivity) (by nlinarith only [hz])
    have h5 : 0 ≤ c * ((x * y) ^ 2 - 1) / ((x * y * z) ^ 2 * z * ((x * y * z) ^ 2 - 1)) * z ^ 2 +
        c₀ / (x * y) * (((x * y * z) ^ 2 - (x * y) ^ 2) / ((x * y * z) ^ 2 - 1)) := by positivity
    linarith only [h2, h5]
  · have h1 : ‖Q.offDiag g₀ g₁ Y‖ ^ 2 ≤ 43 * c ^ 2 / (y * z) ^ 2 := (le_div_iff₀ (by positivity)).2 hF
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring

end Variance

end LieAction

end Rqc.Weingarten

end
