import RqcLean.Channel.PositiveLink
import RqcLean.Haar.MatrixIntegral

/-!
# The positive link of a rank-one operator, and averages of linear maps

Two facts used by the averaging step of the Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`, §3.3,
eqs. (3.21)–(3.23)).

* **The link of a unitary channel is a conjugation.** For `X = |V⟩⟩⟨⟨V|`, the map `Γ_X` is `Y ↦ V Y V†`, so its
  trace adjoint is `Z ↦ V† Z V` and the link `(Γ_X† ⊗ id)(Ξ)` of `RqcLean/Channel/PositiveLink.lean` is
  `(V ⊗ 1 ⊗ 1)† Ξ (V ⊗ 1 ⊗ 1)` (`linkMapL_vecProj`).
* **Linear maps commute with entrywise integrals.** For a `ℂ`-linear map `Φ` between matrix spaces and a continuous
  `F` on a compact probability space, `Φ (∫ F) = ∫ Φ ∘ F` (`linearMap_mint`, with `mint` of
  `RqcLean/Haar/MatrixIntegral.lean`).

## Main results

* `linkMapL_smul`: `L(c X) = c L(X)`;
* `linkMapL_vecProj`: `linkMapL |V⟩⟩⟨⟨V| Ξ = ((V ⊗ 1) ⊗ 1)ᴴ Ξ ((V ⊗ 1) ⊗ 1)`;
* `linearMap_eq_sum_single`: `Φ X = ∑ᵢⱼ Xᵢⱼ Φ(Eᵢⱼ)`;
* `linearMap_mint`: `Φ (mint μ F) = mint μ (Φ ∘ F)`;
* `mint_kronecker_one`: `mint μ F ⊗ 1 = mint μ (F ⊗ 1)`;
* `mint_mul_right_eq_self`: `mint μ (fun U => F (U V)) = mint μ F` for a right-invariant `μ`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-! ## The link of a rank-one operator -/

section Link

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

omit [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- The link is homogeneous in `X`: `L(c X) = c L(X)`. -/
theorem linkMapL_smul (c : ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    linkMapL (c • X) Ξ = c • linkMapL X Ξ := by
  ext ⟨⟨a', c₁⟩, s⟩ ⟨⟨a, c₂⟩, s'⟩
  simp only [Matrix.smul_apply, linkMapL_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

/-- **The link of a unitary channel is a conjugation.** For `X = |V⟩⟩⟨⟨V|`,
`(Γ_X† ⊗ id)(Ξ) = ((V ⊗ 1) ⊗ 1)† Ξ ((V ⊗ 1) ⊗ 1)`, with `V` acting on the earlier outputs. -/
theorem linkMapL_vecProj (V : Matrix ι ι ℂ) (Ξ : Matrix ((ι × ι) × σ) ((ι × ι) × σ) ℂ) :
    linkMapL (vecProj V) Ξ =
      ((V ⊗ₖ (1 : Matrix ι ι ℂ)) ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ * Ξ *
        ((V ⊗ₖ (1 : Matrix ι ι ℂ)) ⊗ₖ (1 : Matrix σ σ ℂ)) := by
  ext ⟨⟨a', c⟩, s⟩ ⟨⟨a, c'⟩, s'⟩
  rw [linkMapL_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
    vecProj_apply, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

end Link

/-! ## Linear maps and entrywise integrals -/

section Mint

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
/-- A linear map on matrices is determined by the matrix units: `Φ X = ∑ᵢⱼ Xᵢⱼ Φ(Eᵢⱼ)`. -/
theorem linearMap_eq_sum_single (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    Φ X = ∑ i, ∑ j, X i j • Φ (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype κ] in
/-- **A linear map commutes with an entrywise integral**: `Φ (∫ F) = ∫ Φ ∘ F` for continuous `F`. -/
theorem linearMap_mint (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) :
    Φ (mint μ F) = mint μ fun x => Φ (F x) := by
  ext a b
  have h : ∀ x, Φ (F x) a b = ∑ i, ∑ j, F x i j * Φ (single i j 1) a b := fun x => by
    rw [linearMap_eq_sum_single Φ (F x)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  show Φ (mint μ F) a b = ∫ x, Φ (F x) a b ∂μ
  simp only [h]
  rw [linearMap_eq_sum_single Φ (mint μ F)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_of_cont (hF.matrix_elem i j)).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_of_cont (hF.matrix_elem i j)).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  [IsProbabilityMeasure μ] in
/-- `(∫ F) ⊗ 1 = ∫ (F ⊗ 1)`. -/
theorem mint_kronecker_one [DecidableEq κ] {F : Ω → Matrix ι ι ℂ} :
    mint μ F ⊗ₖ (1 : Matrix κ κ ℂ) = mint μ fun x => F x ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [mint, kroneckerMap_apply, Matrix.of_apply]
  exact (integral_mul_const _ _).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- **Right invariance.** For a right-invariant probability measure, `∫ F(U V) dU = ∫ F(U) dU`. -/
theorem mint_mul_right_eq_self {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]
    (F : G → Matrix ι ι ℂ) (V : G) : mint ν (fun U => F (U * V)) = mint ν F := by
  ext i j
  exact integral_mul_right_eq_self (fun U => F U i j) V

end Mint

end Rqc
