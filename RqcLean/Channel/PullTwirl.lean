import RqcLean.Entropy.Sector.PositiveLift
import RqcLean.Haar.Weingarten.GluingSpectator

/-!
# Pulling a group twirl back along a relabelling of the basis

For a relabelling `e : κ ≃ ι` of a finite basis and a continuous unitary representation
`π : G →ₜ* unitaryGroup ι ℂ`, the representation `pullRep e π : G →ₜ* unitaryGroup κ ℂ`,
`g ↦ π(g)` read in the basis `κ` (`(π g).submatrix e e`), has as its twirl the pull-back of the twirl of `π`
along `e` (`Rqc.pullMap`, `RqcLean/Entropy/Sector/PositiveLift.lean`).

## Main definitions

* `pullRep e π`: the representation `g ↦ (π g).submatrix e e`.

## Main results

* `pullMap_groupTwirl`: `pullMap e (groupTwirl μ π) = groupTwirl μ (pullRep e π)`. Together with
  `Rqc.groupTwirl_eq_of_range`, this identifies a pulled-back twirl with any twirl whose representation has the
  same range of matrices, without transporting Haar measure;
* `pullMap_comp`: `pullMap e (A ∘ₗ B) = pullMap e A ∘ₗ pullMap e B`;
* `isCP_pullMap`, `cpLe_pullMap`: the pull-back respects complete positivity and the completely positive order;
* `Drel_submatrix_le`: data processing under a relabelling, `D(ρ∘e‖σ∘e) ≤ D(ρ‖σ)`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [Fintype κ] [DecidableEq κ] in
theorem continuous_submatrix_rep (e : κ ≃ ι) (π : G →ₜ* Matrix.unitaryGroup ι ℂ) :
    Continuous fun g => (π g : Matrix ι ι ℂ).submatrix e e :=
  (continuous_rep π).matrix_submatrix e e

/-- The representation `g ↦ π(g)` read in the basis `κ` through `e : κ ≃ ι`. -/
def pullRep (e : κ ≃ ι) (π : G →ₜ* Matrix.unitaryGroup ι ℂ) : G →ₜ* Matrix.unitaryGroup κ ℂ where
  toFun g := ⟨(π g : Matrix ι ι ℂ).submatrix e e, reindex_mem_unitary e.symm (π g).2⟩
  map_one' := Subtype.ext (by
    show ((π 1 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ).submatrix e e = 1
    rw [map_one]
    exact submatrix_one_equiv e)
  map_mul' g h := Subtype.ext (by
    show ((π (g * h) : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ).submatrix e e =
      (π g : Matrix ι ι ℂ).submatrix e e * (π h : Matrix ι ι ℂ).submatrix e e
    rw [map_mul]
    exact (submatrix_mul_equiv (π g : Matrix ι ι ℂ) (π h : Matrix ι ι ℂ) e e e).symm)
  continuous_toFun := (continuous_submatrix_rep e π).subtype_mk _

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
@[simp] theorem coe_pullRep (e : κ ≃ ι) (π : G →ₜ* Matrix.unitaryGroup ι ℂ) (g : G) :
    (pullRep e π g : Matrix κ κ ℂ) = (π g : Matrix ι ι ℂ).submatrix e e := rfl

/-- **The pull-back of a twirl is the twirl of the pulled-back representation**:
`pullMap e (groupTwirl μ π) = groupTwirl μ (pullRep e π)`. -/
theorem pullMap_groupTwirl (e : κ ≃ ι) (π : G →ₜ* Matrix.unitaryGroup ι ℂ) :
    pullMap e (groupTwirl μ π) = groupTwirl μ (pullRep e π) := by
  refine LinearMap.ext fun Y => ?_
  rw [pullMap_apply, groupTwirl_apply, groupTwirl_apply]
  have key : ∀ g, (pullRep e π g : Matrix κ κ ℂ) * Y * (pullRep e π g : Matrix κ κ ℂ)ᴴ =
      ((π g : Matrix ι ι ℂ) * Y.submatrix e.symm e.symm * (π g : Matrix ι ι ℂ)ᴴ).submatrix e e := by
    intro g
    rw [coe_pullRep, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e,
      submatrix_symm_submatrix, conjTranspose_submatrix]
  ext i j
  simp only [mint, Matrix.submatrix_apply, Matrix.of_apply, key]

/-! ## Composition and relative entropy under a relabelling -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The pull-back along a relabelling respects composition. -/
theorem pullMap_comp (e : κ ≃ ι) (A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    pullMap e (A ∘ₗ B) = pullMap e A ∘ₗ pullMap e B := by
  refine LinearMap.ext fun Y => ?_
  rw [LinearMap.comp_apply, pullMap_apply, pullMap_apply, pullMap_apply, LinearMap.comp_apply,
    submatrix_submatrix_symm]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_id (e : κ ≃ ι) :
    pullMap e (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  refine LinearMap.ext fun Y => Matrix.ext fun i j => ?_
  simp [pullMap_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_smul (e : κ ≃ ι) (c : ℂ) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    pullMap e (c • E) = c • pullMap e E :=
  LinearMap.ext fun Y => by
    rw [pullMap_apply, LinearMap.smul_apply, LinearMap.smul_apply, pullMap_apply]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pullMap_eq_comp (e : κ ≃ ι) (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    pullMap e E = reindexL e.symm ∘ₗ E ∘ₗ reindexL e := by
  refine LinearMap.ext fun Y => ?_
  rw [pullMap_apply, LinearMap.comp_apply, LinearMap.comp_apply, reindexL_apply, reindexL_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The pull-back of a completely positive map along a relabelling is completely positive. -/
theorem isCP_pullMap (e : κ ≃ ι) {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : IsCP E) : IsCP (pullMap e E) := by
  rw [pullMap_eq_comp]
  exact (isCP_reindexL _).comp (h.comp (isCP_reindexL _))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The pull-back along a relabelling preserves the completely positive order. -/
theorem cpLe_pullMap (e : κ ≃ ι) {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : CPLe A B) :
    CPLe (pullMap e A) (pullMap e B) := by
  rw [pullMap_eq_comp, pullMap_eq_comp]
  exact (h.comp_right (isCP_reindexL e)).comp_left (isCP_reindexL e.symm)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem reindexL_symm_eq_submatrix (e : κ ≃ ι) (X : Matrix ι ι ℂ) : reindexL e.symm X = X.submatrix e e := by
  rw [reindexL_apply, Matrix.reindex_apply, Equiv.symm_symm]

/-- **Data processing under a relabelling of the basis**: `D(ρ∘e‖σ∘e) ≤ D(ρ‖σ)` for `ρ, σ ≻ 0` (in fact an
equality, by applying it to `e.symm`). -/
theorem Drel_submatrix_le (e : κ ≃ ι) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Drel (ρ.submatrix e e) (σ.submatrix e e) ≤ Drel ρ σ := by
  have h := Drel_map_le_of_unital (reindexL e.symm)
    (fun X hX => by rw [reindexL_symm_eq_submatrix]; exact hX.submatrix _)
    (fun X => by rw [reindexL_symm_eq_submatrix]; exact trace_submatrix_equiv X e)
    (by rw [reindexL_symm_eq_submatrix]; exact submatrix_one_equiv e) hρ hσ
  rwa [reindexL_symm_eq_submatrix, reindexL_symm_eq_submatrix] at h

end Rqc

end
