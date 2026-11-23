import RqcLean.Haar.Commutant
import RqcLean.Haar.Conj
import RqcLean.Haar.MatrixIntegral
import RqcLean.Matrix.Basic

/-!
# The Haar layer for an arbitrary finite index type: transfer, invariance, degree-one twirl

The `Fin d`-indexed API (`UG`, `haarU`, `cj`, `twirl`, ...) is the specialisation of the objects for
`Matrix.unitaryGroup ι ℂ` with `[Fintype ι] [DecidableEq ι]`, so that tensor factors and registers can be used
without reindexing by hand.  The group `UGι ι`, its Haar probability measure `haarι ι` (with `haarU = haarι (Fin d)`
by `rfl`) and their instances are in `RqcLean.Haar.Basic`, the conjugation `cjι U X = U X U†` in `RqcLean.Haar.Conj`.
This module adds:

* transfer along an equivalence `e : ι ≃ κ`: `reindexUG e : UGι ι ≃* UGι κ` (reindexing of the matrix) is a
  continuous isomorphism of topological groups (`continuous_reindexUG`, `reindexHomeo`) that carries `haarι ι` to
  `haarι κ` (`reindexUG_measurePreserving`, `map_reindexUG_haarι`); the integral transfer is
  `integral_reindexUG` (`∫ g (reindexUG e U) d haarι ι = ∫ g d haarι κ`), and `reindex_cjι` says that the conjugation
  commutes with the reindexing;
* the invariance principle for entrywise integrals, `integral_conj_invariantι` (the `U(ι)` form of
  `integral_conj_invariant`);
* the degree-one twirl for any index type: `twirlι X = ∫ U X U† d haarι` (entrywise) is invariant
  (`twirlι_conj_invariant`), keeps the trace (`trace_twirlι`) and equals `(tr X / card ι) • 1` (`twirlι_eq`,
  from `eq_smul_one_of_comm_unitaryι`).  `RqcLean.Haar.Twirl1` has the `rfl` bridge `twirl_eq_twirlι` and the `Fin d`
  form `twirl_eq`, a corollary of `twirlι_eq`.
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Transfer along an equivalence of index types -/

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- reindexing preserves unitarity -/
theorem reindex_mem_unitary (e : ι ≃ κ) {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    Matrix.reindex e e U ∈ unitary (Matrix κ κ ℂ) := by
  rw [mem_unitary_iff_conjTranspose] at hU ⊢
  obtain ⟨h1, h2⟩ := hU
  refine ⟨?_, ?_⟩
  · rw [← reindex_conjTranspose_equiv, ← reindex_mul_equiv, h1]
    simp [Matrix.reindex_apply]
  · rw [← reindex_conjTranspose_equiv, ← reindex_mul_equiv, h2]
    simp [Matrix.reindex_apply]

/-- The group isomorphism `U(ι) ≃* U(κ)` given by reindexing a matrix along `e : ι ≃ κ`. -/
def reindexUG (e : ι ≃ κ) : UGι ι ≃* UGι κ where
  toFun U := ⟨Matrix.reindex e e (U : Matrix ι ι ℂ), reindex_mem_unitary e U.2⟩
  invFun V := ⟨Matrix.reindex e.symm e.symm (V : Matrix κ κ ℂ), reindex_mem_unitary e.symm V.2⟩
  left_inv U := Subtype.ext (by ext i j; simp [Matrix.reindex_apply])
  right_inv V := Subtype.ext (by ext i j; simp [Matrix.reindex_apply])
  map_mul' U V := Subtype.ext (reindex_mul_equiv e (U : Matrix ι ι ℂ) V)

theorem coe_reindexUG (e : ι ≃ κ) (U : UGι ι) :
    ((reindexUG e U : UGι κ) : Matrix κ κ ℂ) = Matrix.reindex e e (U : Matrix ι ι ℂ) := rfl

theorem reindexUG_symm (e : ι ≃ κ) : (reindexUG e).symm = reindexUG e.symm := rfl

theorem continuous_reindexUG (e : ι ≃ κ) : Continuous (reindexUG e) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_submatrix _ _) _

/-- `reindexUG e` as a homeomorphism -/
def reindexHomeo (e : ι ≃ κ) : UGι ι ≃ₜ UGι κ where
  toEquiv := (reindexUG e).toEquiv
  continuous_toFun := continuous_reindexUG e
  continuous_invFun := continuous_reindexUG e.symm

/-- the reindexing isomorphism carries `haarι ι` to `haarι κ` -/
theorem map_reindexUG_haarι (e : ι ≃ κ) :
    Measure.map (reindexUG e) (haarι ι) = haarι κ := by
  have hmeas : Measurable (reindexUG e) := (continuous_reindexUG e).measurable
  have : Measure.IsHaarMeasure (Measure.map (reindexUG e) (haarι ι)) :=
    (reindexUG e).isHaarMeasure_map (haarι ι) (continuous_reindexUG e) (continuous_reindexUG e.symm)
  have : IsProbabilityMeasure (Measure.map (reindexUG e) (haarι ι)) := inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem reindexUG_measurePreserving (e : ι ≃ κ) :
    MeasurePreserving (reindexUG e) (haarι ι) (haarι κ) :=
  ⟨(continuous_reindexUG e).measurable, map_reindexUG_haarι e⟩

/-- Integral transfer: a function on `U(κ)` integrates the same against `haarι κ` as its pullback along
`reindexUG e` against `haarι ι`. -/
theorem integral_reindexUG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ι ≃ κ)
    (g : UGι κ → E) : ∫ U : UGι ι, g (reindexUG e U) ∂haarι ι = ∫ V : UGι κ, g V ∂haarι κ :=
  (reindexUG_measurePreserving e).integral_comp (reindexHomeo e).measurableEmbedding g

end Reindex

/-! ## Invariance of entrywise integrals and the degree-one twirl for any index type -/

/-- The invariance principle for the Haar measure of `U(ι)` (`integral_conj_invariant` for `ι = Fin d`): if
`F(V U) = R F(U) R†` for a continuous `F`, then the entrywise integral of `F` over `haarι ι` is fixed by
conjugation with `R`. -/
theorem integral_conj_invariantι {κ : Type*} [Fintype κ]
    (F : UGι ι → Matrix κ κ ℂ) (hF : Continuous F) (R : Matrix κ κ ℂ) (V : UGι ι)
    (hcov : ∀ U, R * F U * Rᴴ = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : UGι ι, F U p q ∂haarι ι) * Rᴴ
      = Matrix.of fun p q => ∫ U : UGι ι, F U p q ∂haarι ι :=
  integral_conj_invariant_of_integrable F
    (fun a b => integrable_of_continuous (haarι ι) (hF.matrix_elem a b)) R V hcov

variable (ι) in
/-- the degree-one twirl `∫ U X U† d haarι`, defined entrywise (`twirl X = twirlι (Fin d) X` by `rfl`) -/
def twirlι (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ U : UGι ι, (cjι U X) i j ∂haarι ι

/-- reindexing commutes with conjugation by a unitary -/
theorem reindex_cjι {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (U : UGι ι)
    (X : Matrix ι ι ℂ) :
    Matrix.reindex e e (cjι U X) = cjι (reindexUG e U) (Matrix.reindex e e X) := by
  simp only [cjι, coe_reindexUG, reindex_mul_equiv, reindex_conjTranspose_equiv]

/-- invariance: `V (twirlι X) V† = twirlι X` for every unitary `V` -/
theorem twirlι_conj_invariant (X : Matrix ι ι ℂ) (V : UGι ι) : cjι V (twirlι ι X) = twirlι ι X :=
  integral_conj_invariantι (fun U => cjι U X) (continuous_cjι X) V V fun U => cjι_cjι V U X

/-- the trace of the twirl is the trace -/
theorem trace_twirlι (X : Matrix ι ι ℂ) : (twirlι ι X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, twirlι, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun i _ =>
    integrable_of_continuous (haarι ι) ((continuous_cjι X).matrix_elem i i))]
  have : ∀ U : UGι ι, ∑ i, cjι U X i i = X.trace := fun U => trace_cjι U X
  simp only [this, integral_const, probReal_univ, one_smul, Matrix.trace, Matrix.diag]

/-- The degree-one twirl on any finite index type: `∫ U X U† d haarι = (tr X / card ι) • 1`. -/
theorem twirlι_eq (X : Matrix ι ι ℂ) :
    twirlι ι X = (X.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) := by
  rw [← trace_twirlι X]
  exact eq_smul_one_of_comm_unitaryι (twirlι ι X) (twirlι_conj_invariant X)

end Rqc
