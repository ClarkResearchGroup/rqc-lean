import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import RqcLean.Matrix.Adjoint
import RqcLean.Probability.Integrable

/-!
# Haar measure on `U(d)` and `U(ι)`: basic API

* `UG d := Matrix.unitaryGroup (Fin d) ℂ` (an `abbrev`, explicit `d`) and `UGι ι := Matrix.unitaryGroup ι ℂ` for an
  arbitrary finite index type (`UGι (Fin d) = UG d`); compactness, nonemptiness and second countability are stated
  once for `UGι ι` (`instCompactSpaceUGι`, `instNonemptyUGι`, `instSecondCountableUGι`, and
  `instSecondCountableMatrixι` for `Matrix ι ι ℂ`, so that `Fin t → UGι ι` is an `OpensMeasurableSpace`) and
  apply to `UG d`;
* `map_mul_right_of_haar_prob`, `inv_of_haar_prob`: a Haar probability measure on a compact group is right and
  inversion invariant (uniqueness of Haar measure);
* `haarU`, the Haar probability measure of `U(d)` (`Measure.haarMeasure ⊤`, a `def`: downstream `rfl` bridges
  depend on this body, which must not change), and `haarι ι`, the one of `U(ι)` (`haarU_eq_haarι : haarU = haarι (Fin d)`
  is `rfl`); instances for `IsHaarMeasure`, `IsProbabilityMeasure`, left, **right** (`haarU_map_mul_right`) and
  **inversion** invariance of both;
* continuity and integrability of functions on `U(d)`: `continuous_coe`, `integrable_entry`,
  `integrable_haarU_of_continuous`, `integral_re_haarU`, `abs_integral_le_const`,
  `continuous_re_trace_of_continuous`;
* determinants of unitary matrices: `star_det_mul_det_eq_one`, `isUnit_det_unitary`,
  `isUnit_det_conjTranspose_unitary`.

The transfer along an equivalence of index types (`reindexUG`) and the degree-one twirl for any index type are in
`RqcLean.Haar.Index`.
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable (d : ℕ)

/-- the unitary group `U(d)` as a type -/
abbrev UG := Matrix.unitaryGroup (Fin d) ℂ

variable (ι : Type*) [Fintype ι] [DecidableEq ι] in
/-- the unitary group of `ℂ^ι` for an arbitrary finite index type (`UGι (Fin d) = UG d`) -/
abbrev UGι := Matrix.unitaryGroup ι ℂ

variable {d}

/-! ## Compactness and second countability -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance instCompactSpaceUGι : CompactSpace (UGι ι) := by
  refine isCompact_iff_compactSpace.mp ?_
  -- the unitary group is a closed subset of the compact set of matrices with all entries in the closed unit disc
  let K : Set (Matrix ι ι ℂ) := {U | ∀ i j, U i j ∈ Metric.closedBall (0:ℂ) 1}
  have hK : IsCompact K := by
    have hK' : K = Set.pi Set.univ (fun _ : ι => Set.pi Set.univ
        (fun _ : ι => Metric.closedBall (0:ℂ) 1)) := by
      ext U
      simp only [K, Set.mem_ofPred_eq]
      constructor
      · intro h; exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => h i j
      · intro h i j; exact Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j
    rw [hK']
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix ι ι ℂ)) ?_
  intro U hU i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

instance instNonemptyUGι : Nonempty (UGι ι) := ⟨1⟩

/-- `Matrix ι ι ℂ` is second countable (Lean does not see through `Matrix`); together with
`instSecondCountableUGι` this makes `Fin t → UGι ι` an `OpensMeasurableSpace`. -/
instance instSecondCountableMatrixι : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))

instance instSecondCountableUGι : SecondCountableTopology (UGι ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _

end Generic

/-! ## Haar probability measures on compact groups: right and inversion invariance -/

section CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]

/-- a Haar probability measure on a compact group is right invariant (uniqueness of Haar measure) -/
theorem map_mul_right_of_haar_prob (g₀ : G) : Measure.map (· * g₀) μ = μ := by
  set ν := Measure.map (· * g₀) μ with hν
  have hcont : Continuous (· * g₀ : G → G) := by fun_prop
  have hmeas : Measurable (· * g₀ : G → G) := hcont.measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro h
    have hcomm : (fun x : G => h * (x * g₀)) = (· * g₀) ∘ (h * ·) := by
      funext x; simp [mul_assoc]
    calc Measure.map (h * ·) ν
        = Measure.map (h * ·) (Measure.map (· * g₀) μ) := by rw [hν]
      _ = Measure.map ((h * ·) ∘ (· * g₀)) μ := by
          rw [Measure.map_map (by fun_prop) hmeas]
      _ = Measure.map (fun x => h * (x * g₀)) μ := rfl
      _ = Measure.map ((· * g₀) ∘ (h * ·)) μ := by rw [hcomm]
      _ = Measure.map (· * g₀) (Measure.map (h * ·) μ) := by
          rw [Measure.map_map hmeas (by fun_prop)]
      _ = Measure.map (· * g₀) μ := by
          rw [Measure.IsMulLeftInvariant.map_mul_left_eq_self h]
      _ = ν := hν.symm
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.map_apply hmeas MeasurableSet.univ]
    simp
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have h1 : ν Set.univ = 1 := hprob.measure_univ
  have h2 : μ Set.univ = 1 := measure_univ
  rw [hsmul] at h1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, h2, mul_one] at h1
  rw [hsmul, ENNReal.coe_eq_one.mp h1, one_smul]

/-- a Haar probability measure on a compact group is invariant under inversion -/
theorem inv_of_haar_prob : μ.inv = μ := by
  have : Measure.IsMulRightInvariant μ := ⟨fun g => map_mul_right_of_haar_prob μ g⟩
  have hprob : μ.inv Set.univ = 1 := by
    rw [Measure.inv_apply, Set.inv_univ]
    exact measure_univ
  have : IsFiniteMeasure μ.inv := ⟨by rw [hprob]; exact ENNReal.one_lt_top⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have h1 := hprob
  have h2 : μ Set.univ = 1 := measure_univ
  rw [hsmul] at h1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, h2, mul_one] at h1
  rw [hsmul, ENNReal.coe_eq_one.mp h1, one_smul]

end CompactGroup

/-! ## Haar probability measures -/

/-- Haar measure on `U(d)`, normalised to a probability measure. -/
def haarU : Measure (UG d) := Measure.haarMeasure ⊤

variable (ι : Type*) [Fintype ι] [DecidableEq ι] in
/-- Haar measure on `U(ι)` for an arbitrary finite index type, normalised to a probability measure
(`haarU = haarι (Fin d)` by `rfl`). -/
def haarι : Measure (UGι ι) := Measure.haarMeasure ⊤

/-- `haarU` is `haarι` at the index type `Fin d` -/
theorem haarU_eq_haarι (d : ℕ) : haarU (d := d) = haarι (Fin d) := rfl

instance instIsHaarMeasureHaarU : Measure.IsHaarMeasure (haarU (d := d)) := by
  unfold haarU; infer_instance

instance instIsProbabilityMeasureHaarU : IsProbabilityMeasure (haarU (d := d)) :=
  IsProbabilityMeasure.mk Measure.haarMeasure_self

instance instIsMulLeftInvariantHaarU : Measure.IsMulLeftInvariant (haarU (d := d)) := by
  unfold haarU; infer_instance

theorem haarU_map_mul_right (g₀ : UG d) :
    Measure.map (· * g₀) (haarU (d := d)) = haarU (d := d) :=
  map_mul_right_of_haar_prob haarU g₀

instance instIsMulRightInvariantHaarU : Measure.IsMulRightInvariant (haarU (d := d)) :=
  ⟨fun g => haarU_map_mul_right g⟩

instance instIsInvInvariantHaarU : Measure.IsInvInvariant (haarU (d := d)) :=
  ⟨inv_of_haar_prob haarU⟩

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance instIsHaarMeasureHaarι : Measure.IsHaarMeasure (haarι ι) := by
  unfold haarι; infer_instance

instance instIsProbabilityMeasureHaarι : IsProbabilityMeasure (haarι ι) :=
  IsProbabilityMeasure.mk Measure.haarMeasure_self

instance instIsMulLeftInvariantHaarι : Measure.IsMulLeftInvariant (haarι ι) := by
  unfold haarι; infer_instance

instance instIsMulRightInvariantHaarι : Measure.IsMulRightInvariant (haarι ι) :=
  ⟨fun g => map_mul_right_of_haar_prob (haarι ι) g⟩

instance instIsInvInvariantHaarι : Measure.IsInvInvariant (haarι ι) :=
  ⟨inv_of_haar_prob (haarι ι)⟩

end Generic

/-! ## Continuity and integrability of functions on `U(d)` -/

/-- coercion `U(d) → Matrix` is continuous -/
theorem continuous_coe : Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) :=
  continuous_subtype_val

theorem integrable_entry {ι : Type*} (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (i j : ι) :
    Integrable (fun U => F U i j) (haarU (d := d)) :=
  (hF.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- a continuous function on the compact group `U(d)` is Haar-integrable (explicit `f`, any normed
codomain; the `haarU` specialisation of `Rqc.integrable_of_continuous`) -/
theorem integrable_haarU_of_continuous {E : Type*} [NormedAddCommGroup E] (f : UG d → E)
    (hf : Continuous f) : Integrable f (haarU (d := d)) :=
  integrable_of_continuous _ hf

/-- `Re ∫ = ∫ Re` for a continuous `ℂ`-valued function on `U(d)` -/
theorem integral_re_haarU {f : UG d → ℂ} (hf : Continuous f) :
    ∫ U, (f U).re ∂haarU = (∫ U, f U ∂haarU).re :=
  _root_.integral_re (integrable_haarU_of_continuous f hf)

/-- a pointwise bound `|f| ≤ C` bounds the Haar integral (`haarU` is a probability measure) -/
theorem abs_integral_le_const {f : UG d → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(haarU (d := d))| ≤ C := by
  have h := norm_integral_le_of_norm_le (μ := (haarU (d := d))) (f := f) (g := fun _ => C)
    (integrable_const C) (Filter.Eventually.of_forall fun x => by simpa using hf x)
  simpa using h

/-- the real part of the trace of a continuous matrix-valued function is continuous -/
theorem continuous_re_trace_of_continuous {Y : Type*} [TopologicalSpace Y]
    (F : Y → Matrix (Fin d) (Fin d) ℂ) (hF : Continuous F) :
    Continuous fun y => (F y).trace.re :=
  Complex.continuous_re.comp (hF.matrix_trace)

/-! ## Determinants of unitary matrices -/

theorem star_det_mul_det_eq_one (u : UG d) :
    star (u : Matrix (Fin d) (Fin d) ℂ).det * (u : Matrix (Fin d) (Fin d) ℂ).det = 1 := by
  rw [← Matrix.det_conjTranspose, ← Matrix.det_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup u.2, Matrix.det_one]

theorem isUnit_det_unitary (u : UG d) : IsUnit (u : Matrix (Fin d) (Fin d) ℂ).det :=
  IsUnit.of_mul_eq_one_right _ (star_det_mul_det_eq_one u)

theorem isUnit_det_conjTranspose_unitary (u : UG d) :
    IsUnit ((u : Matrix (Fin d) (Fin d) ℂ)ᴴ).det := by
  rw [Matrix.det_conjTranspose]
  exact IsUnit.of_mul_eq_one _ (star_det_mul_det_eq_one u)

end Rqc
