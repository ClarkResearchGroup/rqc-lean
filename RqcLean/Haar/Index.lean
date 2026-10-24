import RqcLean.Haar.Twirl1
import RqcLean.Matrix.Basic

/-!
# Haar measure on the unitary group of an arbitrary finite index type

The `Fin d`-indexed API (`UG`, `haarU`, `cj`, `twirl`, ...) is kept as it is; this module adds the same objects for
`Matrix.unitaryGroup ι ℂ` with `[Fintype ι] [DecidableEq ι]`, so that tensor factors and registers can be used
without reindexing by hand.

* `UGι ι` (an `abbrev`, so that `UGι (Fin d) = UG d`), with compactness, nonemptiness and second countability;
* `haarι ι := Measure.haarMeasure ⊤`, a Haar probability measure, left, right and inversion invariant
  (`map_mul_right_of_haar_prob`, `inv_of_haar_prob`: any Haar probability measure on a compact group);
  `haarU_eq_haarι : haarU = haarι (Fin d)` is `rfl`;
* transfer along an equivalence `e : ι ≃ κ`: `reindexUG e : UGι ι ≃* UGι κ` (reindexing of the matrix) is a
  continuous isomorphism of topological groups (`continuous_reindexUG`, `reindexHomeo`) that carries `haarι ι` to
  `haarι κ` (`reindexUG_measurePreserving`, `map_reindexUG_haarι`); the integral transfer is
  `integral_reindexUG` (`∫ g (reindexUG e U) d haarι ι = ∫ g d haarι κ`);
* the degree-one twirl for any index type: `twirlι X = ∫ U X U† d haarι` (entrywise) satisfies
  `twirlι_eq : twirlι X = (tr X / card ι) • 1`; `twirl_eq_twirlι` and `cj_eq_cjι` are `rfl` bridges to the
  `Fin d` API.
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- the unitary group of `ℂ^ι` as a type (`UGι (Fin d) = UG d`) -/
abbrev UGι := Matrix.unitaryGroup ι ℂ

variable {ι}

/-! ## Compactness and second countability -/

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

instance instSecondCountableMatrixι : SecondCountableTopology (Matrix ι ι ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))

instance instSecondCountableUGι : SecondCountableTopology (UGι ι) :=
  TopologicalSpace.Subtype.secondCountableTopology _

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

/-! ## The Haar probability measure `haarι` -/

variable (ι) in
/-- Haar measure on `U(ι)`, normalised to a probability measure (`haarU = haarι (Fin d)` by `rfl`). -/
def haarι : Measure (UGι ι) := Measure.haarMeasure ⊤

/-- `haarU` is `haarι` at the index type `Fin d` -/
theorem haarU_eq_haarι (d : ℕ) : haarU (d := d) = haarι (Fin d) := rfl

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

/-! ## The degree-one twirl for any index type -/

/-- `U X U†` on an arbitrary index type (`cj U X = cjι U X` for `UG d`) -/
abbrev cjι (U : UGι ι) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ

/-- `cjι` is `cj` at the index type `Fin d` -/
theorem cj_eq_cjι {d : ℕ} (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : cj U X = cjι U X := rfl

variable (ι) in
/-- the degree-one twirl `∫ U X U† d haarι`, defined entrywise -/
def twirlι (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ U : UGι ι, (cjι U X) i j ∂haarι ι

/-- `twirl` is `twirlι` at the index type `Fin d` -/
theorem twirl_eq_twirlι {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : twirl X = twirlι (Fin d) X := rfl

/-- reindexing commutes with conjugation by a unitary -/
theorem reindex_cjι {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (U : UGι ι)
    (X : Matrix ι ι ℂ) :
    Matrix.reindex e e (cjι U X) = cjι (reindexUG e U) (Matrix.reindex e e X) := by
  simp only [cjι, coe_reindexUG, reindex_mul_equiv, reindex_conjTranspose_equiv]

/-- The degree-one twirl on any finite index type: `∫ U X U† d haarι = (tr X / card ι) • 1`. -/
theorem twirlι_eq (X : Matrix ι ι ℂ) :
    twirlι ι X = (X.trace / (Fintype.card ι : ℂ)) • (1 : Matrix ι ι ℂ) := by
  ext p q
  have hd : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨p⟩
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcj : ∀ U : UGι ι, (cjι U X) p q
      = (cj (reindexUG e U) (Matrix.reindex e e X)) (e p) (e q) := by
    intro U
    have h := congrFun (congrFun (reindex_cjι e U X) (e p)) (e q)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h
    exact h
  have h1 : twirlι ι X p q
      = ∫ U : UGι ι, (cj (reindexUG e U) (Matrix.reindex e e X)) (e p) (e q) ∂haarι ι := by
    simp only [twirlι, Matrix.of_apply, hcj]
  rw [h1, integral_reindexUG e (fun V => (cj V (Matrix.reindex e e X)) (e p) (e q))]
  have h2 := congrFun (congrFun (twirl_eq (Matrix.reindex e e X) hd) (e p)) (e q)
  simp only [twirl, Matrix.of_apply] at h2
  rw [show haarι (Fin (Fintype.card ι)) = haarU from rfl, h2, trace_reindex_equiv]
  by_cases hpq : p = q
  · subst hpq; simp
  · have : e p ≠ e q := fun h => hpq (e.injective h)
    simp [Matrix.one_apply_ne this, Matrix.one_apply_ne hpq]

end Rqc
