import RqcLean.Haar.MatrixIntegral
import RqcLean.Matrix.HilbertSchmidt.Projection
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Twirls over unitary representations of compact groups

For a continuous unitary representation `π` of a compact group `G` with a left-invariant probability measure `μ`, the
twirl `groupTwirl μ π X = ∫ π(g) X π(g)ᴴ dμ` is the orthogonal projection onto the commutant of `π`, for the
Hilbert–Schmidt pairing `tr(Xᴴ Y)`.

## Main results

* `groupTwirl`, `groupTwirl_apply`: the twirl as a linear map, by entrywise integrals (`mint`);
* `InRepCommutant π X`: `X` commutes with every `π g`;
* `inRepCommutant_groupTwirl`, `groupTwirl_of_inRepCommutant`, `groupTwirl_eq_self_iff`: the range and the fixed points
  of the twirl are the commutant;
* `groupTwirl_mul_left`, `groupTwirl_mul_right`: the twirl is a bimodule map over the commutant;
* **`isHSProjection_groupTwirl`**: the twirl is a Hilbert–Schmidt projection;
* `groupTwirl_comm_of_commute`: twirls over representations that commute elementwise commute;
* `groupTwirl_eq_of_range`: representations with the same image have the same twirl;
* **`map_groupTwirl`**: a linear map that intertwines conjugation by two representations intertwines their twirls;
* `StrongKDesign.sigmaRep π`: the direct sum of the unitary representations `π x`.
-/

open Matrix MeasureTheory

noncomputable section

namespace Rqc

/-! ## Two facts on entrywise integrals -/

section Mint

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}

theorem conjTranspose_mint (F : Ω → Matrix ι ι ℂ) : (mint μ F)ᴴ = mint μ fun x => (F x)ᴴ := by
  ext i j
  simp only [mint, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  exact integral_conj.symm

end Mint

/-! ## The commutant of a representation -/

section Commutant

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]

/-- `X` commutes with `π g` for every `g`. -/
def InRepCommutant (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) : Prop :=
  ∀ g, (π g : Matrix n n ℂ) * X = X * (π g : Matrix n n ℂ)

/-- If `B` commutes with a unitary `U`, then it commutes with `Uᴴ`. -/
theorem mul_conjTranspose_comm_of_comm {U B : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (h : U * B = B * U) : B * Uᴴ = Uᴴ * B :=
  calc B * Uᴴ = Uᴴ * U * B * Uᴴ := by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.one_mul]
    _ = Uᴴ * (U * B) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (B * U) * Uᴴ := by rw [h]
    _ = Uᴴ * B * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * B := by rw [mul_conjTranspose_self_of_mem_unitaryGroup hU, Matrix.mul_one]

/-- If conjugation by a unitary `U` fixes `X`, then `U` commutes with `X`. -/
theorem mul_comm_of_conj_eq {U X : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (h : U * X * Uᴴ = X) :
    U * X = X * U :=
  calc U * X = U * X * (Uᴴ * U) := by rw [conjTranspose_mul_self_of_mem_unitaryGroup hU, Matrix.mul_one]
    _ = U * X * Uᴴ * U := by simp only [Matrix.mul_assoc]
    _ = X * U := by rw [h]

namespace InRepCommutant

variable {π : G →ₜ* Matrix.unitaryGroup n ℂ}

theorem conj_eq {X : Matrix n n ℂ} (h : InRepCommutant π X) (g : G) :
    (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ = X := by
  rw [h g, Matrix.mul_assoc, mul_conjTranspose_self_of_mem_unitaryGroup (π g).2, Matrix.mul_one]

theorem conjTranspose_comm {X : Matrix n n ℂ} (h : InRepCommutant π X) (g : G) :
    X * (π g : Matrix n n ℂ)ᴴ = (π g : Matrix n n ℂ)ᴴ * X :=
  mul_conjTranspose_comm_of_comm (π g).2 (h g)

end InRepCommutant

end Commutant

/-! ## The twirl -/

section GroupTwirl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_rep (π : G →ₜ* Matrix.unitaryGroup n ℂ) :
    Continuous fun g => (π g : Matrix n n ℂ) :=
  continuous_subtype_val.comp π.continuous

/-- The twirl over a continuous unitary representation `π`: `X ↦ ∫ π(g) X π(g)ᴴ dμ(g)`, integrated entrywise. -/
def groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := mint μ fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ
  map_add' X Y := by
    have h := continuous_rep π
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (integrable_of_cont (((h.matrix_mul continuous_const).matrix_mul
      h.matrix_conjTranspose).matrix_elem i j)) (integrable_of_cont (((h.matrix_mul continuous_const).matrix_mul
      h.matrix_conjTranspose).matrix_elem i j))
  map_smul' c X := by
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul,
      RingHom.id_apply]
    exact integral_const_mul c _

theorem groupTwirl_apply (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    groupTwirl μ π X = mint μ fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ := rfl

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
theorem continuous_conj_rep (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    Continuous fun g => (π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ :=
  ((continuous_rep π).matrix_mul continuous_const).matrix_mul (continuous_rep π).matrix_conjTranspose

/-- The twirl fixes every element of the commutant. -/
theorem groupTwirl_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {Y : Matrix n n ℂ}
    (h : InRepCommutant π Y) : groupTwirl μ π Y = Y := by
  rw [groupTwirl_apply]
  simp only [h.conj_eq]
  exact mint_const μ Y

/-- The twirl preserves the trace. -/
theorem trace_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (groupTwirl μ π X).trace = X.trace := by
  rw [groupTwirl_apply, trace_mint (continuous_conj_rep π X)]
  have e : ∀ g, ((π g : Matrix n n ℂ) * X * (π g : Matrix n n ℂ)ᴴ).trace = X.trace := fun g => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup (π g).2,
      Matrix.one_mul]
  simp only [e]
  simp

/-- An element of the commutant can be pulled out of the twirl on the left. -/
theorem groupTwirl_mul_left {π : G →ₜ* Matrix.unitaryGroup n ℂ} {A : Matrix n n ℂ} (hA : InRepCommutant π A)
    (X : Matrix n n ℂ) : groupTwirl μ π (A * X) = A * groupTwirl μ π X := by
  rw [groupTwirl_apply, groupTwirl_apply, mint_mul_left A (continuous_conj_rep π X)]
  congr 1
  funext g
  simp only [← Matrix.mul_assoc, hA g]

/-- An element of the commutant can be pulled out of the twirl on the right. -/
theorem groupTwirl_mul_right {π : G →ₜ* Matrix.unitaryGroup n ℂ} {B : Matrix n n ℂ} (hB : InRepCommutant π B)
    (X : Matrix n n ℂ) : groupTwirl μ π (X * B) = groupTwirl μ π X * B := by
  rw [groupTwirl_apply, groupTwirl_apply, mint_mul_right B (continuous_conj_rep π X)]
  congr 1
  funext g
  simp only [Matrix.mul_assoc, hB.conjTranspose_comm g]

/-- The twirl commutes with the adjoint. -/
theorem conjTranspose_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (groupTwirl μ π X)ᴴ = groupTwirl μ π Xᴴ := by
  rw [groupTwirl_apply, groupTwirl_apply, conjTranspose_mint]
  congr 1
  funext g
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The trace against an element `C` of the commutant is unchanged by the twirl; `C` on the left. -/
theorem trace_mul_groupTwirl_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {C : Matrix n n ℂ}
    (hC : InRepCommutant π C) (X : Matrix n n ℂ) : (C * groupTwirl μ π X).trace = (C * X).trace := by
  rw [← groupTwirl_mul_left μ hC, trace_groupTwirl]

/-- The trace against an element `C` of the commutant is unchanged by the twirl; `C` on the right. -/
theorem trace_groupTwirl_mul_of_inRepCommutant {π : G →ₜ* Matrix.unitaryGroup n ℂ} {C : Matrix n n ℂ}
    (hC : InRepCommutant π C) (X : Matrix n n ℂ) : (groupTwirl μ π X * C).trace = (X * C).trace := by
  rw [← groupTwirl_mul_right μ hC, trace_groupTwirl]

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **The twirl maps into the commutant**, because `μ` is left invariant. -/
theorem inRepCommutant_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    InRepCommutant π (groupTwirl μ π X) := fun h => by
  refine mul_comm_of_conj_eq (π h).2 ?_
  rw [groupTwirl_apply]
  have hcov : ∀ U : G, (π h : Matrix n n ℂ) * ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) *
      (π h : Matrix n n ℂ)ᴴ = (π (h * U) : Matrix n n ℂ) * X * (π (h * U) : Matrix n n ℂ)ᴴ := fun U => by
    have hmul : (π (h * U) : Matrix n n ℂ) = (π h : Matrix n n ℂ) * (π U : Matrix n n ℂ) := by
      rw [map_mul]; rfl
    rw [hmul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact integral_conj_invariant_of_integrable (μ := μ)
    (fun U : G => (π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)
    (fun a b => integrable_of_cont ((continuous_conj_rep π X).matrix_elem a b)) _ h hcov

/-- The fixed points of the twirl are the commutant. -/
theorem groupTwirl_eq_self_iff {π : G →ₜ* Matrix.unitaryGroup n ℂ} {X : Matrix n n ℂ} :
    groupTwirl μ π X = X ↔ InRepCommutant π X :=
  ⟨fun h => h ▸ inRepCommutant_groupTwirl μ π X, groupTwirl_of_inRepCommutant μ⟩

/-- The twirl is idempotent. -/
theorem groupTwirl_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    groupTwirl μ π (groupTwirl μ π X) = groupTwirl μ π X :=
  groupTwirl_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π X)

/-- The twirl is self-adjoint for the bilinear pairing `tr(X Y)`. -/
theorem trace_groupTwirl_mul (π : G →ₜ* Matrix.unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    (groupTwirl μ π X * Y).trace = (X * groupTwirl μ π Y).trace := by
  rw [← trace_mul_groupTwirl_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π X) Y,
    trace_groupTwirl_mul_of_inRepCommutant μ (inRepCommutant_groupTwirl μ π Y) X]

/-- **The twirl is a Hilbert–Schmidt projection.** -/
theorem isHSProjection_groupTwirl (π : G →ₜ* Matrix.unitaryGroup n ℂ) : IsHSProjection (groupTwirl μ π) where
  idem := groupTwirl_groupTwirl μ π
  trace_symm X Y := by rw [conjTranspose_groupTwirl, trace_groupTwirl_mul]

end GroupTwirl

/-! ## Two twirls -/

section Twirls

variable {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [μ.IsMulLeftInvariant]
  [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] (ν : Measure H) [IsProbabilityMeasure ν] [MeasurableMul H] [ν.IsMulLeftInvariant]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [MeasurableMul G] [μ.IsMulLeftInvariant] [CompactSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [MeasurableMul H] in
/-- The twirl over `π` preserves the commutant of `σ`, if every `π g` commutes with every `σ h`. -/
theorem inRepCommutant_groupTwirl_of_commute {π : G →ₜ* Matrix.unitaryGroup n ℂ}
    {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (hc : ∀ g h, (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) = (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ))
    {Y : Matrix n n ℂ} (hY : InRepCommutant σ Y) : InRepCommutant σ (groupTwirl μ π Y) := fun h => by
  have hσ : InRepCommutant π (σ h : Matrix n n ℂ) := fun g => hc g h
  rw [← groupTwirl_mul_left μ hσ, hY h, groupTwirl_mul_right μ hσ]

/-- **If every `π g` commutes with every `σ h`, the two twirls commute.** -/
theorem groupTwirl_comm_of_commute {π : G →ₜ* Matrix.unitaryGroup n ℂ} {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (hc : ∀ g h, (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) = (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ))
    (X : Matrix n n ℂ) : groupTwirl μ π (groupTwirl ν σ X) = groupTwirl ν σ (groupTwirl μ π X) := by
  have hc' : ∀ h g, (σ h : Matrix n n ℂ) * (π g : Matrix n n ℂ) = (π g : Matrix n n ℂ) * (σ h : Matrix n n ℂ) :=
    fun h g => (hc g h).symm
  have h2 : ∀ Y, groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π Y)) = groupTwirl ν σ (groupTwirl μ π Y) :=
    fun Y => groupTwirl_of_inRepCommutant μ
      (inRepCommutant_groupTwirl_of_commute ν hc' (inRepCommutant_groupTwirl μ π Y))
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  calc (groupTwirl μ π (groupTwirl ν σ X) * Y).trace
      = (groupTwirl ν σ X * groupTwirl μ π Y).trace := trace_groupTwirl_mul μ π _ _
    _ = (X * groupTwirl ν σ (groupTwirl μ π Y)).trace := trace_groupTwirl_mul ν σ _ _
    _ = (X * groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π Y))).trace := by rw [h2]
    _ = (groupTwirl μ π X * groupTwirl ν σ (groupTwirl μ π Y)).trace := (trace_groupTwirl_mul μ π _ _).symm
    _ = (groupTwirl ν σ (groupTwirl μ π X) * groupTwirl μ π Y).trace := (trace_groupTwirl_mul ν σ _ _).symm
    _ = (groupTwirl μ π (groupTwirl ν σ (groupTwirl μ π X)) * Y).trace := (trace_groupTwirl_mul μ π _ _).symm
    _ = (groupTwirl ν σ (groupTwirl μ π X) * Y).trace := by rw [h2]

/-- **The twirl depends only on the image of the representation**: two representations with the same set of matrices
have the same commutant, and both twirls are the orthogonal projection onto it. -/
theorem groupTwirl_eq_of_range {π : G →ₜ* Matrix.unitaryGroup n ℂ} {σ : H →ₜ* Matrix.unitaryGroup n ℂ}
    (h1 : ∀ g, ∃ h, (π g : Matrix n n ℂ) = (σ h : Matrix n n ℂ))
    (h2 : ∀ h, ∃ g, (σ h : Matrix n n ℂ) = (π g : Matrix n n ℂ)) (X : Matrix n n ℂ) :
    groupTwirl μ π X = groupTwirl ν σ X := by
  have c1 : ∀ Y, InRepCommutant π Y → InRepCommutant σ Y := fun Y hY h => by
    obtain ⟨g, hg⟩ := h2 h
    rw [hg]
    exact hY g
  have c2 : ∀ Y, InRepCommutant σ Y → InRepCommutant π Y := fun Y hY g => by
    obtain ⟨h, hh⟩ := h1 g
    rw [hh]
    exact hY h
  have f1 : ∀ Y, groupTwirl ν σ (groupTwirl μ π Y) = groupTwirl μ π Y := fun Y =>
    groupTwirl_of_inRepCommutant ν (c1 _ (inRepCommutant_groupTwirl μ π Y))
  have f2 : ∀ Y, groupTwirl μ π (groupTwirl ν σ Y) = groupTwirl ν σ Y := fun Y =>
    groupTwirl_of_inRepCommutant μ (c2 _ (inRepCommutant_groupTwirl ν σ Y))
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  calc (groupTwirl μ π X * Y).trace = (groupTwirl ν σ (groupTwirl μ π X) * Y).trace := by rw [f1]
    _ = (groupTwirl μ π X * groupTwirl ν σ Y).trace := trace_groupTwirl_mul ν σ _ _
    _ = (X * groupTwirl μ π (groupTwirl ν σ Y)).trace := trace_groupTwirl_mul μ π _ _
    _ = (X * groupTwirl ν σ Y).trace := by rw [f2]
    _ = (groupTwirl ν σ X * Y).trace := (trace_groupTwirl_mul ν σ _ _).symm

end Twirls

/-! ## Intertwiners -/

section Intertwiner

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- A linear map that intertwines conjugation by `π g` and by `σ g` intertwines the twirls over `π` and `σ`. -/
theorem map_groupTwirl {π : G →ₜ* Matrix.unitaryGroup m ℂ} {σ : G →ₜ* Matrix.unitaryGroup k ℂ}
    (T : Matrix m m ℂ →ₗ[ℂ] Matrix k k ℂ)
    (h : ∀ g X, T ((π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ) =
      (σ g : Matrix k k ℂ) * T X * (σ g : Matrix k k ℂ)ᴴ) (X : Matrix m m ℂ) :
    T (groupTwirl μ π X) = groupTwirl μ σ (T X) := by
  have hT : ∀ Y i j, T Y i j = ∑ a, ∑ b, Y a b * T (Matrix.single a b 1) i j := fun Y i j => by
    have hY : Y = ∑ a, ∑ b, Y a b • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      simp [Matrix.smul_single]
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hint : ∀ a b, Integrable (fun g => ((π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ) a b) μ := fun a b =>
    integrable_of_cont ((continuous_conj_rep π X).matrix_elem a b)
  ext i j
  have hσ : ∀ g, ((σ g : Matrix k k ℂ) * T X * (σ g : Matrix k k ℂ)ᴴ) i j = ∑ a, ∑ b,
      ((π g : Matrix m m ℂ) * X * (π g : Matrix m m ℂ)ᴴ) a b * T (Matrix.single a b 1) i j := fun g => by
    rw [← h, hT]
  rw [hT, groupTwirl_apply, groupTwirl_apply]
  simp only [mint, Matrix.of_apply, hσ]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hint a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hint a b).mul_const _]
  exact Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm

end Intertwiner

end Rqc

/-! ## Direct sums of representations -/

namespace StrongKDesign

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → Type*} [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

/-- The direct sum of representations. -/
def sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ) :
    G →ₜ* unitaryGroup (Σ y, K y) ℂ where
  toFun g := ⟨blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ), by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun x => mem_unitaryGroup_iff'.1 (π x g).2)⟩
  map_one' := Subtype.ext (by
    change (blockDiagonal' fun x => (π x 1 : Matrix (K x) (K x) ℂ)) = 1
    simp only [map_one, OneMemClass.coe_one]
    exact blockDiagonal'_one)
  map_mul' g h := Subtype.ext (by
    change (blockDiagonal' fun x => (π x (g * h) : Matrix (K x) (K x) ℂ)) =
      (blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ)) *
        blockDiagonal' fun x => (π x h : Matrix (K x) (K x) ℂ)
    rw [← blockDiagonal'_mul]
    simp only [map_mul, Submonoid.coe_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.matrix_blockDiagonal' (continuous_pi fun x => Rqc.continuous_rep (π x))

theorem coe_sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ)
    (g : G) : (sigmaRep π g : Matrix (Σ y, K y) (Σ y, K y) ℂ) =
      blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ) := rfl

end Blocks

end StrongKDesign

end
