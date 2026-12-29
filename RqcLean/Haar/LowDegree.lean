import RqcLean.Haar.DegreeFiltration
import RqcLean.Matrix.Positive.Factorization

/-!
# The part of low degree of a unitary representation

Let `π` be a unitary representation of `U(ι)` on matrices of size `n`, acting on them by conjugation. The coefficient
functions of a matrix `X` are `U ↦ tr (Aᴴ π(U) X π(U)ᴴ)`. A matrix has degree at most `s` if all its coefficient
functions are linear combinations of products of `s` entries of `U` and `s` conjugated entries. `lowDegree s π` is the
orthogonal projection onto these matrices. For `s = 0` it is the Haar twirl.

## Main results

* `degreeKernel ι s`: the function `κ` of degree `s` with `⟪κ, u⟫ = u 1` for all `u` of degree `s`;
  `norm_degreeKernel_apply_le`: `|κ| ≤ dim (degreeFun ι s)`;
* `lowDegree s π X = ∫ conj(κ(U)) π(U) X π(U)ᴴ dU`;
* **`coefL_lowDegree`**: the coefficient functions of `lowDegree s π X` are the projections of those of `X` to degree
  `s`;
* **`isHSProjection_lowDegree`**, `lowDegree_eq_self_iff`, `lowDegree_eq_zero_iff`: it is an orthogonal projection, with
  range and kernel described by coefficient functions;
* `lowDegree_zero`, `lowDegree_eq_self_of_repDegreeLE`: the cases `s = 0` and `s` at least the degree of `π`;
* `lowDegree_conj`, `conjTranspose_lowDegree`, `lowDegree_lowDegree_of_le`: it commutes with the action and with the
  adjoint, and the projection to a smaller degree absorbs the one to a larger degree;
* `map_lowDegree`: it commutes with every linear map that intertwines the representations;
* `lowDegree_comp_lowDegree`: restriction to a subgroup `U(κ)` whose entries have degree one can only enlarge the range;
* `norm_trace_lowDegree_le`: `|tr (Y P_s Z)| ≤ dim (degreeFun ι s) tr (Y P_0 Z)` for `Y, Z ⪰ 0`;
* **`hsN_groupTwirl_le_of_lowDegree_eq_zero`**: if averaging over a measure `ν` multiplies the squared norm of traceless
  operators on `j` copies by at most `C`, for `s < j ≤ t`, then it does the same for matrices `X` with
  `lowDegree s π X = 0`, for every representation `π` of degree at most `t`.

## Proof idea

`X ↦ (tr (E_{ij}ᴴ π(U) X π(U)ᴴ))_{ij}` is an isometry from matrices to families of functions in `L²(Haar)`. It turns the
average over `ν` into the operator `avgR ν` and `lowDegree s π` into the projection to functions of degree `s`. So the
last result is a statement on `avgR ν`; there it follows from `norm_avgR_sq_le` one degree at a time.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace Rqc

open HaarFun

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ℕ}

/-! ## Translations and the projections to functions of bounded degree -/

/-- Moving a left translation to the other side of the inner product. -/
theorem inner_transL (h : UGι ι) (u v : HaarFun ι) : ⟪u, transL h v⟫_ℂ = ⟪transL h⁻¹ u, v⟫_ℂ := by
  rw [inner_def, inner_def, ← integral_mul_left_eq_self (fun x => star (transL h⁻¹ u x) * v x) h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [transL_apply, inv_mul_cancel_left]

theorem transL_mem_orthogonal {u : HaarFun ι} (h : UGι ι) (hu : u ∈ (degreeHaar ι s)ᗮ) :
    transL h u ∈ (degreeHaar ι s)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun v hv => ?_
  rw [inner_transL]
  exact (Submodule.mem_orthogonal _ _).1 hu _ (transL_mem _ hv)

/-- The projection to degree `s` of a sum of a function of degree `s` and one orthogonal to degree `s`. -/
theorem starProjection_add_of_mem {a b : HaarFun ι} (ha : a ∈ degreeHaar ι s) (hb : b ∈ (degreeHaar ι s)ᗮ) :
    (degreeHaar ι s).starProjection (a + b) = a := by
  rw [map_add, Submodule.starProjection_eq_self_iff.2 ha, (Submodule.starProjection_apply_eq_zero_iff _).2 hb, add_zero]

/-- The projection to functions of degree `s` commutes with left translations. -/
theorem starProjection_transL (h : UGι ι) (u : HaarFun ι) :
    (degreeHaar ι s).starProjection (transL h u) = transL h ((degreeHaar ι s).starProjection u) := by
  have h1 : transL h u = transL h ((degreeHaar ι s).starProjection u) +
      transL h (u - (degreeHaar ι s).starProjection u) := by
    rw [← map_add, add_sub_cancel]
  conv_lhs => rw [h1]
  exact starProjection_add_of_mem (transL_mem h (Submodule.starProjection_apply_mem _ _))
    (transL_mem_orthogonal h (Submodule.sub_starProjection_mem_orthogonal _))

/-! ## The kernel -/

variable (ι s) in
/-- The function `κ` of degree `s` with `⟪κ, u⟫ = u 1` for every `u` of degree `s`. -/
def degreeKernel : HaarFun ι :=
  haveI : CompleteSpace (degreeHaar ι s) := FiniteDimensional.complete ℂ _
  (((InnerProductSpace.toDual ℂ (degreeHaar ι s)).symm
    (LinearMap.toContinuousLinearMap ((evalL 1).comp (degreeHaar ι s).subtype)) : degreeHaar ι s) : HaarFun ι)

theorem degreeKernel_mem : degreeKernel ι s ∈ degreeHaar ι s := Subtype.property _

theorem inner_degreeKernel_of_mem {u : HaarFun ι} (hu : u ∈ degreeHaar ι s) : ⟪degreeKernel ι s, u⟫_ℂ = u 1 := by
  have : CompleteSpace (degreeHaar ι s) := FiniteDimensional.complete ℂ _
  let L := LinearMap.toContinuousLinearMap ((evalL (1 : UGι ι)).comp (degreeHaar ι s).subtype)
  have h : ⟪(InnerProductSpace.toDual ℂ (degreeHaar ι s)).symm L, (⟨u, hu⟩ : degreeHaar ι s)⟫_ℂ = L ⟨u, hu⟩ :=
    InnerProductSpace.toDual_symm_apply
  exact h

/-- The inner product with the kernel is the value at `1` of the projection to degree `s`. -/
theorem inner_degreeKernel (u : HaarFun ι) :
    ⟪degreeKernel ι s, u⟫_ℂ = (degreeHaar ι s).starProjection u 1 := by
  have h1 := (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := degreeHaar ι s) u) _
    degreeKernel_mem
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [h1]
  exact inner_degreeKernel_of_mem (Submodule.starProjection_apply_mem _ _)

theorem norm_degreeKernel_one : ‖degreeKernel ι s 1‖ = ‖degreeKernel ι s‖ ^ 2 := by
  rw [← inner_degreeKernel_of_mem degreeKernel_mem, inner_self_eq_norm_sq_to_K]
  simp

theorem norm_degreeKernel_sq_le : ‖degreeKernel ι s‖ ^ 2 ≤ Module.finrank ℂ (degreeFun ι s) := by
  have h := norm_apply_sq_le (degreeHaar ι s) (fun _ _ hw => transL_mem _ hw) (degreeKernel_mem (ι := ι) (s := s)) 1
  rw [finrank_degreeHaar, norm_degreeKernel_one] at h
  rcases (sq_nonneg ‖degreeKernel ι s‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Nat.cast_nonneg _
  · rw [sq (‖degreeKernel ι s‖ ^ 2)] at h
    exact le_of_mul_le_mul_right h h0

/-- The kernel is bounded by the dimension of the space of functions of degree `s`. -/
theorem norm_degreeKernel_apply_le (x : UGι ι) : ‖degreeKernel ι s x‖ ≤ Module.finrank ℂ (degreeFun ι s) := by
  have h := norm_apply_sq_le (degreeHaar ι s) (fun _ _ hw => transL_mem _ hw) (degreeKernel_mem (ι := ι) (s := s)) x
  rw [finrank_degreeHaar] at h
  refine le_of_sq_le_sq (h.trans ?_) (Nat.cast_nonneg _)
  rw [sq (Module.finrank ℂ (degreeFun ι s) : ℝ)]
  exact mul_le_mul_of_nonneg_left norm_degreeKernel_sq_le (Nat.cast_nonneg _)

/-- `κ(x⁻¹)` is the conjugate of `κ(x)`. -/
theorem degreeKernel_inv (x : UGι ι) : degreeKernel ι s x⁻¹ = star (degreeKernel ι s x) := by
  have h1 : ∀ y : UGι ι, ⟪degreeKernel ι s, transL y (degreeKernel ι s)⟫_ℂ = degreeKernel ι s y := fun y => by
    rw [inner_degreeKernel_of_mem (transL_mem y degreeKernel_mem), transL_apply, mul_one]
  rw [← h1 x⁻¹, ← h1 x, inner_transL, inv_inv, Complex.star_def, inner_conj_symm]

/-! ## Coefficient functions -/

variable {n : Type*} [Fintype n] [DecidableEq n] (π : UGι ι →ₜ* Matrix.unitaryGroup n ℂ)

/-- The coefficient function `U ↦ tr (Aᴴ π(U) X π(U)ᴴ)`, linear in `X`. -/
def coefL (A : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] HaarFun ι where
  toFun X := HaarFun.mk (fun U => (Aᴴ * ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)).trace)
    (continuous_const.matrix_mul (continuous_conj_rep π X)).matrix_trace
  map_add' X Y := HaarFun.ext fun U => by
    simp only [HaarFun.mk_apply, HaarFun.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := HaarFun.ext fun U => by
    simp only [HaarFun.mk_apply, HaarFun.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply]

theorem coefL_apply (A X : Matrix n n ℂ) (U : UGι ι) :
    coefL π A X U = (Aᴴ * ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)).trace := rfl

theorem coe_rep_mul (U V : UGι ι) : (π (U * V) : Matrix n n ℂ) = (π U : Matrix n n ℂ) * (π V : Matrix n n ℂ) := by
  rw [map_mul]
  rfl

theorem coe_rep_one : (π 1 : Matrix n n ℂ) = 1 := by
  rw [map_one]
  rfl

theorem coe_rep_inv (U : UGι ι) : (π U⁻¹ : Matrix n n ℂ) = (π U : Matrix n n ℂ)ᴴ := by
  rw [map_inv]
  rfl

theorem coefL_apply_one (A X : Matrix n n ℂ) : coefL π A X 1 = (Aᴴ * X).trace := by
  rw [coefL_apply, coe_rep_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A left translation of a coefficient function acts on `A`. -/
theorem transL_coefL (V : UGι ι) (A X : Matrix n n ℂ) :
    transL V (coefL π A X) = coefL π ((π V : Matrix n n ℂ)ᴴ * A * (π V : Matrix n n ℂ)) X := by
  refine HaarFun.ext fun U => ?_
  rw [transL_apply, coefL_apply, coefL_apply, coe_rep_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (Aᴴ * ((π V : Matrix n n ℂ) * (π U : Matrix n n ℂ) * X * ((π U : Matrix n n ℂ)ᴴ * (π V : Matrix n n ℂ)ᴴ))).trace
      = (Aᴴ * (π V : Matrix n n ℂ) * ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) *
          (π V : Matrix n n ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]

/-- Exchanging `A` and `X` conjugates the coefficient function and inverts its argument. -/
theorem coefL_inv (A X : Matrix n n ℂ) (U : UGι ι) : coefL π A X U⁻¹ = star (coefL π X A U) := by
  rw [coefL_apply, coefL_apply, coe_rep_inv, ← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc Aᴴ, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Two matrices with the same Hilbert–Schmidt pairings are equal. -/
theorem eq_of_trace_conjTranspose_mul {X Y : Matrix n n ℂ} (h : ∀ A : Matrix n n ℂ, (Aᴴ * X).trace = (Aᴴ * Y).trace) :
    X = Y := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro B
  have h1 := h Bᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at h1

/-! ## The projection -/

variable (s) in
/-- The part of degree at most `s` of a matrix, for the action of `U(ι)` by conjugation with `π`. -/
def lowDegree : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := mint (haarι ι) fun U =>
    star (degreeKernel ι s U) • ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)
  map_add' X Y := by
    have hc : ∀ Z : Matrix n n ℂ, Continuous fun U =>
        star (degreeKernel ι s U) • ((π U : Matrix n n ℂ) * Z * (π U : Matrix n n ℂ)ᴴ) := fun Z =>
      (degreeKernel ι s).continuous.star.smul (continuous_conj_rep π Z)
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, smul_add]
    exact integral_add (integrable_of_cont ((hc X).matrix_elem i j)) (integrable_of_cont ((hc Y).matrix_elem i j))
  map_smul' c X := by
    ext i j
    simp only [mint, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul,
      RingHom.id_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    ring

theorem lowDegree_apply (X : Matrix n n ℂ) : lowDegree s π X = mint (haarι ι) fun U =>
    star (degreeKernel ι s U) • ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) := rfl

/-- The pairing with `lowDegree s π X` is the inner product of the kernel with a coefficient function. -/
theorem trace_conjTranspose_mul_lowDegree (A X : Matrix n n ℂ) :
    (Aᴴ * lowDegree s π X).trace = ⟪degreeKernel ι s, coefL π A X⟫_ℂ := by
  have hc : Continuous fun U => star (degreeKernel ι s U) • ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) :=
    (degreeKernel ι s).continuous.star.smul (continuous_conj_rep π X)
  rw [lowDegree_apply, mint_mul_left _ hc, trace_mint (continuous_const.matrix_mul hc), inner_def]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, coefL_apply]

/-- **The coefficient functions of `lowDegree s π X`** are the projections to degree `s` of those of `X`. -/
theorem coefL_lowDegree (A X : Matrix n n ℂ) :
    coefL π A (lowDegree s π X) = (degreeHaar ι s).starProjection (coefL π A X) := by
  refine HaarFun.ext fun V => ?_
  have h1 : ∀ u : HaarFun ι, u V = transL V u 1 := fun u => by rw [transL_apply, mul_one]
  rw [h1, h1, transL_coefL, coefL_apply_one, trace_conjTranspose_mul_lowDegree, inner_degreeKernel, ← transL_coefL,
    starProjection_transL]

theorem lowDegree_eq_self_iff {X : Matrix n n ℂ} :
    lowDegree s π X = X ↔ ∀ A, coefL π A X ∈ degreeHaar ι s := by
  constructor
  · intro h A
    rw [← h, coefL_lowDegree]
    exact Submodule.starProjection_apply_mem _ _
  · intro h
    refine eq_of_trace_conjTranspose_mul fun A => ?_
    rw [← coefL_apply_one π, coefL_lowDegree, Submodule.starProjection_eq_self_iff.2 (h A), coefL_apply_one]

theorem lowDegree_eq_zero_iff {X : Matrix n n ℂ} :
    lowDegree s π X = 0 ↔ ∀ A, coefL π A X ∈ (degreeHaar ι s)ᗮ := by
  constructor
  · intro h A
    rw [← Submodule.starProjection_apply_eq_zero_iff, ← coefL_lowDegree, h, map_zero]
  · intro h
    refine eq_of_trace_conjTranspose_mul fun A => ?_
    rw [← coefL_apply_one π, coefL_lowDegree, (Submodule.starProjection_apply_eq_zero_iff _).2 (h A), Matrix.mul_zero,
      Matrix.trace_zero]
    rfl

/-- **The part of low degree is an orthogonal projection.** -/
theorem isHSProjection_lowDegree : IsHSProjection (lowDegree s π) where
  idem X := (lowDegree_eq_self_iff π).2 fun A => by
    rw [coefL_lowDegree]
    exact Submodule.starProjection_apply_mem _ _
  trace_symm X Y := by
    have h1 : ((lowDegree s π X)ᴴ * Y).trace = star (Yᴴ * lowDegree s π X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : ⟪degreeKernel ι s, coefL π X Y⟫_ℂ =
        ∫ U, star (degreeKernel ι s U⁻¹) * coefL π X Y U⁻¹ ∂haarι ι :=
      (integral_inv_eq_self (fun U => star (degreeKernel ι s U) * coefL π X Y U) (haarι ι)).symm
    have h3 : star ⟪degreeKernel ι s, coefL π Y X⟫_ℂ =
        ∫ U, star (star (degreeKernel ι s U) * coefL π Y X U) ∂haarι ι := integral_conj.symm
    rw [h1, trace_conjTranspose_mul_lowDegree, trace_conjTranspose_mul_lowDegree, h2, h3]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [degreeKernel_inv, coefL_inv, star_mul', star_star]

/-! ## Special cases -/

theorem apply_eq_of_mem_degreeHaar_zero {u : HaarFun ι} (hu : u ∈ degreeHaar ι 0) (x : UGι ι) : u x = u 1 := by
  have h : (evalL x - evalL 1 : HaarFun ι →ₗ[ℂ] ℂ) u ∈ (⊥ : Submodule ℂ ℂ) := by
    refine map_mem_of_entryF _ (fun p q => ?_) hu
    simp [entryProd, tpowι_apply]
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

/-- Two orthogonal projections with the same range are equal. -/
theorem IsHSProjection.ext_range {m : Type*} [Fintype m] {E F : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hE : IsHSProjection E) (hF : IsHSProjection F) (h1 : ∀ X, E (F X) = F X) (h2 : ∀ X, F (E X) = E X)
    (X : Matrix m m ℂ) : E X = F X := by
  rw [← h2 X, hE.comp_eq_of_comp_eq hF h1 X]

/-- **The part of low degree commutes with the action.** -/
theorem lowDegree_conj (V : UGι ι) (X : Matrix n n ℂ) :
    lowDegree s π ((π V : Matrix n n ℂ) * X * (π V : Matrix n n ℂ)ᴴ) =
      (π V : Matrix n n ℂ) * lowDegree s π X * (π V : Matrix n n ℂ)ᴴ := by
  -- a right translation of a coefficient function
  have hright : ∀ (W : UGι ι) (A Y : Matrix n n ℂ) (U : UGι ι),
      coefL π A ((π W : Matrix n n ℂ) * Y * (π W : Matrix n n ℂ)ᴴ) U = coefL π A Y (U * W) := by
    intro W A Y U
    rw [coefL_apply, coefL_apply, coe_rep_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hmem : ∀ (W : UGι ι) (Y : Matrix n n ℂ), lowDegree s π Y = Y →
      lowDegree s π ((π W : Matrix n n ℂ) * Y * (π W : Matrix n n ℂ)ᴴ) =
        (π W : Matrix n n ℂ) * Y * (π W : Matrix n n ℂ)ᴴ := by
    intro W Y hY
    refine (lowDegree_eq_self_iff π).2 fun A => ?_
    let R : HaarFun ι →ₗ[ℂ] HaarFun ι :=
      { toFun := fun u => HaarFun.mk (fun U => u (U * W)) (u.continuous.comp (continuous_id.mul continuous_const))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : coefL π A ((π W : Matrix n n ℂ) * Y * (π W : Matrix n n ℂ)ᴴ) = R (coefL π A Y) :=
      HaarFun.ext fun U => hright W A Y U
    rw [h1]
    refine map_mem_of_entryF R (fun p q => ?_) ((lowDegree_eq_self_iff π).1 hY A)
    have h2 : R (entryF p q) = ∑ r, entryProd r q W • entryF p r := by
      refine HaarFun.ext fun U => ?_
      simp only [HaarFun.sum_apply, HaarFun.smul_apply, entryF_apply]
      refine (entryProd_mul p q U W).trans (Finset.sum_congr rfl fun r _ => mul_comm _ _)
    rw [h2]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (entryF_mem p r)
  have hu1 := conjTranspose_mul_self_of_mem_unitaryGroup (π V).2
  have hu2 := mul_conjTranspose_self_of_mem_unitaryGroup (π V).2
  -- split `X` into its projection and the rest, and use that the conjugation preserves the pairing
  refine eq_of_trace_conjTranspose_mul fun A => ?_
  have hpair : ∀ Y Z : Matrix n n ℂ, (Yᴴ * ((π V : Matrix n n ℂ) * Z * (π V : Matrix n n ℂ)ᴴ)).trace =
      (((π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ))ᴴ * Z).trace := by
    intro Y Z
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hE := isHSProjection_lowDegree (s := s) π
  have hback : ∀ Y : Matrix n n ℂ, (π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ) =
      (π V⁻¹ : Matrix n n ℂ) * Y * (π V⁻¹ : Matrix n n ℂ)ᴴ := fun Y => by
    rw [coe_rep_inv, Matrix.conjTranspose_conjTranspose]
  have hcancel : ∀ Y : Matrix n n ℂ, (π V : Matrix n n ℂ)ᴴ * ((π V : Matrix n n ℂ) * Y * (π V : Matrix n n ℂ)ᴴ) *
      (π V : Matrix n n ℂ) = Y := fun Y => by
    calc _ = ((π V : Matrix n n ℂ)ᴴ * (π V : Matrix n n ℂ)) * Y * ((π V : Matrix n n ℂ)ᴴ * (π V : Matrix n n ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
  have hcancel' : ∀ Y : Matrix n n ℂ, (π V : Matrix n n ℂ) * ((π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ)) *
      (π V : Matrix n n ℂ)ᴴ = Y := fun Y => by
    calc _ = ((π V : Matrix n n ℂ) * (π V : Matrix n n ℂ)ᴴ) * Y * ((π V : Matrix n n ℂ) * (π V : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Y := by rw [hu2, Matrix.one_mul, Matrix.mul_one]
  -- the conjugated projection
  let F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun Y => (π V : Matrix n n ℂ) * lowDegree s π ((π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ)) *
        (π V : Matrix n n ℂ)ᴴ
      map_add' := fun Y Z => by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c Y => by simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  have hFd : ∀ Y, F Y = (π V : Matrix n n ℂ) * lowDegree s π ((π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ)) *
      (π V : Matrix n n ℂ)ᴴ := fun _ => rfl
  have hF : IsHSProjection F :=
    { idem := fun Y => by rw [hFd (F Y), hFd Y, hcancel, hE.idem]
      trace_symm := fun Y Z => by
        rw [hFd Z, hpair, ← hE.trace_symm, hFd Y]
        have h1 := hpair ((π V : Matrix n n ℂ) *
          lowDegree s π ((π V : Matrix n n ℂ)ᴴ * Y * (π V : Matrix n n ℂ)) * (π V : Matrix n n ℂ)ᴴ)
            ((π V : Matrix n n ℂ)ᴴ * Z * (π V : Matrix n n ℂ))
        rw [hcancel', hcancel] at h1
        exact h1 }
  have h1 : ∀ Y, lowDegree s π (F Y) = F Y := fun Y => hmem V _ (hE.idem _)
  have h2 : ∀ Y, F (lowDegree s π Y) = lowDegree s π Y := fun Y => by
    rw [hFd, hback, hmem V⁻¹ _ (hE.idem _), ← hback, hcancel']
  rw [hE.ext_range hF h1 h2, hFd, hcancel]

/-- **The part of low degree commutes with the adjoint.** -/
theorem conjTranspose_lowDegree (X : Matrix n n ℂ) : (lowDegree s π X)ᴴ = lowDegree s π Xᴴ := by
  have hmem : ∀ Y : Matrix n n ℂ, lowDegree s π Y = Y → lowDegree s π Yᴴ = Yᴴ := by
    intro Y hY
    refine (lowDegree_eq_self_iff π).2 fun A => ?_
    have h1 : ∀ U, coefL π A Yᴴ U = star (coefL π Aᴴ Y U) := fun U => by
      rw [coefL_apply, coefL_apply, ← Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 : ∀ u ∈ degreeHaar ι s, ∀ v : HaarFun ι, (∀ U, v U = star (u U)) → v ∈ degreeHaar ι s := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨p, q⟩, rfl⟩ := hu
        intro v hv
        have h3 : v = entryF (p.2, p.1) (q.2, q.1) := HaarFun.ext fun U => by
          rw [hv U, entryF_apply, entryF_apply, entryProd, entryProd, star_mul', star_star, mul_comm]
        rw [h3]
        exact entryF_mem _ _
      | zero =>
        intro v hv
        have h3 : v = 0 := HaarFun.ext fun U => by
          rw [hv U]
          exact star_zero ℂ
        rw [h3]
        exact Submodule.zero_mem _
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro v hv
        have h3 : v = HaarFun.mk (fun U => star (u₁ U)) u₁.continuous.star +
            HaarFun.mk (fun U => star (u₂ U)) u₂.continuous.star := HaarFun.ext fun U => by
          rw [hv U]
          exact star_add _ _
        rw [h3]
        exact Submodule.add_mem _ (ih₁ _ fun _ => rfl) (ih₂ _ fun _ => rfl)
      | smul c u _ ih =>
        intro v hv
        have h3 : v = star c • HaarFun.mk (fun U => star (u U)) u.continuous.star := HaarFun.ext fun U => by
          rw [hv U]
          exact star_mul' _ _
        rw [h3]
        exact Submodule.smul_mem _ _ (ih _ fun _ => rfl)
    exact h2 _ ((lowDegree_eq_self_iff π).1 hY Aᴴ) _ h1
  have hE := isHSProjection_lowDegree (s := s) π
  let F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun Y => (lowDegree s π Yᴴ)ᴴ
      map_add' := fun Y Z => by rw [Matrix.conjTranspose_add, map_add, Matrix.conjTranspose_add]
      map_smul' := fun c Y => by
        rw [Matrix.conjTranspose_smul, map_smul, Matrix.conjTranspose_smul, star_star, RingHom.id_apply] }
  have hFd : ∀ Y, F Y = (lowDegree s π Yᴴ)ᴴ := fun _ => rfl
  have hF : IsHSProjection F :=
    { idem := fun Y => by rw [hFd (F Y), hFd Y, Matrix.conjTranspose_conjTranspose, hE.idem]
      trace_symm := fun Y Z => by
        have h1 := congrArg star (hE.trace_symm Yᴴ Zᴴ)
        rw [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.trace_mul_comm] at h1
        simp only [Matrix.conjTranspose_conjTranspose] at h1
        rw [hFd, hFd, Matrix.conjTranspose_conjTranspose, h1, Matrix.trace_mul_comm] }
  have h1 : ∀ Y, lowDegree s π (F Y) = F Y := fun Y => hmem _ (hE.idem _)
  have h2 : ∀ Y, F (lowDegree s π Y) = lowDegree s π Y := fun Y => by
    rw [hFd, hmem _ (hE.idem _), Matrix.conjTranspose_conjTranspose]
  rw [hE.ext_range hF h1 h2 Xᴴ, hFd, Matrix.conjTranspose_conjTranspose]

/-- **Degree zero is the commutant**: `lowDegree 0 π` is the Haar twirl. -/
theorem lowDegree_zero (X : Matrix n n ℂ) : lowDegree 0 π X = groupTwirl (haarι ι) π X := by
  have h1 : ∀ Y : Matrix n n ℂ, lowDegree 0 π Y = Y → groupTwirl (haarι ι) π Y = Y := fun Y hY => by
    refine groupTwirl_of_inRepCommutant _ fun U => mul_comm_of_conj_eq (π U).2 ?_
    refine eq_of_trace_conjTranspose_mul fun A => ?_
    have h2 := apply_eq_of_mem_degreeHaar_zero ((lowDegree_eq_self_iff π).1 hY A) U
    rwa [coefL_apply_one] at h2
  have h3 : ∀ Y : Matrix n n ℂ, lowDegree 0 π (groupTwirl (haarι ι) π Y) = groupTwirl (haarι ι) π Y := fun Y => by
    refine (lowDegree_eq_self_iff π).2 fun A => ?_
    have h4 : coefL π A (groupTwirl (haarι ι) π Y) =
        (Aᴴ * groupTwirl (haarι ι) π Y).trace • entryF (k := 0) (ι := ι) default default := by
      refine HaarFun.ext fun U => ?_
      rw [coefL_apply, (inRepCommutant_groupTwirl (haarι ι) π Y).conj_eq]
      simp [entryProd, tpowι_apply]
    rw [h4]
    exact Submodule.smul_mem _ _ (entryF_mem _ _)
  rw [← h1 _ ((isHSProjection_lowDegree π).idem X)]
  exact (isHSProjection_lowDegree π).comp_eq_of_comp_eq (isHSProjection_groupTwirl _ π) h3 X

/-- All coefficient functions of `π` have degree at most `t`. -/
def RepDegreeLE (t : ℕ) : Prop := ∀ A X : Matrix n n ℂ, coefL π A X ∈ degreeHaar ι t

variable {π} in
theorem lowDegree_eq_self_of_repDegreeLE [Nonempty ι] (hπ : RepDegreeLE π t) (hts : t ≤ s) (X : Matrix n n ℂ) :
    lowDegree s π X = X :=
  (lowDegree_eq_self_iff π).2 fun A => degreeHaar_mono hts (hπ A X)

/-- A larger degree gives a larger projection. -/
theorem lowDegree_lowDegree_of_le [Nonempty ι] {r : ℕ} (hrs : r ≤ s) (X : Matrix n n ℂ) :
    lowDegree s π (lowDegree r π X) = lowDegree r π X :=
  (lowDegree_eq_self_iff π).2 fun A =>
    degreeHaar_mono hrs ((lowDegree_eq_self_iff π).1 ((isHSProjection_lowDegree π).idem X) A)

/-- A representation whose entries are those of `U^{⊗t}`, up to constant factors, has degree at most `t`. -/
theorem repDegreeLE_of_entries (f : n → Fin t → ι) (δ : n → n → ℂ)
    (h : ∀ (U : UGι ι) (x y : n), (π U : Matrix n n ℂ) x y = δ x y * tpowι t (U : Matrix ι ι ℂ) (f x) (f y)) :
    RepDegreeLE π t := fun A X => by
  have h1 : coefL π A X = ∑ x, ∑ y, ∑ b, ∑ a,
      (star (A y x) * (δ y a * X a b * star (δ x b))) • entryF (f y, f x) (f a, f b) := by
    refine HaarFun.ext fun U => ?_
    simp only [HaarFun.sum_apply, HaarFun.smul_apply, entryF_apply, entryProd]
    simp only [coefL_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, h,
      Finset.sum_mul, Finset.mul_sum, star_mul']
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h1]
  exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun b _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (entryF_mem _ _)

/-! ## Intertwining maps -/

/-- Every linear functional on matrices is a Hilbert–Schmidt pairing. -/
theorem exists_eq_trace_conjTranspose_mul (l : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    ∃ B : Matrix n n ℂ, ∀ Y, l Y = (Bᴴ * Y).trace := by
  refine ⟨Matrix.of fun a b => star (l (Matrix.single a b 1)), fun Y => ?_⟩
  have hY : Y = ∑ a, ∑ b, Y a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    simp [Matrix.smul_single]
  conv_lhs => rw [hY]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Maps that intertwine two representations** intertwine the projections to low degree. -/
theorem map_lowDegree {m : Type*} [Fintype m] [DecidableEq m] {π : UGι ι →ₜ* Matrix.unitaryGroup n ℂ}
    {σ : UGι ι →ₜ* Matrix.unitaryGroup m ℂ} (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (h : ∀ U X, T ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) =
      (σ U : Matrix m m ℂ) * T X * (σ U : Matrix m m ℂ)ᴴ) (X : Matrix n n ℂ) :
    T (lowDegree s π X) = lowDegree s σ (T X) := by
  refine eq_of_trace_conjTranspose_mul fun A => ?_
  obtain ⟨B, hB⟩ := exists_eq_trace_conjTranspose_mul
    ((Matrix.traceLinearMap m ℂ ℂ).comp ((LinearMap.mulLeft ℂ Aᴴ).comp T))
  have hB' : ∀ Y, (Aᴴ * T Y).trace = (Bᴴ * Y).trace := hB
  have h1 : coefL σ A (T X) = coefL π B X := HaarFun.ext fun U => by rw [coefL_apply, coefL_apply, ← h, hB']
  rw [hB', trace_conjTranspose_mul_lowDegree, trace_conjTranspose_mul_lowDegree, h1]

/-! ## Restriction to a subgroup -/

/-- **Restriction to a smaller unitary group can only enlarge the part of degree `s`**, if the entries of the embedding
`j` are entries of the argument up to constant factors. -/
theorem lowDegree_comp_lowDegree {κ : Type*} [Fintype κ] [DecidableEq κ] (j : UGι κ →ₜ* UGι ι) (f : ι → κ)
    (δ : ι → ι → ℂ)
    (hj : ∀ (V : UGι κ) (a b : ι), (j V : Matrix ι ι ℂ) a b = δ a b * (V : Matrix κ κ ℂ) (f a) (f b))
    (X : Matrix n n ℂ) : lowDegree s (π.comp j) (lowDegree s π X) = lowDegree s π X := by
  refine (lowDegree_eq_self_iff _).2 fun A => ?_
  let R : HaarFun ι →ₗ[ℂ] HaarFun κ :=
    { toFun := fun u => HaarFun.mk (fun V => u (j V)) (u.continuous.comp j.continuous_toFun)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : coefL (π.comp j) A (lowDegree s π X) = R (coefL π A (lowDegree s π X)) := rfl
  rw [h1]
  refine map_mem_of_entryF R (fun p q => ?_)
    ((lowDegree_eq_self_iff π).1 ((isHSProjection_lowDegree π).idem X) A)
  have h2 : R (entryF p q) = ((∏ i, δ (p.1 i) (q.1 i)) * star (∏ i, δ (p.2 i) (q.2 i))) •
      entryF (f ∘ p.1, f ∘ p.2) (f ∘ q.1, f ∘ q.2) := by
    refine HaarFun.ext fun V => ?_
    change entryProd p q (j V) = _ * entryProd _ _ V
    simp only [entryProd, tpowι_apply, hj, Finset.prod_mul_distrib, star_mul', Function.comp_apply]
    ring
  rw [h2]
  exact Submodule.smul_mem _ _ (entryF_mem _ _)

/-! ## Comparison with the Haar twirl on positive semidefinite matrices -/

/-- `|tr (Y P_s Z)| ≤ dim (degreeFun ι s) tr (Y P_0 Z)` for positive semidefinite `Y` and `Z`. -/
theorem norm_trace_lowDegree_le {Y Z : Matrix n n ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
    ‖(Y * lowDegree s π Z).trace‖ ≤
      Module.finrank ℂ (degreeFun ι s) * (Y * groupTwirl (haarι ι) π Z).trace.re := by
  set N : ℝ := (Module.finrank ℂ (degreeFun ι s) : ℝ)
  have hpos : ∀ U, ‖coefL π Y Z U‖ = (coefL π Y Z U).re := fun U => by
    obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hY
    have h1 : coefL π Y Z U = (B * ((π U : Matrix n n ℂ) * Z * (π U : Matrix n n ℂ)ᴴ) * Bᴴ).trace := by
      rw [coefL_apply, hY.1.eq, hB, Matrix.mul_assoc, Matrix.trace_mul_comm]
    have h2 := ((hZ.mul_mul_conjTranspose_same (π U : Matrix n n ℂ)).mul_mul_conjTranspose_same B).trace_nonneg
    rw [← h1] at h2
    have h3 := congrArg Complex.re (Complex.norm_of_nonneg' h2)
    rwa [Complex.ofReal_re] at h3
  have h0 : ∫ U, (coefL π Y Z U).re ∂haarι ι = (Y * groupTwirl (haarι ι) π Z).trace.re := by
    have h2 : (Y * groupTwirl (haarι ι) π Z).trace = ∫ U, coefL π Y Z U ∂haarι ι := by
      rw [groupTwirl_apply, mint_mul_left _ (continuous_conj_rep π Z),
        trace_mint (continuous_const.matrix_mul (continuous_conj_rep π Z))]
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp only [coefL_apply, hY.1.eq]
    rw [h2]
    exact integral_re ((coefL π Y Z).integrable _)
  have h3 := trace_conjTranspose_mul_lowDegree (s := s) π Y Z
  rw [hY.1.eq] at h3
  rw [h3, inner_def, ← h0, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_star_mul _ _ _).norm (((coefL π Y Z).integrable _).re.const_mul N) fun U => ?_)
  simp only [norm_mul, norm_star, hpos]
  refine mul_le_mul_of_nonneg_right (norm_degreeKernel_apply_le U) ?_
  rw [← hpos]
  exact norm_nonneg _

/-! ## Averages on matrices without a part of low degree -/

/-- The average over `ν` acts on coefficient functions as `avgR ν`. -/
theorem avgR_coefL (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] (A X : Matrix n n ℂ) :
    avgR ν (coefL π A X) = coefL π A (groupTwirl ν π X) := by
  refine HaarFun.ext fun V => ?_
  have h1 : coefL π A (groupTwirl ν π X) V = coefL π ((π V : Matrix n n ℂ)ᴴ * A * (π V : Matrix n n ℂ))
      (groupTwirl ν π X) 1 := by
    rw [← transL_coefL, transL_apply, mul_one]
  rw [h1, coefL_apply_one, groupTwirl_apply, mint_mul_left _ (continuous_conj_rep π X),
    trace_mint (continuous_const.matrix_mul (continuous_conj_rep π X)), avgR_apply]
  refine integral_congr_ae (.of_forall fun U => ?_)
  have h2 : coefL π A X (V * U) = transL V (coefL π A X) U := rfl
  simp only [h2, transL_coefL, coefL_apply]

/-- **The coefficient functions for the matrix units** form an isometry. -/
theorem sum_norm_sq_coefL (X : Matrix n n ℂ) :
    ∑ p : n × n, ‖coefL π (Matrix.single p.1 p.2 1) X‖ ^ 2 = StrongKDesign.hsN X := by
  have h1 : ∀ (p : n × n) (U : UGι ι), coefL π (Matrix.single p.1 p.2 1) X U =
      ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) p.1 p.2 := fun p U => by
    rw [coefL_apply, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul]
  have h2 : ∀ U : UGι ι, ∑ p : n × n, ‖((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ) p.1 p.2‖ ^ 2 =
      StrongKDesign.hsN X := fun U => by
    rw [← hsN_eq_sum_prod, StrongKDesign.hsN, StrongKDesign.hsN]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc ((π U : Matrix n n ℂ) * (Xᴴ * (π U : Matrix n n ℂ)ᴴ) *
          ((π U : Matrix n n ℂ) * X * (π U : Matrix n n ℂ)ᴴ)).trace
        = ((π U : Matrix n n ℂ) * (Xᴴ * ((π U : Matrix n n ℂ)ᴴ * (π U : Matrix n n ℂ)) * X) *
            (π U : Matrix n n ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Xᴴ * X).trace := by
          rw [conjTranspose_mul_self_of_mem_unitaryGroup (π U).2, Matrix.mul_one, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup (π U).2, Matrix.one_mul]
  simp only [norm_sq_eq]
  rw [← integral_finsetSum _ fun p _ =>
    integrable_of_continuous _ ((coefL π (Matrix.single p.1 p.2 1) X).continuous.norm.pow 2)]
  simp only [h1, h2]
  simp

/-- `norm_avgR_sq_le` for functions of degree `t` that are orthogonal to degree `s`: the degrees between contribute
separately. -/
theorem norm_avgR_sq_le_of_mem_orthogonal [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] {C : ℝ}
    (hst : s ≤ t)
    (hC : ∀ j, s < j → j ≤ t → ∀ X : Matrix (Fin j → ι) (Fin j → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι j ι) X) ≤ C * StrongKDesign.hsN X) :
    ∀ u ∈ degreeHaar ι t, u ∈ (degreeHaar ι s)ᗮ → ‖avgR ν u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  induction t, hst using Nat.le_induction with
  | base =>
    intro u hu hu'
    have h0 : u = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hu' u hu)
    simp [h0]
  | succ t hst ih =>
    intro u hu hu'
    set v := (degreeHaar ι t).starProjection u
    have hv : v ∈ degreeHaar ι t := Submodule.starProjection_apply_mem _ _
    have hw : u - v ∈ (degreeHaar ι t)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have hle : (degreeHaar ι t)ᗮ ≤ (degreeHaar ι s)ᗮ := Submodule.orthogonal_le (degreeHaar_mono hst)
    have hv' : v ∈ (degreeHaar ι s)ᗮ := by
      have h1 := Submodule.sub_mem _ hu' (hle hw)
      rwa [sub_sub_cancel] at h1
    have h1 := ih (fun j h2 h3 => hC j h2 (h3.trans (Nat.le_succ t))) v hv hv'
    have h2 := norm_avgR_sq_le ν (hC (t + 1) (Nat.lt_succ_of_le hst) le_rfl)
      (Submodule.sub_mem _ hu (degreeHaar_mono (Nat.le_succ t) hv)) hw
    have h3 : ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖u - v‖ ^ 2 := by
      have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) v (u - v)
        ((Submodule.mem_orthogonal _ _).1 hw v hv)
      rw [add_sub_cancel] at h4
      simpa only [sq] using h4
    have h5 : ‖avgR ν u‖ ^ 2 = ‖avgR ν v‖ ^ 2 + ‖avgR ν (u - v)‖ ^ 2 := by
      have h4 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (avgR ν v) (avgR ν (u - v))
        ((Submodule.mem_orthogonal _ _).1 (avgR_mem_orthogonal ν hw) _ (avgR_mem ν hv))
      rw [← map_add, add_sub_cancel] at h4
      simpa only [sq] using h4
    rw [h5, h3, mul_add]
    exact add_le_add h1 h2

variable {π} in
/-- **Averages on matrices without a part of low degree.** Suppose that averaging over `ν` multiplies the squared norm
of traceless operators on `j` copies by at most `C`, for `s < j ≤ t`. Then the same holds for every representation `π`
of degree at most `t` and every matrix `X` with `lowDegree s π X = 0`. -/
theorem hsN_groupTwirl_le_of_lowDegree_eq_zero [Nonempty ι] (ν : Measure (UGι ι)) [IsProbabilityMeasure ν] {C : ℝ}
    (hst : s ≤ t)
    (hC : ∀ j, s < j → j ≤ t → ∀ X : Matrix (Fin j → ι) (Fin j → ι) ℂ, Weingarten.IsTraceless X →
      StrongKDesign.hsN (groupTwirl ν (tpowRepι j ι) X) ≤ C * StrongKDesign.hsN X)
    (hπ : RepDegreeLE π t) {X : Matrix n n ℂ} (hX : lowDegree s π X = 0) :
    StrongKDesign.hsN (groupTwirl ν π X) ≤ C * StrongKDesign.hsN X := by
  rw [← sum_norm_sq_coefL π, ← sum_norm_sq_coefL π, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← avgR_coefL]
  exact norm_avgR_sq_le_of_mem_orthogonal ν hst hC _ (hπ _ _) ((lowDegree_eq_zero_iff π).1 hX _)

end Rqc

end
