import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import Misc.Designs.Sharpenings.MatchingStrongRelative.Rates

/-!
# Moments of the triangular factor of a Gaussian matrix

Let `M` be a `3 × N` matrix with independent standard Gaussian entries and `M = L Q` with `L` lower triangular and `Q` with
orthonormal rows. The squares of the diagonal entries of `L` are independent chi-square variables with `N`, `N - 1` and
`N - 2` degrees of freedom.

## Main results

* `gaussMat N`: the law of `M`; `gaussMat_map_mul`: it is invariant under `M ↦ M R` for orthogonal `R`.
* `exists_lower_mul`: every `3 × N` matrix, `N ≥ 3`, is `L Q`, where `Q` consists of the first three rows of a matrix in
  `SO(N)`.
* **`integral_prod_diag`**: if `F M` is `|L 0 0|^(2α) |L 1 1|^(2β) |L 2 2|^(2γ)` for every such factorization with
  `L 0 0, L 1 1 ≠ 0`, then its mean is `rise N α · rise (N - 1) β · rise (N - 2) γ`; `integral_eq_rise_mul` is the form for
  complex functions with a constant factor.

## Proof of `integral_prod_diag`

The squares of the diagonal entries are ratios of the leading minors of `M Mᵀ`: `x·x`, `gramTwo x y / x·x` and
`gramThree x y z / gramTwo x y` for the rows `x, y, z`. For fixed `x, y` the last one is the sum of the squares of the
coordinates of `R z` other than the first two, where `R` is a rotation adapted to `x, y`. Since `R z` has the law of `z`,
its moments do not depend on `x, y` (`lintegral_sum_sq_pow`). The second one is treated in the same way for fixed `x`.
-/

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

/-- The law of a `3 × N` matrix with independent standard Gaussian entries. -/
def gaussMat (N : ℕ) : Measure (Fin 3 → Fin N → ℝ) :=
  Measure.pi fun _ : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal 0 1

instance (N : ℕ) : IsProbabilityMeasure (gaussMat N) := by
  unfold gaussMat
  infer_instance

/-- The law of one row. -/
abbrev rowGauss (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => gaussianReal 0 1

/-! ## Invariance -/

theorem measurable_firstThree :
    Measurable fun (x : Fin 6 → ℝ) (b : Fin 3) => x (Fin.castLE (by norm_num : 3 ≤ 6) b) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem rowGauss_map_first :
    (rowGauss 6).map (fun x (b : Fin 3) => x (Fin.castLE (by norm_num : 3 ≤ 6) b)) = rowGauss 3 := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_firstThree (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin 6 → ℝ) (b : Fin 3) => x (Fin.castLE (by norm_num : 3 ≤ 6) b)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin 6 => if h : i.1 < 3 then s ⟨i.1, h⟩ else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i.1 < 3
      · rw [dite_eq_left hi]
        exact h ⟨i.1, hi⟩
      · rw [dite_eq_right hi]
        exact Set.mem_univ _
    · intro h b
      have h2 := h (Fin.castLE (by norm_num : 3 ≤ 6) b)
      have hb : (Fin.castLE (by norm_num : 3 ≤ 6) b).1 < 3 := b.2
      rw [dite_eq_left hb] at h2
      exact h2
  rw [hpre, Measure.pi_pi]
  have h6 : ∏ i : Fin 6, gaussianReal 0 1 (if h : i.1 < 3 then s ⟨i.1, h⟩ else Set.univ) =
      ∏ i : Fin (3 + 3), gaussianReal 0 1 (if h : i.1 < 3 then s ⟨i.1, h⟩ else Set.univ) := rfl
  have h1 : ∀ i : Fin 3, gaussianReal 0 1
      (if h : (Fin.castAdd 3 i).1 < 3 then s ⟨(Fin.castAdd 3 i).1, h⟩ else Set.univ) = gaussianReal 0 1 (s i) := by
    intro i
    have hi : (Fin.castAdd 3 i).1 < 3 := i.2
    rw [dite_eq_left hi]
    rfl
  have h2 : ∀ i : Fin 3, gaussianReal 0 1
      (if h : (Fin.natAdd 3 i).1 < 3 then s ⟨(Fin.natAdd 3 i).1, h⟩ else Set.univ) = 1 := by
    intro i
    have hi : ¬ (Fin.natAdd 3 i).1 < 3 := by
      rw [Fin.val_natAdd]
      omega
    rw [dite_eq_right hi, measure_univ]
  refine h6.trans ?_
  rw [Fin.prod_univ_add, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_congr rfl fun i _ => h2 i,
    Finset.prod_const_one, mul_one]

/-- The law of the first three columns of a `3 × 6` Gaussian matrix. -/
theorem gaussMat_map_firstCols :
    (gaussMat 6).map (fun M => fun a (b : Fin 3) => M a (Fin.castLE (by norm_num) b)) = gaussMat 3 := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin 3 => rowGauss 6)
    (f := fun (_ : Fin 3) (x : Fin 6 → ℝ) (b : Fin 3) => x (Fin.castLE (by norm_num : 3 ≤ 6) b))
    (fun _ => measurable_firstThree.aemeasurable)
  exact h.trans (congrArg (fun ν : Fin 3 → Measure (Fin 3 → ℝ) => Measure.pi ν) (funext fun _ => rowGauss_map_first))

theorem transpose_mul_self_of_mul_transpose {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) : Rᵀ * R = 1 :=
  mul_eq_one_comm.1 hR

theorem mulVec_dotProduct_mulVec {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) (x y : Fin N → ℝ) :
    (R *ᵥ x) ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul_self_of_mul_transpose hR, one_mulVec]

/-- An orthogonal matrix as an isometry. -/
def rotIso {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 (R *ᵥ WithLp.ofLp x)
  invFun x := WithLp.toLp 2 (Rᵀ *ᵥ WithLp.ofLp x)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' r x := by ext i; simp [Matrix.mulVec_smul]
  left_inv x := by simp [Matrix.mulVec_mulVec, transpose_mul_self_of_mul_transpose hR]
  right_inv x := by simp [Matrix.mulVec_mulVec, hR]
  norm_map' x := by
    have h1 : ‖(WithLp.toLp 2 (R *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [pow_two]
      exact mulVec_dotProduct_mulVec hR (WithLp.ofLp x) (WithLp.ofLp x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem measurable_mulVec {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) : Measurable fun x : Fin N → ℝ => R *ᵥ x :=
  (continuous_const.matrix_mulVec continuous_id).measurable

theorem rowGauss_map_mulVec {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) :
    (rowGauss N).map (fun x => R *ᵥ x) = rowGauss N := by
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ)) := (PiLp.continuous_ofLp 2 _).measurable
  have hto : Measurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) := (PiLp.continuous_toLp 2 _).measurable
  have h2 : (stdGaussian (EuclideanSpace ℝ (Fin N))).map WithLp.ofLp = rowGauss N := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hof hto]
    exact Measure.map_id
  have hcomp : (fun x : Fin N → ℝ => R *ᵥ x) ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin N) → (Fin N → ℝ)) =
      WithLp.ofLp ∘ (rotIso hR) := rfl
  calc (rowGauss N).map (fun x => R *ᵥ x)
      = ((stdGaussian (EuclideanSpace ℝ (Fin N))).map WithLp.ofLp).map (fun x => R *ᵥ x) := by rw [h2]
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin N))).map (rotIso hR)).map WithLp.ofLp := by
        rw [Measure.map_map (measurable_mulVec R) hof, hcomp,
          ← Measure.map_map hof (rotIso hR).continuous.measurable]
    _ = rowGauss N := by rw [stdGaussian_map, h2]

/-- **Invariance under orthogonal matrices.** -/
theorem gaussMat_map_mul {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) :
    (gaussMat N).map (fun M => fun a b => (Matrix.of M * R) a b) = gaussMat N := by
  have hR' : Rᵀ * Rᵀᵀ = 1 := by
    rw [transpose_transpose]
    exact transpose_mul_self_of_mul_transpose hR
  have hfun : (fun (M : Fin 3 → Fin N → ℝ) => fun a b => (Matrix.of M * R) a b) = fun M a => Rᵀ *ᵥ M a := by
    funext M a
    rw [mulVec_transpose]
    rfl
  have h := Measure.pi_map_pi (μ := fun _ : Fin 3 => rowGauss N)
    (f := fun (_ : Fin 3) (x : Fin N → ℝ) => Rᵀ *ᵥ x) (fun _ => (measurable_mulVec Rᵀ).aemeasurable)
  rw [hfun]
  exact h.trans (congrArg (fun ν : Fin 3 → Measure (Fin N → ℝ) => Measure.pi ν)
    (funext fun _ => rowGauss_map_mulVec hR'))

/-! ## Integrability -/

/-- The power of the size of the entries is integrable. -/
theorem integrable_size_pow {N : ℕ} (m : ℕ) :
    Integrable (fun M : Fin 3 → Fin N → ℝ => (1 + ∑ a, ∑ b, |M a b|) ^ m) (gaussMat N) := by
  have hcoord : ∀ a b, MemLp (fun M : Fin 3 → Fin N → ℝ => |M a b|) (m : ℝ≥0∞) (gaussMat N) := by
    intro a b
    have h1 : MeasurePreserving (fun M : Fin 3 → Fin N → ℝ => M a b) (gaussMat N) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) b).comp
        (measurePreserving_eval (fun _ : Fin 3 => rowGauss N) a)
    have h2 : MemLp (fun M : Fin 3 → Fin N → ℝ => M a b) (m : ℝ≥0∞) (gaussMat N) :=
      (memLp_id_gaussianReal' (m : ℝ≥0∞) (ENNReal.natCast_ne_top m)).comp_measurePreserving h1
    exact h2.norm
  have hsum : MemLp (fun M : Fin 3 → Fin N → ℝ => 1 + ∑ a, ∑ b, |M a b|) (m : ℝ≥0∞) (gaussMat N) :=
    (memLp_const (1 : ℝ)).add (memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => hcoord a b)
  refine hsum.integrable_norm_pow'.congr (Filter.Eventually.of_forall fun M => ?_)
  have h0 : 0 ≤ 1 + ∑ a, ∑ b, |M a b| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
  change ‖1 + ∑ a, ∑ b, |M a b|‖ ^ m = (1 + ∑ a, ∑ b, |M a b|) ^ m
  rw [Real.norm_of_nonneg h0]

theorem continuous_matrixOf {N : ℕ} : Continuous fun M : Fin 3 → Fin N → ℝ => (Matrix.of M : Matrix (Fin 3) (Fin N) ℝ) :=
  continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)

/-- Polynomials in the entries are integrable. It is enough to have a bound by a power of the size of the entries. -/
theorem integrable_gaussMat {N : ℕ} {F : Matrix (Fin 3) (Fin N) ℝ → ℂ} (hF : Continuous F) {C : ℝ} {m : ℕ}
    (h : ∀ M, ‖F M‖ ≤ C * (1 + ∑ a, ∑ b, |M a b|) ^ m) : Integrable (fun M => F (Matrix.of M)) (gaussMat N) :=
  ((integrable_size_pow m).const_mul C).mono' (hF.comp continuous_matrixOf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun M => h (Matrix.of M))

/-! ## The triangular factorization -/

/-- `L` is lower triangular. -/
def IsLower (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ∀ a b : Fin 3, a < b → L a b = 0

/-- The first three rows of an `N × N` matrix. -/
def topRows {N : ℕ} (hN : 3 ≤ N) (R : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin 3) (Fin N) ℝ :=
  R.submatrix (Fin.castLE hN) id

/-- The triangular factorization by the process of Gram and Schmidt, without a condition on the determinant. -/
theorem exists_lower_mul_orthogonal {N : ℕ} (hN : 3 ≤ N) (M : Matrix (Fin 3) (Fin N) ℝ) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ),
      IsLower L ∧ R * Rᵀ = 1 ∧ M = L * topRows hN R := by
  let v : Fin N → EuclideanSpace ℝ (Fin N) := fun i => if h : i.1 < 3 then WithLp.toLp 2 (M ⟨i.1, h⟩) else 0
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) v
  let R : Matrix (Fin N) (Fin N) ℝ := of fun i j => (e i) j
  let L : Matrix (Fin 3) (Fin 3) ℝ := of fun a c => inner ℝ (e (Fin.castLE hN c)) (v (Fin.castLE hN a))
  have hv : ∀ a : Fin 3, v (Fin.castLE hN a) = WithLp.toLp 2 (M a) := by
    intro a
    have ha : (Fin.castLE hN a).1 < 3 := a.2
    change (if h : (Fin.castLE hN a).1 < 3 then (WithLp.toLp 2 (M ⟨(Fin.castLE hN a).1, h⟩) :
      EuclideanSpace ℝ (Fin N)) else 0) = _
    rw [dite_eq_left ha]
    rfl
  have hzero : ∀ i j : Fin N, i < j → inner ℝ (e j) (v i) = 0 := fun i j hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ v hij
  refine ⟨L, R, fun a c hac => ?_, ?_, ?_⟩
  · exact hzero (Fin.castLE hN a) (Fin.castLE hN c) (Fin.lt_def.2 (Fin.lt_def.1 hac))
  · ext i j
    have h := e.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, of_apply, Matrix.one_apply, R]
    rw [← h]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ext a c
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin N) => x c) (e.sum_repr' (v (Fin.castLE hN a)))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    have h' : (v (Fin.castLE hN a)).ofLp c = M a c := congrFun (congrArg WithLp.ofLp (hv a)) c
    rw [h'] at h
    rw [← h, Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Fin.castLE hN) (Fin.castLE_injective hN)
      (fun b : Fin 3 => L a b * topRows hN R b c)
      (fun i : Fin N => inner ℝ (e i) (v (Fin.castLE hN a)) * (e i).ofLp c) (fun i hi => ?_) fun b => rfl).symm
    have h3 : 3 ≤ i.1 := by
      by_contra h3
      exact hi ⟨⟨i.1, not_le.1 h3⟩, rfl⟩
    have hlt : Fin.castLE hN a < i := by
      rw [Fin.lt_def]
      exact lt_of_lt_of_le a.2 h3
    change inner ℝ (e i) (v (Fin.castLE hN a)) * (e i).ofLp c = 0
    rw [hzero _ _ hlt, zero_mul]

/-- **Triangular factorization**, for every matrix. For `N = 3` the sign of the determinant of the orthogonal factor is
moved into `L`. -/
theorem exists_lower_mul {N : ℕ} (hN : 3 ≤ N) (M : Matrix (Fin 3) (Fin N) ℝ) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ),
      IsLower L ∧ R * Rᵀ = 1 ∧ R.det = 1 ∧ M = L * topRows hN R := by
  obtain ⟨L, R, hL, hR, hM⟩ := exists_lower_mul_orthogonal hN M
  have hdet : R.det * R.det = 1 := by
    have h := congrArg Matrix.det hR
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.1 hdet with h1 | h1
  · exact ⟨L, R, hL, hR, h1, hM⟩
  -- change the sign of the third row of `R` and of the third column of `L`
  let s : Fin N → ℝ := fun i => if i = Fin.castLE hN 2 then -1 else 1
  have hs : ∀ i, s i * s i = 1 := by
    intro i
    change (if i = Fin.castLE hN 2 then (-1 : ℝ) else 1) * (if i = Fin.castLE hN 2 then (-1 : ℝ) else 1) = 1
    split_ifs <;> norm_num
  have hprod : ∏ i, s i = -1 := by
    change ∏ i, (if i = Fin.castLE hN 2 then (-1 : ℝ) else 1) = -1
    rw [Finset.prod_ite_eq']
    simp
  refine ⟨of fun a c => L a c * s (Fin.castLE hN c), diagonal s * R, fun a c hac => ?_, ?_, ?_, ?_⟩
  · rw [of_apply, hL a c hac, zero_mul]
  · have hss : (fun i => s i * s i) = fun _ => (1 : ℝ) := funext hs
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul,
      diagonal_mul_diagonal, hss, diagonal_one]
  · rw [Matrix.det_mul, det_diagonal, hprod, h1]
    norm_num
  · rw [hM]
    ext a c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : topRows hN (diagonal s * R) b c = s (Fin.castLE hN b) * topRows hN R b c := by
      change (diagonal s * R) (Fin.castLE hN b) c = _
      rw [diagonal_mul]
      rfl
    rw [h2, of_apply]
    calc L a b * topRows hN R b c
        = L a b * topRows hN R b c * (s (Fin.castLE hN b) * s (Fin.castLE hN b)) := by rw [hs, mul_one]
      _ = L a b * s (Fin.castLE hN b) * (s (Fin.castLE hN b) * topRows hN R b c) := by ring

theorem mul_topRows_zero {N : ℕ} (hN : 3 ≤ N) {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsLower L)
    (R : Matrix (Fin N) (Fin N) ℝ) : (L * topRows hN R) 0 = L 0 0 • R (Fin.castLE hN 0) := by
  have h1 : L 0 1 = 0 := hL 0 1 (by decide)
  have h2 : L 0 2 = 0 := hL 0 2 (by decide)
  funext j
  rw [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, zero_mul, zero_mul, add_zero, add_zero]
  rfl

theorem mul_topRows_one {N : ℕ} (hN : 3 ≤ N) {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsLower L)
    (R : Matrix (Fin N) (Fin N) ℝ) :
    (L * topRows hN R) 1 = L 1 0 • R (Fin.castLE hN 0) + L 1 1 • R (Fin.castLE hN 1) := by
  have h2 : L 1 2 = 0 := hL 1 2 (by decide)
  funext j
  rw [Matrix.mul_apply, Fin.sum_univ_three, h2, zero_mul, add_zero]
  rfl

theorem mul_topRows_two {N : ℕ} (hN : 3 ≤ N) (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ) :
    (L * topRows hN R) 2 =
      L 2 0 • R (Fin.castLE hN 0) + L 2 1 • R (Fin.castLE hN 1) + L 2 2 • R (Fin.castLE hN 2) := by
  funext j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rfl

theorem castLE_ne {N : ℕ} (hN : 3 ≤ N) {a b : Fin 3} (h : a ≠ b) : Fin.castLE hN a ≠ Fin.castLE hN b :=
  fun h' => h (Fin.castLE_injective hN h')

/-! ## Leading minors of the matrix of scalar products -/

/-- The second leading minor. -/
def gramTwo {N : ℕ} (x y : Fin N → ℝ) : ℝ := (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2

/-- The third leading minor. -/
def gramThree {N : ℕ} (x y z : Fin N → ℝ) : ℝ :=
  (x ⬝ᵥ x) * (y ⬝ᵥ y) * (z ⬝ᵥ z) + 2 * (x ⬝ᵥ y) * (x ⬝ᵥ z) * (y ⬝ᵥ z) - (x ⬝ᵥ x) * (y ⬝ᵥ z) ^ 2 -
    (y ⬝ᵥ y) * (x ⬝ᵥ z) ^ 2 - (z ⬝ᵥ z) * (x ⬝ᵥ y) ^ 2

theorem measurable_dot {X : Type*} [MeasurableSpace X] {N : ℕ} {f g : X → Fin N → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun p => f p ⬝ᵥ g p := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

theorem measurable_gramTwo {X : Type*} [MeasurableSpace X] {N : ℕ} {f g : X → Fin N → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun p => gramTwo (f p) (g p) :=
  ((measurable_dot hf hf).mul (measurable_dot hg hg)).sub ((measurable_dot hf hg).pow_const 2)

theorem measurable_gramThree {X : Type*} [MeasurableSpace X] {N : ℕ} {f g h : X → Fin N → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun p => gramThree (f p) (g p) (h p) :=
  (((((measurable_dot hf hf).mul (measurable_dot hg hg)).mul (measurable_dot hh hh)).add
    ((((measurable_dot hf hg).const_mul 2).mul (measurable_dot hf hh)).mul (measurable_dot hg hh))).sub
    ((measurable_dot hf hf).mul ((measurable_dot hg hh).pow_const 2))).sub
    ((measurable_dot hg hg).mul ((measurable_dot hf hh).pow_const 2)) |>.sub
    ((measurable_dot hh hh).mul ((measurable_dot hf hg).pow_const 2))

section Orthogonal

variable {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}

theorem row_dot (hR : R * Rᵀ = 1) (i j : Fin N) : R i ⬝ᵥ R j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hR i) j
  rw [Matrix.one_apply] at h
  exact h

theorem row_dot_self (hR : R * Rᵀ = 1) (i : Fin N) : R i ⬝ᵥ R i = 1 := by
  rw [row_dot hR]
  simp

theorem row_dot_ne (hR : R * Rᵀ = 1) {i j : Fin N} (h : i ≠ j) : R i ⬝ᵥ R j = 0 := by
  rw [row_dot hR, ite_eq_right h]

theorem sum_sq_mulVec (hR : R * Rᵀ = 1) (z : Fin N → ℝ) : ∑ j, (R *ᵥ z) j ^ 2 = z ⬝ᵥ z := by
  rw [← mulVec_dotProduct_mulVec hR z z]
  exact Finset.sum_congr rfl fun j _ => pow_two _

/-- The minors for vectors in the frame of the rows of `R`, with a general last vector. -/
theorem gram_frame (hR : R * Rᵀ = 1) {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) {a b c : ℝ} {x y : Fin N → ℝ} (z : Fin N → ℝ)
    (hx : x = a • R i₀) (hy : y = b • R i₀ + c • R i₁) :
    x ⬝ᵥ x = a ^ 2 ∧ gramTwo x z = a ^ 2 * ∑ j ∈ Finset.univ.erase i₀, (R *ᵥ z) j ^ 2 ∧
      gramTwo x y = a ^ 2 * c ^ 2 ∧
      gramThree x y z = a ^ 2 * c ^ 2 * ∑ j ∈ (Finset.univ.erase i₀).erase i₁, (R *ᵥ z) j ^ 2 := by
  have h00 := row_dot_self hR i₀
  have h11 := row_dot_self hR i₁
  have h01 := row_dot_ne hR hne
  have h10 := row_dot_ne hR hne.symm
  have e0 : R i₀ ⬝ᵥ z = (R *ᵥ z) i₀ := rfl
  have e1 : R i₁ ⬝ᵥ z = (R *ᵥ z) i₁ := rfl
  have s0 : (R *ᵥ z) i₀ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (R *ᵥ z) j ^ 2 = z ⬝ᵥ z := by
    rw [← sum_sq_mulVec hR z]
    exact Finset.add_sum_erase Finset.univ (fun j => (R *ᵥ z) j ^ 2) (Finset.mem_univ i₀)
  have s1 : (R *ᵥ z) i₁ ^ 2 + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, (R *ᵥ z) j ^ 2 =
      ∑ j ∈ Finset.univ.erase i₀, (R *ᵥ z) j ^ 2 :=
    Finset.add_sum_erase (Finset.univ.erase i₀) (fun j => (R *ᵥ z) j ^ 2)
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₁⟩)
  have hxx : x ⬝ᵥ x = a ^ 2 := by
    rw [hx]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h00]
    ring
  have hxy : x ⬝ᵥ y = a * b := by
    rw [hx, hy]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul, h00, h01]
    ring
  have hyy : y ⬝ᵥ y = b ^ 2 + c ^ 2 := by
    rw [hy]
    simp only [smul_dotProduct, dotProduct_smul, dotProduct_add, add_dotProduct, smul_eq_mul, h00, h01, h10, h11]
    ring
  have hxz : x ⬝ᵥ z = a * (R *ᵥ z) i₀ := by
    rw [hx, smul_dotProduct, smul_eq_mul, e0]
  have hyz : y ⬝ᵥ z = b * (R *ᵥ z) i₀ + c * (R *ᵥ z) i₁ := by
    rw [hy, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, e0, e1]
  refine ⟨hxx, ?_, ?_, ?_⟩
  · rw [gramTwo, hxx, hxz, ← s0]
    ring
  · rw [gramTwo, hxx, hxy, hyy]
    ring
  · rw [gramThree, hxx, hxy, hyy, hxz, hyz, ← s0, ← s1]
    ring

/-- The third minor for three vectors in the frame. -/
theorem gramThree_frame (hR : R * Rᵀ = 1) {i₀ i₁ i₂ : Fin N} (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    {a b c d e f : ℝ} {x y z : Fin N → ℝ} (hx : x = a • R i₀) (hy : y = b • R i₀ + c • R i₁)
    (hz : z = d • R i₀ + e • R i₁ + f • R i₂) : gramThree x y z = a ^ 2 * c ^ 2 * f ^ 2 := by
  have h00 := row_dot_self hR i₀
  have h11 := row_dot_self hR i₁
  have h22 := row_dot_self hR i₂
  have h01 := row_dot_ne hR h₀₁
  have h10 := row_dot_ne hR h₀₁.symm
  have h02 := row_dot_ne hR h₀₂
  have h20 := row_dot_ne hR h₀₂.symm
  have h12 := row_dot_ne hR h₁₂
  have h21 := row_dot_ne hR h₁₂.symm
  rw [hx, hy, hz]
  simp only [gramThree, smul_dotProduct, dotProduct_smul, dotProduct_add, add_dotProduct, smul_eq_mul, h00, h11, h22,
    h01, h10, h02, h20, h12, h21]
  ring

end Orthogonal

/-- Two vectors in the frame of the rows of a rotation. -/
theorem exists_frame {N : ℕ} (hN : 3 ≤ N) (x y : Fin N → ℝ) :
    ∃ (R : Matrix (Fin N) (Fin N) ℝ) (a b c : ℝ), R * Rᵀ = 1 ∧ x = a • R (Fin.castLE hN 0) ∧
      y = b • R (Fin.castLE hN 0) + c • R (Fin.castLE hN 1) := by
  obtain ⟨L, R, hL, hR, -, hM⟩ := exists_lower_mul hN (Matrix.of ![x, y, 0])
  refine ⟨R, L 0 0, L 1 0, L 1 1, hR, ?_, ?_⟩
  · have h : (Matrix.of ![x, y, 0] : Matrix (Fin 3) (Fin N) ℝ) 0 = (L * topRows hN R) 0 := congrFun hM 0
    exact h.trans (mul_topRows_zero hN hL R)
  · have h : (Matrix.of ![x, y, 0] : Matrix (Fin 3) (Fin N) ℝ) 1 = (L * topRows hN R) 1 := congrFun hM 1
    exact h.trans (mul_topRows_one hN hL R)

/-! ## Moments of a sum of squares -/

theorem rise_zero_right (a : ℕ) : rise a 0 = 1 := Finset.prod_range_zero _

theorem rise_nonneg (a t : ℕ) : 0 ≤ rise a t := Finset.prod_nonneg fun j _ => by positivity

/-- The binomial formula for `rise`. -/
theorem sum_choose_mul_rise (a b t : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, (t.choose p.1 : ℝ) * (rise a p.1 * rise b p.2) = rise (a + b) t := by
  induction t with
  | zero => simp [rise_zero_right]
  | succ t ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => rise a i * rise b j) t, rise_succ, ← ih, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hc : ((t.choose p.2 : ℕ) : ℝ) = ((t.choose p.1 : ℕ) : ℝ) := by
      rw [← hp', Nat.choose_symm_add]
    have ht : (t : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hp'.symm
    change (t.choose p.1 : ℝ) * (rise a p.1 * rise b (p.2 + 1)) + (t.choose p.2 : ℝ) * (rise a (p.1 + 1) * rise b p.2) =
      (t.choose p.1 : ℝ) * (rise a p.1 * rise b p.2) * (((a + b : ℕ) : ℝ) + 2 * (t : ℝ))
    rw [hc, rise_succ b p.2, rise_succ a p.1, ht]
    push_cast
    ring

/-- The even moments of a standard Gaussian variable in terms of the Gamma function. -/
theorem integral_sq_pow_gaussian_eq (i : ℕ) :
    ∫ t, (t ^ 2) ^ i ∂gaussianReal 0 1 = (Real.sqrt (2 * Real.pi))⁻¹ * (2 *
      ((1 / 2 : ℝ) ^ (-(2 * (i : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma ((2 * (i : ℝ) + 1) / 2))) := by
  have hpt : ∀ t : ℝ, gaussianPDFReal 0 1 t • (t ^ 2) ^ i =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ (2 * (i : ℝ)) * Real.exp (-(1 / 2) * |t| ^ (2 : ℝ))) := by
    intro t
    have h1 : |t| ^ (2 * (i : ℝ)) = (t ^ 2) ^ i := by
      rw [Real.rpow_mul (abs_nonneg t), Real.rpow_two, sq_abs, Real.rpow_natCast]
    have h2 : |t| ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_two, sq_abs]
    have h3 : -t ^ 2 / 2 = -(1 / 2) * t ^ 2 := by ring
    rw [h1, h2]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [h3]
    ring
  have hcongr : ∫ t : ℝ, gaussianPDFReal 0 1 t • (t ^ 2) ^ i =
      ∫ t : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * (|t| ^ (2 * (i : ℝ)) * Real.exp (-(1 / 2) * |t| ^ (2 : ℝ))) :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  have habs : ∫ t : ℝ, |t| ^ (2 * (i : ℝ)) * Real.exp (-(1 / 2) * |t| ^ (2 : ℝ)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * (i : ℝ)) * Real.exp (-(1 / 2) * t ^ (2 : ℝ)) :=
    integral_comp_abs (f := fun u : ℝ => u ^ (2 * (i : ℝ)) * Real.exp (-(1 / 2) * u ^ (2 : ℝ)))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, hcongr, integral_const_mul, habs]
  have hi : (-1 : ℝ) < 2 * (i : ℝ) := by
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  rw [integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * (i : ℝ)) (b := 1 / 2) two_pos hi (by norm_num)]

theorem integral_sq_pow_gaussian (i : ℕ) : ∫ t, (t ^ 2) ^ i ∂gaussianReal 0 1 = rise 1 i := by
  induction i with
  | zero =>
    rw [rise_zero_right]
    simp
  | succ i ih =>
    have e1 : (1 / 2 : ℝ) ^ (-(2 * ((i + 1 : ℕ) : ℝ) + 1) / 2) = (1 / 2 : ℝ) ^ (-(2 * (i : ℝ) + 1) / 2) * 2 := by
      have h : -(2 * ((i + 1 : ℕ) : ℝ) + 1) / 2 = -(2 * (i : ℝ) + 1) / 2 + (-1) := by
        push_cast
        ring
      rw [h, Real.rpow_add (by norm_num), Real.rpow_neg_one]
      norm_num
    have e2 : Real.Gamma ((2 * ((i + 1 : ℕ) : ℝ) + 1) / 2) =
        (2 * (i : ℝ) + 1) / 2 * Real.Gamma ((2 * (i : ℝ) + 1) / 2) := by
      have h : (2 * ((i + 1 : ℕ) : ℝ) + 1) / 2 = (2 * (i : ℝ) + 1) / 2 + 1 := by
        push_cast
        ring
      have h0 : (2 * (i : ℝ) + 1) / 2 ≠ 0 := by positivity
      rw [h, Real.Gamma_add_one h0]
    rw [rise_succ, ← ih, integral_sq_pow_gaussian_eq, integral_sq_pow_gaussian_eq, e1, e2, Nat.cast_one]
    ring

theorem lintegral_sq_pow_gaussian (i : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t ^ 2) ^ i ∂gaussianReal 0 1 = ENNReal.ofReal (rise 1 i) := by
  have hint : Integrable (fun t : ℝ => (t ^ 2) ^ i) (gaussianReal 0 1) := by
    have h : Integrable (fun t : ℝ => ‖id t‖ ^ (2 * i)) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' ((2 * i : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    change ‖t‖ ^ (2 * i) = (t ^ 2) ^ i
    rw [pow_mul, Real.norm_eq_abs, sq_abs]
  rw [← integral_sq_pow_gaussian i, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => pow_nonneg (sq_nonneg t) i)]
  exact lintegral_congr fun t => (ENNReal.ofReal_pow (sq_nonneg t) i).symm

theorem measurable_ofReal_sq : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2) :=
  (measurable_id.pow_const 2).ennreal_ofReal

theorem measurable_coord_sq {N : ℕ} (j : Fin N) : Measurable fun z : Fin N → ℝ => ENNReal.ofReal (z j ^ 2) :=
  measurable_ofReal_sq.comp (measurable_pi_apply j)

/-- **The moments of a sum of `|S|` squares of independent standard Gaussian variables.** -/
theorem lintegral_sum_sq_pow {N : ℕ} (S : Finset (Fin N)) (t : ℕ) :
    ∫⁻ z, (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ t ∂rowGauss N = ENNReal.ofReal (rise S.card t) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    rcases t with - | t
    · simp [rise_zero_right]
    · have h0 : rise 0 (t + 1) = 0 := Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos t)) (by simp)
      simp [h0]
  | insert a S ha ih =>
    have hindep := iIndepFun_pi (μ := fun _ : Fin N => gaussianReal 0 1)
      (X := fun (_ : Fin N) (u : ℝ) => ENNReal.ofReal (u ^ 2)) (fun _ => measurable_ofReal_sq.aemeasurable)
    have hsum := hindep.indepFun_finsetSum_of_notMem (fun j => measurable_coord_sq j) ha
    have hfun : (∑ j ∈ S, fun z : Fin N → ℝ => ENNReal.ofReal (z j ^ 2)) =
        fun z => ∑ j ∈ S, ENNReal.ofReal (z j ^ 2) := by
      funext z
      exact Finset.sum_apply _ _ _
    have hind : IndepFun (fun z : Fin N → ℝ => ∑ j ∈ S, ENNReal.ofReal (z j ^ 2))
        (fun z => ENNReal.ofReal (z a ^ 2)) (rowGauss N) := by
      rw [← hfun]
      exact hsum
    have hmS : Measurable fun z : Fin N → ℝ => ∑ j ∈ S, ENNReal.ofReal (z j ^ 2) :=
      Finset.measurable_sum _ fun j _ => measurable_coord_sq j
    have hone : ∀ i : ℕ, ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (z a ^ 2) ^ i ∂rowGauss N = ENNReal.ofReal (rise 1 i) := by
      intro i
      have h := (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) a).lintegral_comp
        (measurable_ofReal_sq.pow_const i)
      exact h.trans (lintegral_sq_pow_gaussian i)
    have hterm : ∀ p : ℕ × ℕ, ∫⁻ z : Fin N → ℝ, (t.choose p.1 : ℝ≥0∞) *
        (ENNReal.ofReal (z a ^ 2) ^ p.1 * (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ p.2) ∂rowGauss N =
        ENNReal.ofReal ((t.choose p.1 : ℝ) * (rise 1 p.1 * rise S.card p.2)) := by
      intro p
      have hp : IndepFun (fun z : Fin N → ℝ => ENNReal.ofReal (z a ^ 2) ^ p.1)
          (fun z => (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ p.2) (rowGauss N) :=
        hind.symm.comp (φ := fun u : ℝ≥0∞ => u ^ p.1) (ψ := fun u : ℝ≥0∞ => u ^ p.2)
          (measurable_id.pow_const p.1) (measurable_id.pow_const p.2)
      have hmp : Measurable fun z : Fin N → ℝ =>
          ENNReal.ofReal (z a ^ 2) ^ p.1 * (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ p.2 :=
        ((measurable_coord_sq a).pow_const p.1).mul (hmS.pow_const p.2)
      rw [lintegral_const_mul _ hmp,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' ((measurable_coord_sq a).pow_const p.1).aemeasurable
          (hmS.pow_const p.2).aemeasurable hp, hone p.1, ih p.2,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (rise_nonneg _ _), ENNReal.ofReal_natCast]
    have hpt : ∀ z : Fin N → ℝ, (∑ j ∈ insert a S, ENNReal.ofReal (z j ^ 2)) ^ t =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, (t.choose p.1 : ℝ≥0∞) *
          (ENNReal.ofReal (z a ^ 2) ^ p.1 * (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ p.2) := by
      intro z
      rw [Finset.sum_insert ha, (Commute.all _ _).add_pow']
      exact Finset.sum_congr rfl fun p _ => nsmul_eq_mul _ _
    have hcast : ENNReal.ofReal (∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
        (t.choose p.1 : ℝ) * (rise 1 p.1 * rise S.card p.2)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, ENNReal.ofReal ((t.choose p.1 : ℝ) * (rise 1 p.1 * rise S.card p.2)) :=
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg (t.choose p.1))
        (mul_nonneg (rise_nonneg 1 p.1) (rise_nonneg S.card p.2))
    have hmp : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal t, Measurable fun z : Fin N → ℝ => (t.choose p.1 : ℝ≥0∞) *
        (ENNReal.ofReal (z a ^ 2) ^ p.1 * (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ p.2) := fun p _ =>
      measurable_const.mul (((measurable_coord_sq a).pow_const p.1).mul (hmS.pow_const p.2))
    rw [lintegral_congr hpt, lintegral_finsetSum _ hmp, Finset.sum_congr rfl fun p _ => hterm p, ← hcast,
      sum_choose_mul_rise, Finset.card_insert_of_notMem ha, add_comm 1]

/-- The same for the coordinates of `R z`. -/
theorem lintegral_rot {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R * Rᵀ = 1) (S : Finset (Fin N)) (t : ℕ) :
    ∫⁻ z, (∑ j ∈ S, ENNReal.ofReal ((R *ᵥ z) j ^ 2)) ^ t ∂rowGauss N = ENNReal.ofReal (rise S.card t) := by
  have hf : Measurable fun z : Fin N → ℝ => (∑ j ∈ S, ENNReal.ofReal (z j ^ 2)) ^ t :=
    (Finset.measurable_sum _ fun j _ => measurable_coord_sq j).pow_const t
  have h := lintegral_map (μ := rowGauss N) hf (measurable_mulVec R)
  rw [rowGauss_map_mulVec hR] at h
  exact h.symm.trans (lintegral_sum_sq_pow S t)

/-! ## The three factors -/

theorem lintegral_gaussMat {N : ℕ} {H : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hH : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => H p.1 p.2.1 p.2.2) :
    ∫⁻ M, H (M 0) (M 1) (M 2) ∂gaussMat N =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, H x y z ∂rowGauss N ∂rowGauss N ∂rowGauss N := by
  have hH' : Measurable fun p : (Fin N → ℝ) × (Fin 2 → Fin N → ℝ) => H p.1 (p.2 0) (p.2 1) :=
    hH.comp (g := fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => H p.1 p.2.1 p.2.2)
      (f := fun p : (Fin N → ℝ) × (Fin 2 → Fin N → ℝ) => (p.1, p.2 0, p.2 1))
      (measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd)))
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 => rowGauss N) 0).lintegral_comp hH').trans
    (lintegral_prod _ hH'.aemeasurable)
  refine Eq.trans ?_ (h.trans (lintegral_congr fun x => ?_))
  · rfl
  · have hx : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) => H x p.1 p.2 :=
      hH.comp (g := fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) => H p.1 p.2.1 p.2.2)
        (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) => (x, p.1, p.2))
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    exact ((measurePreserving_finTwoArrow (rowGauss N)).lintegral_comp hx).trans (lintegral_prod _ hx.aemeasurable)

/-- The factor of the first row. -/
def wOne {N : ℕ} (α : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ := ENNReal.ofReal (x ⬝ᵥ x) ^ α

/-- The factor of the second row. -/
def wTwo {N : ℕ} (β : ℕ) (x y : Fin N → ℝ) : ℝ≥0∞ := ENNReal.ofReal (gramTwo x y / (x ⬝ᵥ x)) ^ β

/-- The factor of the third row. -/
def wThree {N : ℕ} (γ : ℕ) (x y z : Fin N → ℝ) : ℝ≥0∞ := ENNReal.ofReal (gramThree x y z / gramTwo x y) ^ γ

section Factors

variable {X : Type*} [MeasurableSpace X] {N : ℕ} {f g h : X → Fin N → ℝ}

theorem measurable_wOne (α : ℕ) (hf : Measurable f) : Measurable fun p => wOne α (f p) :=
  (measurable_dot hf hf).ennreal_ofReal.pow_const α

theorem measurable_wTwo (β : ℕ) (hf : Measurable f) (hg : Measurable g) : Measurable fun p => wTwo β (f p) (g p) :=
  ((measurable_gramTwo hf hg).div (measurable_dot hf hf)).ennreal_ofReal.pow_const β

theorem measurable_wThree (γ : ℕ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun p => wThree γ (f p) (g p) (h p) :=
  ((measurable_gramThree hf hg hh).div (measurable_gramTwo hf hg)).ennreal_ofReal.pow_const γ

end Factors

theorem ofReal_sum_sq {N : ℕ} (S : Finset (Fin N)) (w : Fin N → ℝ) :
    ENNReal.ofReal (∑ j ∈ S, w j ^ 2) = ∑ j ∈ S, ENNReal.ofReal (w j ^ 2) :=
  ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (w j)

theorem lintegral_wOne {N : ℕ} (α : ℕ) : ∫⁻ x : Fin N → ℝ, wOne α x ∂rowGauss N = ENNReal.ofReal (rise N α) := by
  have hpt : ∀ x : Fin N → ℝ, wOne α x = (∑ j ∈ Finset.univ, ENNReal.ofReal (x j ^ 2)) ^ α := by
    intro x
    have h : x ⬝ᵥ x = ∑ j ∈ Finset.univ, x j ^ 2 := Finset.sum_congr rfl fun j _ => (pow_two (x j)).symm
    rw [wOne, h, ofReal_sum_sq]
  rw [lintegral_congr hpt, lintegral_sum_sq_pow, Finset.card_univ, Fintype.card_fin]

theorem lintegral_wTwo {N : ℕ} (hN : 3 ≤ N) (β : ℕ) {x : Fin N → ℝ} (hx : x ⬝ᵥ x ≠ 0) :
    ∫⁻ y, wTwo β x y ∂rowGauss N = ENNReal.ofReal (rise (N - 1) β) := by
  obtain ⟨R, a, b, c, hR, h1, h2⟩ := exists_frame hN x 0
  have hne : Fin.castLE hN 0 ≠ Fin.castLE hN 1 := castLE_ne hN (by decide)
  have hpt : ∀ y, wTwo β x y =
      (∑ j ∈ Finset.univ.erase (Fin.castLE hN 0), ENNReal.ofReal ((R *ᵥ y) j ^ 2)) ^ β := by
    intro y
    obtain ⟨g1, g2, -, -⟩ := gram_frame hR hne y h1 h2
    rw [g1] at hx
    rw [wTwo, g2, g1, mul_div_cancel_left₀ _ hx, ofReal_sum_sq]
  have hcard : (Finset.univ.erase (Fin.castLE hN 0)).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [lintegral_congr hpt, lintegral_rot hR, hcard]

theorem lintegral_wThree {N : ℕ} (hN : 3 ≤ N) (γ : ℕ) {x y : Fin N → ℝ} (hxy : gramTwo x y ≠ 0) :
    ∫⁻ z, wThree γ x y z ∂rowGauss N = ENNReal.ofReal (rise (N - 2) γ) := by
  obtain ⟨R, a, b, c, hR, h1, h2⟩ := exists_frame hN x y
  have hne : Fin.castLE hN 0 ≠ Fin.castLE hN 1 := castLE_ne hN (by decide)
  have hpt : ∀ z, wThree γ x y z = (∑ j ∈ (Finset.univ.erase (Fin.castLE hN 0)).erase (Fin.castLE hN 1),
      ENNReal.ofReal ((R *ᵥ z) j ^ 2)) ^ γ := by
    intro z
    obtain ⟨-, -, g3, g4⟩ := gram_frame hR hne z h1 h2
    rw [g3] at hxy
    rw [wThree, g4, g3, mul_div_cancel_left₀ _ hxy, ofReal_sum_sq]
  have hcard : ((Finset.univ.erase (Fin.castLE hN 0)).erase (Fin.castLE hN 1)).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [lintegral_congr hpt, lintegral_rot hR, hcard]

theorem ae_coord_ne_zero {N : ℕ} (i : Fin N) : ∀ᵐ x : Fin N → ℝ ∂rowGauss N, x i ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.ae_eval_ne (fun _ : Fin N => gaussianReal 0 1) i 0

theorem ae_dot_self {N : ℕ} (hN : 3 ≤ N) : ∀ᵐ x : Fin N → ℝ ∂rowGauss N, x ⬝ᵥ x ≠ 0 := by
  filter_upwards [ae_coord_ne_zero (Fin.castLE hN 0)] with x hx
  have h : x (Fin.castLE hN 0) * x (Fin.castLE hN 0) ≤ ∑ j, x j * x j :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ _)
  exact (lt_of_lt_of_le (mul_self_pos.2 hx) h).ne'

theorem ae_gramTwo {N : ℕ} (hN : 3 ≤ N) {x : Fin N → ℝ} (hx : x ⬝ᵥ x ≠ 0) :
    ∀ᵐ y ∂rowGauss N, gramTwo x y ≠ 0 := by
  obtain ⟨R, a, b, c, hR, h1, h2⟩ := exists_frame hN x 0
  have hne : Fin.castLE hN 0 ≠ Fin.castLE hN 1 := castLE_ne hN (by decide)
  have h3 : ∀ᵐ y ∂(rowGauss N).map (fun z => R *ᵥ z), y (Fin.castLE hN 1) ≠ 0 := by
    rw [rowGauss_map_mulVec hR]
    exact ae_coord_ne_zero _
  filter_upwards [ae_of_ae_map (measurable_mulVec R).aemeasurable h3] with y hy
  obtain ⟨g1, g2, -, -⟩ := gram_frame hR hne y h1 h2
  rw [g1] at hx
  rw [g2]
  have h : (R *ᵥ y) (Fin.castLE hN 1) ^ 2 ≤ ∑ j ∈ Finset.univ.erase (Fin.castLE hN 0), (R *ᵥ y) j ^ 2 :=
    Finset.single_le_sum (f := fun j => (R *ᵥ y) j ^ 2) (fun j _ => sq_nonneg ((R *ᵥ y) j))
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)
  have h0 : 0 < (R *ᵥ y) (Fin.castLE hN 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hy).symm
  exact mul_ne_zero hx (lt_of_lt_of_le h0 h).ne'

theorem lintegral_weight {N : ℕ} (hN : 3 ≤ N) (α β γ : ℕ) :
    ∫⁻ M, wOne α (M 0) * wTwo β (M 0) (M 1) * wThree γ (M 0) (M 1) (M 2) ∂gaussMat N =
      ENNReal.ofReal (rise N α) * ENNReal.ofReal (rise (N - 1) β) * ENNReal.ofReal (rise (N - 2) γ) := by
  have hm : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
      wOne α p.1 * wTwo β p.1 p.2.1 * wThree γ p.1 p.2.1 p.2.2 :=
    ((measurable_wOne α measurable_fst).mul (measurable_wTwo β measurable_fst (measurable_fst.comp measurable_snd))).mul
      (measurable_wThree γ measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have h2 : ∀ᵐ x ∂rowGauss N,
      ∫⁻ y, ∫⁻ z, wOne α x * wTwo β x y * wThree γ x y z ∂rowGauss N ∂rowGauss N =
        wOne α x * (ENNReal.ofReal (rise (N - 1) β) * ENNReal.ofReal (rise (N - 2) γ)) := by
    filter_upwards [ae_dot_self hN] with x hx
    have h3 : ∀ᵐ y ∂rowGauss N, ∫⁻ z, wOne α x * wTwo β x y * wThree γ x y z ∂rowGauss N =
        wOne α x * ENNReal.ofReal (rise (N - 2) γ) * wTwo β x y := by
      filter_upwards [ae_gramTwo hN hx] with y hy
      have hm3 : Measurable fun z : Fin N → ℝ => wThree γ x y z :=
        measurable_wThree γ measurable_const measurable_const measurable_id
      rw [lintegral_const_mul _ hm3, lintegral_wThree hN γ hy]
      ring
    have hm2 : Measurable fun y : Fin N → ℝ => wTwo β x y := measurable_wTwo β measurable_const measurable_id
    rw [lintegral_congr_ae h3, lintegral_const_mul _ hm2, lintegral_wTwo hN β hx]
    ring
  refine (lintegral_gaussMat (H := fun x y z => wOne α x * wTwo β x y * wThree γ x y z) hm).trans ?_
  refine (lintegral_congr_ae h2).trans ?_
  have hm1 : Measurable fun x : Fin N → ℝ => wOne α x := measurable_wOne α measurable_id
  rw [lintegral_mul_const _ hm1, lintegral_wOne, mul_assoc]

theorem ae_gaussMat_gramTwo {N : ℕ} (hN : 3 ≤ N) : ∀ᵐ M ∂gaussMat N, gramTwo (M 0) (M 1) ≠ 0 := by
  classical
  have hm : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) =>
      if gramTwo p.1 p.2.1 = 0 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_gramTwo measurable_fst (measurable_fst.comp measurable_snd))
      measurable_const) measurable_const measurable_const
  have hm' : Measurable fun M : Fin 3 → Fin N → ℝ => if gramTwo (M 0) (M 1) = 0 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_gramTwo (measurable_pi_apply 0) (measurable_pi_apply 1))
      measurable_const) measurable_const measurable_const
  have h1 : ∀ᵐ x ∂rowGauss N, ∫⁻ y, ∫⁻ _z : Fin N → ℝ, (if gramTwo x y = 0 then (1 : ℝ≥0∞) else 0)
      ∂rowGauss N ∂rowGauss N = 0 := by
    filter_upwards [ae_dot_self hN] with x hx
    have h2 : ∀ᵐ y ∂rowGauss N, ∫⁻ _z : Fin N → ℝ, (if gramTwo x y = 0 then (1 : ℝ≥0∞) else 0) ∂rowGauss N = 0 := by
      filter_upwards [ae_gramTwo hN hx] with y hy
      rw [ite_eq_right hy, lintegral_zero]
    exact (lintegral_congr_ae (g := fun _ => 0) h2).trans lintegral_zero
  have h0 : ∫⁻ M, (if gramTwo (M 0) (M 1) = 0 then (1 : ℝ≥0∞) else 0) ∂gaussMat N = 0 :=
    (lintegral_gaussMat (H := fun x y _ => if gramTwo x y = 0 then (1 : ℝ≥0∞) else 0) hm).trans
      ((lintegral_congr_ae (g := fun _ => 0) h1).trans lintegral_zero)
  filter_upwards [(lintegral_eq_zero_iff hm').1 h0] with M hM
  intro hz
  have h3 : (if gramTwo (M 0) (M 1) = 0 then (1 : ℝ≥0∞) else 0) = 0 := hM
  rw [ite_eq_left hz] at h3
  exact one_ne_zero h3

/-- Almost every matrix has a triangular factorization with nonzero entries `L 0 0` and `L 1 1`, and the squares of the
diagonal are the ratios of the minors. -/
theorem ae_exists_lower {N : ℕ} (hN : 3 ≤ N) : ∀ᵐ M ∂gaussMat N,
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ), IsLower L ∧ R * Rᵀ = 1 ∧ R.det = 1 ∧
      L 0 0 ≠ 0 ∧ L 1 1 ≠ 0 ∧ (Matrix.of M : Matrix (Fin 3) (Fin N) ℝ) = L * topRows hN R ∧
      M 0 ⬝ᵥ M 0 = L 0 0 ^ 2 ∧ gramTwo (M 0) (M 1) / (M 0 ⬝ᵥ M 0) = L 1 1 ^ 2 ∧
      gramThree (M 0) (M 1) (M 2) / gramTwo (M 0) (M 1) = L 2 2 ^ 2 := by
  filter_upwards [ae_gaussMat_gramTwo hN] with M hM
  obtain ⟨L, R, hL, hR, hd, hMeq⟩ := exists_lower_mul hN (Matrix.of M)
  have r0 : M 0 = L 0 0 • R (Fin.castLE hN 0) := by
    have h : M 0 = (L * topRows hN R) 0 := congrFun hMeq 0
    exact h.trans (mul_topRows_zero hN hL R)
  have r1 : M 1 = L 1 0 • R (Fin.castLE hN 0) + L 1 1 • R (Fin.castLE hN 1) := by
    have h : M 1 = (L * topRows hN R) 1 := congrFun hMeq 1
    exact h.trans (mul_topRows_one hN hL R)
  have r2 : M 2 = L 2 0 • R (Fin.castLE hN 0) + L 2 1 • R (Fin.castLE hN 1) + L 2 2 • R (Fin.castLE hN 2) := by
    have h : M 2 = (L * topRows hN R) 2 := congrFun hMeq 2
    exact h.trans (mul_topRows_two hN L R)
  have h01 : Fin.castLE hN 0 ≠ Fin.castLE hN 1 := castLE_ne hN (by decide)
  have h02 : Fin.castLE hN 0 ≠ Fin.castLE hN 2 := castLE_ne hN (by decide)
  have h12 : Fin.castLE hN 1 ≠ Fin.castLE hN 2 := castLE_ne hN (by decide)
  obtain ⟨g1, -, g3, -⟩ := gram_frame hR h01 (M 2) r0 r1
  have g4 := gramThree_frame hR h01 h02 h12 r0 r1 r2
  rw [g3] at hM
  have ha : L 0 0 ^ 2 ≠ 0 := left_ne_zero_of_mul hM
  have hc : L 1 1 ^ 2 ≠ 0 := right_ne_zero_of_mul hM
  refine ⟨L, R, hL, hR, hd, fun h => ha (by rw [h]; norm_num), fun h => hc (by rw [h]; norm_num), hMeq, g1, ?_, ?_⟩
  · rw [g3, g1, mul_div_cancel_left₀ _ ha]
  · rw [g4, g3, mul_div_cancel_left₀ _ hM]

/-! ## The moments -/

/-- The product of powers of the squares of the diagonal, as a function of the rows. -/
def diagWeight {N : ℕ} (α β γ : ℕ) (x y z : Fin N → ℝ) : ℝ :=
  (x ⬝ᵥ x) ^ α * (gramTwo x y / (x ⬝ᵥ x)) ^ β * (gramThree x y z / gramTwo x y) ^ γ

theorem diagWeight_eq {N : ℕ} (α β γ : ℕ) {x y z : Fin N → ℝ} {a b c : ℝ} (h1 : x ⬝ᵥ x = a ^ 2)
    (h2 : gramTwo x y / (x ⬝ᵥ x) = b ^ 2) (h3 : gramThree x y z / gramTwo x y = c ^ 2) :
    diagWeight α β γ x y z = a ^ (2 * α) * b ^ (2 * β) * c ^ (2 * γ) := by
  rw [diagWeight, h3, h2, h1, pow_mul a, pow_mul b, pow_mul c]

theorem integral_diagWeight {N : ℕ} (hN : 3 ≤ N) (α β γ : ℕ) :
    ∫ M, diagWeight α β γ (M 0) (M 1) (M 2) ∂gaussMat N = rise N α * rise (N - 1) β * rise (N - 2) γ := by
  have hae := ae_exists_lower hN
  have hnn : 0 ≤ᵐ[gaussMat N] fun M => diagWeight α β γ (M 0) (M 1) (M 2) := by
    filter_upwards [hae] with M hM
    obtain ⟨L, R, -, -, -, -, -, -, h1, h2, h3⟩ := hM
    change 0 ≤ diagWeight α β γ (M 0) (M 1) (M 2)
    rw [diagWeight, h3, h2, h1]
    positivity
  have m0 : Measurable fun M : Fin 3 → Fin N → ℝ => M 0 := measurable_pi_apply 0
  have m1 : Measurable fun M : Fin 3 → Fin N → ℝ => M 1 := measurable_pi_apply 1
  have m2 : Measurable fun M : Fin 3 → Fin N → ℝ => M 2 := measurable_pi_apply 2
  have hmeas : Measurable fun M : Fin 3 → Fin N → ℝ => diagWeight α β γ (M 0) (M 1) (M 2) :=
    (((measurable_dot m0 m0).pow_const α).mul
      (((measurable_gramTwo m0 m1).div (measurable_dot m0 m0)).pow_const β)).mul
      (((measurable_gramThree m0 m1 m2).div (measurable_gramTwo m0 m1)).pow_const γ)
  have h : ∫⁻ M, ENNReal.ofReal (diagWeight α β γ (M 0) (M 1) (M 2)) ∂gaussMat N =
      ∫⁻ M, wOne α (M 0) * wTwo β (M 0) (M 1) * wThree γ (M 0) (M 1) (M 2) ∂gaussMat N := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with M hM
    obtain ⟨L, R, -, -, -, -, -, -, h1, h2, h3⟩ := hM
    rw [diagWeight, wOne, wTwo, wThree, h3, h2, h1, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (sq_nonneg _), ENNReal.ofReal_pow (sq_nonneg _),
      ENNReal.ofReal_pow (sq_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, h, lintegral_weight hN,
    ← ENNReal.ofReal_mul (rise_nonneg _ _), ← ENNReal.ofReal_mul (mul_nonneg (rise_nonneg _ _) (rise_nonneg _ _)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (rise_nonneg _ _) (rise_nonneg _ _)) (rise_nonneg _ _))]

/-- **The moments of the diagonal of the triangular factor.** The squares of the diagonal are unique if `L 0 0` and
`L 1 1` are not zero, and this holds almost surely. -/
theorem integral_prod_diag {N : ℕ} (hN : 3 ≤ N) (α β γ : ℕ) {F : Matrix (Fin 3) (Fin N) ℝ → ℝ}
    (hF : ∀ (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ), IsLower L → R * Rᵀ = 1 → R.det = 1 →
      L 0 0 ≠ 0 → L 1 1 ≠ 0 →
      F (L * topRows hN R) = L 0 0 ^ (2 * α) * L 1 1 ^ (2 * β) * L 2 2 ^ (2 * γ)) :
    ∫ M, F (Matrix.of M) ∂gaussMat N = rise N α * rise (N - 1) β * rise (N - 2) γ := by
  rw [← integral_diagWeight hN α β γ]
  refine integral_congr_ae ?_
  filter_upwards [ae_exists_lower hN] with M hM
  obtain ⟨L, R, hL, hR, hd, h00, h11, hMeq, h1, h2, h3⟩ := hM
  rw [diagWeight_eq α β γ h1 h2 h3, hMeq]
  exact hF L R hL hR hd h00 h11

/-- The same for a complex function that is a constant times the product of the powers. -/
theorem integral_eq_rise_mul {N : ℕ} (hN : 3 ≤ N) (α β γ : ℕ) {F : Matrix (Fin 3) (Fin N) ℝ → ℂ} {c : ℂ}
    (hF : ∀ (L : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin N) (Fin N) ℝ), IsLower L → R * Rᵀ = 1 → R.det = 1 →
      L 0 0 ≠ 0 → L 1 1 ≠ 0 →
      F (L * topRows hN R) = ((L 0 0 ^ (2 * α) * L 1 1 ^ (2 * β) * L 2 2 ^ (2 * γ) : ℝ) : ℂ) * c) :
    ∫ M, F (Matrix.of M) ∂gaussMat N = ((rise N α * rise (N - 1) β * rise (N - 2) γ : ℝ) : ℂ) * c := by
  rw [← integral_diagWeight hN α β γ, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_exists_lower hN] with M hM
  obtain ⟨L, R, hL, hR, hd, h00, h11, hMeq, h1, h2, h3⟩ := hM
  rw [diagWeight_eq α β γ h1 h2 h3, hMeq]
  exact hF L R hL hR hd h00 h11

end StrongKDesign.MatchingStrongRelative

end
