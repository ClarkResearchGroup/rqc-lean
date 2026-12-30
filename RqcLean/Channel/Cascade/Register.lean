import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Topology.Sion
import RqcLean.Channel.Cascade.Equivariant
import RqcLean.Channel.OverlapDistance
import RqcLean.Matrix.Positive.Factorization

/-!
# Two-factor cascades: one register for the real and the ideal factor

Let `μ` and `ν` be two finite laws on `G` such that for every unit vector `ψ` the states `(τ g ⊗ 1) ψ`, averaged over `μ`
and over `ν`, have purifications with overlap at least `1 − η` (`OverlapBound τ μ ν η`). Then the registers that purify `μ`
and `ν` embed isometrically into one register, in such a way that the purifications of *every* equivariant state family with
coefficients in `τ` are close to each other. The embeddings do not depend on the family.

If no test of `g ↦ τ g ⊗ 1` distinguishes `μ` from `ν` with advantage more than `η` (`TestBound τ μ ν η`), then
`OverlapBound τ μ ν η` holds (`TestBound.overlapBound`).

Sources: Anthropic note 000117, "Two weak make one strong, against quantum queries"
(github.com/anthropics/crypto-notes, MIT / CC0), Lemma 4.4; the use of Sion's theorem and the closure under direct sums are
adapted from its Lean files `TwoWeak/Background/Minimax.lean` and `TwoWeak/Adaptive/Isometry.lean`. Also
`two-factor-cascade-strong-designs.pdf` (22 Dec 2026), section 4. The theorem of Fuchs–van de Graaf used there is replaced
by the Powers–Størmer inequality (`StrongKDesign.OvlClose.of_effClose`), and that of Uhlmann by `exists_contraction_mul_eq`.

## Main results

* `exists_forall_nonneg_of_convex`: a consequence of Sion's theorem. If every function in a convex set of continuous
  concave functions is nonnegative somewhere on a compact convex set, then all are nonnegative at one point.
* `TestBound.overlapBound`: the test bound gives the overlap bound, without loss.
* `exists_contraction_of_ovlClose`: if the averaged states of `μ` and `ν` are close in overlap, their amplitude matrices are
  matched by a contraction.
* `OverlapBound.exists_contraction`: one family has a contraction `W` with `overlap μ ν W φ ≥ (1 − η) ‖φ 1‖²`.
* `OverlapBound.exists_contraction_forall`: one `W` serves all families.
* `exists_commonRegister`: isometries `R`, `K`, chosen once, with
  `‖μ.purify R φ − ν.purify K φ‖² ≤ 2 η ‖φ 1‖²` for every family.

The bound for `τ` reaches every family through `Equivariant.exists_input`: an equivariant family with coefficients in `τ` has
the same inner products as `g ↦ (τ g ⊗ 1) ψ` for a fixed `ψ`, and `overlap μ ν W φ` depends only on the inner products.
-/

open Matrix
open scoped Kronecker ComplexOrder
open StrongKDesign (OvlClose ovlClose_iff_exists_amp)

noncomputable section

namespace Rqc.Cascade

/-! ## A consequence of Sion's theorem -/

/-- Let `F` be a convex set of functions that are continuous, and concave on a compact convex set `C`. If each of them is
nonnegative somewhere on `C`, then all of them are nonnegative at one point of `C`. -/
theorem exists_forall_nonneg_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : Set E} {F : Set (E → ℝ)} (hne : C.Nonempty) (hC : IsCompact C)
    (hconv : Convex ℝ C) (hF : Convex ℝ F) (hcont : ∀ f ∈ F, Continuous f) (hconc : ∀ f ∈ F, ConcaveOn ℝ C f)
    (heach : ∀ f ∈ F, ∃ x ∈ C, 0 ≤ f x) : ∃ x ∈ C, ∀ f ∈ F, 0 ≤ f x := by
  by_contra! hnone
  -- by compactness finitely many functions exclude every point
  obtain ⟨I, hI, hfin, hcover⟩ := hC.elim_finite_subcover_image (b := F) (c := fun f => {x | f x < 0})
    (fun f hf => isOpen_lt (hcont f hf) continuous_const) (by simpa [Set.subset_def] using hnone)
  -- by the minimax theorem one mixture of them excludes every point
  obtain ⟨f, hf, hneg⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := fun x (f : E → ℝ) => -f x) (t := 0) hne hC
    (fun f hf => (hcont f hf).neg.continuousOn.lowerSemicontinuousOn) (fun f hf => (hconc f hf).neg.quasiconvexOn) hF
    (fun x _ => (continuous_apply x).neg.continuousOn.upperSemicontinuousOn)
    (fun x _ => ((LinearMap.proj x).convexOn hF).neg.quasiconcaveOn) hconv hfin hI
    (by simpa [Set.subset_def] using hcover)
  obtain ⟨x, hx, h0⟩ := heach f hf
  linarith [hneg x hx]

/-! ## Contractions -/

section Contraction

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- `‖W‖ ≤ 1` in the operator norm is the same as `Wᴴ W ⪯ 1`. -/
theorem l2_opNorm_le_one_iff (W : Matrix m n ℂ) : ‖W‖ ≤ 1 ↔ (1 - Wᴴ * W).PosSemidef := by
  rw [← Matrix.le_iff, ← CStarAlgebra.norm_le_one_iff_of_nonneg (Wᴴ * W)
    (Matrix.nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self W)), l2_opNorm_conjTranspose_mul_self]
  constructor
  · intro h; nlinarith [norm_nonneg W]
  · intro h; nlinarith [norm_nonneg W]

open scoped Matrix.Norms.L2Operator in
/-- If `W₁`, `W₂` are contractions, so is `W₁ᴴ W₂`. -/
theorem posSemidef_one_sub_conjTranspose_mul [DecidableEq m] {l : Type*} [Fintype l] [DecidableEq l] {W₁ : Matrix m n ℂ}
    {W₂ : Matrix m l ℂ} (h₁ : (1 - W₁ᴴ * W₁).PosSemidef) (h₂ : (1 - W₂ᴴ * W₂).PosSemidef) :
    (1 - (W₁ᴴ * W₂)ᴴ * (W₁ᴴ * W₂)).PosSemidef := by
  rw [← l2_opNorm_le_one_iff] at h₁ h₂ ⊢
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  nlinarith only [h₁, h₂, norm_nonneg W₁, norm_nonneg W₂]

omit [Fintype n] in
/-- The entrywise conjugate of a contraction is a contraction. -/
theorem posSemidef_one_sub_map_star {W : Matrix m n ℂ} (h : (1 - Wᴴ * W).PosSemidef) :
    (1 - (Wᴴᵀ)ᴴ * Wᴴᵀ).PosSemidef := by
  have e : 1 - (Wᴴᵀ)ᴴ * Wᴴᵀ = (1 - Wᴴ * W)ᵀ := by
    have e' : (Wᴴᵀ)ᴴ = Wᵀ := by ext i j; simp [conjTranspose_apply]
    rw [transpose_sub, transpose_one, transpose_mul, e']
  rw [e]
  exact h.transpose

/-- A positive semidefinite matrix has a positive semidefinite square root. -/
theorem exists_posSemidef_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ S : Matrix n n ℂ, S.PosSemidef ∧ S * S = A := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  exact ⟨CFC.sqrt A, Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A),
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 hA)⟩

end Contraction

/-! ## One contraction for two averaged states -/

section Amplitudes

variable {G H H' I J : Type} [Fintype H] [Fintype H'] [Fintype I] [Fintype J] {μ : FinLaw G I} {ν : FinLaw G J}

/-- The overlap depends only on the inner products of the family. -/
theorem overlap_congr {φ : G → H → ℂ} {x : G → H' → ℂ} (h : ∀ g g', star (φ g) ⬝ᵥ φ g' = star (x g) ⬝ᵥ x g')
    (W : Matrix I J ℂ) : overlap μ ν W φ = overlap μ ν W x := by
  have key {K : Type} [Fintype K] (y : G → K → ℂ) (m : I) (j : J) : ((μ.amp y)ᴴ * ν.amp y) m j =
      star (√(μ.wt m) : ℂ) * √(ν.wt j) * (star (y (μ.pt m)) ⬝ᵥ y (ν.pt j)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, FinLaw.amp_apply, dotProduct, Pi.star_apply, star_mul',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold overlap
  refine congrArg Complex.re (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [key φ, key x, h]

/-- If the averages of a unit family over `μ` and over `ν` have purifications with overlap at least `1 − η`, then a contraction
between the registers of `μ` and `ν` attains this overlap: every purification is a contraction times the amplitude matrix. -/
theorem exists_contraction_of_ovlClose [DecidableEq H] [DecidableEq I] [DecidableEq J] {x : G → H → ℂ} {η : ℝ}
    (hx : ∀ g, vecNormSq (x g) = 1) (h : OvlClose (μ.amp x * (μ.amp x)ᴴ) (ν.amp x * (ν.amp x)ᴴ) η) :
    ∃ W : Matrix I J ℂ, (1 - Wᴴ * W).PosSemidef ∧ 1 - η ≤ overlap μ ν W x := by
  obtain ⟨A, B, hA, hB, hAB⟩ := ovlClose_iff_exists_amp.1 h
  have t₁ : (A * Aᴴ).trace.re = 1 := by
    rw [hA, μ.trace_amp_mul_conjTranspose]
    simp only [hx, μ.avg_const]
  have t₂ : (B * Bᴴ).trace.re = 1 := by
    rw [hB, ν.trace_amp_mul_conjTranspose]
    simp only [hx, ν.avg_const]
  have hov : 1 - η ≤ (A * Bᴴ).trace.re := by
    rw [StrongKDesign.re_trace_sub_mul_conjTranspose_sub, t₁, t₂] at hAB
    linarith only [hAB]
  obtain ⟨W₁, f₁, c₁⟩ := exists_contraction_mul_eq (A := Aᴴ) (B := (μ.amp x)ᴴ) (by
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, hA])
  obtain ⟨W₂, f₂, c₂⟩ := exists_contraction_mul_eq (A := Bᴴ) (B := (ν.amp x)ᴴ) (by
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, hB])
  refine ⟨(W₁ᴴ * W₂)ᴴᵀ, posSemidef_one_sub_map_star (posSemidef_one_sub_conjTranspose_mul c₁ c₂), hov.trans_eq ?_⟩
  -- `tr A Bᴴ = tr (W₁ᴴ W₂) (Nᴴ M)` for the amplitude matrices `M`, `N`: the complex conjugate of the sum in `overlap`
  have hA' : A = μ.amp x * W₁ᴴ := by
    have e := congrArg conjTranspose f₁
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e
  have e : (A * Bᴴ).trace = ((W₁ᴴ * W₂) * ((μ.amp x)ᴴ * ν.amp x)ᴴ).trace := by
    rw [f₂, hA', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e' : (∑ m, ∑ j, (W₁ᴴ * W₂)ᴴᵀ m j * ((μ.amp x)ᴴ * ν.amp x) m j) = star (A * Bᴴ).trace := by
    rw [e, trace, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [diag_apply, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', ← conjTranspose_apply, ← conjTranspose_apply, conjTranspose_conjTranspose, transpose_apply]
  rw [overlap, e', Complex.star_def, Complex.conj_re]

end Amplitudes

/-! ## From the representation to one contraction for one family -/

section Register

variable {G Y H I J : Type} [Group G] [Fintype Y] [DecidableEq Y] [Fintype H] [Fintype I] [Fintype J]
  {τ : G →* unitaryGroup Y ℂ} {μ : FinLaw G I} {ν : FinLaw G J} {η : ℝ} {φ : G → H → ℂ}

/-- For every workspace and every unit input vector `ψ`, the states `(τ g ⊗ 1) ψ` averaged over `μ` and over `ν` have
purifications with overlap at least `1 − η`. -/
def OverlapBound (τ : G →* unitaryGroup Y ℂ) (μ : FinLaw G I) (ν : FinLaw G J) (η : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (ψ : Y × W → ℂ), vecNormSq ψ = 1 →
    OvlClose (μ.amp (fun g => repExt τ W g *ᵥ ψ) * (μ.amp fun g => repExt τ W g *ᵥ ψ)ᴴ)
      (ν.amp (fun g => repExt τ W g *ᵥ ψ) * (ν.amp fun g => repExt τ W g *ᵥ ψ)ᴴ) η

/-- **From tests to overlaps**, without loss (Powers–Størmer). -/
theorem TestBound.overlapBound (h : TestBound τ μ ν η) : OverlapBound τ μ ν η := by
  intro W _ _ ψ hψ
  refine StrongKDesign.OvlClose.of_effClose (posSemidef_self_mul_conjTranspose _) (posSemidef_self_mul_conjTranspose _)
    fun M hM hM1 => ?_
  rw [μ.trace_mul_amp_mul_conjTranspose, ν.trace_mul_amp_mul_conjTranspose, μ.avg_re, ν.avg_re]
  exact h W ψ hψ M hM hM1

/-- One contraction for one unit family `φ` that has the inner products of `g ↦ (τ g ⊗ 1) ψ`. -/
theorem OverlapBound.exists_contraction_of_unit [DecidableEq I] [DecidableEq J] (h : OverlapBound τ μ ν η)
    {ψ : Y × Y → ℂ}
    (hψ : ∀ g g', star (φ g) ⬝ᵥ φ g' = star (repExt τ Y g *ᵥ ψ) ⬝ᵥ (repExt τ Y g' *ᵥ ψ)) (h1 : vecNormSq (φ 1) = 1) :
    ∃ W : Matrix I J ℂ, (1 - Wᴴ * W).PosSemidef ∧ 1 - η ≤ overlap μ ν W φ := by
  have hψ1 : vecNormSq ψ = 1 := by
    have e := hψ 1 1
    rw [repExt_one, one_mulVec, star_dotProduct_self, star_dotProduct_self, h1] at e
    exact_mod_cast e.symm
  obtain ⟨W, hW, hov⟩ := exists_contraction_of_ovlClose (x := fun g => repExt τ Y g *ᵥ ψ)
    (fun g => (vecNormSq_mulVec (conjTranspose_repExt_mul_self τ g) ψ).trans hψ1) (h Y ψ hψ1)
  exact ⟨W, hW, hov.trans_eq (overlap_congr (x := fun g => repExt τ Y g *ᵥ ψ) hψ W).symm⟩

/-- One contraction for one family of any norm. -/
theorem OverlapBound.exists_contraction [DecidableEq I] [DecidableEq J] (h : OverlapBound τ μ ν η) (hφ : Equivariant φ)
    (hc : IsCoeff τ φ) :
    ∃ W : Matrix I J ℂ, (1 - Wᴴ * W).PosSemidef ∧ (1 - η) * vecNormSq (φ 1) ≤ overlap μ ν W φ := by
  obtain h0 | hpos := (vecNormSq_nonneg (φ 1)).eq_or_lt
  · refine ⟨0, by simpa using PosSemidef.one, ?_⟩
    simp [← h0, overlap]
  · set c : ℂ := (((√(vecNormSq (φ 1)))⁻¹ : ℝ) : ℂ) with hcdef
    have hcn : ‖c‖ ^ 2 = (vecNormSq (φ 1))⁻¹ := by
      rw [hcdef, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    obtain ⟨ψ, hψ⟩ := (hφ.smul c).exists_input (hc.smul c)
    obtain ⟨W, hW, hov⟩ := h.exists_contraction_of_unit (φ := fun g => c • φ g) hψ (by
      show vecNormSq (c • φ 1) = 1
      rw [vecNormSq_smul, hcn, inv_mul_cancel₀ hpos.ne'])
    refine ⟨W, hW, ?_⟩
    rwa [overlap_smul, hcn, inv_mul_eq_div, le_div_iff₀ hpos] at hov

/-! ## One contraction for all families -/

open scoped Matrix.Norms.L2Operator in
/-- **One contraction for all families.** Sion's theorem applies because the class of equivariant families with
coefficients in `τ` is closed under direct sums `√a φ ⊕ √b φ'`. -/
theorem OverlapBound.exists_contraction_forall [DecidableEq I] [DecidableEq J] (h : OverlapBound τ μ ν η) :
    ∃ W : Matrix I J ℂ, (1 - Wᴴ * W).PosSemidef ∧
      ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        (1 - η) * vecNormSq (φ 1) ≤ overlap μ ν W φ := by
  have hball (W : Matrix I J ℂ) : W ∈ Metric.closedBall (0 : Matrix I J ℂ) 1 ↔ (1 - Wᴴ * W).PosSemidef := by
    rw [mem_closedBall_zero_iff, l2_opNorm_le_one_iff]
  obtain ⟨W, hW, hall⟩ := exists_forall_nonneg_of_convex (E := Matrix I J ℂ) (C := Metric.closedBall 0 1)
    (F := {f | ∃ (H : Type) (_ : Fintype H) (φ : G → H → ℂ), Equivariant φ ∧ IsCoeff τ φ ∧
      f = fun W => overlap μ ν W φ - (1 - η) * vecNormSq (φ 1)})
    (Metric.nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (by
      rintro _ ⟨H, _, φ, hφ, hc, rfl⟩ _ ⟨H', _, φ', hφ', hc', rfl⟩ a b ha hb -
      have hn {x : ℝ} (hx : 0 ≤ x) : ‖((√x : ℝ) : ℂ)‖ ^ 2 = x := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]
      refine ⟨H ⊕ H', inferInstance, fun g => Sum.elim (((√a : ℝ) : ℂ) • φ g) (((√b : ℝ) : ℂ) • φ' g),
        (hφ.smul _).sumElim (hφ'.smul _), (hc.smul _).sumElim (hc'.smul _), funext fun W => ?_⟩
      rw [overlap_sumElim, overlap_smul, overlap_smul, vecNormSq_sumElim, vecNormSq_smul, vecNormSq_smul, hn ha, hn hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
    (by
      rintro _ ⟨H, _, φ, -, -, rfl⟩
      exact (continuous_overlap μ ν φ).sub continuous_const)
    (by
      rintro _ ⟨H, _, φ, -, -, rfl⟩
      refine ⟨convex_closedBall 0 1, fun W _ W' _ a b _ _ hab => le_of_eq ?_⟩
      simp only [overlap_mix, smul_eq_mul]
      linear_combination -((1 - η) * vecNormSq (φ 1)) * hab)
    (by
      rintro _ ⟨H, _, φ, hφ, hc, rfl⟩
      obtain ⟨W, hW, hov⟩ := h.exists_contraction hφ hc
      exact ⟨W, (hball W).2 hW, sub_nonneg.2 hov⟩)
  exact ⟨W, (hball W).1 hW, fun H _ φ hφ hc => sub_nonneg.1 (hall _ ⟨H, _, φ, hφ, hc, rfl⟩)⟩

/-! ## The common register -/

/-- **One register for the real and the ideal factor.** Under the overlap bound there are isometries `R` and `K` into
`I ⊕ J`, chosen once, such that the two purifications of every equivariant family with coefficients in `τ` are at squared
distance at most `2 η ‖φ 1‖²`. -/
theorem exists_commonRegister [DecidableEq I] [DecidableEq J] (h : OverlapBound τ μ ν η) :
    ∃ (R : Matrix (I ⊕ J) I ℂ) (K : Matrix (I ⊕ J) J ℂ), Rᴴ * R = 1 ∧ Kᴴ * K = 1 ∧
      ∀ (H : Type) [Fintype H] (φ : G → H → ℂ), Equivariant φ → IsCoeff τ φ →
        vecNormSq (μ.purify R φ - ν.purify K φ) ≤ 2 * η * vecNormSq (φ 1) := by
  obtain ⟨W, hW, hall⟩ := h.exists_contraction_forall
  -- the contraction is completed to an isometry
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self_of_posSemidef hW
  have hstack {l l' : Type} (A : Matrix I l ℂ) (A' : Matrix I l' ℂ) (C : Matrix J l ℂ) (C' : Matrix J l' ℂ) :
      (fromRows A C)ᴴ * fromRows A' C' = Aᴴ * A' + Cᴴ * C' := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have hR : (fromRows (1 : Matrix I I ℂ) (0 : Matrix J I ℂ))ᴴ * fromRows (1 : Matrix I I ℂ) (0 : Matrix J I ℂ) = 1 := by
    simp [hstack]
  have hK : (fromRows W B)ᴴ * fromRows W B = 1 := by rw [hstack, ← hB, add_sub_cancel]
  refine ⟨_, _, hR, hK, fun H _ φ hφ hc => ?_⟩
  rw [hφ.vecNormSq_purify_sub μ ν hR hK, hstack, conjTranspose_one, Matrix.one_mul, conjTranspose_zero, Matrix.zero_mul,
    add_zero]
  linarith [hall H φ hφ hc]

end Register

end Rqc.Cascade

end
