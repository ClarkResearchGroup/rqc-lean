import StrongKDesign.BlockMiddle.HsSweepDefs
import StrongKDesign.IntervalProj.Statement
import StrongKDesign.LargeQStatement
import StrongKDesign.Middle.LawCE
import StrongKDesign.RelDesign.ChoiForms
import RqcLean.Channel.PullTwirl

/-!
# From an operator-norm bound to a relative bound for Choi matrices

The Choi matrix `J` of the twirl over a representation `π` of dimension `h` is supported on the span `V` of the vectors
`vec π(g)`, and it is at least `1/h` there. The Choi matrix `J₁` of any random unitary in the range of `π` is supported on `V`
as well. So `-(ε/h) ≤ J₁ - J ≤ ε/h` implies `(1 - ε) J ≤ J₁ ≤ (1 + ε) J`.

## Main results

* `choi_floor`: `‖b‖² ≤ h ⟨vec b, J vec b⟩` for the matrices `b` that commute with the range of the conditional expectation;
* `sandwich_of_floor`: the step from the absolute to the relative bound, for matrices supported on a subspace;
* `weakRelLe_of_bound`: the result for `lawChoi` and `haarChoi`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

section Floor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_trace_sq_le (W : Matrix ι ι ℂ) : ‖W.trace‖ ^ 2 ≤ Fintype.card ι * hsN W := by
  have h1 : ‖W.trace‖ ≤ ∑ i, ‖W i i‖ := norm_sum_le _ _
  have h2 : (∑ i, ‖W i i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖W i i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖W i i‖)
    simpa using this
  have h3 : ∑ i, ‖W i i‖ ^ 2 ≤ hsN W := by
    rw [hsN_eq_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => ‖W j i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖W.trace‖ ^ 2 ≤ (∑ i, ‖W i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

theorem norm_trace_sq_le_condExp {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) (Z : Matrix ι ι ℂ) :
    ‖Z.trace‖ ^ 2 ≤ Fintype.card ι * (Zᴴ * E Z).trace.re := by
  have h : (Zᴴ * E Z).trace.re = hsN (E Z) := by
    rw [hsN, ← hE.map_conjTranspose, hE.trace_mul, hE.idem]
  rw [h, ← hE.trace Z]
  exact norm_trace_sq_le _

theorem single_mul_eq_sum (a w : ι) (b : Matrix ι ι ℂ) :
    Matrix.single a w 1 * b = ∑ c, b w c • Matrix.single a c (1 : ℂ) := by
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [Matrix.smul_apply, Matrix.single_apply, ite_and, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  by_cases h : a = x <;> simp [h]

/-- The quadratic form of the Choi matrix at `vec b`, for `b` in the commutant of the range of `E`. -/
theorem choi_form_eq {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {b : Matrix ι ι ℂ}
    (hb : ∀ X, E X * bᴴ = bᴴ * E X) :
    star (Rqc.vecK b) ⬝ᵥ (Rqc.choi E *ᵥ Rqc.vecK b) =
      ∑ w, ∑ a, ((Matrix.single a w 1 * b)ᴴ * E (Matrix.single a w 1 * b)).trace := by
  have h1 : star (Rqc.vecK b) ⬝ᵥ (Rqc.choi E *ᵥ Rqc.vecK b) =
      ∑ a, ∑ c, (bᴴ * E (Matrix.single a c 1) * b) a c := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Rqc.choi_apply, Rqc.vecK, Pi.star_apply, Matrix.mul_apply,
      conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∀ w a, ((Matrix.single a w 1 * b)ᴴ * E (Matrix.single a w 1 * b)).trace =
      ∑ c, ∑ z, E (Matrix.single a c 1) a z * (star (b w z) * b w c) := by
    intro w a
    have h3 : ((Matrix.single a w 1 * b)ᴴ * E (Matrix.single a w 1 * b)).trace =
        ∑ z, star (b w z) * E (Matrix.single a w 1 * b) a z := by
      rw [conjTranspose_mul, Matrix.conjTranspose_single, star_one, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [Finset.sum_eq_single w]
      · rw [Matrix.mul_assoc, Matrix.single_mul_apply_same, one_mul, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun z _ => by rw [conjTranspose_apply, mul_comm]
      · intro x _ hx
        rw [Matrix.mul_assoc, Matrix.single_mul_apply_of_ne _ _ _ _ _ hx]
      · exact fun h => absurd (Finset.mem_univ w) h
    rw [h3, single_mul_eq_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  simp only [h2]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  rw [← hb, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [conjTranspose_apply]

/-- **The floor of the Choi matrix.** -/
theorem choi_floor {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) {b : Matrix ι ι ℂ}
    (hb : ∀ X, E X * bᴴ = bᴴ * E X) :
    hsN b ≤ Fintype.card ι * (star (Rqc.vecK b) ⬝ᵥ (Rqc.choi E *ᵥ Rqc.vecK b)).re := by
  rw [choi_form_eq hb, Complex.re_sum, Finset.mul_sum, hsN_eq_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := norm_trace_sq_le_condExp hE (Matrix.single a w 1 * b)
  rwa [Matrix.trace_single_mul, one_smul] at h

end Floor

section Sandwich

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- A Hermitian matrix that vanishes on `Vᗮ` is positive semidefinite if its form is nonnegative on `V`. -/
theorem posSemidef_of_support {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (V : Submodule ℂ (EuclideanSpace ℂ κ))
    (hker : ∀ c ∈ Vᗮ, M *ᵥ c.ofLp = 0) (hpos : ∀ b ∈ V, 0 ≤ (star b.ofLp ⬝ᵥ (M *ᵥ b.ofLp)).re) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  obtain ⟨b, hb, c, hc, hx⟩ := V.exists_add_mem_mem_orthogonal (WithLp.toLp 2 x)
  have hx' : x = b.ofLp + c.ofLp := by
    have := congrArg WithLp.ofLp hx
    simpa using this
  have h1 : M *ᵥ x = M *ᵥ b.ofLp := by rw [hx', Matrix.mulVec_add, hker c hc, add_zero]
  have h2 : star x ⬝ᵥ (M *ᵥ b.ofLp) = star b.ofLp ⬝ᵥ (M *ᵥ b.ofLp) := by
    have h3 : star c.ofLp ⬝ᵥ (M *ᵥ b.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← hM.eq, ← Matrix.star_mulVec, hker c hc, star_zero, zero_dotProduct]
    rw [hx', star_add, add_dotProduct, h3, add_zero]
  rw [h1, h2, Complex.nonneg_iff]
  refine ⟨hpos b hb, ?_⟩
  exact (hM.im_star_dotProduct_mulVec_self b.ofLp).symm

/-- **From the absolute to the relative bound.** -/
theorem sandwich_of_floor {J J₁ : Matrix κ κ ℂ} (hJ : J.IsHermitian) (hJ₁ : J₁.IsHermitian)
    (V : Submodule ℂ (EuclideanSpace ℂ κ)) (hker : ∀ c ∈ Vᗮ, J *ᵥ c.ofLp = 0) (hker₁ : ∀ c ∈ Vᗮ, J₁ *ᵥ c.ofLp = 0)
    {h c ε : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hfl : ∀ b ∈ V, (star b.ofLp ⬝ᵥ b.ofLp).re ≤ h * (star b.ofLp ⬝ᵥ (J *ᵥ b.ofLp)).re) (hε : c * h ≤ ε)
    (hup : ((c : ℂ) • (1 : Matrix κ κ ℂ) - (J₁ - J)).PosSemidef)
    (hlo : ((c : ℂ) • (1 : Matrix κ κ ℂ) + (J₁ - J)).PosSemidef) :
    (J₁ - ((1 - ε : ℝ) : ℂ) • J).PosSemidef ∧ (((1 + ε : ℝ) : ℂ) • J - J₁).PosSemidef := by
  have hsm : ∀ r : ℝ, ((r : ℂ) • J).IsHermitian := fun r => by
    rw [Matrix.IsHermitian, conjTranspose_smul, hJ.eq, Complex.star_def, Complex.conj_ofReal]
  have key : ∀ b ∈ V, c * (star b.ofLp ⬝ᵥ b.ofLp).re ≤ ε * (star b.ofLp ⬝ᵥ (J *ᵥ b.ofLp)).re := fun b hb => by
    have h1 := hfl b hb
    have h0 : 0 ≤ (star b.ofLp ⬝ᵥ b.ofLp).re := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg b.ofLp)).1
    have h2 : 0 ≤ (star b.ofLp ⬝ᵥ (J *ᵥ b.ofLp)).re := by
      by_contra hn
      push Not at hn
      have := mul_neg_of_pos_of_neg hh hn
      linarith
    calc c * (star b.ofLp ⬝ᵥ b.ofLp).re ≤ c * (h * (star b.ofLp ⬝ᵥ (J *ᵥ b.ofLp)).re) :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = c * h * (star b.ofLp ⬝ᵥ (J *ᵥ b.ofLp)).re := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε h2
  constructor
  · refine posSemidef_of_support (hJ₁.sub (hsm _)) V (fun x hx => ?_) (fun b hb => ?_)
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hker x hx, hker₁ x hx, smul_zero, sub_zero]
    · have h1 := (Complex.nonneg_iff.1 (hlo.dotProduct_mulVec_nonneg b.ofLp)).1
      have h2 := key b hb
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h1 ⊢
      linarith
  · refine posSemidef_of_support ((hsm _).sub hJ₁) V (fun x hx => ?_) (fun b hb => ?_)
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hker x hx, hker₁ x hx, smul_zero, sub_zero]
    · have h1 := (Complex.nonneg_iff.1 (hup.dotProduct_mulVec_nonneg b.ofLp)).1
      have h2 := key b hb
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h1 ⊢
      linarith

end Sandwich

section Gram

variable {κ : Type*} [Fintype κ]

/-- The Gram integral of vectors `v ω` vanishes on every vector orthogonal to all `v ω`. -/
theorem gram_mulVec_eq_zero {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {v : Ω → κ → ℂ}
    (hint : ∀ s s', Integrable (fun w => v w s * star (v w s')) ν) {c : κ → ℂ} (hc : ∀ w, star (v w) ⬝ᵥ c = 0) :
    (Matrix.of fun s s' => ∫ w, v w s * star (v w s') ∂ν) *ᵥ c = 0 := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun s' _ => (hint s s').mul_const _]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  show ∑ s', v w s * star (v w s') * c s' = 0
  have := hc w
  simp only [dotProduct, Pi.star_apply] at this
  simp only [mul_assoc]
  rw [← Finset.mul_sum, this, mul_zero]

omit [Fintype κ] in
theorem gram_isHermitian {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (v : Ω → κ → ℂ) :
    (Matrix.of fun s s' => ∫ w, v w s * star (v w s') ∂ν).IsHermitian := by
  ext s s'
  rw [conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp [mul_comm]

end Gram

section Instance

variable {n q : ℕ} (k : ℕ)

/-- The index of `k` copies, as an index of the register with trivial reference. -/
def tEquiv (n q k : ℕ) : (Fin k → Reg n q) ≃ PReg n q k 0 × Unit where
  toFun x := ((x, Fin.elim0), ())
  invFun y := y.1.1
  left_inv _ := rfl
  right_inv y := by
    obtain ⟨⟨a, b⟩, c⟩ := y
    simp only [Prod.mk.injEq, and_true, true_and]
    exact Subsingleton.elim _ _

/-- The representation `U ↦ U^{⊗k}`. -/
def tRep (n q k : ℕ) : UG (Reg n q) →ₜ* Matrix.unitaryGroup (Fin k → Reg n q) ℂ :=
  Rqc.pullRep (tEquiv n q k) (parRepA k 0 Unit)

theorem tRep_apply (U : UG (Reg n q)) (x y : Fin k → Reg n q) :
    (tRep n q k U : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) x y =
      vecT k (U : Matrix (Reg n q) (Reg n q) ℂ) (x, y) := by
  simp [tRep, tEquiv, parRep, vecT]

/-- The vector `vec U^{⊗k}` in the index order of `Rqc.vecK`. -/
theorem vecK_tRep (U : UG (Reg n q)) (s : TIdx n q k) :
    Rqc.vecK (tRep n q k U : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) s =
      vecT k (U : Matrix (Reg n q) (Reg n q) ℂ) s.swap := tRep_apply k U s.2 s.1

theorem continuous_vecT (s : TIdx n q k) : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => vecT k U s :=
  continuous_finsetProd _ fun _ _ => continuous_id.matrix_elem _ _

theorem haarChoi_eq_choi :
    (haarChoi (n := n) (q := q) k).submatrix Prod.swap Prod.swap =
      Rqc.choi (Rqc.groupTwirl (haar (Reg n q)) (tRep n q k)) := by
  rw [Rqc.choi_groupTwirl]
  ext s s'
  simp only [haarChoi, choiT, Matrix.submatrix_apply, Matrix.of_apply, Rqc.mint, vecMulVec_apply, Pi.star_apply, Rqc.repVec,
    vecK_tRep]

/-- **The relative bound from the absolute bound**, for the Choi matrices of a circuit and of Haar measure. -/
theorem weakRelLe_of_bound (hq : 1 ≤ q) {L : ℕ} (S : Fin L → Edge n) {c ε : ℝ} (hc : 0 ≤ c)
    (hε : c * ((q : ℝ) ^ n) ^ k ≤ ε)
    (hup : ((c : ℂ) • (1 : Matrix (TIdx n q k) (TIdx n q k) ℂ) - (lawChoi k S - haarChoi k)).PosSemidef)
    (hlo : ((c : ℂ) • (1 : Matrix (TIdx n q k) (TIdx n q k) ℂ) + (lawChoi k S - haarChoi k)).PosSemidef) :
    RelDesignLe q k S ε := by
  set σ : TIdx n q k ≃ TIdx n q k := Equiv.prodComm _ _ with hσ
  set J := (haarChoi (n := n) (q := q) k).submatrix σ σ with hJ
  set J₁ := (lawChoi (q := q) k S).submatrix σ σ with hJ₁
  set v : UG (Reg n q) → TIdx n q k → ℂ := fun U =>
    Rqc.vecK (tRep n q k U : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) with hv
  set V : Submodule ℂ (EuclideanSpace ℂ (TIdx n q k)) := Submodule.span ℂ (Set.range fun U => WithLp.toLp 2 (v U)) with hV
  have hE := Rqc.isCondExp_groupTwirl (haar (Reg n q)) (tRep n q k)
  have hJc : J = Rqc.choi (Rqc.groupTwirl (haar (Reg n q)) (tRep n q k)) := haarChoi_eq_choi k
  have hJg : J = Matrix.of fun s s' => ∫ U, v U s * star (v U s') ∂haar (Reg n q) := by
    ext s s'
    simp only [hJ, hv, haarChoi, choiT, Matrix.submatrix_apply, Matrix.of_apply, vecK_tRep]
    rfl
  have hJ₁g : J₁ = Matrix.of fun s s' =>
      ∫ g, v ⟨circuit S g, circuit_mem_unitary S g⟩ s * star (v ⟨circuit S g, circuit_mem_unitary S g⟩ s')
        ∂gateMeasure q L := by
    ext s s'
    simp only [hJ₁, hv, lawChoi, choiT, Matrix.submatrix_apply, Matrix.of_apply, vecK_tRep]
    rfl
  have horth : ∀ x ∈ Vᗮ, ∀ U, star (v U) ⬝ᵥ x.ofLp = 0 := fun x hx U => by
    have h := (Submodule.mem_orthogonal V x).1 hx _ (Submodule.subset_span ⟨U, rfl⟩)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hcomm : ∀ b ∈ V, ∀ X, Rqc.groupTwirl (haar (Reg n q)) (tRep n q k) X * (Matrix.of fun x y => b.ofLp (y, x))ᴴ =
      (Matrix.of fun x y => b.ofLp (y, x))ᴴ * Rqc.groupTwirl (haar (Reg n q)) (tRep n q k) X := by
    intro b hb X
    have key : ∀ Y, Y ∈ Set.range (Rqc.groupTwirl (haar (Reg n q)) (tRep n q k)) →
        (Matrix.of fun x y => b.ofLp (y, x)) * Y = Y * (Matrix.of fun x y => b.ofLp (y, x)) := by
      rintro _ ⟨Y, rfl⟩
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨U, rfl⟩ := hx
        exact Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (tRep n q k) Y U
      | zero =>
        have : (Matrix.of fun x y => (0 : EuclideanSpace ℂ (TIdx n q k)).ofLp (y, x)) =
          (0 : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) := by ext; simp
        rw [this, Matrix.zero_mul, Matrix.mul_zero]
      | add x y _ _ hx hy =>
        have : (Matrix.of fun a b => (x + y).ofLp (b, a)) =
          ((Matrix.of fun a b => x.ofLp (b, a)) + Matrix.of fun a b => y.ofLp (b, a) :
            Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) := by ext; simp
        rw [this, Matrix.add_mul, Matrix.mul_add, hx, hy]
      | smul r x _ hx =>
        have : (Matrix.of fun a b => (r • x).ofLp (b, a)) =
          (r • (Matrix.of fun a b => x.ofLp (b, a)) : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) := by ext; simp
        rw [this, Matrix.smul_mul, Matrix.mul_smul, hx]
    have h := congrArg conjTranspose (key (Rqc.groupTwirl (haar (Reg n q)) (tRep n q k) Xᴴ) ⟨Xᴴ, rfl⟩)
    rwa [conjTranspose_mul, conjTranspose_mul, hE.map_conjTranspose, conjTranspose_conjTranspose] at h
  have hcard : (Fintype.card (Fin k → Reg n q) : ℝ) = ((q : ℝ) ^ n) ^ k := by simp [Reg]
  have hsub : ∀ M : Matrix (TIdx n q k) (TIdx n q k) ℂ, (M.submatrix σ σ).PosSemidef ↔ M.PosSemidef :=
    fun M => Matrix.posSemidef_submatrix_equiv σ
  have hup' : ((c : ℂ) • (1 : Matrix (TIdx n q k) (TIdx n q k) ℂ) - (J₁ - J)).PosSemidef := by
    have h := (hsub _).2 hup
    convert h using 1
    ext s s'
    simp only [hJ, hJ₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply, σ.injective.eq_iff]
  have hlo' : ((c : ℂ) • (1 : Matrix (TIdx n q k) (TIdx n q k) ℂ) + (J₁ - J)).PosSemidef := by
    have h := (hsub _).2 hlo
    convert h using 1
    ext s s'
    simp only [hJ, hJ₁, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      σ.injective.eq_iff]
  have hmain := sandwich_of_floor (J := J) (J₁ := J₁) (hJg ▸ gram_isHermitian _ _) (hJ₁g ▸ gram_isHermitian _ _) V
    (fun x hx => by
      rw [hJg]
      refine gram_mulVec_eq_zero (fun s s' => ?_) (horth x hx)
      refine integrable_haar_of_continuous ?_
      simp only [hv, vecK_tRep]
      exact ((continuous_vecT k _).comp continuous_subtype_val).mul
        ((continuous_vecT k _).comp continuous_subtype_val).star)
    (fun x hx => by
      rw [hJ₁g]
      refine gram_mulVec_eq_zero (fun s s' => ?_) fun g => horth x hx _
      refine integrable_gate_of_continuous ?_
      simp only [hv, vecK_tRep]
      exact ((continuous_vecT k _).comp (continuous_circuit S)).mul
        ((continuous_vecT k _).comp (continuous_circuit S)).star)
    (h := ((q : ℝ) ^ n) ^ k) (c := c) (ε := ε) (by have : (0 : ℝ) < q := by exact_mod_cast hq
                                                   positivity) hc
    (fun b hb => by
      have h := choi_floor hE (b := Matrix.of fun x y => b.ofLp (y, x)) (hcomm b hb)
      rw [hcard, ← hJc] at h
      refine le_trans (le_of_eq ?_) h
      rw [hsN_eq_sum, dotProduct, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.of_apply, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq])
    hε hup' hlo'
  exact ⟨(hsub _).1 hmain.1, (hsub _).1 hmain.2⟩

end Instance

end IntervalProj

end StrongKDesign

end
