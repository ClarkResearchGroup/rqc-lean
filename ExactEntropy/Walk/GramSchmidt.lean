import ExactEntropy.Walk.Process
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem mult via the Gram–Schmidt walk

`exact_entropy_brownian.tex`, Proposition `iid` (the Laplace-transform form): for the walk
`W_t = U_{t-1} B ⋯ U_0 B` of `Walk/Process.lean` and real exponents `s`,

  `E_U [ E_V ∏ᵢ πᵢ(V X_t V†)^{sᵢ} ] = (E_V ∏ᵢ πᵢ(V B†B V†)^{sᵢ})^t`   (`mult`).

Ingredients:
* pivots as leading-minor ratios `πₖ = Δₖ₊₁/Δₖ` (`gs_schurPivot_eq`, Schur complement);
* pivots are multiplicative along upper-triangular conjugation (`pivots_upperTriangular_conj`);
* QR decomposition from Mathlib's `gramSchmidtOrthonormalBasis` (`exists_QR_upper`, and `exists_QR` with positive diagonal);
* right- and inversion-invariance of `haarU` (uniqueness of Haar probability measures);
* the peeling step `gs_peel`: `E_u T(N u B) = T(N) T(B)` for `T(G) := pivotTransform s (G†G)`,
  by Fubini over `(u, V)`, `B V† = Q R`, `Φ(N u Q R) = Φ(N u Q) Φ(R)` and right-invariance in `u`.
-/

open MeasureTheory Matrix CChannel
open scoped ComplexOrder InnerProductSpace
open InnerProductSpace

noncomputable section

namespace Walk

variable {d : ℕ}

instance gsMatrixSecondCountable : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

instance gsUGSecondCountable : SecondCountableTopology (HaarTwirl.UG d) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- vector of pivots, 0-indexed: `pivots M i = π_{i}(M) = M_ii − b†(M_[i])⁻¹ b` -/
def pivots (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ := schurPivot i i.isLt M

/-- pivot Mellin transform: `E_V ∏ᵢ πᵢ(V M V†)^{sᵢ}` -/
def pivotTransform (s : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ V, ∏ i, pivots (HaarTwirl.cj V M) i ^ s i ∂HaarTwirl.haarU

/-! ## Leading minors and the Schur-complement formula -/

/-- the leading principal minor `Δₖ(K)` (real part) -/
def gsDelta (k : ℕ) (hk : k ≤ d) (K : Matrix (Fin d) (Fin d) ℂ) : ℝ := (topLeft k hk K).det.re

theorem gs_topLeft_posDef {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k ≤ d) :
    (topLeft k hk K).PosDef :=
  hK.submatrix (Fin.castLE_injective hk)

theorem gs_det_topLeft_pos {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k ≤ d) :
    ((gsDelta k hk K : ℝ) : ℂ) = (topLeft k hk K).det ∧ 0 < gsDelta k hk K := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 (gs_topLeft_posDef hK k hk).det_pos
  exact ⟨Complex.ext (by simp [gsDelta]) (by simp [← h2]), h1⟩

/-- Schur complement: `Δₖ₊₁ = Δₖ · (M_kk − r (M_[k])⁻¹ b)` with `r` the row left of the diagonal -/
theorem gs_det_topLeft_succ (K : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : k < d)
    (h : IsUnit (topLeft k hk.le K).det) :
    (topLeft (k + 1) hk K).det = (topLeft k hk.le K).det *
      (K ⟨k, hk⟩ ⟨k, hk⟩ - (fun j : Fin k => K ⟨k, hk⟩ (Fin.castLE hk.le j)) ⬝ᵥ
        ((topLeft k hk.le K)⁻¹ *ᵥ colAbove k hk K)) := by
  let _ := invertibleOfIsUnitDet _ h
  rw [← det_submatrix_equiv_self finSumFinEquiv (topLeft (k + 1) hk K)]
  have hb : (topLeft (k + 1) hk K).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (topLeft k hk.le K) (of fun i (_ : Fin 1) => colAbove k hk K i)
        (of fun (_ : Fin 1) j => K ⟨k, hk⟩ (Fin.castLE hk.le j))
        (of fun (_ : Fin 1) (_ : Fin 1) => K ⟨k, hk⟩ ⟨k, hk⟩) := by
    ext (i | i) (j | j)
    · rfl
    · fin_cases j; rfl
    · fin_cases i; rfl
    · fin_cases i; fin_cases j; rfl
  rw [hb, det_fromBlocks₁₁, Matrix.det_fin_one, invOf_eq_nonsing_inv]
  congr 1
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **pivot = ratio of leading minors** for `K ≻ 0` -/
theorem gs_schurPivot_eq {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k < d) :
    schurPivot k hk K = gsDelta (k + 1) hk K / gsDelta k hk.le K := by
  obtain ⟨e0, p0⟩ := gs_det_topLeft_pos hK k hk.le
  obtain ⟨e1, _⟩ := gs_det_topLeft_pos hK (k + 1) hk
  have h0 : ((gsDelta k hk.le K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p0.ne'
  have hu : IsUnit (topLeft k hk.le K).det := by rw [← e0]; exact h0.isUnit
  have hf := gs_det_topLeft_succ K k hk hu
  have hr : (fun j : Fin k => K ⟨k, hk⟩ (Fin.castLE hk.le j)) = star (colAbove k hk K) := by
    funext j
    simp only [Pi.star_apply, colAbove]
    exact (hK.1.apply _ _).symm
  rw [hr, ← e0, ← e1] at hf
  unfold schurPivot
  have : (K ⟨k, hk⟩ ⟨k, hk⟩ - star (colAbove k hk K) ⬝ᵥ ((topLeft k hk.le K)⁻¹ *ᵥ colAbove k hk K))
      = ((gsDelta (k + 1) hk K / gsDelta k hk.le K : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, hf, mul_div_cancel_left₀ _ h0]
  rw [this, Complex.ofReal_re]

theorem pivots_eq {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (i : Fin d) :
    pivots K i = gsDelta (i + 1) i.isLt K / gsDelta i i.isLt.le K :=
  gs_schurPivot_eq hK i i.isLt

theorem pivots_pos {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (i : Fin d) : 0 < pivots K i := by
  rw [pivots_eq hK]
  exact div_pos (gs_det_topLeft_pos hK _ _).2 (gs_det_topLeft_pos hK _ _).2

/-! ## Upper-triangular conjugation -/

/-- restrict a double sum to the range of `castLE` -/
theorem gs_sum_sum_castLE {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : k ≤ d) (f : Fin d → Fin d → M)
    (h0 : ∀ a b, a ∉ Set.range (Fin.castLE hk) ∨ b ∉ Set.range (Fin.castLE hk) → f a b = 0) :
    ∑ a, ∑ b, f a b = ∑ a' : Fin k, ∑ b' : Fin k, f (Fin.castLE hk a') (Fin.castLE hk b') := by
  rw [pivA_sum_castLE k hk (fun a => ∑ b, f a b)]
  · refine Finset.sum_congr rfl fun a' _ => ?_
    exact pivA_sum_castLE k hk (fun b => f (Fin.castLE hk a') b)
      (fun b hb => h0 _ b (Or.inr hb))
  · intro a ha
    exact Finset.sum_eq_zero fun b _ => h0 a b (Or.inl ha)

/-- the top-left block of `R† K R` is `R_[k]† K_[k] R_[k]` for `R` upper triangular -/
theorem gs_topLeft_conj (k : ℕ) (hk : k ≤ d) (R K : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) :
    topLeft k hk (star R * K * R) =
      star (topLeft k hk R) * topLeft k hk K * topLeft k hk R := by
  ext i j
  simp only [topLeft, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [gs_sum_sum_castLE k hk
    (fun a b => star (R a (Fin.castLE hk i)) * (K a b * R b (Fin.castLE hk j)))]
  · exact Finset.sum_comm
  · rintro a b (ha | hb)
    · have : R a (Fin.castLE hk i) = 0 := by
        apply hR
        by_contra hcon
        push Not at hcon
        exact ha ⟨⟨a.1, lt_of_le_of_lt hcon i.2⟩, by ext; simp⟩
      simp [this]
    · have : R b (Fin.castLE hk j) = 0 := by
        apply hR
        by_contra hcon
        push Not at hcon
        exact hb ⟨⟨b.1, lt_of_le_of_lt hcon j.2⟩, by ext; simp⟩
      simp [this]

theorem gs_det_topLeft_upper (k : ℕ) (hk : k ≤ d) (R : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) :
    (topLeft k hk R).det = ∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i) := by
  have hRk : (topLeft k hk R).IsUpperTriangular := by
    intro i j hij
    exact hR (i := Fin.castLE hk i) (j := Fin.castLE hk j) (by simpa using hij)
  rw [Matrix.det_of_isUpperTriangular hRk]
  rfl

theorem gs_delta_conj (R K : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsUpperTriangular) (hK : K.PosDef)
    (k : ℕ) (hk : k ≤ d) :
    gsDelta k hk (star R * K * R) =
      (∏ i : Fin k, Complex.normSq (R (Fin.castLE hk i) (Fin.castLE hk i))) * gsDelta k hk K := by
  unfold gsDelta
  rw [gs_topLeft_conj k hk R K hR, Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose,
    Matrix.det_conjTranspose, gs_det_topLeft_upper k hk R hR, ← (gs_det_topLeft_pos hK k hk).1]
  have : star (∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i)) *
      ((gsDelta k hk K : ℝ) : ℂ) * ∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i) =
      (((∏ i : Fin k, Complex.normSq (R (Fin.castLE hk i) (Fin.castLE hk i))) *
        gsDelta k hk K : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def, map_prod]
    rw [Finset.prod_mul_distrib]
    ring
  rw [this]
  simp only [Complex.ofReal_re]

/-- **pivots are multiplicative along upper-triangular conjugation** -/
theorem pivots_upperTriangular_conj (R K : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsUpperTriangular)
    (hRu : IsUnit R.det) (hK : K.PosDef) (i : Fin d) :
    pivots (Rᴴ * K * R) i = ‖R i i‖ ^ 2 * pivots K i := by
  have hK' : (Rᴴ * K * R).PosDef :=
    hK.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det R).2 hRu))
  have hdiag : ∀ j, R j j ≠ 0 := by
    intro j hj
    rw [Matrix.det_of_isUpperTriangular hR] at hRu
    exact hRu.ne_zero (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  rw [pivots_eq hK', pivots_eq hK, ← Matrix.star_eq_conjTranspose, gs_delta_conj R K hR hK,
    gs_delta_conj R K hR hK, Fin.prod_univ_castSucc]
  have hc : ∀ j : Fin i, (Fin.castLE (i.isLt : (i : ℕ) + 1 ≤ d) (Fin.castSucc j)) =
      Fin.castLE i.isLt.le j := fun j => Fin.ext rfl
  have hl : Fin.castLE (i.isLt : (i : ℕ) + 1 ≤ d) (Fin.last i) = i := Fin.ext rfl
  simp only [hc, hl]
  have hA : (∏ j : Fin i, Complex.normSq (R (Fin.castLE i.isLt.le j) (Fin.castLE i.isLt.le j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (Complex.normSq_pos.2 (hdiag _)).ne'
  have hD := (gs_det_topLeft_pos hK i i.isLt.le).2.ne'
  rw [Complex.normSq_eq_norm_sq]
  field_simp

theorem gs_topLeft_one (k : ℕ) (hk : k ≤ d) : topLeft k hk (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext a b
  simp [topLeft, Matrix.one_apply, Fin.castLE_inj]

theorem pivots_one (i : Fin d) : pivots (1 : Matrix (Fin d) (Fin d) ℂ) i = 1 := by
  rw [pivots_eq Matrix.PosDef.one]
  simp [gsDelta, gs_topLeft_one]

/-! ## QR decomposition -/

/-- **QR decomposition** (Gram–Schmidt): `M = Q R`, `Q` unitary, `R` upper triangular. -/
theorem exists_QR_upper (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Q : HaarTwirl.UG d, ∃ R : Matrix (Fin d) (Fin d) ℂ,
      R.IsUpperTriangular ∧ M = (Q : Matrix (Fin d) (Fin d) ℂ) * R := by
  classical
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j => WithLp.toLp 2 (fun i => M i j)
  let e := gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) v
  let Q : Matrix (Fin d) (Fin d) ℂ := of fun i j => (e j) i
  let R : Matrix (Fin d) (Fin d) ℂ := of fun j k => ⟪e j, v k⟫_ℂ
  have hQ : Q ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext j l
    have h := e.inner_eq_ite j l
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [Matrix.mul_apply, Matrix.star_apply, of_apply, Matrix.one_apply, Q]
    rw [← h]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨⟨Q, hQ⟩, R, fun j k hkj => gramSchmidtOrthonormalBasis_inv_triangular _ v hkj, ?_⟩
  ext i k
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin d) => x i) (e.sum_repr' (v k))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, of_apply, Q, R]
  have h' : (v k).ofLp i = M i k := rfl
  rw [h'] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem gs_diag_ne_zero {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.IsUpperTriangular)
    (hRu : IsUnit R.det) (j : Fin d) : R j j ≠ 0 := by
  intro hj
  rw [Matrix.det_of_isUpperTriangular hR] at hRu
  exact hRu.ne_zero (Finset.prod_eq_zero (Finset.mem_univ j) hj)

/-- **QR decomposition** of an invertible matrix: `M = Q R`, `Q` unitary, `R` upper triangular with
positive real diagonal (`0 < R i i` in the `ComplexOrder`). -/
theorem exists_QR (M : Matrix (Fin d) (Fin d) ℂ) (hM : IsUnit M.det) :
    ∃ Q : HaarTwirl.UG d, ∃ R : Matrix (Fin d) (Fin d) ℂ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ M = (Q : Matrix (Fin d) (Fin d) ℂ) * R := by
  obtain ⟨Q, R, hR, hQR⟩ := exists_QR_upper M
  have hRu : IsUnit R.det := by
    rw [hQR, Matrix.det_mul] at hM
    exact isUnit_of_mul_isUnit_right hM
  have hdiag := gs_diag_ne_zero hR hRu
  have hn : ∀ i, ((‖R i i‖ : ℝ) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hdiag i))
  let φ : Fin d → ℂ := fun i => R i i / ((‖R i i‖ : ℝ) : ℂ)
  have hφ : ∀ i, star (φ i) * φ i = 1 := by
    intro i
    simp only [φ, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, Complex.conj_mul', sq]
    exact div_self (mul_ne_zero (hn i) (hn i))
  have hφ' : ∀ i, star (φ i) * R i i = ((‖R i i‖ : ℝ) : ℂ) := by
    intro i
    simp only [φ, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self (hn i), mul_one]
  have hD : diagonal φ ∈ unitaryGroup (Fin d) ℂ := by
    rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact hφ i
  let D : HaarTwirl.UG d := ⟨diagonal φ, hD⟩
  have hsD : star (D : Matrix (Fin d) (Fin d) ℂ) = diagonal (star φ) := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
  refine ⟨Q * D, star (D : Matrix (Fin d) (Fin d) ℂ) * R, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hsD, diagonal_mul, hR hij, mul_zero]
  · intro i
    rw [hsD, diagonal_mul, Pi.star_apply, hφ' i]
    exact Complex.zero_lt_real.2 (norm_pos_iff.2 (hdiag i))
  · rw [UnitaryGroup.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (D : Matrix (Fin d) (Fin d) ℂ),
      pivA_U_mul_star D, Matrix.one_mul, hQR]

/-! ## Invariance of Haar measure on `U(d)` -/

theorem haarU_map_mul_right (g₀ : HaarTwirl.UG d) :
    Measure.map (· * g₀) (HaarTwirl.haarU (d := d)) = HaarTwirl.haarU (d := d) := by
  set μ := HaarTwirl.haarU (d := d)
  set ν := Measure.map (· * g₀) μ with hν
  have hcont : Continuous (· * g₀ : HaarTwirl.UG d → HaarTwirl.UG d) := by fun_prop
  have hmeas : Measurable (· * g₀ : HaarTwirl.UG d → HaarTwirl.UG d) := hcont.measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro h
    have hcomm : (fun x : HaarTwirl.UG d => h * (x * g₀)) = (· * g₀) ∘ (h * ·) := by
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
  have := hleft
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.map_apply hmeas MeasurableSet.univ]
    simp
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have h1 : ν Set.univ = 1 := hprob.measure_univ
  have h2 : μ Set.univ = 1 := (inferInstance : IsProbabilityMeasure μ).measure_univ
  rw [hsmul] at h1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, h2, mul_one] at h1
  rw [hsmul, ENNReal.coe_eq_one.mp h1, one_smul]

instance gsHaarRight : Measure.IsMulRightInvariant (HaarTwirl.haarU (d := d)) :=
  ⟨fun g => haarU_map_mul_right g⟩

instance gsHaarInv : Measure.IsInvInvariant (HaarTwirl.haarU (d := d)) := by
  constructor
  set μ := HaarTwirl.haarU (d := d)
  have hprob : μ.inv Set.univ = 1 := by
    rw [Measure.inv_apply, Set.inv_univ]
    exact (inferInstance : IsProbabilityMeasure μ).measure_univ
  have : IsFiniteMeasure μ.inv := ⟨by rw [hprob]; exact ENNReal.one_lt_top⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  have h1 := hprob
  have h2 : μ Set.univ = 1 := (inferInstance : IsProbabilityMeasure μ).measure_univ
  rw [hsmul] at h1
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, h2, mul_one] at h1
  rw [hsmul, ENNReal.coe_eq_one.mp h1, one_smul]

/-! ## The one-step functional `Φ(G) = ∏ᵢ πᵢ(G†G)^{sᵢ}` -/

/-- `Φ_s(G) = ∏ᵢ πᵢ(G†G)^{sᵢ}` -/
def gsPhi (s : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∏ i, pivots (Gᴴ * G) i ^ s i

theorem gs_posDef_of_isUnit {G : Matrix (Fin d) (Fin d) ℂ} (hG : IsUnit G.det) : (Gᴴ * G).PosDef :=
  PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det G).2 hG))

theorem gs_isUnit_det_unitary (u : HaarTwirl.UG d) : IsUnit (u : Matrix (Fin d) (Fin d) ℂ).det :=
  IsUnit.of_mul_eq_one_right _ (Process_det_unitary_normSq u)

theorem gs_isUnit_det_star_unitary (u : HaarTwirl.UG d) :
    IsUnit (star (u : Matrix (Fin d) (Fin d) ℂ)).det := by
  rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  exact IsUnit.of_mul_eq_one _ (Process_det_unitary_normSq u)

theorem gsPhi_mul_upper (s : Fin d → ℝ) (G R : Matrix (Fin d) (Fin d) ℂ) (hG : IsUnit G.det)
    (hR : R.IsUpperTriangular) (hRu : IsUnit R.det) :
    gsPhi s (G * R) = gsPhi s G * ∏ i, (‖R i i‖ ^ 2) ^ s i := by
  unfold gsPhi
  have : (G * R)ᴴ * (G * R) = Rᴴ * (Gᴴ * G) * R := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pivots_upperTriangular_conj R _ hR hRu (gs_posDef_of_isUnit hG),
    Real.mul_rpow (sq_nonneg _) (pivots_pos (gs_posDef_of_isUnit hG) i).le, mul_comm]

theorem gsPhi_unitary_mul (s : Fin d → ℝ) (Q : HaarTwirl.UG d) (G : Matrix (Fin d) (Fin d) ℂ) :
    gsPhi s ((Q : Matrix (Fin d) (Fin d) ℂ) * G) = gsPhi s G := by
  unfold gsPhi
  have : ((Q : Matrix (Fin d) (Fin d) ℂ) * G)ᴴ * ((Q : Matrix (Fin d) (Fin d) ℂ) * G) = Gᴴ * G := by
    rw [conjTranspose_mul, ← Matrix.star_eq_conjTranspose (Q : Matrix (Fin d) (Fin d) ℂ),
      Matrix.mul_assoc, ← Matrix.mul_assoc (star _), Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [this]

theorem gsPhi_one (s : Fin d → ℝ) : gsPhi s (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  unfold gsPhi
  simp [pivots_one]

theorem gsPhi_unitary (s : Fin d → ℝ) (Q : HaarTwirl.UG d) :
    gsPhi s (Q : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have := gsPhi_unitary_mul s Q 1
  rw [Matrix.mul_one, gsPhi_one] at this
  exact this

/-- `pivotTransform s (G†G) = E_V Φ(G V†)` -/
theorem pivotTransform_eq (s : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℂ) :
    pivotTransform s (Gᴴ * G) =
      ∫ V : HaarTwirl.UG d, gsPhi s (G * star (V : Matrix (Fin d) (Fin d) ℂ)) ∂HaarTwirl.haarU := by
  unfold pivotTransform gsPhi
  congr 1
  funext V
  have : HaarTwirl.cj V (Gᴴ * G) =
      (G * star (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * (G * star (V : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [conjTranspose_mul, Matrix.star_eq_conjTranspose (V : Matrix (Fin d) (Fin d) ℂ),
      conjTranspose_conjTranspose]
    simp only [HaarTwirl.cj, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [this]

theorem pivotTransform_one (s : Fin d → ℝ) : pivotTransform s (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have h := pivotTransform_eq s 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one] at h
  rw [h]
  simp_rw [Matrix.one_mul]
  have : ∀ V : HaarTwirl.UG d, gsPhi s (star (V : Matrix (Fin d) (Fin d) ℂ)) = 1 := fun V => by
    rw [← UnitaryGroup.inv_apply]; exact gsPhi_unitary s V⁻¹
  simp [this]

/-- `E_u Φ(N u) = pivotTransform s (N†N)` (inversion invariance) -/
theorem gs_integral_phi_mul (s : Fin d → ℝ) (N : Matrix (Fin d) (Fin d) ℂ) :
    ∫ u : HaarTwirl.UG d, gsPhi s (N * (u : Matrix (Fin d) (Fin d) ℂ)) ∂HaarTwirl.haarU =
      pivotTransform s (Nᴴ * N) := by
  rw [pivotTransform_eq,
    ← integral_inv_eq_self (fun u : HaarTwirl.UG d => gsPhi s (N * (u : Matrix (Fin d) (Fin d) ℂ)))]
  simp only [UnitaryGroup.inv_apply]

/-! ## Continuity and integrability -/

theorem gs_continuous_delta {Y : Type*} [TopologicalSpace Y] {F : Y → Matrix (Fin d) (Fin d) ℂ}
    (hF : Continuous F) (k : ℕ) (hk : k ≤ d) : Continuous fun y => gsDelta k hk (F y) :=
  Complex.continuous_re.comp (Continuous.matrix_det (continuous_matrix fun _ _ => hF.matrix_elem _ _))

theorem gs_continuous_phi {Y : Type*} [TopologicalSpace Y] (s : Fin d → ℝ)
    {F : Y → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) (hu : ∀ y, IsUnit (F y).det) :
    Continuous fun y => gsPhi s (F y) := by
  have hG : Continuous fun y => (F y)ᴴ * F y := hF.matrix_conjTranspose.matrix_mul hF
  have heq : (fun y => gsPhi s (F y)) = fun y => ∏ i : Fin d,
      (gsDelta (i + 1) i.isLt ((F y)ᴴ * F y) / gsDelta i i.isLt.le ((F y)ᴴ * F y)) ^ s i := by
    funext y
    unfold gsPhi
    exact Finset.prod_congr rfl fun i _ => by rw [pivots_eq (gs_posDef_of_isUnit (hu y))]
  rw [heq]
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.rpow_const ((gs_continuous_delta hG _ _).div (gs_continuous_delta hG _ _)
    fun y => (gs_det_topLeft_pos (gs_posDef_of_isUnit (hu y)) _ _).2.ne') fun y => Or.inl ?_
  exact (div_pos (gs_det_topLeft_pos (gs_posDef_of_isUnit (hu y)) _ _).2
    (gs_det_topLeft_pos (gs_posDef_of_isUnit (hu y)) _ _).2).ne'

theorem gs_continuous_T {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] (s : Fin d → ℝ) {F : Y → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F)
    (hu : ∀ y, IsUnit (F y).det) :
    Continuous fun y => pivotTransform s ((F y)ᴴ * F y) := by
  simp_rw [pivotTransform_eq]
  have h := continuous_parametric_integral_of_continuous (μ := HaarTwirl.haarU (d := d))
    (f := fun y (V : HaarTwirl.UG d) => gsPhi s (F y * star (V : Matrix (Fin d) (Fin d) ℂ)))
    ?_ isCompact_univ
  · simpa only [Measure.restrict_univ] using h
  · refine gs_continuous_phi s ((hF.comp continuous_fst).matrix_mul
      (HaarTwirl.continuous_coe.comp continuous_snd).star) fun p => ?_
    simp only [Matrix.det_mul]
    exact (hu p.1).mul (gs_isUnit_det_star_unitary p.2)

theorem gs_integrable_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## The peeling step -/

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- **peeling**: `E_u T(N u B) = T(N) T(B)` with `T(G) = pivotTransform s (G†G)` -/
theorem gs_peel (hB : IsUnit B.det) (s : Fin d → ℝ) (N : Matrix (Fin d) (Fin d) ℂ)
    (hN : IsUnit N.det) :
    ∫ u : HaarTwirl.UG d, pivotTransform s ((N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))) ∂HaarTwirl.haarU =
      pivotTransform s (Nᴴ * N) * pivotTransform s (Bᴴ * B) := by
  have inner : ∀ V : HaarTwirl.UG d,
      ∫ u : HaarTwirl.UG d, gsPhi s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
        star (V : Matrix (Fin d) (Fin d) ℂ)) ∂HaarTwirl.haarU =
      gsPhi s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) * pivotTransform s (Nᴴ * N) := by
    intro V
    obtain ⟨Q, R, hR, hQR⟩ := exists_QR_upper (B * star (V : Matrix (Fin d) (Fin d) ℂ))
    have hBV : IsUnit (B * star (V : Matrix (Fin d) (Fin d) ℂ)).det := by
      rw [Matrix.det_mul]; exact hB.mul (gs_isUnit_det_star_unitary V)
    have hRu : IsUnit R.det := by
      rw [hQR, Matrix.det_mul] at hBV
      exact isUnit_of_mul_isUnit_right hBV
    have h1 : ∀ u : HaarTwirl.UG d, gsPhi s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
        star (V : Matrix (Fin d) (Fin d) ℂ)) =
        gsPhi s (N * ((u * Q : HaarTwirl.UG d) : Matrix (Fin d) (Fin d) ℂ)) *
          ∏ i, (‖R i i‖ ^ 2) ^ s i := by
      intro u
      have : N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) * star (V : Matrix (Fin d) (Fin d) ℂ) =
          N * ((u * Q : HaarTwirl.UG d) : Matrix (Fin d) (Fin d) ℂ) * R := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hQR, UnitaryGroup.mul_apply, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [this, gsPhi_mul_upper s _ R _ hR hRu]
      rw [Matrix.det_mul]
      exact hN.mul (gs_isUnit_det_unitary _)
    have h2 : gsPhi s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) = ∏ i, (‖R i i‖ ^ 2) ^ s i := by
      rw [hQR, gsPhi_mul_upper s _ R (gs_isUnit_det_unitary Q) hR hRu, gsPhi_unitary, one_mul]
    simp_rw [h1]
    rw [integral_mul_const,
      integral_mul_right_eq_self (fun u : HaarTwirl.UG d => gsPhi s (N * (u : Matrix (Fin d) (Fin d) ℂ))) Q,
      gs_integral_phi_mul, h2, mul_comm]
  have hint : Integrable (Function.uncurry fun (u V : HaarTwirl.UG d) =>
      gsPhi s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) * star (V : Matrix (Fin d) (Fin d) ℂ)))
      (HaarTwirl.haarU.prod HaarTwirl.haarU) := by
    refine gs_integrable_of_continuous _ (gs_continuous_phi s ?_ fun p => ?_)
    · exact (continuous_const.matrix_mul ((HaarTwirl.continuous_coe.comp continuous_fst).matrix_mul
        continuous_const)).matrix_mul (HaarTwirl.continuous_coe.comp continuous_snd).star
    · simp only [Matrix.det_mul]
      exact ((hN.mul ((gs_isUnit_det_unitary p.1).mul hB))).mul (gs_isUnit_det_star_unitary p.2)
  calc ∫ u : HaarTwirl.UG d, pivotTransform s ((N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))) ∂HaarTwirl.haarU
      = ∫ u : HaarTwirl.UG d, ∫ V : HaarTwirl.UG d, gsPhi s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
          star (V : Matrix (Fin d) (Fin d) ℂ)) ∂HaarTwirl.haarU ∂HaarTwirl.haarU := by
        simp_rw [pivotTransform_eq]
    _ = ∫ V : HaarTwirl.UG d, ∫ u : HaarTwirl.UG d, gsPhi s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
          star (V : Matrix (Fin d) (Fin d) ℂ)) ∂HaarTwirl.haarU ∂HaarTwirl.haarU :=
        integral_integral_swap hint
    _ = ∫ V : HaarTwirl.UG d, gsPhi s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) *
          pivotTransform s (Nᴴ * N) ∂HaarTwirl.haarU := by
        simp_rw [inner]
    _ = _ := by rw [integral_mul_const, ← pivotTransform_eq, mul_comm]

/-! ## Theorem mult -/

theorem gs_X_eq (t : ℕ) (U : Fin t → HaarTwirl.UG d) : X B t U = (W B t U)ᴴ * W B t U := rfl

/-- **Theorem mult** via the Gram–Schmidt walk:
`E_U pivotTransform s (X_t) = pivotTransform s (B†B)^t` for all real exponent vectors `s`. -/
theorem mult (hB : IsUnit B.det) (s : Fin d → ℝ) (t : ℕ) :
    ∫ U, pivotTransform s (X B t U) ∂(P t) = pivotTransform s (Bᴴ * B) ^ t := by
  induction t with
  | zero =>
    simp only [X_zero, pow_zero, pivotTransform_one, integral_const, smul_eq_mul, mul_one]
    simp
  | succ t ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => HaarTwirl.UG d) 0
    have hmp : MeasurePreserving e (P (t + 1)) (HaarTwirl.haarU.prod (P t)) :=
      measurePreserving_piFinSuccAbove (fun _ => HaarTwirl.haarU) 0
    let F : HaarTwirl.UG d × (Fin t → HaarTwirl.UG d) → ℝ := fun p =>
      pivotTransform s ((W B t p.2 * ((p.1 : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (W B t p.2 * ((p.1 : Matrix (Fin d) (Fin d) ℂ) * B)))
    have hF : ∀ U, pivotTransform s (X B (t + 1) U) = F (e U) := by
      intro U
      have hU : U = e.symm (e U) := (e.symm_apply_apply U).symm
      conv_lhs => rw [hU]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, gs_X_eq]
      simp only [F, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.insertNth_zero', W_cons]
    have hFc : Continuous F := by
      refine gs_continuous_T s (((continuous_W B t).comp continuous_snd).matrix_mul
        ((HaarTwirl.continuous_coe.comp continuous_fst).matrix_mul continuous_const)) fun p => ?_
      rw [Matrix.det_mul, Matrix.det_mul]
      exact (isUnit_det_W B hB t p.2).mul ((gs_isUnit_det_unitary p.1).mul hB)
    calc ∫ U, pivotTransform s (X B (t + 1) U) ∂P (t + 1) = ∫ U, F (e U) ∂P (t + 1) := by
          simp_rw [hF]
      _ = ∫ p, F p ∂(HaarTwirl.haarU.prod (P t)) := hmp.integral_comp e.measurableEmbedding F
      _ = ∫ U', ∫ u, F (u, U') ∂HaarTwirl.haarU ∂P t :=
          integral_prod_symm F (gs_integrable_of_continuous _ hFc)
      _ = ∫ U', pivotTransform s (X B t U') * pivotTransform s (Bᴴ * B) ∂P t := by
          congr 1
          funext U'
          exact gs_peel B hB s (W B t U') (isUnit_det_W B hB t U')
      _ = _ := by rw [integral_mul_const, ih, pow_succ]

end Walk

#print axioms Walk.mult
#print axioms Walk.pivots_upperTriangular_conj
#print axioms Walk.exists_QR
#print axioms Walk.haarU_map_mul_right
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X
