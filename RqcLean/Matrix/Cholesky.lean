import RqcLean.Matrix.Pivot
import RqcLean.Matrix.Basic
import RqcLean.Haar.Conj
import RqcLean.Probability.Integrable
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import RqcLean.Haar.Basic

/-!
# Cholesky pivots, QR decomposition and the Schur complement of the `(0,0)` entry

* pivots as leading-minor ratios `πₖ = Δₖ₊₁/Δₖ` (`schurPivot_eq_leadingMinor_div`, `pivots_eq`, `pivots_pos`), written
  `pivots M i` (`schurPivot i _ M`), the leading minors `leadingMinor`, and the Mellin transform
  `pivotTransform s M = E_V ∏ᵢ πᵢ(V M V†)^{sᵢ}`;
* pivots are multiplicative along upper-triangular conjugation (`pivots_upperTriangular_conj`);
* QR decomposition from Mathlib's `gramSchmidtOrthonormalBasis` (`exists_QR_upper`, and `exists_QR` with positive
  diagonal);
* the peeling step `pivotTransform_peel`: `E_u T(N u B) = T(N) T(B)` for `T(G) := pivotTransform s (G†G)`, by Fubini over
  `(u, V)`, `B V† = Q R`, `Φ(N u Q R) = Φ(N u Q) Φ(R)` and right-invariance in `u` (the multiplicativity of the Mellin
  transform along a product of i.i.d. Haar-rotated factors);
* (namespace `Rqc.HC`) the Schur complement `schurC M` of the `(0,0)` entry, the block form of a Hermitian matrix,
  `det_eq_mul_schurC`, `posDef_schurC`, the telescoping of pivots `pivots_succ`, `schurC_inv`, and the block-diagonal
  unitary `embedU` with `schurC_cj_embedU` (the matrix part of the Harish-Chandra induction).
-/

open MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace
open InnerProductSpace

noncomputable section

namespace Rqc

section pivots

variable {d : ℕ}

/-- vector of pivots, 0-indexed: `pivots M i = π_{i}(M) = M_ii − b†(M_[i])⁻¹ b` -/
def pivots (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ := schurPivot i i.isLt M

/-- pivot Mellin transform: `E_V ∏ᵢ πᵢ(V M V†)^{sᵢ}` -/
def pivotTransform (s : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∫ V, ∏ i, pivots (Rqc.cj V M) i ^ s i ∂Rqc.haarU

/-! ## Leading minors and the Schur-complement formula -/

/-- the leading principal minor `Δₖ(K)` (real part) -/
def leadingMinor (k : ℕ) (hk : k ≤ d) (K : Matrix (Fin d) (Fin d) ℂ) : ℝ := (topLeft k hk K).det.re

/-- leading blocks of a positive definite matrix are positive definite -/
theorem posDef_topLeft {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k ≤ d) :
    (topLeft k hk K).PosDef :=
  hK.submatrix (Fin.castLE_injective hk)

/-- the leading minors of a positive definite matrix are positive (and the determinant of the block is real) -/
theorem leadingMinor_spec {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k ≤ d) :
    ((leadingMinor k hk K : ℝ) : ℂ) = (topLeft k hk K).det ∧ 0 < leadingMinor k hk K := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 (posDef_topLeft hK k hk).det_pos
  exact ⟨Complex.ext (by simp [leadingMinor]) (by simp [← h2]), h1⟩

/-- Schur complement: `Δₖ₊₁ = Δₖ · (M_kk − r (M_[k])⁻¹ b)` with `r` the row left of the diagonal -/
theorem det_topLeft_succ (K : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : k < d)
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
theorem schurPivot_eq_leadingMinor_div {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (k : ℕ) (hk : k < d) :
    schurPivot k hk K = leadingMinor (k + 1) hk K / leadingMinor k hk.le K := by
  obtain ⟨e0, p0⟩ := leadingMinor_spec hK k hk.le
  obtain ⟨e1, _⟩ := leadingMinor_spec hK (k + 1) hk
  have h0 : ((leadingMinor k hk.le K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p0.ne'
  have hu : IsUnit (topLeft k hk.le K).det := by rw [← e0]; exact h0.isUnit
  have hf := det_topLeft_succ K k hk hu
  have hr : (fun j : Fin k => K ⟨k, hk⟩ (Fin.castLE hk.le j)) = star (colAbove k hk K) := by
    funext j
    simp only [Pi.star_apply, colAbove]
    exact (hK.1.apply _ _).symm
  rw [hr, ← e0, ← e1] at hf
  unfold schurPivot
  have : (K ⟨k, hk⟩ ⟨k, hk⟩ - star (colAbove k hk K) ⬝ᵥ ((topLeft k hk.le K)⁻¹ *ᵥ colAbove k hk K))
      = ((leadingMinor (k + 1) hk K / leadingMinor k hk.le K : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, hf, mul_div_cancel_left₀ _ h0]
  rw [this, Complex.ofReal_re]

/-- `π_i(K) = Δ_{i+1}/Δ_i` for `K ≻ 0` -/
theorem pivots_eq {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (i : Fin d) :
    pivots K i = leadingMinor (i + 1) i.isLt K / leadingMinor i i.isLt.le K :=
  schurPivot_eq_leadingMinor_div hK i i.isLt

/-- the pivots of a positive definite matrix are positive -/
theorem pivots_pos {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.PosDef) (i : Fin d) : 0 < pivots K i := by
  rw [pivots_eq hK]
  exact div_pos (leadingMinor_spec hK _ _).2 (leadingMinor_spec hK _ _).2

/-- `π₀(M) = Re M₀₀` for `Fin d`, `0 < d` -/
theorem pivots_zero_of_pos (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    pivots M ⟨0, hd⟩ = (M ⟨0, hd⟩ ⟨0, hd⟩).re :=
  schurPivot_zero hd M

/-! ## Upper-triangular conjugation -/

/-- restrict a double sum to the range of `castLE` -/
theorem sum_sum_eq_sum_sum_castLE {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : k ≤ d) (f : Fin d → Fin d → M)
    (h0 : ∀ a b, a ∉ Set.range (Fin.castLE hk) ∨ b ∉ Set.range (Fin.castLE hk) → f a b = 0) :
    ∑ a, ∑ b, f a b = ∑ a' : Fin k, ∑ b' : Fin k, f (Fin.castLE hk a') (Fin.castLE hk b') := by
  rw [sum_eq_sum_castLE k hk (fun a => ∑ b, f a b)]
  · refine Finset.sum_congr rfl fun a' _ => ?_
    exact sum_eq_sum_castLE k hk (fun b => f (Fin.castLE hk a') b)
      (fun b hb => h0 _ b (Or.inr hb))
  · intro a ha
    exact Finset.sum_eq_zero fun b _ => h0 a b (Or.inl ha)

/-- the top-left block of `R† K R` is `R_[k]† K_[k] R_[k]` for `R` upper triangular -/
theorem topLeft_conj_upperTriangular (k : ℕ) (hk : k ≤ d) (R K : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) :
    topLeft k hk (Rᴴ * K * R) =
      (topLeft k hk R)ᴴ * topLeft k hk K * topLeft k hk R := by
  ext i j
  simp only [topLeft, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [sum_sum_eq_sum_sum_castLE k hk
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

/-- the determinant of a leading block of an upper triangular matrix is the product of its diagonal -/
theorem det_topLeft_upperTriangular (k : ℕ) (hk : k ≤ d) (R : Matrix (Fin d) (Fin d) ℂ)
    (hR : R.IsUpperTriangular) :
    (topLeft k hk R).det = ∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i) := by
  have hRk : (topLeft k hk R).IsUpperTriangular := by
    intro i j hij
    exact hR (i := Fin.castLE hk i) (j := Fin.castLE hk j) (by simpa using hij)
  rw [Matrix.det_of_isUpperTriangular hRk]
  rfl

/-- `Δ_k(R† K R) = ∏_{i<k} |R_ii|² · Δ_k(K)` for `R` upper triangular -/
theorem leadingMinor_conj_upperTriangular (R K : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsUpperTriangular) (hK : K.PosDef)
    (k : ℕ) (hk : k ≤ d) :
    leadingMinor k hk (Rᴴ * K * R) =
      (∏ i : Fin k, Complex.normSq (R (Fin.castLE hk i) (Fin.castLE hk i))) * leadingMinor k hk K := by
  unfold leadingMinor
  rw [topLeft_conj_upperTriangular k hk R K hR, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, det_topLeft_upperTriangular k hk R hR, ← (leadingMinor_spec hK k hk).1]
  have : star (∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i)) *
      ((leadingMinor k hk K : ℝ) : ℂ) * ∏ i : Fin k, R (Fin.castLE hk i) (Fin.castLE hk i) =
      (((∏ i : Fin k, Complex.normSq (R (Fin.castLE hk i) (Fin.castLE hk i))) *
        leadingMinor k hk K : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def, map_prod]
    rw [Finset.prod_mul_distrib]
    ring
  rw [this]
  simp only [Complex.ofReal_re]

/-- the diagonal of an invertible upper triangular matrix has no zero entry -/
theorem diag_ne_zero_of_upperTriangular {R : Matrix (Fin d) (Fin d) ℂ} (hR : R.IsUpperTriangular)
    (hRu : IsUnit R.det) (j : Fin d) : R j j ≠ 0 := by
  intro hj
  rw [Matrix.det_of_isUpperTriangular hR] at hRu
  exact hRu.ne_zero (Finset.prod_eq_zero (Finset.mem_univ j) hj)

/-- **pivots are multiplicative along upper-triangular conjugation** -/
theorem pivots_upperTriangular_conj (R K : Matrix (Fin d) (Fin d) ℂ) (hR : R.IsUpperTriangular)
    (hRu : IsUnit R.det) (hK : K.PosDef) (i : Fin d) :
    pivots (Rᴴ * K * R) i = ‖R i i‖ ^ 2 * pivots K i := by
  have hK' : (Rᴴ * K * R).PosDef :=
    hK.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det R).2 hRu))
  have hdiag : ∀ j, R j j ≠ 0 := diag_ne_zero_of_upperTriangular hR hRu
  rw [pivots_eq hK', pivots_eq hK, leadingMinor_conj_upperTriangular R K hR hK,
    leadingMinor_conj_upperTriangular R K hR hK, Fin.prod_univ_castSucc]
  have hc : ∀ j : Fin i, (Fin.castLE (i.isLt : (i : ℕ) + 1 ≤ d) (Fin.castSucc j)) =
      Fin.castLE i.isLt.le j := fun j => Fin.ext rfl
  have hl : Fin.castLE (i.isLt : (i : ℕ) + 1 ≤ d) (Fin.last i) = i := Fin.ext rfl
  simp only [hc, hl]
  have hA : (∏ j : Fin i, Complex.normSq (R (Fin.castLE i.isLt.le j) (Fin.castLE i.isLt.le j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => (Complex.normSq_pos.2 (hdiag _)).ne'
  have hD := (leadingMinor_spec hK i i.isLt.le).2.ne'
  rw [Complex.normSq_eq_norm_sq]
  field_simp

/-- the leading blocks of the identity are identities -/
theorem topLeft_one (k : ℕ) (hk : k ≤ d) : topLeft k hk (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext a b
  simp [topLeft, Matrix.one_apply, Fin.castLE_inj]

/-- all pivots of the identity are `1` -/
theorem pivots_one (i : Fin d) : pivots (1 : Matrix (Fin d) (Fin d) ℂ) i = 1 := by
  rw [pivots_eq Matrix.PosDef.one]
  simp [leadingMinor, topLeft_one]

/-! ## QR decomposition -/

/-- **QR decomposition** (Gram–Schmidt): `M = Q R`, `Q` unitary, `R` upper triangular. -/
theorem exists_QR_upper (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Q : Rqc.UG d, ∃ R : Matrix (Fin d) (Fin d) ℂ,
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

/-- **QR decomposition** of an invertible matrix: `M = Q R`, `Q` unitary, `R` upper triangular with
positive real diagonal (`0 < R i i` in the `ComplexOrder`). -/
theorem exists_QR (M : Matrix (Fin d) (Fin d) ℂ) (hM : IsUnit M.det) :
    ∃ Q : Rqc.UG d, ∃ R : Matrix (Fin d) (Fin d) ℂ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ M = (Q : Matrix (Fin d) (Fin d) ℂ) * R := by
  obtain ⟨Q, R, hR, hQR⟩ := exists_QR_upper M
  have hRu : IsUnit R.det := by
    rw [hQR, Matrix.det_mul] at hM
    exact isUnit_of_mul_isUnit_right hM
  have hdiag := diag_ne_zero_of_upperTriangular hR hRu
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
  let D : Rqc.UG d := ⟨diagonal φ, hD⟩
  have hsD : star (D : Matrix (Fin d) (Fin d) ℂ) = diagonal (star φ) := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
  refine ⟨Q * D, star (D : Matrix (Fin d) (Fin d) ℂ) * R, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hsD, diagonal_mul, hR hij, mul_zero]
  · intro i
    rw [hsD, diagonal_mul, Pi.star_apply, hφ' i]
    exact Complex.zero_lt_real.2 (norm_pos_iff.2 (hdiag i))
  · rw [UnitaryGroup.mul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (D : Matrix (Fin d) (Fin d) ℂ),
      Matrix.mem_unitaryGroup_iff.mp D.2, Matrix.one_mul, hQR]

/-! ## The one-step functional `Φ(G) = ∏ᵢ πᵢ(G†G)^{sᵢ}` -/

/-- `Φ_s(G) = ∏ᵢ πᵢ(G†G)^{sᵢ}` -/
def pivotPowProd (s : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℂ) : ℝ := ∏ i, pivots (Gᴴ * G) i ^ s i

/-- `Φ_s(G R) = Φ_s(G) ∏ᵢ (|R_ii|²)^{sᵢ}` for `R` upper triangular -/
theorem pivotPowProd_mul_upper (s : Fin d → ℝ) (G R : Matrix (Fin d) (Fin d) ℂ) (hG : IsUnit G.det)
    (hR : R.IsUpperTriangular) (hRu : IsUnit R.det) :
    pivotPowProd s (G * R) = pivotPowProd s G * ∏ i, (‖R i i‖ ^ 2) ^ s i := by
  unfold pivotPowProd
  have : (G * R)ᴴ * (G * R) = Rᴴ * (Gᴴ * G) * R := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pivots_upperTriangular_conj R _ hR hRu (posDef_conjTranspose_mul_self_of_isUnit hG),
    Real.mul_rpow (sq_nonneg _) (pivots_pos (posDef_conjTranspose_mul_self_of_isUnit hG) i).le, mul_comm]

/-- `Φ_s(Q G) = Φ_s(G)` for unitary `Q` -/
theorem pivotPowProd_unitary_mul (s : Fin d → ℝ) (Q : Rqc.UG d) (G : Matrix (Fin d) (Fin d) ℂ) :
    pivotPowProd s ((Q : Matrix (Fin d) (Fin d) ℂ) * G) = pivotPowProd s G := by
  unfold pivotPowProd
  have : ((Q : Matrix (Fin d) (Fin d) ℂ) * G)ᴴ * ((Q : Matrix (Fin d) (Fin d) ℂ) * G) = Gᴴ * G := by
    rw [conjTranspose_mul, ← Matrix.star_eq_conjTranspose (Q : Matrix (Fin d) (Fin d) ℂ),
      Matrix.mul_assoc, ← Matrix.mul_assoc (star _), Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [this]

/-- `Φ_s(1) = 1` -/
theorem pivotPowProd_one (s : Fin d → ℝ) : pivotPowProd s (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  unfold pivotPowProd
  simp [pivots_one]

/-- `Φ_s(Q) = 1` for unitary `Q` -/
theorem pivotPowProd_unitary (s : Fin d → ℝ) (Q : Rqc.UG d) :
    pivotPowProd s (Q : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have := pivotPowProd_unitary_mul s Q 1
  rw [Matrix.mul_one, pivotPowProd_one] at this
  exact this

/-- `pivotTransform s (G†G) = E_V Φ(G V†)` -/
theorem pivotTransform_eq (s : Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℂ) :
    pivotTransform s (Gᴴ * G) =
      ∫ V : Rqc.UG d, pivotPowProd s (G * star (V : Matrix (Fin d) (Fin d) ℂ)) ∂Rqc.haarU := by
  unfold pivotTransform pivotPowProd
  congr 1
  funext V
  have : Rqc.cj V (Gᴴ * G) =
      (G * star (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * (G * star (V : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [conjTranspose_mul, Matrix.star_eq_conjTranspose (V : Matrix (Fin d) (Fin d) ℂ),
      conjTranspose_conjTranspose]
    simp only [Rqc.cj, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  rw [this]

/-- `pivotTransform s 1 = 1` -/
theorem pivotTransform_one (s : Fin d → ℝ) : pivotTransform s (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have h := pivotTransform_eq s 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one] at h
  rw [h]
  simp_rw [Matrix.one_mul]
  have : ∀ V : Rqc.UG d, pivotPowProd s (star (V : Matrix (Fin d) (Fin d) ℂ)) = 1 := fun V => by
    rw [← UnitaryGroup.inv_apply]; exact pivotPowProd_unitary s V⁻¹
  simp [this]

/-- `E_u Φ(N u) = pivotTransform s (N†N)` (inversion invariance) -/
theorem integral_pivotPowProd_mul (s : Fin d → ℝ) (N : Matrix (Fin d) (Fin d) ℂ) :
    ∫ u : Rqc.UG d, pivotPowProd s (N * (u : Matrix (Fin d) (Fin d) ℂ)) ∂Rqc.haarU =
      pivotTransform s (Nᴴ * N) := by
  rw [pivotTransform_eq,
    ← integral_inv_eq_self (fun u : Rqc.UG d => pivotPowProd s (N * (u : Matrix (Fin d) (Fin d) ℂ)))]
  simp only [UnitaryGroup.inv_apply]

/-! ## Continuity and integrability -/

/-- continuity of the leading minors -/
theorem continuous_leadingMinor {Y : Type*} [TopologicalSpace Y] {F : Y → Matrix (Fin d) (Fin d) ℂ}
    (hF : Continuous F) (k : ℕ) (hk : k ≤ d) : Continuous fun y => leadingMinor k hk (F y) :=
  Complex.continuous_re.comp (Continuous.matrix_det (continuous_matrix fun _ _ => hF.matrix_elem _ _))

-- deprecated spellings, still used by `RqcLean/Spectral/Psi.lean`; delete once that file uses the new names
@[deprecated leadingMinor (since := "2026-10-21")]
abbrev gsDelta (k : ℕ) (hk : k ≤ d) (K : Matrix (Fin d) (Fin d) ℂ) : ℝ := leadingMinor k hk K
@[deprecated leadingMinor_spec (since := "2026-10-21")] alias gs_det_topLeft_pos := leadingMinor_spec
@[deprecated continuous_leadingMinor (since := "2026-10-21")] alias gs_continuous_delta := continuous_leadingMinor

/-- continuity of `Φ_s` along continuous families of invertible matrices -/
theorem continuous_pivotPowProd {Y : Type*} [TopologicalSpace Y] (s : Fin d → ℝ)
    {F : Y → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) (hu : ∀ y, IsUnit (F y).det) :
    Continuous fun y => pivotPowProd s (F y) := by
  have hG : Continuous fun y => (F y)ᴴ * F y := hF.matrix_conjTranspose.matrix_mul hF
  have heq : (fun y => pivotPowProd s (F y)) = fun y => ∏ i : Fin d,
      (leadingMinor (i + 1) i.isLt ((F y)ᴴ * F y) / leadingMinor i i.isLt.le ((F y)ᴴ * F y)) ^ s i := by
    funext y
    unfold pivotPowProd
    exact Finset.prod_congr rfl fun i _ => by rw [pivots_eq (posDef_conjTranspose_mul_self_of_isUnit (hu y))]
  rw [heq]
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.rpow_const ((continuous_leadingMinor hG _ _).div (continuous_leadingMinor hG _ _)
    fun y => (leadingMinor_spec (posDef_conjTranspose_mul_self_of_isUnit (hu y)) _ _).2.ne') fun y => Or.inl ?_
  exact (div_pos (leadingMinor_spec (posDef_conjTranspose_mul_self_of_isUnit (hu y)) _ _).2
    (leadingMinor_spec (posDef_conjTranspose_mul_self_of_isUnit (hu y)) _ _).2).ne'

/-- continuity of `y ↦ pivotTransform s (F(y)ᴴ F(y))` along continuous families of invertible matrices -/
theorem continuous_pivotTransform_gram {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] (s : Fin d → ℝ) {F : Y → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F)
    (hu : ∀ y, IsUnit (F y).det) :
    Continuous fun y => pivotTransform s ((F y)ᴴ * F y) := by
  simp_rw [pivotTransform_eq]
  have h := continuous_parametric_integral_of_continuous (μ := Rqc.haarU (d := d))
    (f := fun y (V : Rqc.UG d) => pivotPowProd s (F y * star (V : Matrix (Fin d) (Fin d) ℂ)))
    ?_ isCompact_univ
  · simpa only [Measure.restrict_univ] using h
  · refine continuous_pivotPowProd s ((hF.comp continuous_fst).matrix_mul
      (Rqc.continuous_coe.comp continuous_snd).star) fun p => ?_
    simp only [Matrix.det_mul]
    exact (hu p.1).mul (Rqc.isUnit_det_star_unitary p.2)

/-! ## The peeling step -/

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- **peeling**: `E_u T(N u B) = T(N) T(B)` with `T(G) = pivotTransform s (G†G)` -/
theorem pivotTransform_peel (hB : IsUnit B.det) (s : Fin d → ℝ) (N : Matrix (Fin d) (Fin d) ℂ)
    (hN : IsUnit N.det) :
    ∫ u : Rqc.UG d, pivotTransform s ((N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))) ∂Rqc.haarU =
      pivotTransform s (Nᴴ * N) * pivotTransform s (Bᴴ * B) := by
  have inner : ∀ V : Rqc.UG d,
      ∫ u : Rqc.UG d, pivotPowProd s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
        star (V : Matrix (Fin d) (Fin d) ℂ)) ∂Rqc.haarU =
      pivotPowProd s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) * pivotTransform s (Nᴴ * N) := by
    intro V
    obtain ⟨Q, R, hR, hQR⟩ := exists_QR_upper (B * star (V : Matrix (Fin d) (Fin d) ℂ))
    have hBV : IsUnit (B * star (V : Matrix (Fin d) (Fin d) ℂ)).det := by
      rw [Matrix.det_mul]; exact hB.mul (Rqc.isUnit_det_star_unitary V)
    have hRu : IsUnit R.det := by
      rw [hQR, Matrix.det_mul] at hBV
      exact isUnit_of_mul_isUnit_right hBV
    have h1 : ∀ u : Rqc.UG d, pivotPowProd s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
        star (V : Matrix (Fin d) (Fin d) ℂ)) =
        pivotPowProd s (N * ((u * Q : Rqc.UG d) : Matrix (Fin d) (Fin d) ℂ)) *
          ∏ i, (‖R i i‖ ^ 2) ^ s i := by
      intro u
      have : N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) * star (V : Matrix (Fin d) (Fin d) ℂ) =
          N * ((u * Q : Rqc.UG d) : Matrix (Fin d) (Fin d) ℂ) * R := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hQR, UnitaryGroup.mul_apply, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [this, pivotPowProd_mul_upper s _ R _ hR hRu]
      rw [Matrix.det_mul]
      exact hN.mul (Rqc.isUnit_det_unitary _)
    have h2 : pivotPowProd s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) = ∏ i, (‖R i i‖ ^ 2) ^ s i := by
      rw [hQR, pivotPowProd_mul_upper s _ R (Rqc.isUnit_det_unitary Q) hR hRu, pivotPowProd_unitary, one_mul]
    simp_rw [h1]
    rw [integral_mul_const,
      integral_mul_right_eq_self (fun u : Rqc.UG d => pivotPowProd s (N * (u : Matrix (Fin d) (Fin d) ℂ))) Q,
      integral_pivotPowProd_mul, h2, mul_comm]
  have hint : Integrable (Function.uncurry fun (u V : Rqc.UG d) =>
      pivotPowProd s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) * star (V : Matrix (Fin d) (Fin d) ℂ)))
      (Rqc.haarU.prod Rqc.haarU) := by
    refine Rqc.integrable_of_continuous _ (continuous_pivotPowProd s ?_ fun p => ?_)
    · exact (continuous_const.matrix_mul ((Rqc.continuous_coe.comp continuous_fst).matrix_mul
        continuous_const)).matrix_mul (Rqc.continuous_coe.comp continuous_snd).star
    · simp only [Matrix.det_mul]
      exact ((hN.mul ((Rqc.isUnit_det_unitary p.1).mul hB))).mul (Rqc.isUnit_det_star_unitary p.2)
  calc ∫ u : Rqc.UG d, pivotTransform s ((N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B))) ∂Rqc.haarU
      = ∫ u : Rqc.UG d, ∫ V : Rqc.UG d, pivotPowProd s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
          star (V : Matrix (Fin d) (Fin d) ℂ)) ∂Rqc.haarU ∂Rqc.haarU := by
        simp_rw [pivotTransform_eq]
    _ = ∫ V : Rqc.UG d, ∫ u : Rqc.UG d, pivotPowProd s (N * ((u : Matrix (Fin d) (Fin d) ℂ) * B) *
          star (V : Matrix (Fin d) (Fin d) ℂ)) ∂Rqc.haarU ∂Rqc.haarU :=
        integral_integral_swap hint
    _ = ∫ V : Rqc.UG d, pivotPowProd s (B * star (V : Matrix (Fin d) (Fin d) ℂ)) *
          pivotTransform s (Nᴴ * N) ∂Rqc.haarU := by
        simp_rw [inner]
    _ = _ := by rw [integral_mul_const, ← pivotTransform_eq, mul_comm]

end pivots

namespace HC

variable {k : ℕ}

/-! ## The Schur complement of the `(0,0)` entry -/

/-- Schur complement of the `(0,0)` entry: `N = M_{rest,rest} − M_{rest,0} M_{0,rest} / M₀₀`. -/
def schurC (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0

/-! ## Splitting `Fin (k+1)` off at `0` -/

/-- the equivalence splitting the index `0` off `Fin (k+1)`. -/
def splitZero (k : ℕ) : Fin (k + 1) ≃ Fin 1 ⊕ Fin k where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv s := by
    rcases s with a | b
    · simp [Subsingleton.elim a (0 : Fin 1)]
    · simp

@[simp] theorem splitZero_zero : splitZero k 0 = Sum.inl 0 := rfl

@[simp] theorem splitZero_succ (i : Fin k) : splitZero k i.succ = Sum.inr i := rfl

@[simp] theorem splitZero_symm_inl (a : Fin 1) : (splitZero k).symm (Sum.inl a) = 0 := rfl

@[simp] theorem splitZero_symm_inr (b : Fin k) : (splitZero k).symm (Sum.inr b) = b.succ := rfl

/-! ## Block form -/

section Blocks
variable (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

/-- the top-left `1 × 1` corner, as a block -/
def blockA : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => M 0 0

/-- the top-right `1 × k` row, as a block -/
def blockB : Matrix (Fin 1) (Fin k) ℂ := fun _ j => M 0 j.succ

/-- the bottom-right `k × k` corner, as a block -/
def blockD : Matrix (Fin k) (Fin k) ℂ := fun i j => M i.succ j.succ

theorem submatrix_splitZero_symm (hM : M.IsHermitian) :
    M.submatrix (splitZero k).symm (splitZero k).symm =
      Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M) := by
  ext (i | i) (j | j)
  · simp [blockA]
  · simp [blockB]
  · simp only [Matrix.submatrix_apply, splitZero_symm_inr, splitZero_symm_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, blockB]
    exact (hM.apply i.succ 0).symm
  · simp [blockD]

/-- the (scalar) inverse of the top-left `1 × 1` corner, as a block -/
def blockAinv : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (M 0 0)⁻¹

theorem blockA_det : (blockA M).det = M 0 0 := Matrix.det_fin_one _

theorem blockA_inv (h00 : M 0 0 ≠ 0) : (blockA M)⁻¹ = blockAinv M := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos (Subsingleton.elim i j)]
  show (M 0 0)⁻¹ * M 0 0 = 1
  exact inv_mul_cancel₀ h00

/-- the algebraic content of the Schur complement: `D − Bᴴ A⁻¹ B = schurC M`. -/
theorem schurC_eq_block (hM : M.IsHermitian) (h00 : M 0 0 ≠ 0) :
    blockD M - (blockB M)ᴴ * (blockA M)⁻¹ * blockB M = schurC M := by
  rw [blockA_inv M h00]
  ext i j
  have hBHA : (blockB M)ᴴ i 0 * blockAinv M 0 0 = star (M 0 i.succ) * (M 0 0)⁻¹ := by
    simp [blockB, blockAinv, Matrix.conjTranspose_apply]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, hBHA, blockD, blockB,
    schurC, Matrix.of_apply]
  rw [hM.apply i.succ 0]
  ring

def blockA_invertible (h00 : M 0 0 ≠ 0) : Invertible (blockA M) :=
  invertibleOfIsUnitDet _ (by rw [blockA_det]; exact h00.isUnit)

end Blocks

/-! ## `det (schurC M)` and `PosDef (schurC M)` (S2) -/

theorem posDef_diag_ne_zero {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) :
    M 0 0 ≠ 0 := hM.diag_pos.ne'

/-- **S2**: the determinant multiplies through the Schur complement. -/
theorem det_eq_mul_schurC {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) :
    M.det = M 0 0 * (schurC M).det := by
  have h00 := posDef_diag_ne_zero hM
  letI := blockA_invertible M h00
  have hdet : (M.submatrix (splitZero k).symm (splitZero k).symm).det = M.det :=
    Matrix.det_submatrix_equiv_self (splitZero k).symm M
  rw [submatrix_splitZero_symm M hM.1] at hdet
  rw [← hdet, det_fromBlocks₁₁, invOf_eq_nonsing_inv, schurC_eq_block M hM.1 h00, blockA_det]

/-- **S2**: the Schur complement of a positive definite matrix is positive definite. -/
theorem posDef_schurC {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) :
    (schurC M).PosDef := by
  have h00 := posDef_diag_ne_zero hM
  letI := blockA_invertible M h00
  have hA : (blockA M).IsHermitian := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simpa [blockA] using hM.1.apply (0 : Fin (k + 1)) 0
  have hMsub : (M.submatrix (splitZero k).symm (splitZero k).symm).PosDef :=
    hM.submatrix (splitZero k).symm.injective
  rw [submatrix_splitZero_symm M hM.1] at hMsub
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [← schurC_eq_block M hM.1 h00]
    exact (Matrix.IsHermitian.fromBlocks₁₁ (blockB M) (blockD M) hA).mp hMsub.1
  · intro y hy
    set x : Fin 1 → ℂ := -(((blockA M)⁻¹ * blockB M) *ᵥ y) with hxdef
    have hxy : (x ⊕ᵥ y : Fin 1 ⊕ Fin k → ℂ) ≠ 0 := by
      intro h
      exact hy (funext fun i => by simpa using congrFun h (Sum.inr i))
    have hpos := hMsub.dotProduct_mulVec_pos hxy
    rw [dotProduct_mulVec, schur_complement_eq₁₁ (blockB M) (blockD M) x y hA] at hpos
    have hzero : x + ((blockA M)⁻¹ * blockB M) *ᵥ y = 0 := by rw [hxdef]; ring
    rw [hzero] at hpos
    simp only [star_zero, Matrix.zero_vecMul, zero_dotProduct, zero_add] at hpos
    rw [← dotProduct_mulVec, schurC_eq_block M hM.1 h00] at hpos
    exact hpos

/-! ## Telescoping leading minors -/

theorem pivots_zero (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Rqc.pivots M (0 : Fin (k + 1)) = (M 0 0).re :=
  schurPivot_zero (Nat.succ_pos k) M

theorem topLeft_schurC (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (k' : ℕ) (hk' : k' ≤ k) :
    Rqc.topLeft k' hk' (schurC M) =
      schurC (Rqc.topLeft (k' + 1) (Nat.succ_le_succ hk') M) := by
  have hc : ∀ i : Fin k', Fin.castLE (Nat.succ_le_succ hk') i.succ = (Fin.castLE hk' i).succ :=
    fun i => Fin.ext rfl
  have h0 : Fin.castLE (Nat.succ_le_succ hk') (0 : Fin (k' + 1)) = (0 : Fin (k + 1)) := Fin.ext rfl
  ext i j
  simp only [Rqc.topLeft, schurC, Matrix.of_apply, hc, h0]

theorem leadingMinor_succ_eq {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) (k' : ℕ)
    (hk' : k' ≤ k) :
    Rqc.leadingMinor (k' + 1) (Nat.succ_le_succ hk') M = (M 0 0).re * Rqc.leadingMinor k' hk' (schurC M) := by
  have hgsDelta1 : Rqc.leadingMinor 1 (Nat.succ_le_succ (Nat.zero_le k)) M = (M 0 0).re := by
    simp [Rqc.leadingMinor, Rqc.topLeft, Matrix.det_fin_one]
  have hM00 : ((M 0 0).re : ℂ) = M 0 0 := by
    have h3 := (Rqc.leadingMinor_spec hM 1 (Nat.succ_le_succ (Nat.zero_le k))).1
    rw [hgsDelta1] at h3
    simpa [Rqc.topLeft, Matrix.det_fin_one] using h3
  set N := Rqc.topLeft (k' + 1) (Nat.succ_le_succ hk') M with hNdef
  have hNpd : N.PosDef := hM.submatrix (Fin.castLE_injective _)
  have hN00 : N 0 0 = M 0 0 := by simp [hNdef, Rqc.topLeft]
  have hNschur : schurC N = Rqc.topLeft k' hk' (schurC M) := (topLeft_schurC M k' hk').symm
  have hNdet : N.det = M 0 0 * (Rqc.topLeft k' hk' (schurC M)).det := by
    rw [det_eq_mul_schurC hNpd, hN00, hNschur]
  have h1 : ((Rqc.leadingMinor (k' + 1) (Nat.succ_le_succ hk') M : ℝ) : ℂ) = N.det :=
    (Rqc.leadingMinor_spec hM (k' + 1) (Nat.succ_le_succ hk')).1
  have h2 : ((Rqc.leadingMinor k' hk' (schurC M) : ℝ) : ℂ) =
      (Rqc.topLeft k' hk' (schurC M)).det :=
    (Rqc.leadingMinor_spec (posDef_schurC hM) k' hk').1
  have hcast : ((Rqc.leadingMinor (k' + 1) (Nat.succ_le_succ hk') M : ℝ) : ℂ)
      = (((M 0 0).re * Rqc.leadingMinor k' hk' (schurC M) : ℝ) : ℂ) := by
    rw [h1, hNdet, ← h2, Complex.ofReal_mul, hM00]
  exact_mod_cast hcast

/-- **S2**: pivots telescope through the Schur complement. -/
theorem pivots_succ {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) (j : Fin k) :
    Rqc.pivots M j.succ = Rqc.pivots (schurC M) j := by
  have hSchur := posDef_schurC hM
  have h00 : (M 0 0).re ≠ 0 := (Complex.pos_iff.mp hM.diag_pos).1.ne'
  have hnum := leadingMinor_succ_eq hM (j.val + 1) j.isLt
  have hden := leadingMinor_succ_eq hM j.val j.isLt.le
  rw [Rqc.pivots_eq hM, Rqc.pivots_eq hSchur]
  have e1 : ((j.succ : Fin (k + 1)) : ℕ) + 1 = j.val + 1 + 1 := by simp
  have e2 : ((j.succ : Fin (k + 1)) : ℕ) = j.val + 1 := by simp
  simp only [e1, e2]
  rw [hnum, hden, mul_div_mul_left _ _ h00]

/-- **S2**: the inverse of the Schur complement is the corresponding block of `M⁻¹`. -/
theorem schurC_inv {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) :
    (schurC M)⁻¹ = M⁻¹.submatrix Fin.succ Fin.succ := by
  have h00 := posDef_diag_ne_zero hM
  letI := blockA_invertible M h00
  have hblocks : (M.submatrix (splitZero k).symm (splitZero k).symm) =
      Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M) :=
    submatrix_splitZero_symm M hM.1
  have hMsub : (Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M)).PosDef := by
    rw [← hblocks]; exact hM.submatrix (splitZero k).symm.injective
  letI : Invertible (Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M)) :=
    hMsub.isUnit.invertible
  have hSchurEq : blockD M - (blockB M)ᴴ * ⅟(blockA M) * blockB M = schurC M := by
    rw [invOf_eq_nonsing_inv]; exact schurC_eq_block M hM.1 h00
  letI : Invertible (blockD M - (blockB M)ᴴ * ⅟(blockA M) * blockB M) :=
    Invertible.copy (posDef_schurC hM).isUnit.invertible _ hSchurEq
  have hinv := invOf_fromBlocks₁₁_eq (blockA M) (blockB M) (blockB M)ᴴ (blockD M)
  simp only [invOf_eq_nonsing_inv] at hinv
  ext i j
  show (schurC M)⁻¹ i j = M⁻¹ i.succ j.succ
  rw [← splitZero_symm_inr i, ← splitZero_symm_inr j]
  show (schurC M)⁻¹ i j =
      (M⁻¹.submatrix (splitZero k).symm (splitZero k).symm) (Sum.inr i) (Sum.inr j)
  rw [← inv_submatrix_equiv M (splitZero k).symm (splitZero k).symm, hblocks, hinv]
  simp only [Matrix.fromBlocks_apply₂₂]
  rw [schurC_eq_block M hM.1 h00]

/-! ## The block-diagonal unitary `diag(1, U′)` -/

/-- the block-diagonal unitary `diag(1, U′)` -/
def embedU (U' : Rqc.UG k) : Rqc.UG (k + 1) :=
  ⟨(Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (U' : Matrix (Fin k) (Fin k) ℂ)).submatrix
      (splitZero k) (splitZero k), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU' : (U' : Matrix (Fin k) (Fin k) ℂ) * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U'.2
    simp [hU']⟩

theorem cj_embedU_eq (U' : Rqc.UG k) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hM : M.IsHermitian) :
    Rqc.cj (embedU U') M =
      (Matrix.fromBlocks (blockA M) (blockB M * star (U' : Matrix (Fin k) (Fin k) ℂ))
          ((U' : Matrix (Fin k) (Fin k) ℂ) * (blockB M)ᴴ)
          ((U' : Matrix (Fin k) (Fin k) ℂ) * blockD M * star (U' : Matrix (Fin k) (Fin k) ℂ))
        ).submatrix (splitZero k) (splitZero k) := by
  have hA : (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (U' : Matrix (Fin k) (Fin k) ℂ)).submatrix (splitZero k) (splitZero k) := rfl
  have hM' : M = (Matrix.fromBlocks (blockA M) (blockB M) (blockB M)ᴴ (blockD M)).submatrix
      (splitZero k) (splitZero k) := by
    rw [← submatrix_splitZero_symm M hM, Matrix.submatrix_submatrix]
    have hcomp : (splitZero k).symm ∘ (splitZero k) = id :=
      funext fun x => (splitZero k).symm_apply_apply x
    rw [hcomp, Matrix.submatrix_id_id]
  have hstar : star (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        (star (U' : Matrix (Fin k) (Fin k) ℂ))).submatrix (splitZero k) (splitZero k) := by
    rw [hA, Matrix.star_eq_conjTranspose, conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
    simp [← Matrix.star_eq_conjTranspose]
  show (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) * M *
      star (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) = _
  rw [hstar, hA]
  conv_lhs => rw [hM']
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- conjugation by `embedU U′` fixes the `(0,0)` entry. -/
theorem cj_embedU_zero_zero (U' : Rqc.UG k) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) : Rqc.cj (embedU U') M 0 0 = M 0 0 := by
  rw [cj_embedU_eq U' M hM]
  simp [Matrix.submatrix_apply, blockA]

/-- conjugation by `embedU U′` conjugates the Schur complement by `U′`. -/
theorem schurC_cj_embedU {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef)
    (U' : Rqc.UG k) :
    schurC (Rqc.cj (embedU U') M) = Rqc.cj U' (schurC M) := by
  have h00 := posDef_diag_ne_zero hM
  have hcj00 : Rqc.cj (embedU U') M 0 0 = M 0 0 := cj_embedU_zero_zero U' hM.1
  have hcjHerm : (Rqc.cj (embedU U') M).IsHermitian :=
    (Rqc.cj_posDef hM (embedU U')).1
  have hblockA : blockA (Rqc.cj (embedU U') M) = blockA M := by
    ext i j; simp [blockA, hcj00]
  have hblockB : blockB (Rqc.cj (embedU U') M) =
      blockB M * star (U' : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j
    have hij : i = 0 := Subsingleton.elim i 0
    subst hij
    rw [cj_embedU_eq U' M hM.1]
    simp [blockB, Matrix.submatrix_apply]
  have hblockD : blockD (Rqc.cj (embedU U') M) =
      (U' : Matrix (Fin k) (Fin k) ℂ) * blockD M * star (U' : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j
    rw [cj_embedU_eq U' M hM.1]
    simp [blockD, Matrix.submatrix_apply]
  rw [← schurC_eq_block _ hcjHerm (hcj00 ▸ h00), hblockA, hblockB, hblockD]
  rw [← schurC_eq_block M hM.1 h00]
  have hBH : (blockB M * star (U' : Matrix (Fin k) (Fin k) ℂ))ᴴ =
      (U' : Matrix (Fin k) (Fin k) ℂ) * (blockB M)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    congr 1
    rw [← Matrix.star_eq_conjTranspose, star_star]
  rw [hBH]
  unfold Rqc.cj
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end HC

end Rqc
