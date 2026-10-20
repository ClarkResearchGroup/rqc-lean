import ExactEntropy.Walk.GramSchmidt
import ExactEntropy.Spectral.Psi
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import RqcLean.Probability.Integrable

/-!
# HC stages S2+S3: Schur-complement peeling

`hc_plan.md`, stages S2 ("Schur complement: pivots, inverse block, `π₁ = det M / det N`") and
S3 ("Haar peeling `ψ_α = E[π₁^{s₁} ψ^{(d−1)}(N)]`").

For `M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ`, `schurC M` is the Schur complement of the `(0,0)` entry,
a `k × k` matrix. Main results:

* `posDef_schurC`, `pivots_succ`, `pivots_zero`, `det_eq_mul_schurC`, `schurC_inv` (S2);
* `embedU`, `schurC_cj_embedU`, `cj_embedU_zero_zero` (the block-diagonal unitary `diag(1, U′)`);
* `psi_peel` (S3): `ψ_α(X) = E_V[ π₀(VXV†)^{α₀−δ₀} · ψ_{α∘succ}(schurC(VXV†)) ]`.
-/

open Matrix MeasureTheory CChannel
open scoped ComplexOrder

noncomputable section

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
    Walk.pivots M (0 : Fin (k + 1)) = (M 0 0).re := by
  show CChannel.schurPivot 0 (Nat.succ_pos k) M = (M 0 0).re
  simp [CChannel.schurPivot]

theorem topLeft_schurC (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (k' : ℕ) (hk' : k' ≤ k) :
    CChannel.topLeft k' hk' (schurC M) =
      schurC (CChannel.topLeft (k' + 1) (Nat.succ_le_succ hk') M) := by
  have hc : ∀ i : Fin k', Fin.castLE (Nat.succ_le_succ hk') i.succ = (Fin.castLE hk' i).succ :=
    fun i => Fin.ext rfl
  have h0 : Fin.castLE (Nat.succ_le_succ hk') (0 : Fin (k' + 1)) = (0 : Fin (k + 1)) := Fin.ext rfl
  ext i j
  simp only [CChannel.topLeft, schurC, Matrix.of_apply, hc, h0]

theorem gsDelta_succ_eq {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) (k' : ℕ)
    (hk' : k' ≤ k) :
    Walk.gsDelta (k' + 1) (Nat.succ_le_succ hk') M = (M 0 0).re * Walk.gsDelta k' hk' (schurC M) := by
  have hgsDelta1 : Walk.gsDelta 1 (Nat.succ_le_succ (Nat.zero_le k)) M = (M 0 0).re := by
    simp [Walk.gsDelta, CChannel.topLeft, Matrix.det_fin_one]
  have hM00 : ((M 0 0).re : ℂ) = M 0 0 := by
    have h3 := (Walk.gs_det_topLeft_pos hM 1 (Nat.succ_le_succ (Nat.zero_le k))).1
    rw [hgsDelta1] at h3
    simpa [CChannel.topLeft, Matrix.det_fin_one] using h3
  set N := CChannel.topLeft (k' + 1) (Nat.succ_le_succ hk') M with hNdef
  have hNpd : N.PosDef := hM.submatrix (Fin.castLE_injective _)
  have hN00 : N 0 0 = M 0 0 := by simp [hNdef, CChannel.topLeft]
  have hNschur : schurC N = CChannel.topLeft k' hk' (schurC M) := (topLeft_schurC M k' hk').symm
  have hNdet : N.det = M 0 0 * (CChannel.topLeft k' hk' (schurC M)).det := by
    rw [det_eq_mul_schurC hNpd, hN00, hNschur]
  have h1 : ((Walk.gsDelta (k' + 1) (Nat.succ_le_succ hk') M : ℝ) : ℂ) = N.det :=
    (Walk.gs_det_topLeft_pos hM (k' + 1) (Nat.succ_le_succ hk')).1
  have h2 : ((Walk.gsDelta k' hk' (schurC M) : ℝ) : ℂ) =
      (CChannel.topLeft k' hk' (schurC M)).det :=
    (Walk.gs_det_topLeft_pos (posDef_schurC hM) k' hk').1
  have hcast : ((Walk.gsDelta (k' + 1) (Nat.succ_le_succ hk') M : ℝ) : ℂ)
      = (((M 0 0).re * Walk.gsDelta k' hk' (schurC M) : ℝ) : ℂ) := by
    rw [h1, hNdet, ← h2, Complex.ofReal_mul, hM00]
  exact_mod_cast hcast

/-- **S2**: pivots telescope through the Schur complement. -/
theorem pivots_succ {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef) (j : Fin k) :
    Walk.pivots M j.succ = Walk.pivots (schurC M) j := by
  have hSchur := posDef_schurC hM
  have h00 : (M 0 0).re ≠ 0 := (Complex.pos_iff.mp hM.diag_pos).1.ne'
  have hnum := gsDelta_succ_eq hM (j.val + 1) j.isLt
  have hden := gsDelta_succ_eq hM j.val j.isLt.le
  rw [Walk.pivots_eq hM, Walk.pivots_eq hSchur]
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
def embedU (U' : HaarTwirl.UG k) : HaarTwirl.UG (k + 1) :=
  ⟨(Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (U' : Matrix (Fin k) (Fin k) ℂ)).submatrix
      (splitZero k) (splitZero k), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hU' : (U' : Matrix (Fin k) (Fin k) ℂ) * (U' : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U'.2
    simp [hU']⟩

theorem cj_embedU_eq (U' : HaarTwirl.UG k) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hM : M.IsHermitian) :
    HaarTwirl.cj (embedU U') M =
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
theorem cj_embedU_zero_zero (U' : HaarTwirl.UG k) {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hM : M.IsHermitian) : HaarTwirl.cj (embedU U') M 0 0 = M 0 0 := by
  rw [cj_embedU_eq U' M hM]
  simp [Matrix.submatrix_apply, blockA]

/-- conjugation by `embedU U′` conjugates the Schur complement by `U′`. -/
theorem schurC_cj_embedU {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hM : M.PosDef)
    (U' : HaarTwirl.UG k) :
    schurC (HaarTwirl.cj (embedU U') M) = HaarTwirl.cj U' (schurC M) := by
  have h00 := posDef_diag_ne_zero hM
  have hcj00 : HaarTwirl.cj (embedU U') M 0 0 = M 0 0 := cj_embedU_zero_zero U' hM.1
  have hcjHerm : (HaarTwirl.cj (embedU U') M).IsHermitian :=
    (Spectral.psi_cj_posDef hM (embedU U')).1
  have hblockA : blockA (HaarTwirl.cj (embedU U') M) = blockA M := by
    ext i j; simp [blockA, hcj00]
  have hblockB : blockB (HaarTwirl.cj (embedU U') M) =
      blockB M * star (U' : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j
    have hij : i = 0 := Subsingleton.elim i 0
    subst hij
    rw [cj_embedU_eq U' M hM.1]
    simp [blockB, Matrix.submatrix_apply]
  have hblockD : blockD (HaarTwirl.cj (embedU U') M) =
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
  unfold HaarTwirl.cj
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ## S3: Haar peeling -/

/-- the staircase is compatible with the successor embedding. -/
theorem staircase_succ (j : Fin k) :
    Spherical.staircase (k + 1) j.succ = Spherical.staircase k j := by
  unfold Spherical.staircase
  simp only [Fin.val_succ]
  push_cast
  ring

/-- `embedU` is continuous, as a map into matrices. -/
theorem continuous_embedU_coe :
    Continuous fun U' : HaarTwirl.UG k => (embedU U' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
  (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
    HaarTwirl.continuous_coe).matrix_submatrix _ _

/-- `embedU` is continuous. -/
theorem continuous_embedU : Continuous (embedU : HaarTwirl.UG k → HaarTwirl.UG (k + 1)) :=
  continuous_embedU_coe.subtype_mk (fun U' => (embedU U').2)

/-- **S3**: peeling the first pivot off `ψ_α` by Haar invariance. -/
theorem psi_peel {k : ℕ} (α : Fin (k + 1) → ℝ) {X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hX : X.PosDef) :
    Spectral.psi α X = ∫ V, (Walk.pivots (HaarTwirl.cj V X) 0) ^ (α 0 - Spherical.staircase (k + 1) 0)
        * Spectral.psi (fun j => α j.succ) (schurC (HaarTwirl.cj V X)) ∂HaarTwirl.haarU := by
  set s : Fin (k + 1) → ℝ := fun i => α i - Spherical.staircase (k + 1) i with hsdef
  set K : HaarTwirl.UG (k + 1) → ℝ :=
    fun V => ∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ s i with hKdef
  -- `K` agrees with `psiInt`, hence is continuous and integrable
  have hKeq : ∀ V, K V = Spectral.psiInt s (X, V) := by
    intro V
    show (∏ i, Walk.pivots (HaarTwirl.cj V X) i ^ s i) = Spectral.psiInt s (X, V)
    unfold Spectral.psiInt Spectral.psiDelta
    exact Finset.prod_congr rfl fun i _ => by rw [Walk.pivots_eq (Spectral.psi_cj_posDef hX V)]
  have hKcont : Continuous K := by
    have hKfun : K = fun V => Spectral.psiInt s (X, V) := funext hKeq
    rw [hKfun]
    exact Spectral.psiInt_continuous_V s (Spectral.psiGood_of_posDef hX)
  have hKint : Integrable K HaarTwirl.haarU := Rqc.integrable_of_continuous _ hKcont
  -- the pointwise peeling identity
  have hpt : ∀ (U' : HaarTwirl.UG k) (V : HaarTwirl.UG (k + 1)),
      K (embedU U' * V) =
        (Walk.pivots (HaarTwirl.cj V X) 0) ^ s 0 *
          ∏ j : Fin k, Walk.pivots (HaarTwirl.cj U' (schurC (HaarTwirl.cj V X))) j ^ s j.succ := by
    intro U' V
    have hcocycle : HaarTwirl.cj (embedU U' * V) X = HaarTwirl.cj (embedU U') (HaarTwirl.cj V X) :=
      (Spectral.psi_cj_cj (embedU U') V X).symm
    have hVXpd : (HaarTwirl.cj V X).PosDef := Spectral.psi_cj_posDef hX V
    have hMpd : (HaarTwirl.cj (embedU U') (HaarTwirl.cj V X)).PosDef :=
      Spectral.psi_cj_posDef hVXpd (embedU U')
    have h0 : Walk.pivots (HaarTwirl.cj (embedU U') (HaarTwirl.cj V X)) 0 =
        Walk.pivots (HaarTwirl.cj V X) 0 := by
      rw [pivots_zero, pivots_zero, cj_embedU_zero_zero U' hVXpd.1]
    have hS : schurC (HaarTwirl.cj (embedU U') (HaarTwirl.cj V X)) =
        HaarTwirl.cj U' (schurC (HaarTwirl.cj V X)) := schurC_cj_embedU hVXpd U'
    show (∏ i : Fin (k + 1), Walk.pivots (HaarTwirl.cj (embedU U' * V) X) i ^ s i) = _
    rw [hcocycle, Fin.prod_univ_succ, h0]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pivots_succ hMpd, hS]
  -- integrating out `U'` produces `ψ` of the Schur complement
  have hU'int : ∀ V : HaarTwirl.UG (k + 1),
      ∫ U', K (embedU U' * V) ∂HaarTwirl.haarU =
        (Walk.pivots (HaarTwirl.cj V X) 0) ^ s 0 *
          Spectral.psi (fun j => α j.succ) (schurC (HaarTwirl.cj V X)) := by
    intro V
    have hpt' : ∀ U', K (embedU U' * V) =
        (Walk.pivots (HaarTwirl.cj V X) 0) ^ s 0 *
          ∏ j : Fin k, Walk.pivots (HaarTwirl.cj U' (schurC (HaarTwirl.cj V X))) j ^
            ((fun j => α j.succ) j - Spherical.staircase k j) := by
      intro U'
      rw [hpt U' V]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      show s j.succ = α j.succ - Spherical.staircase k j
      rw [hsdef]
      exact staircase_succ j ▸ rfl
    simp_rw [hpt']
    rw [integral_const_mul, ← Spectral.psi_def]
  -- Fubini + left-invariance to integrate out `V` on the other side
  have hjoint_cont : Continuous fun p : HaarTwirl.UG (k + 1) × HaarTwirl.UG k =>
      K (embedU p.2 * p.1) :=
    hKcont.comp ((continuous_embedU.comp continuous_snd).mul continuous_fst)
  have hjoint_int : Integrable
      (Function.uncurry fun (V : HaarTwirl.UG (k + 1)) (U' : HaarTwirl.UG k) =>
        K (embedU U' * V)) (HaarTwirl.haarU.prod HaarTwirl.haarU) :=
    Rqc.integrable_of_continuous _ hjoint_cont
  have hstep : ∫ V, K V ∂HaarTwirl.haarU =
      ∫ V, ∫ U', K (embedU U' * V) ∂HaarTwirl.haarU ∂HaarTwirl.haarU := by
    rw [integral_integral_swap hjoint_int]
    have hinv : ∀ U' : HaarTwirl.UG k,
        ∫ V, K (embedU U' * V) ∂HaarTwirl.haarU = ∫ V, K V ∂HaarTwirl.haarU :=
      fun U' => integral_mul_left_eq_self K (embedU U')
    simp_rw [hinv]
    simp
  have hpsi_eq : Spectral.psi α X = ∫ V, K V ∂HaarTwirl.haarU := by
    rw [Spectral.psi_def]
  calc Spectral.psi α X
      = ∫ V, K V ∂HaarTwirl.haarU := hpsi_eq
    _ = ∫ V, ∫ U', K (embedU U' * V) ∂HaarTwirl.haarU ∂HaarTwirl.haarU := hstep
    _ = ∫ V, (Walk.pivots (HaarTwirl.cj V X) 0) ^ (α 0 - Spherical.staircase (k + 1) 0) *
          Spectral.psi (fun j => α j.succ) (schurC (HaarTwirl.cj V X)) ∂HaarTwirl.haarU := by
        congr 1
        funext V
        exact hU'int V

end HC

#print axioms HC.det_eq_mul_schurC
#print axioms HC.posDef_schurC
#print axioms HC.pivots_succ
#print axioms HC.schurC_inv
#print axioms HC.schurC_cj_embedU
#print axioms HC.continuous_embedU
#print axioms HC.psi_peel
