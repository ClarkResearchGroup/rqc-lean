import RqcLean.Channel.EffectDistance
import RqcLean.Channel.Index
import RqcLean.Haar.GroupTwirl
import RqcLean.Matrix.Functions.PowersStormer
import RqcLean.Matrix.Positive.Factorization
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Closeness of two positive matrices in overlap

`OvlClose X Y η`: there are matrices `A`, `B` with `A Aᴴ = X`, `B Bᴴ = Y` and `‖A − B‖² ≤ 2 η` in the Hilbert–Schmidt norm.
For two states this says that suitable purifications have overlap at least `1 − η`. The definition uses the matrix `Z = A Bᴴ`
in place of `A` and `B`, so that a completely positive map can be applied to it.

An effect distance `η` gives overlap error `η` (Powers–Størmer). The converse loses a square root. So a chain of
estimates that ends in a bound for purified vectors should be carried out in this form.

## Main results

* `ovlClose_iff_exists_amp`: the form with `A` and `B`;
* `OvlClose.of_effClose`: from the effect distance, without loss;
* `OvlClose.trans`: `√η` satisfies the triangle inequality;
* `OvlClose.conj`: compression by a contraction;
* `OvlClose.groupTwirl`: the twirl over a unitary representation of a compact group.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

/-! ## The Hilbert–Schmidt norm of rectangular matrices -/

section Amplitudes

variable {m ι : Type*} [Fintype m] [Fintype ι]

theorem re_trace_mul_conjTranspose_comm (A B : Matrix m ι ℂ) : (B * Aᴴ).trace.re = (A * Bᴴ).trace.re := by
  have e : B * Aᴴ = (A * Bᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem re_trace_mul_conjTranspose_self_nonneg (A : Matrix m ι ℂ) : 0 ≤ (A * Aᴴ).trace.re :=
  (Complex.nonneg_iff.1 (posSemidef_self_mul_conjTranspose A).trace_nonneg).1

/-- `‖A + B‖² = ‖A‖² + ‖B‖² + 2 re tr(A Bᴴ)`. -/
theorem re_trace_add_mul_conjTranspose_add (A B : Matrix m ι ℂ) :
    ((A + B) * (A + B)ᴴ).trace.re = (A * Aᴴ).trace.re + (B * Bᴴ).trace.re + 2 * (A * Bᴴ).trace.re := by
  have h := re_trace_mul_conjTranspose_comm A B
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add]
  simp only [Complex.add_re]
  rw [h]
  ring

/-- `‖A - B‖² = ‖A‖² + ‖B‖² - 2 re tr(A Bᴴ)`. -/
theorem re_trace_sub_mul_conjTranspose_sub (A B : Matrix m ι ℂ) :
    ((A - B) * (A - B)ᴴ).trace.re = (A * Aᴴ).trace.re + (B * Bᴴ).trace.re - 2 * (A * Bᴴ).trace.re := by
  have h := re_trace_mul_conjTranspose_comm A B
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub]
  simp only [Complex.sub_re]
  rw [h]
  ring

/-- **Cauchy–Schwarz** for rectangular matrices. -/
theorem sq_re_trace_mul_conjTranspose_le (P Q : Matrix m ι ℂ) :
    (P * Qᴴ).trace.re ^ 2 ≤ (P * Pᴴ).trace.re * (Q * Qᴴ).trace.re := by
  have h := discrim_le_zero (a := (P * Pᴴ).trace.re) (b := 2 * (P * Qᴴ).trace.re) (c := (Q * Qᴴ).trace.re) fun t => by
    have h0 := re_trace_mul_conjTranspose_self_nonneg ((t : ℂ) • P + Q)
    have h1 : (((t : ℂ) • P) * ((t : ℂ) • P)ᴴ).trace.re = t * (t * (P * Pᴴ).trace.re) := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have h2 : (((t : ℂ) • P) * Qᴴ).trace.re = t * (P * Qᴴ).trace.re := by
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [re_trace_add_mul_conjTranspose_add, h1, h2] at h0
    have e : (P * Pᴴ).trace.re * (t * t) + 2 * (P * Qᴴ).trace.re * t + (Q * Qᴴ).trace.re =
        t * (t * (P * Pᴴ).trace.re) + (Q * Qᴴ).trace.re + 2 * (t * (P * Qᴴ).trace.re) := by ring
    rw [e]
    exact h0
  unfold discrim at h
  linarith only [h]

/-- The triangle inequality, for squared norms bounded by `2 a²` and `2 b²`. -/
theorem re_trace_add_le {P Q : Matrix m ι ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : (P * Pᴴ).trace.re ≤ 2 * a ^ 2) (hQ : (Q * Qᴴ).trace.re ≤ 2 * b ^ 2) :
    ((P + Q) * (P + Q)ᴴ).trace.re ≤ 2 * (a + b) ^ 2 := by
  have hc := sq_re_trace_mul_conjTranspose_le P Q
  have hpq : (P * Pᴴ).trace.re * (Q * Qᴴ).trace.re ≤ (2 * a ^ 2) * (2 * b ^ 2) :=
    mul_le_mul hP hQ (re_trace_mul_conjTranspose_self_nonneg Q) (by positivity)
  have hab : 0 ≤ 2 * (a * b) := mul_nonneg zero_le_two (mul_nonneg ha hb)
  have hr : (P * Qᴴ).trace.re ≤ 2 * (a * b) := by
    refine (abs_le_of_sq_le_sq' ?_ hab).2
    calc (P * Qᴴ).trace.re ^ 2 ≤ (2 * a ^ 2) * (2 * b ^ 2) := hc.trans hpq
      _ = (2 * (a * b)) ^ 2 := by ring
  rw [re_trace_add_mul_conjTranspose_add]
  have e : 2 * (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 + 2 * (2 * (a * b)) := by ring
  rw [e]
  linarith only [hP, hQ, hr]

end Amplitudes

/-! ## Closeness in overlap -/

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- `X` and `Y` have purifications with overlap at least `(tr X + tr Y)/2 − η`. -/
def OvlClose (X Y : Matrix κ κ ℂ) (η : ℝ) : Prop :=
  ∃ Z : Matrix κ κ ℂ, (fromBlocks X Z Zᴴ Y).PosSemidef ∧ (X.trace.re + Y.trace.re) / 2 - Z.trace.re ≤ η

/-- A positive semidefinite block matrix is the Gram matrix of two amplitude matrices. -/
theorem exists_amp_of_posSemidef_fromBlocks {X Z Z' Y : Matrix κ κ ℂ} (h : (fromBlocks X Z Z' Y).PosSemidef) :
    ∃ A B : Matrix κ (κ ⊕ κ) ℂ, A * Aᴴ = X ∧ B * Bᴴ = Y ∧ A * Bᴴ = Z := by
  obtain ⟨y, hy⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef h
  have hs : ∀ f g : κ → κ ⊕ κ,
      (yᴴ).submatrix f id * ((yᴴ).submatrix g id)ᴴ = (fromBlocks X Z Z' Y).submatrix f g := fun f g => by
    rw [hy]
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id_eq, star_star]
  have h11 : (fromBlocks X Z Z' Y).submatrix Sum.inl Sum.inl = X := by
    ext i j
    rfl
  have h22 : (fromBlocks X Z Z' Y).submatrix Sum.inr Sum.inr = Y := by
    ext i j
    rfl
  have h12 : (fromBlocks X Z Z' Y).submatrix Sum.inl Sum.inr = Z := by
    ext i j
    rfl
  exact ⟨(yᴴ).submatrix Sum.inl id, (yᴴ).submatrix Sum.inr id, (hs Sum.inl Sum.inl).trans h11,
    (hs Sum.inr Sum.inr).trans h22, (hs Sum.inl Sum.inr).trans h12⟩

omit [DecidableEq κ] in
/-- Amplitudes with any index type suffice. -/
theorem OvlClose.of_amp {ι : Type*} [Fintype ι] {A B : Matrix κ ι ℂ} {η : ℝ}
    (h : ((A - B) * (A - B)ᴴ).trace.re ≤ 2 * η) : OvlClose (A * Aᴴ) (B * Bᴴ) η := by
  have e : fromBlocks (A * Aᴴ) (A * Bᴴ) (A * Bᴴ)ᴴ (B * Bᴴ) = fromRows A B * (fromRows A B)ᴴ := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, conjTranspose_mul,
      conjTranspose_conjTranspose]
  refine ⟨A * Bᴴ, ?_, ?_⟩
  · rw [e]
    exact posSemidef_self_mul_conjTranspose _
  · rw [re_trace_sub_mul_conjTranspose_sub] at h
    linarith only [h]

/-- The form with amplitudes: `X = A Aᴴ`, `Y = B Bᴴ`, `‖A − B‖² ≤ 2 η`. -/
theorem ovlClose_iff_exists_amp {X Y : Matrix κ κ ℂ} {η : ℝ} :
    OvlClose X Y η ↔ ∃ A B : Matrix κ (κ ⊕ κ) ℂ, A * Aᴴ = X ∧ B * Bᴴ = Y ∧
      ((A - B) * (A - B)ᴴ).trace.re ≤ 2 * η := by
  constructor
  · rintro ⟨Z, hZ, hη⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := exists_amp_of_posSemidef_fromBlocks hZ
    refine ⟨A, B, hA, hB, ?_⟩
    rw [re_trace_sub_mul_conjTranspose_sub, hA, hB, hAB]
    linarith only [hη]
  · rintro ⟨A, B, hA, hB, h⟩
    rw [← hA, ← hB]
    exact OvlClose.of_amp h

theorem OvlClose.nonneg {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) : 0 ≤ η := by
  obtain ⟨A, B, -, -, h1⟩ := ovlClose_iff_exists_amp.1 h
  linarith only [h1, re_trace_mul_conjTranspose_self_nonneg (A - B)]

omit [DecidableEq κ] in
theorem OvlClose.mono {X Y : Matrix κ κ ℂ} {η η' : ℝ} (h : OvlClose X Y η) (hη : η ≤ η') : OvlClose X Y η' :=
  let ⟨Z, hZ, hZη⟩ := h
  ⟨Z, hZ, hZη.trans hη⟩

omit [DecidableEq κ] in
theorem OvlClose.symm {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) : OvlClose Y X η := by
  obtain ⟨Z, hZ, hη⟩ := h
  have e : fromBlocks Y Zᴴ Z X = (fromBlocks X Z Zᴴ Y).submatrix Sum.swap Sum.swap := by
    ext (i | i) (j | j) <;> rfl
  refine ⟨Zᴴ, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose, e]
    exact hZ.submatrix _
  · rw [trace_conjTranspose, Complex.star_def, Complex.conj_re]
    linarith only [hη]

/-- **From the effect distance, without loss** (Powers–Størmer). -/
theorem OvlClose.of_effClose {X Y : Matrix κ κ ℂ} {η : ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : EffClose X Y η) : OvlClose X Y η := by
  have hS₁ := Rqc.msqrt_posSemidef hX
  have hS₂ := Rqc.msqrt_posSemidef hY
  have e₁ := Rqc.msqrt_mul_msqrt_of_posSemidef hX
  have e₂ := Rqc.msqrt_mul_msqrt_of_posSemidef hY
  have hPS := Rqc.trace_sq_sub_le_of_effect hS₁ hS₂ (δ := η) fun M hM hM1 => by
    rw [e₁, e₂, Matrix.mul_sub, trace_sub, Complex.sub_re]
    exact h M hM hM1
  have key : OvlClose (Rqc.msqrt X * (Rqc.msqrt X)ᴴ) (Rqc.msqrt Y * (Rqc.msqrt Y)ᴴ) η := OvlClose.of_amp (by
    rw [conjTranspose_sub, Rqc.msqrt_conjTranspose, Rqc.msqrt_conjTranspose]
    exact hPS)
  rw [Rqc.msqrt_conjTranspose, Rqc.msqrt_conjTranspose, e₁, e₂] at key
  exact key

/-- **The triangle inequality** for `√η`. -/
theorem OvlClose.trans {X Y W : Matrix κ κ ℂ} {η η' : ℝ} (h : OvlClose X Y η) (h' : OvlClose Y W η') :
    OvlClose X W ((√η + √η') ^ 2) := by
  obtain ⟨A, B, hA, hB, h1⟩ := ovlClose_iff_exists_amp.1 h
  obtain ⟨C, D, hC, hD, h2⟩ := ovlClose_iff_exists_amp.1 h'
  -- `C = B Tᴴ` for a contraction, which `S` completes to an isometry
  obtain ⟨T, hT, hT1⟩ := Rqc.exists_contraction_mul_eq (A := Cᴴ) (B := Bᴴ) (by
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, hC, hB])
  obtain ⟨S, hS⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hT1
  have hBT : B * Tᴴ = C := by
    have h3 := congrArg Matrix.conjTranspose hT
    rw [conjTranspose_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] at h3
    exact h3.symm
  have hBS : B * Sᴴ = 0 := by
    have h3 : (B * Sᴴ) * (B * Sᴴ)ᴴ = 0 := by
      calc (B * Sᴴ) * (B * Sᴴ)ᴴ = B * (Sᴴ * S) * Bᴴ := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = B * Bᴴ - (B * Tᴴ) * (T * Bᴴ) := by
            rw [← hS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hBT, ← hT, hB, hC, sub_self]
    exact self_mul_conjTranspose_eq_zero.1 h3
  have hV : ∀ M : Matrix κ (κ ⊕ κ) ℂ,
      fromCols (M * Tᴴ) (M * Sᴴ) * (fromCols (M * Tᴴ) (M * Sᴴ))ᴴ = M * Mᴴ := fun M => by
    have e : fromCols (M * Tᴴ) (M * Sᴴ) * (fromCols (M * Tᴴ) (M * Sᴴ))ᴴ = M * (Tᴴ * T + Sᴴ * S) * Mᴴ := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [e, ← hS, add_sub_cancel, Matrix.mul_one]
  have h0 : ∀ M : Matrix κ (κ ⊕ κ) ℂ,
      fromCols M (0 : Matrix κ (κ ⊕ κ) ℂ) * (fromCols M (0 : Matrix κ (κ ⊕ κ) ℂ))ᴴ = M * Mᴴ := fun M => by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  have hdiff : fromCols (A * Tᴴ) (A * Sᴴ) - fromCols D (0 : Matrix κ (κ ⊕ κ) ℂ) =
      fromCols ((A - B) * Tᴴ) ((A - B) * Sᴴ) + fromCols (C - D) (0 : Matrix κ (κ ⊕ κ) ℂ) := by
    have e1 : (A - B) * Tᴴ = A * Tᴴ - C := by rw [Matrix.sub_mul, hBT]
    have e2 : (A - B) * Sᴴ = A * Sᴴ := by rw [Matrix.sub_mul, hBS, sub_zero]
    rw [e1, e2]
    ext i (j | j)
    · simp only [Matrix.sub_apply, Matrix.add_apply, fromCols_apply_inl]
      ring
    · simp only [Matrix.sub_apply, Matrix.add_apply, fromCols_apply_inr, Matrix.zero_apply]
      ring
  have hP : (fromCols ((A - B) * Tᴴ) ((A - B) * Sᴴ) *
      (fromCols ((A - B) * Tᴴ) ((A - B) * Sᴴ))ᴴ).trace.re ≤ 2 * √η ^ 2 := by
    rw [hV, Real.sq_sqrt h.nonneg]
    exact h1
  have hQ : (fromCols (C - D) (0 : Matrix κ (κ ⊕ κ) ℂ) *
      (fromCols (C - D) (0 : Matrix κ (κ ⊕ κ) ℂ))ᴴ).trace.re ≤ 2 * √η' ^ 2 := by
    rw [h0, Real.sq_sqrt h'.nonneg]
    exact h2
  have key : OvlClose (fromCols (A * Tᴴ) (A * Sᴴ) * (fromCols (A * Tᴴ) (A * Sᴴ))ᴴ)
      (fromCols D (0 : Matrix κ (κ ⊕ κ) ℂ) * (fromCols D (0 : Matrix κ (κ ⊕ κ) ℂ))ᴴ) ((√η + √η') ^ 2) :=
    OvlClose.of_amp (by
      rw [hdiff]
      exact re_trace_add_le (Real.sqrt_nonneg η) (Real.sqrt_nonneg η') hP hQ)
  rw [hV, h0, hA, hD] at key
  exact key

omit [DecidableEq κ'] in
/-- Compression by a contraction does not increase the overlap error. -/
theorem OvlClose.conj {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) {V : Matrix κ' κ ℂ}
    (hV : (1 - Vᴴ * V).PosSemidef) : OvlClose (V * X * Vᴴ) (V * Y * Vᴴ) η := by
  obtain ⟨A, B, hA, hB, h1⟩ := ovlClose_iff_exists_amp.1 h
  have e : ∀ M : Matrix κ (κ ⊕ κ) ℂ, (V * M) * (V * M)ᴴ = V * (M * Mᴴ) * Vᴴ := fun M => by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have key : OvlClose ((V * A) * (V * A)ᴴ) ((V * B) * (V * B)ᴴ) η := OvlClose.of_amp (by
    have h2 := Rqc.re_trace_mul_nonneg hV (posSemidef_self_mul_conjTranspose (A - B))
    have e2 : (Vᴴ * V * ((A - B) * (A - B)ᴴ)).trace = (V * ((A - B) * (A - B)ᴴ) * Vᴴ).trace := by
      rw [Matrix.mul_assoc Vᴴ V, trace_mul_comm Vᴴ]
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, e2] at h2
    rw [← Matrix.mul_sub, e]
    linarith only [h1, h2])
  rw [e, e, hA, hB] at key
  exact key

/-- The twirl over a unitary representation does not increase the overlap error. -/
theorem OvlClose.groupTwirl {X Y : Matrix κ κ ℂ} {η : ℝ} (h : OvlClose X Y η) {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (π : G →ₜ* Matrix.unitaryGroup κ ℂ) :
    OvlClose (Rqc.groupTwirl μ π X) (Rqc.groupTwirl μ π Y) η := by
  obtain ⟨Z, hZ, hη⟩ := h
  refine ⟨Rqc.groupTwirl μ π Z, ?_, ?_⟩
  · have e : fromBlocks (Rqc.groupTwirl μ π X) (Rqc.groupTwirl μ π Z) (Rqc.groupTwirl μ π Zᴴ) (Rqc.groupTwirl μ π Y) =
        Rqc.mint μ fun g => fromBlocks ((π g : Matrix κ κ ℂ) * X * (π g : Matrix κ κ ℂ)ᴴ)
          ((π g : Matrix κ κ ℂ) * Z * (π g : Matrix κ κ ℂ)ᴴ) ((π g : Matrix κ κ ℂ) * Zᴴ * (π g : Matrix κ κ ℂ)ᴴ)
          ((π g : Matrix κ κ ℂ) * Y * (π g : Matrix κ κ ℂ)ᴴ) := by
      simp only [Rqc.groupTwirl_apply]
      ext (i | i) (j | j) <;> rfl
    rw [Rqc.conjTranspose_groupTwirl, e]
    refine Rqc.posSemidef_mint (Continuous.matrix_fromBlocks (Rqc.continuous_conj_rep π X)
      (Rqc.continuous_conj_rep π Z) (Rqc.continuous_conj_rep π Zᴴ) (Rqc.continuous_conj_rep π Y)) fun g => ?_
    have h1 := hZ.mul_mul_conjTranspose_same
      (fromBlocks (π g : Matrix κ κ ℂ) (0 : Matrix κ κ ℂ) (0 : Matrix κ κ ℂ) (π g : Matrix κ κ ℂ))
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at h1
    simpa only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using h1
  · rw [Rqc.trace_groupTwirl, Rqc.trace_groupTwirl, Rqc.trace_groupTwirl]
    exact hη

end StrongKDesign

end
