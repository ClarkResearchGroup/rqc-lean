import RqcLean.Haar.NegativeMoment
import RqcLean.Haar.Weingarten.LieAction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# The Casimir operator of a prefix, conjugated by a gate across its end

Let the unitary group of `ℂ^α ⊗ ℂ^δ₁ ⊗ ℂ^δ₂` act on `H` (`LieAction (α × (δ₁ × δ₂)) H`). Think of `α` as the first
`i - 1` sites of a chain and of `δ₁`, `δ₂` as the sites `i` and `i + 1`. Write `V'`, `V_i` and `V` for the Casimir
operators of `α`, `α × δ₁` and of everything, each divided by the dimension of its region, and let `g` be a unitary on
`δ₁ × δ₂`. The operators `V'` and `V` commute with `R(1 ⊗ g)`, but `V_i` does not.

* **`LieAction.conj_V_site`**: `R(1 ⊗ g) V_i R(1 ⊗ g)* = |δ₁|⁻² V' + |δ₂|² v Q(g)` for `v > 0`, where
  `Q(g) = ∑_a quadQ c (g E_a g†) (g E_a g†)`, `c = |α| |δ₁| |δ₂| v`, and `E_a = |δ₂|^(-1/2) e_a ⊗ 1` for an orthonormal
  basis `e_a` of the traceless Hermitian matrices on `δ₁` (`LieAction.siteQ`, `siteEmb`). The dimensions of the two
  sites may differ. For qubits the identity reads `V'/4 + 4 v Q(g)`, and `E_a` is `halfPauli a`
  (`LieAction.conj_V_qubit`).
* `LieAction.siteQ_nonneg`, **`LieAction.siteQ_le`**: `0 ≤ Q(g) ≤ c⁻¹ (C - |δ₁ × δ₂|⁻¹ C_α)`, with `C` and `C_α` the
  Casimir operators of everything and of `α`. On a joint eigenvector, `V' ψ = v' ψ` and `V ψ = v ψ`, the upper bound is
  the number `s₀ = 1 - v' / (|δ₁ × δ₂|² v)`, and `0 ≤ s₀ ≤ 1`: `LieAction.re_inner_siteQ_le`,
  `LieAction.norm_siteQ_apply_le`, `LieAction.eigenvalue_le_card_sq_mul`.
* `LieAction.casOn_le`, **`LieAction.V_le`**, `LieAction.V_nestEquiv_le`: the Casimir operator of a tensor factor `κ` of
  `κ × σ`, divided by its dimension, is at most `|σ|²` times that of `κ × σ`; the constant is `4` if `σ` is one qubit.
* `exists_isTracelessBasis`: there is an orthonormal basis of the traceless matrices that consists of Hermitian
  matrices.
* **`LieAction.siteQ_eq_sum_siteP`**: `Q(g) = ∑_{s, t} P_st(g) quadQ c T_s T_t` for every such basis `T` of the matrices
  on `δ₁ × δ₂`. The real matrix `P(g)` (`siteP`) is positive semidefinite and does not depend on the representation.
* `LieAction.posSemidef_quadGram`, `LieAction.trace_quadGram`: the matrix `⟨φ, quadQ c T_s T_t φ⟩` is real, positive
  semidefinite, and has trace `s₀ ‖φ‖²` on a joint eigenvector.
* **`exists_sum_siteP_mul_eq`**, `exists_sum_siteP_mul_eq_gateXi`: for a real positive semidefinite matrix `Σ` of trace
  one, `∑_{s, t} P_st(g) Σ_st` is a convex combination `∑_i p_i ξ_{ω_i}(g)` of the functions `gateXi` of Hermitian
  traceless matrices `ω_i` with `tr ω_i² = 1`, and `p`, `ω` do not depend on `g`.

This is Lemma 27 of Li (arXiv 2612.28380), for sites of any dimension.
-/

open Matrix
open scoped Kronecker InnerProductSpace ComplexOrder

namespace Rqc.Weingarten

/-! ## Orthonormal Hermitian traceless matrices -/

section Bases

variable {υ W δ : Type*} [Fintype υ] [DecidableEq υ] [Fintype W] [DecidableEq W] [Fintype δ] [DecidableEq δ]

/-- A family of Hermitian traceless matrices that is orthonormal for the Hilbert–Schmidt inner product. -/
structure IsTracelessFamily (T : υ → Matrix δ δ ℂ) : Prop where
  isHermitian : ∀ s, (T s).IsHermitian
  trace_eq_zero : ∀ s, (T s).trace = 0
  trace_mul : ∀ s t, (T s * T t).trace = if s = t then 1 else 0

/-- An orthonormal basis of the traceless matrices that consists of Hermitian matrices: an orthonormal family of
`|δ|² - 1` Hermitian traceless matrices. -/
structure IsTracelessBasis (T : υ → Matrix δ δ ℂ) : Prop extends IsTracelessFamily T where
  card_add_one : Fintype.card υ + 1 = Fintype.card δ * Fintype.card δ

omit [Fintype υ] [DecidableEq δ] in
theorem IsTracelessFamily.conjTranspose_mul_trace {T : υ → Matrix δ δ ℂ} (hT : IsTracelessFamily T) (s t : υ) :
    ((T s)ᴴ * T t).trace = if s = t then 1 else 0 := by
  rw [(hT.isHermitian s).eq, hT.trace_mul]

omit [Fintype υ] in
/-- conjugation by a unitary matrix preserves orthonormal families of Hermitian traceless matrices -/
theorem IsTracelessFamily.conj {T : υ → Matrix δ δ ℂ} (hT : IsTracelessFamily T) (g : Matrix.unitaryGroup δ ℂ) :
    IsTracelessFamily fun s => (g : Matrix δ δ ℂ) * T s * (g : Matrix δ δ ℂ)ᴴ where
  isHermitian s := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hT.isHermitian s).eq, Matrix.mul_assoc]
  trace_eq_zero s := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup g.2, Matrix.one_mul,
      hT.trace_eq_zero]
  trace_mul s t := by
    have h : (g : Matrix δ δ ℂ) * T s * (g : Matrix δ δ ℂ)ᴴ * ((g : Matrix δ δ ℂ) * T t * (g : Matrix δ δ ℂ)ᴴ) =
        (g : Matrix δ δ ℂ) * (T s * T t) * (g : Matrix δ δ ℂ)ᴴ := by
      calc _ = (g : Matrix δ δ ℂ) * T s * ((g : Matrix δ δ ℂ)ᴴ * (g : Matrix δ δ ℂ)) * T t *
            (g : Matrix δ δ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [conjTranspose_mul_self_of_mem_unitaryGroup g.2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_self_of_mem_unitaryGroup g.2, Matrix.one_mul,
      hT.trace_mul]

omit [DecidableEq δ] in
/-- the trace of a product of two Hermitian matrices is real -/
theorem site_ofReal_re_trace_mul {A B : Matrix δ δ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- **Expansion of a traceless matrix** in an orthonormal basis of the traceless matrices. -/
theorem IsTracelessBasis.eq_sum [Nonempty δ] {T : υ → Matrix δ δ ℂ} (hT : IsTracelessBasis T) {M : Matrix δ δ ℂ}
    (hM : M.trace = 0) : M = ∑ s, (T s * M).trace • T s := by
  have hd : (0 : ℝ) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  set z : ℂ := (((√(Fintype.card δ : ℝ))⁻¹ : ℝ) : ℂ) with hz
  have hzz : z * z = (((Fintype.card δ : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hz, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]
  have hzs : star z = z := by rw [hz, Complex.star_def, Complex.conj_ofReal]
  let T' : Option υ → Matrix δ δ ℂ := fun s => s.elim (z • 1) T
  have h1 : ∀ s t, ((T' s)ᴴ * T' t).trace = if s = t then 1 else 0 := by
    rintro (_ | s) (_ | t)
    · simp only [T', Option.elim_none, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, hzs, smul_eq_mul, ite_true]
      rw [← mul_assoc, hzz, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
    · simp [T', hT.trace_eq_zero]
    · simp [T', hT.trace_eq_zero, Matrix.trace_conjTranspose]
    · simpa [T'] using hT.conjTranspose_mul_trace s t
  have h2 := sum_mul_star_of_orthonormal T' h1 (by rw [Fintype.card_option, hT.card_add_one])
  have h3 : M = ∑ s, ((T' s)ᴴ * M).trace • T' s := by
    ext i j
    calc M i j = ∑ p : δ × δ, (if (i, j) = p then 1 else 0) * M p.1 p.2 := by simp
      _ = ∑ p : δ × δ, ∑ s, T' s i j * star (T' s p.1 p.2) * M p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← h2 (i, j) p, Finset.sum_mul]
      _ = ∑ s, ((T' s)ᴴ * M).trace * T' s i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [trace_mul_eq_sum_prod, ← (Equiv.prodComm δ δ).sum_comp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.conjTranspose_apply]
          ring
      _ = _ := by simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_option] at h3
  have h4 : ((T' none)ᴴ * M).trace = 0 := by
    simp [T', Matrix.conjTranspose_smul, Matrix.trace_smul, hM]
  rw [h4, zero_smul, zero_add] at h3
  refine h3.trans (Finset.sum_congr rfl fun s _ => ?_)
  simp only [T', Option.elim_some, (hT.isHermitian s).eq]

/-- **There is an orthonormal basis of the traceless matrices that consists of Hermitian matrices.** It is the image of
an orthonormal basis of the real traceless matrices under the isometry `A ↦ ((1 + i) A + (1 - i) Aᵀ) / 2`. -/
theorem exists_isTracelessBasis (δ : Type*) [Fintype δ] [DecidableEq δ] [Nonempty δ] :
    ∃ T : Fin (Fintype.card δ * Fintype.card δ - 1) → Matrix δ δ ℂ, IsTracelessBasis T := by
  have hd : 0 < Fintype.card δ * Fintype.card δ := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let w : EuclideanSpace ℝ (δ × δ) := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
  have hw : w ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty δ›
    have h1 := congrArg (fun x : EuclideanSpace ℝ (δ × δ) => x (i, i)) h
    simp [w] at h1
  have hf : Module.finrank ℝ (ℝ ∙ w)ᗮ = Fintype.card δ * Fintype.card δ - 1 := by
    have h1 := (ℝ ∙ w).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw, finrank_euclideanSpace, Fintype.card_prod] at h1
    omega
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ w)ᗮ).reindex (finCongr hf)
  let A : Fin (Fintype.card δ * Fintype.card δ - 1) → δ → δ → ℝ := fun s i j => (b s : EuclideanSpace ℝ (δ × δ)) (i, j)
  have hA0 : ∀ s, ∑ i, A s i i = 0 := by
    intro s
    have h1 : ⟪w, (b s : EuclideanSpace ℝ (δ × δ))⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b s).2
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h1
    simpa [w, A] using h1
  have hA1 : ∀ s t, ∑ i, ∑ j, A s i j * A t i j = if s = t then 1 else 0 := by
    intro s t
    have h1 : ⟪(b s : EuclideanSpace ℝ (δ × δ)), (b t : EuclideanSpace ℝ (δ × δ))⟫_ℝ = if s = t then 1 else 0 := by
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.mp b.orthonormal s t
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [A, mul_comm]
  refine ⟨fun s => Matrix.of fun i j => (1 + Complex.I) / 2 * (A s i j : ℂ) + (1 - Complex.I) / 2 * (A s j i : ℂ),
    ⟨fun s => ?_, fun s => ?_, fun s t => ?_⟩, by rw [Fintype.card_fin]; omega⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_add, map_mul, map_div₀, map_sub,
      map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  · have h1 : ∀ i, (1 + Complex.I) / 2 * (A s i i : ℂ) + (1 - Complex.I) / 2 * (A s i i : ℂ) = (A s i i : ℂ) := by
      intro i
      ring
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, h1]
    exact_mod_cast hA0 s
  · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : ∀ i j, ((1 + Complex.I) / 2 * (A s i j : ℂ) + (1 - Complex.I) / 2 * (A s j i : ℂ)) *
        ((1 + Complex.I) / 2 * (A t j i : ℂ) + (1 - Complex.I) / 2 * (A t i j : ℂ)) =
        Complex.I / 2 * ((A s i j : ℂ) * (A t j i : ℂ)) - Complex.I / 2 * ((A s j i : ℂ) * (A t i j : ℂ)) +
          (1 / 2 * ((A s i j : ℂ) * (A t i j : ℂ)) + 1 / 2 * ((A s j i : ℂ) * (A t j i : ℂ))) := by
      intro i j
      linear_combination ((A s i j : ℂ) * (A t j i : ℂ) / 4 + (A s j i : ℂ) * (A t i j : ℂ) / 4 -
        (A s i j : ℂ) * (A t i j : ℂ) / 4 - (A s j i : ℂ) * (A t j i : ℂ) / 4) * hI
    have h2 : ∑ i, ∑ j, (A s j i : ℂ) * (A t i j : ℂ) = ∑ i, ∑ j, (A s i j : ℂ) * (A t j i : ℂ) := Finset.sum_comm
    have h3 : ∑ i, ∑ j, (A s j i : ℂ) * (A t j i : ℂ) = ∑ i, ∑ j, (A s i j : ℂ) * (A t i j : ℂ) := Finset.sum_comm
    have h4 : ∑ i, ∑ j, (A s i j : ℂ) * (A t i j : ℂ) = if s = t then 1 else 0 := by
      have h := congrArg (fun x : ℝ => (x : ℂ)) (hA1 s t)
      split_ifs at h ⊢ <;> exact_mod_cast h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, h1, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2, h3, h4]
    ring

end Bases

/-! ## Matrices on the first of two sites -/

section SiteEmb

variable {υ δ₁ δ₂ : Type*} [Fintype υ] [DecidableEq υ] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]

variable (δ₂) in
/-- The matrix `|δ₂|^(-1/2) h ⊗ 1` on two sites. It has the same Hilbert–Schmidt norm as `h`. -/
noncomputable def siteEmb (h : Matrix δ₁ δ₁ ℂ) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ :=
  (((√(Fintype.card δ₂ : ℝ))⁻¹ : ℝ) : ℂ) • (h ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ))

omit [Fintype υ] [DecidableEq δ₁] in
theorem IsTracelessFamily.siteEmb [Nonempty δ₂] {e : υ → Matrix δ₁ δ₁ ℂ} (he : IsTracelessFamily e) :
    IsTracelessFamily fun s => siteEmb δ₂ (e s) where
  isHermitian s := by
    rw [Matrix.IsHermitian, Weingarten.siteEmb, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (he.isHermitian s).eq, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  trace_eq_zero s := by
    rw [Weingarten.siteEmb, Matrix.trace_smul, Matrix.trace_kronecker, he.trace_eq_zero, zero_mul, smul_zero]
  trace_mul s t := by
    have hd : (0 : ℝ) < Fintype.card δ₂ := by exact_mod_cast Fintype.card_pos
    rw [Weingarten.siteEmb, Weingarten.siteEmb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_smul, Matrix.trace_kronecker, he.trace_mul, Matrix.one_mul, Matrix.trace_one, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hd.le, smul_eq_mul, mul_left_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hd.ne', Complex.ofReal_one, mul_one]

/-- The Pauli matrices divided by `√2` are an orthonormal basis of the traceless matrices of one qubit. -/
theorem isTracelessBasis_pauliMat :
    IsTracelessBasis fun a : Fin 3 => (((√2)⁻¹ : ℝ) : ℂ) • pauliMat a where
  isHermitian a := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliMat]
  trace_eq_zero a := by
    rw [Matrix.trace_smul]
    fin_cases a <;> simp [pauliMat, Matrix.trace_fin_two]
  trace_mul a b := by
    have h : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, Matrix.trace_smul]
    fin_cases a <;> fin_cases b <;> simp [pauliMat, Matrix.trace_fin_two] <;> norm_num
  card_add_one := by simp

/-- `halfPauli a = (σ_a ⊗ 1)/2` is the normalised Pauli matrix on the first of two qubits. -/
theorem siteEmb_pauliMat (a : Fin 3) :
    siteEmb (Fin 2) ((((√2)⁻¹ : ℝ) : ℂ) • pauliMat a) = halfPauli a := by
  have h : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [siteEmb, halfPauli, Matrix.smul_kronecker, smul_smul, Fintype.card_fin, Nat.cast_ofNat, h]

/-- The matrices `halfPauli a` are Hermitian, traceless and orthonormal. -/
theorem isTracelessFamily_halfPauli : IsTracelessFamily halfPauli := by
  have h := isTracelessBasis_pauliMat.toIsTracelessFamily.siteEmb (δ₂ := Fin 2)
  simp only [siteEmb_pauliMat] at h
  exact h

end SiteEmb

/-! ## The coefficients of a rotated family in a basis -/

section Coefficients

variable {υ W δ : Type*} [Fintype υ] [DecidableEq υ] [Fintype W] [DecidableEq W] [Fintype δ] [DecidableEq δ]

/-- The coefficient `m_as(g) = re tr(T_s g E_a g†)` of `g E_a g†` at the basis element `T_s`. -/
noncomputable def siteCoef (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) (g : Matrix.unitaryGroup δ ℂ) (a : W)
    (s : υ) : ℝ :=
  (T s * (g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ).trace.re

/-- The real matrix `P_st(g) = ∑_a m_as(g) m_at(g)`. -/
noncomputable def siteP (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) (g : Matrix.unitaryGroup δ ℂ) :
    Matrix υ υ ℝ :=
  Matrix.of fun s t => ∑ a, siteCoef T E g a s * siteCoef T E g a t

variable {T : υ → Matrix δ δ ℂ} {E : W → Matrix δ δ ℂ} (g : Matrix.unitaryGroup δ ℂ)

omit [Fintype υ] [DecidableEq υ] [DecidableEq W] in
theorem siteP_apply (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) (s t : υ) :
    siteP T E g s t = ∑ a, siteCoef T E g a s * siteCoef T E g a t := rfl

omit [DecidableEq υ] [DecidableEq W] in
/-- `P(g)` is symmetric and positive semidefinite. -/
theorem posSemidef_siteP (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) : (siteP T E g).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.of fun a s => siteCoef T E g a s)
  have h1 : siteP T E g = (Matrix.of fun a s => siteCoef T E g a s)ᴴ * Matrix.of fun a s => siteCoef T E g a s := by
    ext s t
    simp [siteP_apply, Matrix.mul_apply]
  rwa [h1]

omit [Fintype υ] [DecidableEq υ] [Fintype W] [DecidableEq W] in
theorem continuous_siteCoef (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) (a : W) (s : υ) :
    Continuous fun g => siteCoef T E g a s :=
  Complex.continuous_re.comp ((((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
    continuous_const).matrix_mul continuous_subtype_val.matrix_conjTranspose).matrix_trace)

omit [Fintype υ] [DecidableEq υ] [DecidableEq W] in
theorem continuous_siteP (T : υ → Matrix δ δ ℂ) (E : W → Matrix δ δ ℂ) (s t : υ) :
    Continuous fun g => siteP T E g s t :=
  continuous_finsetSum _ fun a _ => (continuous_siteCoef T E a s).mul (continuous_siteCoef T E a t)

omit [Fintype υ] [Fintype W] in
theorem ofReal_siteCoef (hT : IsTracelessFamily T) (hE : IsTracelessFamily E) (a : W) (s : υ) :
    ((siteCoef T E g a s : ℝ) : ℂ) = (T s * ((g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ)).trace := by
  rw [← site_ofReal_re_trace_mul (hT.isHermitian s) ((hE.conj g).isHermitian a), siteCoef]
  simp only [Matrix.mul_assoc]

omit [Fintype W] in
/-- `g E_a g† = ∑_s m_as(g) T_s` -/
theorem conj_eq_sum_siteCoef [Nonempty δ] (hT : IsTracelessBasis T) (hE : IsTracelessFamily E) (a : W) :
    (g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ = ∑ s, ((siteCoef T E g a s : ℝ) : ℂ) • T s := by
  simp only [ofReal_siteCoef g hT.toIsTracelessFamily hE]
  exact hT.eq_sum ((hE.conj g).trace_eq_zero a)

omit [Fintype W] in
/-- The rows of the coefficients are orthonormal. -/
theorem sum_siteCoef_mul_siteCoef [Nonempty δ] (hT : IsTracelessBasis T) (hE : IsTracelessFamily E) (a b : W) :
    ∑ s, siteCoef T E g a s * siteCoef T E g b s = if a = b then 1 else 0 := by
  have h := (hE.conj g).trace_mul a b
  rw [conj_eq_sum_siteCoef g hT hE a, Finset.sum_mul, Matrix.trace_sum] at h
  simp only [Matrix.smul_mul, Matrix.trace_smul, ← ofReal_siteCoef g hT.toIsTracelessFamily hE, smul_eq_mul] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- The squares of the entries of `P(g)` sum to the size of the family `E` (three for a qubit): `P(g)` is an orthogonal
projection of that rank. -/
theorem sum_siteP_sq [Nonempty δ] (hT : IsTracelessBasis T) (hE : IsTracelessFamily E) :
    ∑ s, ∑ t, siteP T E g s t ^ 2 = Fintype.card W := by
  have h : ∀ s t, siteP T E g s t ^ 2 = ∑ a, ∑ b, (siteCoef T E g a s * siteCoef T E g b s) *
      (siteCoef T E g a t * siteCoef T E g b t) := by
    intro s t
    rw [siteP_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  calc _ = ∑ a, ∑ b, (∑ s, siteCoef T E g a s * siteCoef T E g b s) *
        ∑ t, siteCoef T E g a t * siteCoef T E g b t := by
        simp only [h, Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by simp [sum_siteCoef_mul_siteCoef g hT hE]

omit [DecidableEq W] in
/-- **Averages of `P(g)` with a real positive semidefinite matrix.** If `S` is real and positive semidefinite, then
`∑_{s, t} P_st(g) S_st = ∑_i p_i ∑_a (tr (ω_i g E_a g†))²` with `p_i ≥ 0`, `∑ p_i = tr S` and Hermitian traceless
matrices `ω_i` with `tr ω_i² = 1`; here `p` and `ω` do not depend on `g` or `E`. The `p_i` are the eigenvalues
of `S`. -/
theorem exists_sum_siteP_mul_eq (hT : IsTracelessFamily T) {S : Matrix υ υ ℝ} (hS : S.PosSemidef) :
    ∃ (p : υ → ℝ) (ω : υ → Matrix δ δ ℂ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = S.trace ∧ (∀ i, (ω i).IsHermitian) ∧
      (∀ i, (ω i).trace = 0) ∧ (∀ i, (ω i * ω i).trace = 1) ∧
      ∀ (E : W → Matrix δ δ ℂ) (g : Matrix.unitaryGroup δ ℂ), ∑ s, ∑ t, siteP T E g s t * S s t =
        ∑ i, p i * ∑ a, ((ω i * (g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ).trace.re) ^ 2 := by
  let U : Matrix υ υ ℝ := hS.1.eigenvectorUnitary
  let p : υ → ℝ := hS.1.eigenvalues
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
  have hU1 : ∀ i, ∑ s, U s i * U s i = 1 := by
    intro i
    have h := congrFun (congrFun hU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa [Matrix.star_apply] using h
  have hS1 : ∀ s t, S s t = ∑ i, p i * (U s i * U t i) := by
    intro s t
    have h := congrFun (congrFun hS.1.spectral_theorem s) t
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Matrix.mul_diagonal]
    simp only [Function.comp_apply, Matrix.star_apply, star_trivial, RCLike.ofReal_real_eq_id, id_eq, U, p]
    ring
  refine ⟨p, fun i => ∑ s, ((U s i : ℝ) : ℂ) • T s, fun i => hS.eigenvalues_nonneg i, ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun E g => ?_⟩
  · have h : S.trace = ∑ s, ∑ i, p i * (U s i * U s i) := Finset.sum_congr rfl fun s _ => hS1 s s
    rw [h, Finset.sum_comm]
    simp only [← Finset.mul_sum, hU1, mul_one]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.conjTranspose_smul, (hT.isHermitian s).eq, Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, hT.trace_eq_zero, smul_zero, Finset.sum_const_zero]
  · rw [Finset.sum_mul_sum, Matrix.trace_sum]
    simp only [Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hT.trace_mul, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact_mod_cast hU1 i
  · have h1 : ∀ i a, ((∑ s, ((U s i : ℝ) : ℂ) • T s) * (g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ).trace.re =
        ∑ s, U s i * siteCoef T E g a s := by
      intro i a
      simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
        Complex.re_ofReal_mul, siteCoef]
    have h2 : ∀ i, p i * ∑ a, (∑ s, U s i * siteCoef T E g a s) ^ 2 =
        ∑ s, ∑ t, siteP T E g s t * (p i * (U s i * U t i)) := by
      intro i
      simp only [sq, siteP_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring
    simp only [h1, h2]
    simp only [hS1, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- **Two qubits.** For a real positive semidefinite matrix `S` of trace one, `∑_{s, t} P_st(g) S_st` is a convex
combination `∑_i p_i ξ_{ω_i}(g)` in which `p` and `ω` do not depend on `g`. The conditions on `p` and `ω` are those of
`lintegral_convex_gateXi_rpow_neg_le`. -/
theorem exists_sum_siteP_mul_eq_gateXi {T : υ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hT : IsTracelessFamily T)
    {S : Matrix υ υ ℝ} (hS : S.PosSemidef) (hS1 : S.trace = 1) :
    ∃ (p : υ → ℝ) (ω : υ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, (ω i).IsHermitian) ∧ (∀ i, (ω i).trace = 0) ∧ (∀ i, (ω i * ω i).trace = 1) ∧
      ∀ g : UGι (Fin 2 × Fin 2), ∑ s, ∑ t, siteP T halfPauli g s t * S s t = ∑ i, p i * gateXi (ω i) g := by
  obtain ⟨p, ω, h1, h2, h3, h4, h5, h6⟩ := exists_sum_siteP_mul_eq (W := Fin 3) hT hS
  exact ⟨p, ω, h1, h2.trans hS1, h3, h4, h5, fun g => h6 halfPauli g⟩

end Coefficients

namespace LieAction

/-! ## Order and eigenvectors -/

section Order

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem site_smul_le_smul {a : ℝ} (ha : 0 ≤ a) {A B : H →L[ℂ] H} (h : A ≤ B) : (a : ℂ) • A ≤ (a : ℂ) • B :=
  smul_le_smul_of_nonneg_left h (by exact_mod_cast ha)

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem site_re_inner_le {A B : H →L[ℂ] H} (h : A ≤ B) (ψ : H) :
    (⟪ψ, A ψ⟫_ℂ).re ≤ (⟪ψ, B ψ⟫_ℂ).re := by
  have h1 := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right ψ
  rw [_root_.sub_apply, inner_sub_right, map_sub] at h1
  exact sub_nonneg.mp h1

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem site_re_inner_eigen {A : H →L[ℂ] H} {ψ : H} {a : ℝ} (h : A ψ = (a : ℂ) • ψ) :
    (⟪ψ, A ψ⟫_ℂ).re = a * ‖ψ‖ ^ 2 := by
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
  congr 1
  norm_cast

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- eigenvalues of two operators at a common eigenvector are ordered like the operators -/
theorem site_eigenvalue_le {A B : H →L[ℂ] H} (h : A ≤ B) {ψ : H} (hψ : ψ ≠ 0) {a b : ℝ} (ha : A ψ = (a : ℂ) • ψ)
    (hb : B ψ = (b : ℂ) • ψ) : a ≤ b := by
  have h1 := site_re_inner_le h ψ
  rw [site_re_inner_eigen ha, site_re_inner_eigen hb] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Order

/-! ## The Casimir operators of a tensor factor and of everything -/

section Compare

variable {ι κ σ H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- The Casimir operator of a tensor factor depends only on the embedding of its matrices. -/
theorem site_casOn_congr {σ' : Type*} [Fintype σ'] [DecidableEq σ'] (P : LieAction ι H) (e : ι ≃ κ × σ)
    (e' : ι ≃ κ × σ') (h : ∀ M : Matrix κ κ ℂ, embFst e M = embFst e' M) : P.casOn e = P.casOn e' := by
  simp only [casOn_eq_sum, h]

theorem casOn_refl_le [Nonempty σ] (P : LieAction (κ × σ) H) :
    P.casOn (Equiv.refl (κ × σ)) ≤ ((Fintype.card σ : ℝ) : ℂ) • P.cas := by
  have hd : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  obtain ⟨T, hT⟩ := exists_isTracelessBasis σ
  have h1 := P.sum_quadQ_traceless (c := 1) T hT.conjTranspose_mul_trace hT.trace_eq_zero hT.card_add_one
  have h2 : (0 : H →L[ℂ] H) ≤ ∑ s, P.quadQ 1 (T s) (T s) :=
    Finset.sum_nonneg fun s _ => P.quadQ_self_nonneg zero_le_one
  rw [h1, inv_one, Complex.ofReal_one, one_smul, sub_nonneg] at h2
  have h3 := site_smul_le_smul hd.le h2
  rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_smul] at h3

/-- **The Casimir operator of a tensor factor `κ` of `κ × σ` is at most `|σ|` times that of everything.** -/
theorem casOn_le [Nonempty σ] (P : LieAction ι H) (e : ι ≃ κ × σ) :
    P.casOn e ≤ ((Fintype.card σ : ℝ) : ℂ) • P.cas := by
  let e' : ι ≃ (κ × σ) × Unit := e.trans (Equiv.prodPUnit (κ × σ)).symm
  have h1 : (P.restrict e').cas = P.cas := P.casOn_eq_cas_of_unique e'
  have h2 : (P.restrict e').casOn (Equiv.refl (κ × σ)) = P.casOn e := by
    rw [casOn, restrict_restrict]
    refine P.site_casOn_congr _ e fun M => ?_
    ext i j
    simp [embFst_apply, nestEquiv, e', Matrix.one_apply, Prod.ext_iff]
  rw [← h1, ← h2]
  exact (P.restrict e').casOn_refl_le

/-- **Comparison of the normalised Casimir operators**: that of a tensor factor `κ` of `κ × σ` is at most `|σ|²` times
that of everything. -/
theorem V_le [Nonempty σ] (P : LieAction ι H) (e : ι ≃ κ × σ) :
    P.V e ≤ (((Fintype.card σ : ℝ) ^ 2 : ℝ) : ℂ) • (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • P.cas := by
  have hd : (Fintype.card σ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := site_smul_le_smul (a := (Fintype.card κ : ℝ)⁻¹) (by positivity) (P.casOn_le e)
  refine h.trans (le_of_eq ?_)
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, mul_inv]
  congr 2
  linear_combination (-(Fintype.card κ : ℝ)⁻¹ * (Fintype.card σ : ℝ)) * mul_inv_cancel₀ hd

/-- `V_le` for nested regions: `κ₁` inside `κ ≃ κ₁ × κ₂`. -/
theorem V_nestEquiv_le {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    (P : LieAction ι H) (e : ι ≃ κ × σ) (f : κ ≃ κ₁ × κ₂) :
    P.V (nestEquiv e f) ≤ (((Fintype.card κ₂ : ℝ) ^ 2 : ℝ) : ℂ) • P.V e := by
  have h := (P.restrict e).V_le f
  rwa [V, casOn, restrict_restrict] at h

end Compare

/-! ## Linearity of the quadratic operators -/

section Quad

variable {α δ H : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction (α × δ) H) (c : ℝ)

theorem site_quadQ_smul_right (h k : Matrix δ δ ℂ) (a : ℝ) : P.quadQ c h ((a : ℂ) • k) = (a : ℂ) • P.quadQ c h k := by
  rw [quadQ_comm, quadQ_smul_left, quadQ_comm]

theorem site_quadQ_sum_left {υ : Type*} [Fintype υ] (f : υ → Matrix δ δ ℂ) (k : Matrix δ δ ℂ) :
    P.quadQ c (∑ s, f s) k = ∑ s, P.quadQ c (f s) k :=
  map_sum (AddMonoidHom.mk' (fun h => P.quadQ c h k) fun h h' => P.quadQ_add_left c h k h') f Finset.univ

/-- `quadQ` of two real linear combinations -/
theorem site_quadQ_sum_smul_sum_smul {υ : Type*} [Fintype υ] (T : υ → Matrix δ δ ℂ) (x y : υ → ℝ) :
    P.quadQ c (∑ s, ((x s : ℝ) : ℂ) • T s) (∑ t, ((y t : ℝ) : ℂ) • T t) =
      ∑ s, ∑ t, ((x s * y t : ℝ) : ℂ) • P.quadQ c (T s) (T t) := by
  rw [site_quadQ_sum_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [quadQ_smul_left, quadQ_comm, site_quadQ_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [quadQ_smul_left, quadQ_comm, smul_smul, Complex.ofReal_mul]

/-- The operator `c⁻¹ (C - |δ|⁻¹ C_α)`, with `C` the Casimir operator of everything and `C_α` that of the first factor.
It is the sum of `quadQ c T_s T_s` over an orthonormal basis of the traceless matrices on `δ`. -/
noncomputable def quadTop : H →L[ℂ] H :=
  ((c⁻¹ : ℝ) : ℂ) • (P.cas - (((Fintype.card δ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn (Equiv.refl (α × δ)))

theorem sum_quadQ_eq_quadTop [Nonempty δ] {υ : Type*} [Fintype υ] [DecidableEq υ] {T : υ → Matrix δ δ ℂ}
    (hT : IsTracelessBasis T) : ∑ s, P.quadQ c (T s) (T s) = P.quadTop c :=
  P.sum_quadQ_traceless T hT.conjTranspose_mul_trace hT.trace_eq_zero hT.card_add_one

theorem quadTop_nonneg [Nonempty δ] {c : ℝ} (hc : 0 ≤ c) : 0 ≤ P.quadTop c := by
  obtain ⟨T, hT⟩ := exists_isTracelessBasis δ
  rw [← P.sum_quadQ_eq_quadTop c hT]
  exact Finset.sum_nonneg fun s _ => P.quadQ_self_nonneg hc

theorem site_commute_quadQ_quadTop (h k : Matrix δ δ ℂ) : Commute (P.quadQ c h k) (P.quadTop c) :=
  ((P.commute_quadQ_cas c h k).sub_right ((P.commute_quadQ_casOn_fst c h k).smul_right _)).smul_right _

variable {c} {v v' : ℝ} {ψ : H}

/-- `C_α ψ = |α| v' ψ` if `v'` is the eigenvalue of the normalised operator -/
theorem casOn_apply_of_V [Nonempty α] (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) :
    P.casOn (Equiv.refl (α × δ)) ψ = ((Fintype.card α * v' : ℝ) : ℂ) • ψ := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Complex.ofReal_mul, mul_smul, ← hψ', V, _root_.smul_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha,
    Complex.ofReal_one, one_smul]

/-- On a joint eigenvector, `quadTop` is the number `s₀ = 1 - v' / (|δ|² v)`. -/
theorem quadTop_apply [Nonempty α] [Nonempty δ] (hv : 0 < v) (hc : c = Fintype.card (α × δ) * v)
    (hψ : P.cas ψ = (c : ℂ) • ψ) (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) :
    P.quadTop c ψ = ((1 - v' / ((Fintype.card δ : ℝ) ^ 2 * v) : ℝ) : ℂ) • ψ := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  rw [quadTop, _root_.smul_apply, _root_.sub_apply, _root_.smul_apply, hψ, P.casOn_apply_of_V hψ', smul_smul,
    ← sub_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 2
  rw [hc, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- **The eigenvalues satisfy `v' ≤ |δ|² v`**; for two qubits `δ` this is `v' ≤ 16 v`. -/
theorem eigenvalue_le_card_sq_mul [Nonempty α] [Nonempty δ] (hψ0 : ψ ≠ 0)
    (hψ : P.cas ψ = ((Fintype.card (α × δ) * v : ℝ) : ℂ) • ψ)
    (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) : v' ≤ (Fintype.card δ : ℝ) ^ 2 * v := by
  have ha : (Fintype.card (α × δ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine site_eigenvalue_le (P.V_le (Equiv.refl (α × δ))) hψ0 hψ' ?_
  rw [_root_.smul_apply, _root_.smul_apply, hψ, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem eigenvalue_V_nonneg (hψ0 : ψ ≠ 0) (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) : 0 ≤ v' :=
  site_eigenvalue_le (P.V_nonneg _) hψ0 (a := 0) (by simp) hψ'

/-- `0 ≤ s₀ ≤ 1` for the eigenvalues at a joint eigenvector -/
theorem quadTop_eigenvalue_mem [Nonempty α] [Nonempty δ] (hv : 0 < v) (hψ0 : ψ ≠ 0)
    (hψ : P.cas ψ = ((Fintype.card (α × δ) * v : ℝ) : ℂ) • ψ)
    (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) :
    0 ≤ 1 - v' / ((Fintype.card δ : ℝ) ^ 2 * v) ∧ 1 - v' / ((Fintype.card δ : ℝ) ^ 2 * v) ≤ 1 := by
  have hd : (0 : ℝ) < Fintype.card δ := by exact_mod_cast Fintype.card_pos
  have h1 := P.eigenvalue_le_card_sq_mul hψ0 hψ hψ'
  have h2 := P.eigenvalue_V_nonneg hψ0 hψ'
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1), sub_le_self _ (by positivity)⟩

/-! ### The matrix of expectation values -/

variable {υ : Type*} [Fintype υ] [DecidableEq υ]

/-- The real matrix of expectation values `⟨φ, quadQ c T_s T_t φ⟩`. -/
noncomputable def quadGram (c : ℝ) (T : υ → Matrix δ δ ℂ) (φ : H) : Matrix υ υ ℝ :=
  Matrix.of fun s t => (⟪φ, P.quadQ c (T s) (T t) φ⟫_ℂ).re

omit [Fintype υ] [DecidableEq υ] in
theorem quadGram_apply (T : υ → Matrix δ δ ℂ) (φ : H) (s t : υ) :
    P.quadGram c T φ s t = (⟪φ, P.quadQ c (T s) (T t) φ⟫_ℂ).re := rfl

omit [DecidableEq υ] in
/-- The matrix of expectation values is positive semidefinite. -/
theorem posSemidef_quadGram (hc : 0 ≤ c) (T : υ → Matrix δ δ ℂ) (φ : H) : (P.quadGram c T φ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext s t
    rw [Matrix.conjTranspose_apply, star_trivial, quadGram_apply, quadGram_apply, quadQ_comm]
  · have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (P.quadQ_self_nonneg (h := ∑ s, ((x s : ℝ) : ℂ) • T s) hc)).re_inner_nonneg_right φ
    refine h.trans (le_of_eq ?_)
    rw [site_quadQ_sum_smul_sum_smul]
    simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right, dotProduct, Matrix.mulVec,
      star_trivial, Finset.mul_sum, quadGram_apply, RCLike.re_to_complex, Complex.re_sum, Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

theorem trace_quadGram_eq [Nonempty δ] {T : υ → Matrix δ δ ℂ} (hT : IsTracelessBasis T) (φ : H) :
    (P.quadGram c T φ).trace = (⟪φ, P.quadTop c φ⟫_ℂ).re := by
  rw [← P.sum_quadQ_eq_quadTop c hT]
  simp only [Matrix.trace, Matrix.diag_apply, quadGram_apply, _root_.sum_apply, inner_sum, Complex.re_sum]

/-- On a joint eigenvector the trace of the matrix of expectation values is `s₀ ‖φ‖²`. -/
theorem trace_quadGram [Nonempty α] [Nonempty δ] {T : υ → Matrix δ δ ℂ} (hT : IsTracelessBasis T) (hv : 0 < v)
    (hc : c = Fintype.card (α × δ) * v) (hψ : P.cas ψ = (c : ℂ) • ψ)
    (hψ' : P.V (Equiv.refl (α × δ)) ψ = (v' : ℂ) • ψ) :
    (P.quadGram c T ψ).trace = (1 - v' / ((Fintype.card δ : ℝ) ^ 2 * v)) * ‖ψ‖ ^ 2 := by
  rw [P.trace_quadGram_eq hT, site_re_inner_eigen (P.quadTop_apply hv hc hψ hψ')]

/-! ### The operator `Q(g)` -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `Q(g) = ∑_a quadQ c (g E_a g†) (g E_a g†)` -/
noncomputable def siteQ (c : ℝ) (E : W → Matrix δ δ ℂ) (g : Matrix.unitaryGroup δ ℂ) : H →L[ℂ] H :=
  ∑ a, P.quadQ c ((g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ) ((g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ)

variable (E : W → Matrix δ δ ℂ) (g : Matrix.unitaryGroup δ ℂ)

omit [DecidableEq W] in
/-- `Q(g) = R(1 ⊗ g) Q(1) R(1 ⊗ g)*` -/
theorem siteQ_eq_conj : P.siteQ c E g = (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) *
    (∑ a, P.quadQ c (E a) (E a)) * star (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) := by
  rw [siteQ, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => (P.conj_quadQ c (E a) (E a) g).symm

omit [DecidableEq W] in
/-- **`Q(g)` is positive.** -/
theorem siteQ_nonneg (hc : 0 ≤ c) : 0 ≤ P.siteQ c E g :=
  Finset.sum_nonneg fun _ _ => P.quadQ_self_nonneg hc

omit [DecidableEq W] in
theorem isSelfAdjoint_siteQ : IsSelfAdjoint (P.siteQ c E g) :=
  isSelfAdjoint_sum _ fun _ _ => P.isSelfAdjoint_quadQ _ _ _

omit [DecidableEq W] in
/-- `Q(g)` commutes with the Casimir operator of everything. -/
theorem commute_siteQ_cas : Commute (P.siteQ c E g) P.cas :=
  Commute.sum_left _ _ _ fun _ _ => P.commute_quadQ_cas _ _ _

omit [DecidableEq W] in
/-- `Q(g)` commutes with the Casimir operator of the first factor. -/
theorem commute_siteQ_casOn : Commute (P.siteQ c E g) (P.casOn (Equiv.refl (α × δ))) :=
  Commute.sum_left _ _ _ fun _ _ => P.commute_quadQ_casOn_fst _ _ _

omit [DecidableEq W] in
theorem commute_siteQ_quadTop : Commute (P.siteQ c E g) (P.quadTop c) :=
  Commute.sum_left _ _ _ fun _ _ => P.site_commute_quadQ_quadTop _ _ _

/-- The gate `R(1 ⊗ g)` commutes with the normalised Casimir operator of the first factor. -/
theorem commute_R_embSnd_V : Commute (P.R (embSndU (Equiv.refl (α × δ)) g) : H →L[ℂ] H) (P.V (Equiv.refl (α × δ))) :=
  (P.commute_R_embSnd_casOn _ g).lieAction_V

omit [FiniteDimensional ℂ H] in
/-- an operator that commutes with a unitary operator is fixed by the conjugation -/
theorem site_conj_eq_of_commute {A : H →L[ℂ] H} (u : unitary (H →L[ℂ] H)) (h : Commute (u : H →L[ℂ] H) A) :
    (u : H →L[ℂ] H) * A * star (u : H →L[ℂ] H) = A := by
  rw [h.eq, mul_assoc, (Unitary.mem_iff.mp u.2).2, mul_one]

variable {E}

/-- **Expansion in a basis**: `Q(g) = ∑_{s, t} P_st(g) quadQ c T_s T_t`. -/
theorem siteQ_eq_sum_siteP [Nonempty δ] {T : υ → Matrix δ δ ℂ} (hT : IsTracelessBasis T) (hE : IsTracelessFamily E) :
    P.siteQ c E g = ∑ s, ∑ t, ((siteP T E g s t : ℝ) : ℂ) • P.quadQ c (T s) (T t) := by
  have h : ∀ a, P.quadQ c ((g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ)
      ((g : Matrix δ δ ℂ) * E a * (g : Matrix δ δ ℂ)ᴴ) =
      ∑ s, ∑ t, ((siteCoef T E g a s * siteCoef T E g a t : ℝ) : ℂ) • P.quadQ c (T s) (T t) := by
    intro a
    rw [conj_eq_sum_siteCoef g hT hE a, site_quadQ_sum_smul_sum_smul]
  simp only [siteQ, h, siteP_apply, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- `⟨φ, Q(g) φ⟩ = ∑_{s, t} P_st(g) ⟨φ, quadQ c T_s T_t φ⟩` -/
theorem re_inner_siteQ_eq_sum [Nonempty δ] {T : υ → Matrix δ δ ℂ} (hT : IsTracelessBasis T)
    (hE : IsTracelessFamily E) (φ : H) :
    (⟪φ, P.siteQ c E g φ⟫_ℂ).re = ∑ s, ∑ t, siteP T E g s t * P.quadGram c T φ s t := by
  rw [P.siteQ_eq_sum_siteP g hT hE]
  simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul,
    quadGram_apply]

/-- `Q(g)` depends continuously on `g`. -/
theorem continuous_siteQ [Nonempty δ] (hE : IsTracelessFamily E) : Continuous fun g => P.siteQ c E g := by
  obtain ⟨T, hT⟩ := exists_isTracelessBasis δ
  simp only [P.siteQ_eq_sum_siteP _ hT hE]
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    (Complex.continuous_ofReal.comp (continuous_siteP T E s t)).smul continuous_const

end Quad

/-! ## Two sites -/

section TwoSites

variable {α δ₁ δ₂ W H : Type*} [Fintype α] [DecidableEq α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
  [Fintype W] [DecidableEq W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  (P : LieAction (α × (δ₁ × δ₂)) H) {c v v' : ℝ} {ψ : H} {e : W → Matrix δ₁ δ₁ ℂ}

omit [Fintype α] [DecidableEq α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] in
theorem embFst_prodAssoc_symm (M : Matrix α α ℂ) (h : Matrix δ₁ δ₁ ℂ) :
    embFst (Equiv.prodAssoc α δ₁ δ₂).symm (M ⊗ₖ h) = M ⊗ₖ (h ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) := by
  ext i j
  simp only [embFst_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, mul_assoc]

/-- The quadratic operators of the action on the first two factors, in terms of those of the whole action. -/
theorem quadQ_restrict_prodAssoc [Nonempty δ₂] (c : ℝ) (h : Matrix δ₁ δ₁ ℂ) :
    (P.restrict (Equiv.prodAssoc α δ₁ δ₂).symm).quadQ c h h =
      ((Fintype.card δ₂ : ℝ) : ℂ) • P.quadQ c (siteEmb δ₂ h) (siteEmb δ₂ h) := by
  have hd : (0 : ℝ) < Fintype.card δ₂ := by exact_mod_cast Fintype.card_pos
  rw [siteEmb, quadQ_smul_left, site_quadQ_smul_right, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_assoc, ← mul_inv, Real.mul_self_sqrt hd.le, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_smul,
    quadQ_self, quadQ_self]
  simp only [quadS, restrict_rho, embFst_prodAssoc_symm]

/-- `∑_a quadQ c E_a E_a` in terms of the Casimir operators of `α × δ₁` and `α` -/
theorem sum_quadQ_siteEmb [Nonempty δ₁] [Nonempty δ₂] (c : ℝ) (he : IsTracelessBasis e) :
    ((Fintype.card δ₂ : ℝ) : ℂ) • ∑ a, P.quadQ c (siteEmb δ₂ (e a)) (siteEmb δ₂ (e a)) =
      ((c⁻¹ : ℝ) : ℂ) • (P.casOn (Equiv.prodAssoc α δ₁ δ₂).symm -
        (((Fintype.card δ₁ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn (Equiv.refl (α × (δ₁ × δ₂)))) := by
  have h := (P.restrict (Equiv.prodAssoc α δ₁ δ₂).symm).sum_quadQ_eq_quadTop c he
  simp only [quadQ_restrict_prodAssoc, ← Finset.smul_sum] at h
  have h1 : (P.restrict (Equiv.prodAssoc α δ₁ δ₂).symm).casOn (Equiv.refl (α × δ₁)) =
      P.casOn (Equiv.refl (α × (δ₁ × δ₂))) := by
    rw [casOn, restrict_restrict]
    rfl
  rw [h, quadTop, h1]
  rfl

/-- **`Q(g) ≤ c⁻¹ (C - |δ₁ × δ₂|⁻¹ C_α)`** -/
theorem siteQ_le [Nonempty δ₁] [Nonempty δ₂] (hc : 0 ≤ c) (he : IsTracelessBasis e)
    (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ) : P.siteQ c (fun a => siteEmb δ₂ (e a)) g ≤ P.quadTop c := by
  have hd₁ : (0 : ℝ) < Fintype.card δ₁ := by exact_mod_cast Fintype.card_pos
  have hd₂ : (0 : ℝ) < Fintype.card δ₂ := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ a, P.quadQ c (siteEmb δ₂ (e a)) (siteEmb δ₂ (e a)) ≤ P.quadTop c := by
    have h2 := site_smul_le_smul (a := (Fintype.card δ₂ : ℝ)⁻¹ * c⁻¹) (by positivity)
      (sub_le_sub_right (P.casOn_le (Equiv.prodAssoc α δ₁ δ₂).symm)
        ((((Fintype.card δ₁ : ℝ)⁻¹ : ℝ) : ℂ) • P.casOn (Equiv.refl (α × (δ₁ × δ₂)))))
    rw [Complex.ofReal_mul, mul_smul, ← P.sum_quadQ_siteEmb c he, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hd₂.ne', Complex.ofReal_one, one_smul] at h2
    refine h2.trans (le_of_eq ?_)
    have h3 : ((((Fintype.card δ₂ : ℝ)⁻¹ : ℝ) : ℂ)) * ((Fintype.card δ₂ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hd₂.ne', Complex.ofReal_one]
    rw [quadTop, mul_comm _ ((c⁻¹ : ℝ) : ℂ), mul_smul, Fintype.card_prod, Nat.cast_mul, mul_inv]
    congr 1
    rw [smul_sub, smul_smul, h3, one_smul, smul_smul, ← Complex.ofReal_mul, mul_comm (Fintype.card δ₂ : ℝ)⁻¹]
  have h4 := star_right_conjugate_le_conjugate h1
    (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H)
  rw [← P.siteQ_eq_conj (fun a => siteEmb δ₂ (e a)) g] at h4
  refine h4.trans (le_of_eq (site_conj_eq_of_commute _ ?_))
  exact ((P.commute_R_cas _).sub_right ((P.commute_R_embSnd_casOn _ g).smul_right _)).smul_right _

/-- **The normalised Casimir operator of `α × δ₁`, conjugated by a gate on `δ₁ × δ₂`** (Li, Lemma 27), for an arbitrary
constant `c > 0` in the quadratic operators. -/
theorem conj_V_site_of_pos [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hc : 0 < c) (he : IsTracelessBasis e)
    (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ) :
    (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α δ₁ δ₂).symm *
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) =
      ((((Fintype.card δ₁ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • P.V (Equiv.refl (α × (δ₁ × δ₂))) +
        ((c * Fintype.card δ₂ / (Fintype.card α * Fintype.card δ₁) : ℝ) : ℂ) •
          P.siteQ c (fun a => siteEmb δ₂ (e a)) g := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hd₁ : (0 : ℝ) < Fintype.card δ₁ := by exact_mod_cast Fintype.card_pos
  have h1 : P.V (Equiv.prodAssoc α δ₁ δ₂).symm =
      ((((Fintype.card δ₁ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • P.V (Equiv.refl (α × (δ₁ × δ₂))) +
        ((c * Fintype.card δ₂ / (Fintype.card α * Fintype.card δ₁) : ℝ) : ℂ) •
          ∑ a, P.quadQ c (siteEmb δ₂ (e a)) (siteEmb δ₂ (e a)) := by
    have h2 : ((c * Fintype.card δ₂ / (Fintype.card α * Fintype.card δ₁) : ℝ) : ℂ) =
        ((c / (Fintype.card α * Fintype.card δ₁) : ℝ) : ℂ) * ((Fintype.card δ₂ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    rw [h2, mul_smul, P.sum_quadQ_siteEmb c he, V, V, smul_smul, smul_smul, smul_sub, smul_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Fintype.card_prod, Nat.cast_mul]
    have e1 : ((Fintype.card δ₁ : ℝ) ^ 2)⁻¹ * (Fintype.card α : ℝ)⁻¹ =
        c / (Fintype.card α * Fintype.card δ₁) * c⁻¹ * (Fintype.card δ₁ : ℝ)⁻¹ := by
      field_simp
    have e2 : ((Fintype.card α : ℝ) * Fintype.card δ₁)⁻¹ = c / (Fintype.card α * Fintype.card δ₁) * c⁻¹ := by
      field_simp
    rw [e1, e2, add_sub_cancel]
  rw [h1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    site_conj_eq_of_commute _ (P.commute_R_embSnd_V g), ← P.siteQ_eq_conj (fun a => siteEmb δ₂ (e a)) g]

/-- **The normalised Casimir operator of `α × δ₁`, conjugated by a gate on `δ₁ × δ₂`** (Li, Lemma 27):
`R(1 ⊗ g) V_i R(1 ⊗ g)* = |δ₁|⁻² V' + |δ₂|² v Q(g)`, where `Q(g)` is formed with `c = |α| |δ₁| |δ₂| v`, `v > 0`. -/
theorem conj_V_site [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hv : 0 < v)
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) (he : IsTracelessBasis e) (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ) :
    (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α δ₁ δ₂).symm *
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) =
      ((((Fintype.card δ₁ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • P.V (Equiv.refl (α × (δ₁ × δ₂))) +
        (((Fintype.card δ₂ : ℝ) ^ 2 * v : ℝ) : ℂ) • P.siteQ c (fun a => siteEmb δ₂ (e a)) g := by
  have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hd₁ : (0 : ℝ) < Fintype.card δ₁ := by exact_mod_cast Fintype.card_pos
  have hd₂ : (0 : ℝ) < Fintype.card δ₂ := by exact_mod_cast Fintype.card_pos
  have hc' : c = Fintype.card α * (Fintype.card δ₁ * Fintype.card δ₂) * v := by
    rw [hc, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  have hc0 : 0 < c := by
    rw [hc']
    positivity
  rw [P.conj_V_site_of_pos hc0 he g]
  congr 3
  rw [hc']
  field_simp

/-- `conj_V_site` applied to a joint eigenvector -/
theorem conj_V_site_apply [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hv : 0 < v)
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) (he : IsTracelessBasis e) (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ)
    (hψ' : P.V (Equiv.refl (α × (δ₁ × δ₂))) ψ = (v' : ℂ) • ψ) :
    ((P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α δ₁ δ₂).symm *
        star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) g) : H →L[ℂ] H)) ψ =
      ((v' / (Fintype.card δ₁ : ℝ) ^ 2 : ℝ) : ℂ) • ψ +
        (((Fintype.card δ₂ : ℝ) ^ 2 * v : ℝ) : ℂ) • P.siteQ c (fun a => siteEmb δ₂ (e a)) g ψ := by
  rw [P.conj_V_site hv hc he g, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hψ', smul_smul,
    ← Complex.ofReal_mul, div_eq_inv_mul]

/-- **`⟨ψ, Q(g) ψ⟩ ≤ s₀ ‖ψ‖²`** with `s₀ = 1 - v' / (|δ₁ × δ₂|² v)`, for a joint eigenvector `ψ`. -/
theorem re_inner_siteQ_le [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hv : 0 < v)
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) (he : IsTracelessBasis e) (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ)
    (hψ : P.cas ψ = (c : ℂ) • ψ) (hψ' : P.V (Equiv.refl (α × (δ₁ × δ₂))) ψ = (v' : ℂ) • ψ) :
    (⟪ψ, P.siteQ c (fun a => siteEmb δ₂ (e a)) g ψ⟫_ℂ).re ≤
      (1 - v' / ((Fintype.card (δ₁ × δ₂) : ℝ) ^ 2 * v)) * ‖ψ‖ ^ 2 := by
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  have h := site_re_inner_le (P.siteQ_le hc0 he g) ψ
  rwa [site_re_inner_eigen (P.quadTop_apply hv hc hψ hψ')] at h

/-- **`‖Q(g) ψ‖ ≤ s₀ ‖ψ‖`** with `s₀ = 1 - v' / (|δ₁ × δ₂|² v)`, for a joint eigenvector `ψ`. -/
theorem norm_siteQ_apply_le [Nonempty α] [Nonempty δ₁] [Nonempty δ₂] (hv : 0 < v)
    (hc : c = Fintype.card (α × (δ₁ × δ₂)) * v) (he : IsTracelessBasis e) (g : Matrix.unitaryGroup (δ₁ × δ₂) ℂ)
    (hψ : P.cas ψ = (c : ℂ) • ψ) (hψ' : P.V (Equiv.refl (α × (δ₁ × δ₂))) ψ = (v' : ℂ) • ψ) :
    ‖P.siteQ c (fun a => siteEmb δ₂ (e a)) g ψ‖ ≤ (1 - v' / ((Fintype.card (δ₁ × δ₂) : ℝ) ^ 2 * v)) * ‖ψ‖ := by
  rcases eq_or_ne ψ 0 with rfl | hψ0
  · simp
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  set Q := P.siteQ c (fun a => siteEmb δ₂ (e a)) g with hQ
  set s := 1 - v' / ((Fintype.card (δ₁ × δ₂) : ℝ) ^ 2 * v) with hs
  have hs0 : 0 ≤ s := (P.quadTop_eigenvalue_mem hv hψ0 (by rw [hψ, hc]) hψ').1
  have hQ0 : 0 ≤ Q := P.siteQ_nonneg _ g hc0
  have hS0 : 0 ≤ P.quadTop c := P.quadTop_nonneg hc0
  have hcomm : Commute Q (P.quadTop c) := P.commute_siteQ_quadTop _ g
  have hsub : 0 ≤ P.quadTop c - Q := sub_nonneg.mpr (P.siteQ_le hc0 he g)
  have h1 : 0 ≤ Q * (P.quadTop c - Q) := Commute.mul_nonneg hQ0 hsub (hcomm.sub_right (Commute.refl Q))
  have h2 : 0 ≤ P.quadTop c * (P.quadTop c - Q) :=
    Commute.mul_nonneg hS0 hsub ((Commute.refl _).sub_right hcomm.symm)
  have h3 : Q * Q ≤ P.quadTop c * P.quadTop c := by
    have h := add_nonneg h1 h2
    rw [mul_sub, mul_sub, hcomm.eq] at h
    rw [← sub_nonneg]
    convert h using 1
    abel
  have hSψ := P.quadTop_apply hv hc hψ hψ'
  have h4 := site_re_inner_le h3 ψ
  have h5 : (P.quadTop c * P.quadTop c) ψ = ((s * s : ℝ) : ℂ) • ψ := by
    rw [mul_apply_eq_comp, hSψ, map_smul, hSψ, smul_smul, ← Complex.ofReal_mul]
  have h6 : (⟪ψ, (Q * Q) ψ⟫_ℂ).re = ‖Q ψ‖ ^ 2 := by
    have h8 : ContinuousLinearMap.adjoint Q = Q := (IsSelfAdjoint.of_nonneg hQ0).star_eq
    have h7 : ⟪ψ, Q (Q ψ)⟫_ℂ = ⟪Q ψ, Q ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, h8]
    rw [mul_apply_eq_comp, h7, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h6, site_re_inner_eigen h5] at h4
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq s]
  exact h4

/-! ### Two qubits -/

/-- **Two qubits**: `R(1 ⊗ g) V_i R(1 ⊗ g)* = V'/4 + 4 v Q(g)`, where `Q(g)` is formed with the matrices
`halfPauli a = (σ_a ⊗ 1)/2` and `c = 4 |α| v`, `v > 0`. -/
theorem conj_V_qubit [Nonempty α] (P : LieAction (α × (Fin 2 × Fin 2)) H) (hv : 0 < v)
    (hc : c = Fintype.card (α × (Fin 2 × Fin 2)) * v) (g : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) * P.V (Equiv.prodAssoc α (Fin 2) (Fin 2)).symm *
        star (P.R (embSndU (Equiv.refl (α × (Fin 2 × Fin 2))) g) : H →L[ℂ] H) =
      ((1 / 4 : ℝ) : ℂ) • P.V (Equiv.refl (α × (Fin 2 × Fin 2))) + ((4 * v : ℝ) : ℂ) • P.siteQ c halfPauli g := by
  have h := P.conj_V_site hv hc isTracelessBasis_pauliMat g
  simp only [siteEmb_pauliMat, Fintype.card_fin, Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- **Two qubits**: `Q(g) ≤ c⁻¹ (C - C_α / 4)`. -/
theorem siteQ_halfPauli_le (P : LieAction (α × (Fin 2 × Fin 2)) H) (hc : 0 ≤ c)
    (g : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) : P.siteQ c halfPauli g ≤ P.quadTop c := by
  have h := P.siteQ_le hc isTracelessBasis_pauliMat g
  simp only [siteEmb_pauliMat] at h
  exact h

/-- **Two qubits**: `‖Q(g) ψ‖ ≤ (1 - v' / (16 v)) ‖ψ‖` for a joint eigenvector `ψ`. -/
theorem norm_siteQ_halfPauli_apply_le [Nonempty α] (P : LieAction (α × (Fin 2 × Fin 2)) H) (hv : 0 < v)
    (hc : c = Fintype.card (α × (Fin 2 × Fin 2)) * v) (g : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hψ : P.cas ψ = (c : ℂ) • ψ) (hψ' : P.V (Equiv.refl (α × (Fin 2 × Fin 2))) ψ = (v' : ℂ) • ψ) :
    ‖P.siteQ c halfPauli g ψ‖ ≤ (1 - v' / (16 * v)) * ‖ψ‖ := by
  have h := P.norm_siteQ_apply_le hv hc isTracelessBasis_pauliMat g hψ hψ'
  simp only [siteEmb_pauliMat, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  norm_num at h ⊢
  exact h

end TwoSites

end LieAction

end Rqc.Weingarten
