import RqcLean.Haar.IntegrationByParts
import RqcLean.Haar.Weingarten.CasimirRows
import RqcLean.Haar.Weingarten.GateAverage
import RqcLean.Matrix.PartialTrace

/-!
# The part of a two-site operator on one site

Let `M` be a Hermitian traceless operator with `tr M² = 1` on two sites of dimensions `|δ₁|` and `|δ₂|`. Its part on the
first site is `Z = |δ₂|⁻¹ (tr₂ M) ⊗ 1` (`siteProj`), with squared Hilbert–Schmidt norm `u` (`siteU`); `Y` and `w`
(`siteW`) are the same for the second site. This file has the algebra for the negative moments of `u` in the case
`M = g† ω g` with a Haar random gate `g` (`RqcLean/Haar/Weingarten/SiteMomentBound.lean`):

* `sum_dSiteComm`: the sum over all matrix units `H = e_{ab}` of the `(a, b)` entry of the derivative of `i[Z, M]` in
  the direction `M' = i[M, H]` is `2 ((|δ₁| / |δ₂|) (1 - w) - |δ₁| |δ₂| u)`.
* `hasDerivAt_siteU`, `hasDerivAt_siteComm`: the derivatives of `u` and of the entries of `i[Z, M]` along a curve.
* **`siteKappa_le`**, `siteKappa_le_self`: `‖[Z, M]‖² ≤ (2/|δ₂|) u (1 - w)` and `‖[Z, M]‖² ≤ (2/|δ₂|) u (1 - u)`. These
  bounds are small enough for the moment bounds as soon as both dimensions are at least two.
-/

open MeasureTheory Matrix Rqc.Poincare
open scoped ENNReal Kronecker

noncomputable section

namespace Rqc.Weingarten

variable {δ₁ δ₂ : Type*} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]

/-! ## The part of an operator on one site -/

/-- the partial trace over the second site as a linear map -/
def ptrR : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ →ₗ[ℂ] Matrix δ₁ δ₁ ℂ where
  toFun := ptraceRight
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

/-- the partial trace over the first site as a linear map -/
def ptrL : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ →ₗ[ℂ] Matrix δ₂ δ₂ ℂ where
  toFun := ptraceLeft
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

/-- the part of an operator that acts on the first site only, `|δ₂|⁻¹ (tr₂ X) ⊗ 1` -/
def siteProj : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ →ₗ[ℂ] Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ where
  toFun X := (Fintype.card δ₂ : ℂ)⁻¹ • (ptrR X ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ))
  map_add' X Y := by rw [map_add, Matrix.add_kronecker, smul_add]
  map_smul' c X := by rw [map_smul, Matrix.smul_kronecker, smul_comm, RingHom.id_apply]

omit [Fintype δ₁] [DecidableEq δ₁] in
theorem siteProj_apply (X : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    siteProj X = (Fintype.card δ₂ : ℂ)⁻¹ • (ptrR X ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) := rfl

/-- the squared Hilbert–Schmidt norm of the part on the first site -/
def siteU (M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : ℝ := (ptrR M * ptrR M).trace.re / Fintype.card δ₂

/-- the squared Hilbert–Schmidt norm of the part on the second site -/
def siteW (M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : ℝ := (ptrL M * ptrL M).trace.re / Fintype.card δ₁

/-- `i [Z, M]`, where `Z` is the part of `M` on the first site -/
def siteComm (M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ :=
  Complex.I • (siteProj M * M - M * siteProj M)

/-- the derivative of `siteComm` at `M` in the direction `D` -/
def dSiteComm (M D : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ :=
  Complex.I • ((siteProj D * M + siteProj M * D) - (D * siteProj M + M * siteProj D))

/-- the generator of `M ↦ e^(-iθH) M e^(iθH)` -/
def gen (M H : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ := Complex.I • (M * H - H * M)

omit [DecidableEq δ₁] in
theorem trace_siteProj_mul (X Y : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    (siteProj X * Y).trace = (Fintype.card δ₂ : ℂ)⁻¹ * (ptrR X * ptrR Y).trace := by
  rw [siteProj_apply, Matrix.smul_mul, Matrix.trace_smul, trace_kronecker_one_mul, smul_eq_mul]
  rfl

omit [Fintype δ₁] [DecidableEq δ₁] [DecidableEq δ₂] in
theorem isHermitian_ptrR {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) : (ptrR M).IsHermitian := by
  change (ptraceRight M)ᴴ = ptraceRight M
  rw [← ptraceRight_conjTranspose, hM.eq]

omit [Fintype δ₂] [DecidableEq δ₁] [DecidableEq δ₂] in
theorem isHermitian_ptrL {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) : (ptrL M).IsHermitian := by
  change (ptraceLeft M)ᴴ = ptraceLeft M
  rw [← ptraceLeft_conjTranspose, hM.eq]

omit [Fintype δ₁] [DecidableEq δ₁] in
theorem isHermitian_siteProj {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) : (siteProj M).IsHermitian := by
  rw [Matrix.IsHermitian, siteProj_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    (isHermitian_ptrR hM).eq, Matrix.conjTranspose_one, star_inv₀, star_natCast]

omit [DecidableEq δ₁] in
theorem isHermitian_siteComm {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) : (siteComm M).IsHermitian := by
  rw [Matrix.IsHermitian, siteComm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hM.eq, (isHermitian_siteProj hM).eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← smul_neg, neg_sub]

omit [DecidableEq δ₁] in
theorem ofReal_siteU {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) :
    ((siteU M : ℝ) : ℂ) = (siteProj M * M).trace := by
  rw [trace_siteProj_mul, siteU, Complex.ofReal_div,
    site_ofReal_re_trace_mul (isHermitian_ptrR hM) (isHermitian_ptrR hM), Complex.ofReal_natCast, div_eq_inv_mul]

omit [DecidableEq δ₁] [DecidableEq δ₂] in
theorem ofReal_siteW {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) :
    ((siteW M : ℝ) : ℂ) = (Fintype.card δ₁ : ℂ)⁻¹ * (ptrL M * ptrL M).trace := by
  rw [siteW, Complex.ofReal_div, site_ofReal_re_trace_mul (isHermitian_ptrL hM) (isHermitian_ptrL hM),
    Complex.ofReal_natCast, div_eq_inv_mul]

/-! ## Sums over matrix units -/

section Units

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_sandwich_single (A B : Matrix n n ℂ) :
    ∑ a : n, ∑ b : n, (A * Matrix.single a b (1 : ℂ) * B) a b = A.trace * B.trace := by
  have h : ∀ a b, (A * Matrix.single a b (1 : ℂ) * B) a b = A a a * B b b := fun a b => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        simp [hc.symm]
      · simp
    · intro c _ hc
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro d _
      simp [hc.symm]
    · simp
  simp only [h, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]

theorem sum_trace_single_mul (S T : Matrix n n ℂ) :
    ∑ a : n, ∑ b : n, (Matrix.single a b (1 : ℂ) * S).trace * T a b = (S * T).trace := by
  have h : ∀ a b, (Matrix.single a b (1 : ℂ) * S).trace = S b a := fun a b => by
    rw [Matrix.trace_single_mul, one_smul]
  simp only [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_comm

end Units

/-- the part on the first site as a sum over the matrix units of the second site -/
theorem siteProj_eq_sum (X : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    siteProj X = (Fintype.card δ₂ : ℂ)⁻¹ • ∑ s, ∑ t, ((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ Matrix.single s t (1 : ℂ)) * X *
      ((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ Matrix.single t s (1 : ℂ)) := by
  rw [siteProj_apply]
  congr 1
  ext ⟨i, k⟩ ⟨j, l⟩
  have h : ∀ s t, (((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ Matrix.single s t (1 : ℂ)) * X *
      ((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ Matrix.single t s (1 : ℂ))) (i, k) (j, l) =
        (if s = k then 1 else 0) * (if s = l then 1 else 0) * X (i, t) (j, t) := by
    intro s t
    rw [mul_one_kronecker_apply, Finset.sum_eq_single t]
    · rw [one_kronecker_mul_apply, Finset.sum_eq_single t]
      · simp only [Matrix.single_apply, and_true, true_and]
        ring
      · intro c _ hc
        simp [hc.symm]
      · simp
    · intro c _ hc
      simp [hc.symm]
    · simp
  simp only [Matrix.sum_apply, h, ← Finset.mul_sum, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, one_mul]
    exact mul_comm _ _
  · intro s _ hs
    simp [hs]
  · simp

/-- the sum over matrix units with the part on one site in the middle -/
theorem sum_sandwich_siteProj (A B C D : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    ∑ a : δ₁ × δ₂, ∑ b : δ₁ × δ₂, (A * siteProj (B * Matrix.single a b (1 : ℂ) * C) * D) a b =
      (Fintype.card δ₂ : ℂ)⁻¹ * (ptrL (B * A) * ptrL (D * C)).trace := by
  set F : δ₂ → δ₂ → Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ := fun s t => (1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ Matrix.single s t (1 : ℂ) with hF
  have h1 : ∀ E : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, A * siteProj (B * E * C) * D =
      (Fintype.card δ₂ : ℂ)⁻¹ • ∑ s, ∑ t, (A * F s t * B) * E * (C * F t s * D) := by
    intro E
    rw [siteProj_eq_sum, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, hF]
  have h2 : ∀ s t, (A * F s t * B).trace = ptrL (B * A) t s := by
    intro s t
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hF, trace_one_kronecker_mul, Matrix.trace_single_mul,
      one_smul]
    rfl
  have h3 : ∀ s t, (C * F t s * D).trace = ptrL (D * C) s t := by
    intro s t
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hF, trace_one_kronecker_mul, Matrix.trace_single_mul,
      one_smul]
    rfl
  calc _ = (Fintype.card δ₂ : ℂ)⁻¹ * ∑ s, ∑ t, ∑ a : δ₁ × δ₂, ∑ b : δ₁ × δ₂,
        ((A * F s t * B) * Matrix.single a b (1 : ℂ) * (C * F t s * D)) a b := by
        simp only [h1, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        congr 1
        calc _ = ∑ a : δ₁ × δ₂, ∑ s, ∑ b : δ₁ × δ₂, ∑ t,
              ((A * F s t * B) * Matrix.single a b (1 : ℂ) * (C * F t s * D)) a b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ s, ∑ a : δ₁ × δ₂, ∑ b : δ₁ × δ₂, ∑ t,
              ((A * F s t * B) * Matrix.single a b (1 : ℂ) * (C * F t s * D)) a b :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun s _ => ?_
              calc _ = ∑ a : δ₁ × δ₂, ∑ t, ∑ b : δ₁ × δ₂,
                    ((A * F s t * B) * Matrix.single a b (1 : ℂ) * (C * F t s * D)) a b :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
    _ = _ := by
        simp only [sum_sandwich_single, h2, h3]
        congr 1
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        exact Finset.sum_comm

omit [Fintype δ₂] in
theorem ptrL_one : ptrL (1 : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) = (Fintype.card δ₁ : ℂ) • 1 := by
  change ptraceLeft (1 : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) = _
  rw [← Matrix.one_kronecker_one, ptraceLeft_kronecker, Matrix.trace_one]

/-- The sum over matrix units of the derivatives of the entries of `i [Z, M]`. -/
theorem sum_dSiteComm [Nonempty δ₁] {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hM : M.IsHermitian) (h0 : M.trace = 0)
    (h1 : (M * M).trace = 1) :
    ∑ a, ∑ b, dSiteComm M (gen M (Matrix.single a b 1)) a b =
      ((2 * ((Fintype.card δ₁ : ℝ) / Fintype.card δ₂ * (1 - siteW M) -
        (Fintype.card δ₁ : ℝ) * Fintype.card δ₂ * siteU M) : ℝ) : ℂ) := by
  have hq₁ : (Fintype.card δ₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ H : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, dSiteComm M (gen M H) =
      1 * siteProj (1 * H * M) * M - 1 * siteProj (M * H * 1) * M - siteProj M * M * H * 1 + siteProj M * H * M +
        M * H * siteProj M - 1 * H * (M * siteProj M) + M * siteProj (M * H * 1) * 1 -
          M * siteProj (1 * H * M) * 1 := by
    intro H
    simp only [dSiteComm, gen, map_smul, map_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, ← smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have hZ : (siteProj M).trace = 0 := by
    have h := trace_siteProj_mul M 1
    have h2 : ptrR (1 : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) = (Fintype.card δ₂ : ℂ) • 1 := by
      change ptraceRight (1 : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) = _
      rw [← Matrix.one_kronecker_one, ptraceRight_kronecker, Matrix.trace_one]
    have h3 : (ptrR M).trace = 0 := (trace_ptraceRight M).trans h0
    rw [Matrix.mul_one, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, h3, smul_zero, mul_zero] at h
    exact h
  have hU := ofReal_siteU hM
  have hU' : (M * siteProj M).trace = ((siteU M : ℝ) : ℂ) := by rw [Matrix.trace_mul_comm, hU]
  have hW : (ptrL M * ptrL M).trace = (Fintype.card δ₁ : ℂ) * ((siteW M : ℝ) : ℂ) := by
    rw [ofReal_siteW hM, mul_inv_cancel_left₀ hq₁]
  have hT : (ptrL (M * M)).trace = 1 := (trace_ptraceLeft (M * M)).trans h1
  simp only [e, Matrix.add_apply, Matrix.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [sum_sandwich_siteProj, sum_sandwich_single]
  simp only [Matrix.one_mul, Matrix.mul_one, ptrL_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hT, hZ,
    h0, hU', ← hU, hW, Matrix.trace_one, Fintype.card_prod, smul_eq_mul]
  push_cast
  ring

/-! ## Derivatives along a path -/

section Derivatives

open scoped Matrix.Norms.Operator

variable {X : ℝ → Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} {M D : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ}

theorem hasDerivAt_siteComm (hX : HasDerivAt X D 0) (h0 : X 0 = M) (a b : δ₁ × δ₂) :
    HasDerivAt (fun θ => siteComm (X θ) a b) (dSiteComm M D a b) 0 := by
  have hP : HasDerivAt (fun θ => siteProj (X θ)) (siteProj D) 0 :=
    hasDerivAt_linear (siteProj.restrictScalars ℝ) hX
  have h := ((hP.mul hX).sub (hX.mul hP)).const_smul Complex.I
  rw [h0] at h
  exact hasDerivAt_linear ((Matrix.entryLinearMap ℂ ℂ a b).restrictScalars ℝ) h

theorem hasDerivAt_siteU (hX : HasDerivAt X D 0) (h0 : X 0 = M) :
    HasDerivAt (fun θ => siteU (X θ)) (2 * (siteProj M * D).trace.re) 0 := by
  have hR : HasDerivAt (fun θ => ptrR (X θ)) (ptrR D) 0 := hasDerivAt_linear (ptrR.restrictScalars ℝ) hX
  have h := hR.mul hR
  rw [h0] at h
  have h2 := (hasDerivAt_linear (Complex.reLm.comp ((Matrix.traceLinearMap δ₁ ℂ ℂ).restrictScalars ℝ)) h).div_const
    (Fintype.card δ₂ : ℝ)
  refine h2.congr_deriv ?_
  change (ptrR D * ptrR M + ptrR M * ptrR D).trace.re / (Fintype.card δ₂ : ℝ) = _
  rw [trace_siteProj_mul, Matrix.trace_add, Matrix.trace_mul_comm (ptrR D), Complex.add_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

end Derivatives

omit [DecidableEq δ₁] in
/-- `tr (Z D) = tr (H · i[Z, M])` for the derivative `D = i [M, H]` -/
theorem trace_siteProj_mul_gen (M H : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    (siteProj M * gen M H).trace = (H * siteComm M).trace := by
  rw [gen, siteComm, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  congr 2
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-! ## Bounds for one operator -/

theorem hsRe_self_eq_sum {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    hsRe X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [hsRe, trace_conjTranspose_mul_eq_sum, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.normSq_eq_conj_mul_self.symm, Complex.ofReal_re]

/-- `‖[z ⊗ 1, R]‖² ≤ 2 ‖z‖² ‖R‖²` for a Hermitian matrix `z` on one site -/
theorem hsRe_comm_kronecker_le {z : Matrix δ₁ δ₁ ℂ} (hz : z.IsHermitian) (R : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) :
    hsRe ((z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) * R - R * (z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)))
      ((z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) * R - R * (z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ))) ≤ 2 * (z * z).trace.re * hsRe R R := by
  obtain ⟨U, a, ha⟩ := exists_unitary_diagonal hz
  set V : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ := (U : Matrix δ₁ δ₁ ℂ) ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ) with hVdef
  have hV : V ∈ unitaryGroup (δ₁ × δ₂) ℂ := kronecker_mem_unitary U.2 (one_mem _)
  have hV' : Vᴴ ∈ unitaryGroup (δ₁ × δ₂) ℂ := by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_conjTranspose]
    exact conjTranspose_mul_self_of_mem_unitaryGroup hV
  have hV1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hV
  have hV2 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  set Δ : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ := diagonal fun p => (a p.1 : ℂ) with hΔ
  have hzV : z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ) = V * Δ * Vᴴ := by
    have h1 : Δ = (diagonal fun i => (a i : ℂ)) ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ) := by
      rw [hΔ, ← diagonal_one, diagonal_kronecker_diagonal]
      simp
    rw [h1, hVdef, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, ← ha]
  set S := Vᴴ * R * V with hS
  have hR : R = V * S * Vᴴ := by
    calc R = (V * Vᴴ) * R * (V * Vᴴ) := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
      _ = V * S * Vᴴ := by simp only [hS, Matrix.mul_assoc]
  have hc : (z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) * R - R * (z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) = V * (Δ * S - S * Δ) * Vᴴ := by
    have h1 : ∀ A B : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, V * A * Vᴴ * (V * B * Vᴴ) = V * (A * B) * Vᴴ := fun A B => by
      calc _ = V * A * (Vᴴ * V) * B * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hzV, hR, h1, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hconj : ∀ A : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, hsRe (V * A * Vᴴ) (V * A * Vᴴ) = hsRe A A := fun A => by
    rw [hsRe_mul_unitary hV', hsRe_unitary_mul hV]
  have hRS : hsRe R R = hsRe S S := by rw [hR, hconj]
  have htr : (z * z).trace.re = ∑ i, a i ^ 2 := by
    have h1 : z * z = (U : Matrix δ₁ δ₁ ℂ) * (diagonal fun i => ((a i ^ 2 : ℝ) : ℂ)) * (U : Matrix δ₁ δ₁ ℂ)ᴴ := by
      calc z * z = (U : Matrix δ₁ δ₁ ℂ) * diagonal (fun i => (a i : ℂ)) *
            ((U : Matrix δ₁ δ₁ ℂ)ᴴ * (U : Matrix δ₁ δ₁ ℂ)) * diagonal (fun i => (a i : ℂ)) * (U : Matrix δ₁ δ₁ ℂ)ᴴ := by
            conv_lhs => rw [ha]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [conjTranspose_mul_self_of_mem_unitaryGroup U.2, Matrix.mul_one,
              Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
            simp only [sq, Complex.ofReal_mul]
    rw [h1, trace_unitary_mul_conj, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hc, hconj, hRS, htr, hsRe_self_eq_sum, hsRe_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (Δ * S - S * Δ) i j = ((a i.1 - a j.1 : ℝ) : ℂ) * S i j := by
    rw [Matrix.sub_apply, hΔ, diagonal_mul, mul_diagonal]
    push_cast
    ring
  rw [h1, map_mul, Complex.normSq_ofReal]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  by_cases hij : i.1 = j.1
  · rw [hij, sub_self, mul_zero]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have h2 : a i.1 ^ 2 + a j.1 ^ 2 ≤ ∑ i, a i ^ 2 := by
      rw [← Finset.sum_pair (f := fun i => a i ^ 2) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    nlinarith only [h2, sq_nonneg (a i.1 + a j.1)]

section Bounds

variable [Nonempty δ₁] [Nonempty δ₂] {M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ}

omit [DecidableEq δ₁] [DecidableEq δ₂] [Nonempty δ₁] [Nonempty δ₂] in
theorem siteU_nonneg (hM : M.IsHermitian) : 0 ≤ siteU M := by
  have h := hsRe_self_nonneg (ptrR M)
  rw [hsRe, (isHermitian_ptrR hM).eq] at h
  exact div_nonneg h (Nat.cast_nonneg _)

omit [DecidableEq δ₁] [DecidableEq δ₂] [Nonempty δ₁] [Nonempty δ₂] in
theorem siteW_nonneg (hM : M.IsHermitian) : 0 ≤ siteW M := by
  have h := hsRe_self_nonneg (ptrL M)
  rw [hsRe, (isHermitian_ptrL hM).eq] at h
  exact div_nonneg h (Nat.cast_nonneg _)

omit [Nonempty δ₁] in
omit [DecidableEq δ₁] in
/-- `‖M - Z‖² = 1 - u` -/
theorem hsRe_sub_siteProj (hM : M.IsHermitian) (h1 : (M * M).trace = 1) :
    hsRe (M - siteProj M) (M - siteProj M) = 1 - siteU M := by
  have hq : (Fintype.card δ₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hPP : ptrR (siteProj M) = ptrR M := by
    rw [siteProj_apply, map_smul]
    change (Fintype.card δ₂ : ℂ)⁻¹ • ptraceRight (ptrR M ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ)) = _
    rw [ptraceRight_kronecker, Matrix.trace_one, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have e1 : hsRe M M = 1 := by rw [hsRe, hM.eq, h1, Complex.one_re]
  have e2 : hsRe (siteProj M) M = siteU M := by
    rw [hsRe, (isHermitian_siteProj hM).eq, ← ofReal_siteU hM, Complex.ofReal_re]
  have e3 : hsRe (siteProj M) (siteProj M) = siteU M := by
    rw [hsRe, (isHermitian_siteProj hM).eq, trace_siteProj_mul, hPP, ← trace_siteProj_mul, ← ofReal_siteU hM,
      Complex.ofReal_re]
  rw [hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, hsRe_symm M (siteProj M), e1, e2, e3]
  ring

/-- the part of an operator that acts on the second site only -/
def siteProj₂ (M : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ) : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ :=
  (Fintype.card δ₁ : ℂ)⁻¹ • ((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ ptrL M)

omit [DecidableEq δ₂] [Nonempty δ₂] in
/-- `‖M - Y‖² = 1 - w` -/
theorem hsRe_sub_siteProj₂ (hM : M.IsHermitian) (h1 : (M * M).trace = 1) :
    hsRe (M - siteProj₂ M) (M - siteProj₂ M) = 1 - siteW M := by
  have hq : (Fintype.card δ₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hY : (siteProj₂ M).IsHermitian := by
    rw [Matrix.IsHermitian, siteProj₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (isHermitian_ptrL hM).eq, Matrix.conjTranspose_one, star_inv₀, star_natCast]
  have hmul : ∀ X, (siteProj₂ M * X).trace = (Fintype.card δ₁ : ℂ)⁻¹ * (ptrL M * ptrL X).trace := fun X => by
    rw [siteProj₂, Matrix.smul_mul, Matrix.trace_smul, trace_one_kronecker_mul, smul_eq_mul]
    rfl
  have hPP : ptrL (siteProj₂ M) = ptrL M := by
    rw [siteProj₂, map_smul]
    change (Fintype.card δ₁ : ℂ)⁻¹ • ptraceLeft ((1 : Matrix δ₁ δ₁ ℂ) ⊗ₖ ptrL M) = _
    rw [ptraceLeft_kronecker, Matrix.trace_one, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have e1 : hsRe M M = 1 := by rw [hsRe, hM.eq, h1, Complex.one_re]
  have e2 : hsRe (siteProj₂ M) M = siteW M := by
    rw [hsRe, hY.eq, hmul, ← ofReal_siteW hM, Complex.ofReal_re]
  have e3 : hsRe (siteProj₂ M) (siteProj₂ M) = siteW M := by
    rw [hsRe, hY.eq, hmul, hPP, ← ofReal_siteW hM, Complex.ofReal_re]
  rw [hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, hsRe_symm M (siteProj₂ M), e1, e2, e3]
  ring

omit [Nonempty δ₁] in
omit [DecidableEq δ₁] in
theorem siteU_le_one (hM : M.IsHermitian) (h1 : (M * M).trace = 1) : siteU M ≤ 1 := by
  linarith only [hsRe_self_nonneg (M - siteProj M), hsRe_sub_siteProj hM h1]

omit [DecidableEq δ₂] [Nonempty δ₂] in
theorem siteW_le_one (hM : M.IsHermitian) (h1 : (M * M).trace = 1) : siteW M ≤ 1 := by
  linarith only [hsRe_self_nonneg (M - siteProj₂ M), hsRe_sub_siteProj₂ hM h1]

omit [Nonempty δ₁] in
/-- the squared norm of `i [Z, M]` if `M` is replaced by `R = M - Y` with `Y` in the commutant of `Z` -/
theorem hsRe_siteComm_le (hM : M.IsHermitian) {R : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ}
    (hR : siteProj M * M - M * siteProj M = siteProj M * R - R * siteProj M) :
    hsRe (siteComm M) (siteComm M) ≤ 2 / Fintype.card δ₂ * siteU M * hsRe R R := by
  have hq0 : (0 : ℝ) < Fintype.card δ₂ := by exact_mod_cast Fintype.card_pos
  have hqc : (Fintype.card δ₂ : ℂ)⁻¹ = (((Fintype.card δ₂ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  set z : Matrix δ₁ δ₁ ℂ := (Fintype.card δ₂ : ℂ)⁻¹ • ptrR M with hz
  have hzH : z.IsHermitian := by
    rw [Matrix.IsHermitian, hz, Matrix.conjTranspose_smul, (isHermitian_ptrR hM).eq, star_inv₀, star_natCast]
  have hZ : siteProj M = z ⊗ₖ (1 : Matrix δ₂ δ₂ ℂ) := by rw [siteProj_apply, hz, Matrix.smul_kronecker]
  have hzz : (z * z).trace.re = siteU M / Fintype.card δ₂ := by
    rw [hz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hqc, ← Complex.ofReal_mul, smul_eq_mul,
      Complex.re_ofReal_mul, siteU]
    field_simp
  have hI : hsRe (siteComm M) (siteComm M) =
      hsRe (siteProj M * M - M * siteProj M) (siteProj M * M - M * siteProj M) := by
    rw [siteComm, hsRe, hsRe, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hI, hR, hZ]
  refine (hsRe_comm_kronecker_le hzH R).trans_eq ?_
  rw [hzz]
  ring

omit [Nonempty δ₁] in
/-- `κ ≤ (2/|δ₂|) u (1 - u)` -/
theorem siteKappa_le_self (hM : M.IsHermitian) (h1 : (M * M).trace = 1) :
    hsRe (siteComm M) (siteComm M) ≤ 2 / Fintype.card δ₂ * siteU M * (1 - siteU M) := by
  rw [← hsRe_sub_siteProj hM h1]
  refine hsRe_siteComm_le hM ?_
  rw [Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- `κ ≤ (2/|δ₂|) u (1 - w)` -/
theorem siteKappa_le (hM : M.IsHermitian) (h1 : (M * M).trace = 1) :
    hsRe (siteComm M) (siteComm M) ≤ 2 / Fintype.card δ₂ * siteU M * (1 - siteW M) := by
  rw [← hsRe_sub_siteProj₂ hM h1]
  refine hsRe_siteComm_le hM ?_
  have h2 : siteProj M * siteProj₂ M = siteProj₂ M * siteProj M := by
    rw [siteProj_apply, siteProj₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      smul_comm]
  rw [Matrix.mul_sub, Matrix.sub_mul, h2]
  abel

end Bounds

end Rqc.Weingarten

end
