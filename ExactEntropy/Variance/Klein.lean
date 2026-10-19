import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Klein's inequality (elementary eigenbasis form) and diagonal Loewner bounds

* `Variance.klein_vec` : for probability vectors `ρ`, `σ` (`σ > 0`) and a doubly stochastic `P`,
  `∑ᵢⱼ ρᵢ Pᵢⱼ log σⱼ ≤ ∑ᵢ ρᵢ log ρᵢ`.
* `Variance.klein` : matrix instance. For Hermitian `X' ⪰ 0` of trace 1 with eigenvalues `μ`, and
  Hermitian `X` of trace 1 with eigenvalues `λ > 0` and eigenvector unitary `U`,
  `-∑ μᵢ log μᵢ ≤ -∑ⱼ (Uᴴ X' U)ⱼⱼ.re log λⱼ`.  No matrix logarithm is formed.
* `Variance.diag_conj_bounds` : `a X ⪯ Y ⪯ b X` ⇒ `a (VᴴXV)ⱼⱼ ≤ (VᴴYV)ⱼⱼ ≤ b (VᴴXV)ⱼⱼ` (real parts),
  for any matrix `V`.
-/

open Matrix BigOperators ComplexOrder

namespace Variance

/-- Pointwise step: `ρ P (log σ - log ρ) ≤ P (σ - ρ)`, with `0 · log 0 = 0`. -/
lemma klein_pointwise {r s p : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hp : 0 ≤ p) :
    r * p * (Real.log s - Real.log r) ≤ p * (s - r) := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp only [zero_mul, sub_zero]; exact mul_nonneg hp hs.le
  · have hl : Real.log s - Real.log r ≤ s / r - 1 := by
      rw [← Real.log_div hs.ne' h.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hs h)
    have := mul_le_mul_of_nonneg_left hl (mul_nonneg h.le hp)
    calc r * p * (Real.log s - Real.log r) ≤ r * p * (s / r - 1) := this
      _ = p * (s - r) := by field_simp

/-- **Klein's inequality**, vector form with a doubly stochastic matrix. -/
theorem klein_vec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (σ : κ → ℝ) (P : ι → κ → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hσ : ∀ j, 0 < σ j) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hρ1 : ∑ i, ρ i = 1) (hσ1 : ∑ j, σ j = 1) :
    ∑ i, ∑ j, ρ i * P i j * Real.log (σ j) ≤ ∑ i, ρ i * Real.log (ρ i) := by
  have hsum : ∑ i, ∑ j, P i j * (σ j - ρ i) = 0 := by
    have h1 : ∑ i, ∑ j, P i j * σ j = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, one_mul, hσ1]
    have h2 : ∑ i, ∑ j, P i j * ρ i = 1 := by
      simp_rw [← Finset.sum_mul, hrow, one_mul, hρ1]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hle : ∑ i, ∑ j, ρ i * P i j * (Real.log (σ j) - Real.log (ρ i)) ≤ 0 := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      klein_pointwise (hρ i) (hσ j) (hP i j)
  have hρρ : ∑ i, ∑ j, ρ i * P i j * Real.log (ρ i) = ∑ i, ρ i * Real.log (ρ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, ρ i * P i j * Real.log (ρ i) = ρ i * Real.log (ρ i) * ∑ j, P i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hrow, mul_one]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hρρ] at hle
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal of `W diag(m) Wᴴ` (real part) as a `|W|²`-weighted sum. -/
lemma diag_conj_diagonal_re (W : Matrix n n ℂ) (m : n → ℝ) (j : n) :
    ((W * diagonal (fun i => (m i : ℂ)) * Wᴴ) j j).re = ∑ i, Complex.normSq (W j i) * m i := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have : W j i * (m i : ℂ) * star (W j i) = ((Complex.normSq (W j i) * m i : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_right_comm, Complex.mul_conj]; push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **Klein's inequality**, matrix form: `S(X') ≤ -∑ⱼ (UᴴX'U)ⱼⱼ log λⱼ`, `U` = eigenvectors of `X`. -/
theorem klein {X' X : Matrix n n ℂ} (hX'psd : X'.PosSemidef) (hX : X.IsHermitian)
    (htr' : X'.trace.re = 1) (htr : X.trace.re = 1) (hpos : ∀ j, 0 < hX.eigenvalues j) :
    -∑ i, hX'psd.1.eigenvalues i * Real.log (hX'psd.1.eigenvalues i)
      ≤ -∑ j, (((hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X' *
          (hX.eigenvectorUnitary : Matrix n n ℂ)) j j).re * Real.log (hX.eigenvalues j) := by
  set hX' := hX'psd.1
  set μ := hX'.eigenvalues
  set lam := hX.eigenvalues
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ) with hU
  set U' : Matrix n n ℂ := (hX'.eigenvectorUnitary : Matrix n n ℂ) with hU'
  set W : Matrix n n ℂ := Uᴴ * U' with hW
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hVV : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.mp hX'.eigenvectorUnitary.2
  have hVV' : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.mp hX'.eigenvectorUnitary.2
  have hspec : X' = U' * diagonal (fun i => (μ i : ℂ)) * star U' := by
    have h := hX'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hconj : Uᴴ * X' * U = W * diagonal (fun i => (μ i : ℂ)) * Wᴴ := by
    rw [hspec, hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
  have hWW : W * Wᴴ = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U', ← Matrix.star_eq_conjTranspose U', hVV, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hUU']
  have hWW' : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, ← Matrix.star_eq_conjTranspose U, hUU, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, hVV']
  -- P i j = |W j i|²
  set P : n → n → ℝ := fun i j => Complex.normSq (W j i) with hP
  have hcol : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) hWW
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hrow : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) hWW'
    simp only [Matrix.one_apply_eq, Complex.one_re] at h
    rw [← h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  have hμ1 : ∑ i, μ i = 1 := by
    have h := congrArg Complex.re (hX'.trace_eq_sum_eigenvalues)
    rw [htr', Complex.re_sum] at h
    rw [h]; rfl
  have hl1 : ∑ j, lam j = 1 := by
    have h := congrArg Complex.re (hX.trace_eq_sum_eigenvalues)
    rw [htr, Complex.re_sum] at h
    rw [h]; rfl
  have hk := klein_vec μ lam P (fun i => hX'psd.eigenvalues_nonneg i) hpos
    (fun i j => Complex.normSq_nonneg _) hrow hcol hμ1 hl1
  have hdiag : ∀ j, ((Uᴴ * X' * U) j j).re = ∑ i, μ i * P i j := by
    intro j
    rw [hconj, diag_conj_diagonal_re]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrhs : ∑ j, ((Uᴴ * X' * U) j j).re * Real.log (lam j)
      = ∑ i, ∑ j, μ i * P i j * Real.log (lam j) := by
    simp_rw [hdiag, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hrhs]
  linarith

omit [DecidableEq n] in
/-- Loewner sandwich `a X ⪯ Y ⪯ b X` ⇒ bounds on diagonal entries after any congruence `V`. -/
theorem diag_conj_bounds {m : Type*} [Fintype m] {X Y : Matrix n n ℂ} {a b : ℝ}
    (ha : (Y - a • X).PosSemidef) (hb : (b • X - Y).PosSemidef) (V : Matrix n m ℂ) (j : m) :
    a * ((Vᴴ * X * V) j j).re ≤ ((Vᴴ * Y * V) j j).re ∧
      ((Vᴴ * Y * V) j j).re ≤ b * ((Vᴴ * X * V) j j).re := by
  have h1 := ((ha.conjTranspose_mul_mul_same V).diag_nonneg (i := j))
  have h2 := ((hb.conjTranspose_mul_mul_same V).diag_nonneg (i := j))
  have e1 : Vᴴ * (Y - a • X) * V = Vᴴ * Y * V - a • (Vᴴ * X * V) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Vᴴ * (b • X - Y) * V = b • (Vᴴ * X * V) - Vᴴ * Y * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e1] at h1
  rw [e2] at h2
  have r1 := (Complex.nonneg_iff.1 h1).1
  have r2 := (Complex.nonneg_iff.1 h2).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at r1 r2
  constructor <;> linarith

end Variance

#print axioms Variance.klein_vec
#print axioms Variance.klein
#print axioms Variance.diag_conj_bounds
