import ExactEntropy.CChannel.PivotFacts
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deterministic algebra of the pivot of `U diag(1 + c) U†`

Lemma `schur` of `exact_entropy_pivot.tex`. With `Ct := U diag(c) U†` (`|c_i| ≤ ε < 1`), `C' := Ct_[k]` (top-left
`k × k` block) and `b` the part of column `k` of `Ct` above the diagonal:

* `pivA_quad_norm_le`, `pivA_topLeft_quad_norm_le`: `|x† Ct x| ≤ ε |x|²` and the same for the compression `C'`;
* `pivA_colAbove_normSq_le`: `|b|² ≤ ε²`;
* `pivA_pivot_identity`: `π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − R`, `R := b† C'² (1 + C')⁻¹ b`;
* `pivA_R_bounds`: `0 ≤ R ≤ ε²/(1−ε) |b|²`;
* `pivA_schurPivot_mem`: `1 − 2ε ≤ π_k(1 + Ct) ≤ 1 + 2ε` for `ε ≤ 1/4`;
* `pivA_continuous_schurPivot` and integrability of `π_k^n`, `log π_k` against Haar measure.

All squared norms are written `∑ i, ‖x i‖ ^ 2`; quadratic forms `star x ⬝ᵥ A *ᵥ x`.
-/

open Matrix MeasureTheory

namespace CChannel

noncomputable section

set_option linter.unusedSectionVars false

/-- `Ct = U diag(c) U†` -/
abbrev pivCt {d : ℕ} (U : HaarTwirl.UG d) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  HaarTwirl.cj U (diagonal fun i => (c i : ℂ))

/-! ## Generic vector facts -/

section generic

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma pivA_dot_self (x : n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

lemma pivA_re_dot_self (x : n → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  rw [pivA_dot_self, Complex.ofReal_re]

lemma pivA_normSq_nonneg (x : n → ℂ) : 0 ≤ ∑ i, ‖x i‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `Mᴴ M = 1` preserves the Euclidean norm -/
lemma pivA_norm_mulVec_of_isometry (M : Matrix n n ℂ) (hM : Mᴴ * M = 1) (x : n → ℂ) :
    ∑ i, ‖(M *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← pivA_re_dot_self, ← pivA_re_dot_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM,
    one_mulVec]

/-- `2 t Re(x† y) ≤ t² |x|² + |y|²` -/
lemma pivA_two_mul_re_le (x y : n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * (star x ⬝ᵥ y).re ≤ t ^ 2 * ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (star x i * y i).re ≤ ‖x i‖ * ‖y i‖ := by
    calc (star x i * y i).re ≤ ‖star x i * y i‖ := Complex.re_le_norm _
      _ = ‖x i‖ * ‖y i‖ := by rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (t * ‖x i‖ - ‖y i‖), mul_le_mul_of_nonneg_left h1 ht]

/-- `1 + A` is invertible when `|x† A x| ≤ ε |x|²` with `ε < 1` -/
lemma pivA_det_ne_zero (A : Matrix n n ℂ) {ε : ℝ} (hε1 : ε < 1)
    (hq : ∀ x : n → ℂ, |(star x ⬝ᵥ A *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2) : (1 + A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := (exists_mulVec_eq_zero_iff).2 h
  have h0 : star v ⬝ᵥ (1 + A) *ᵥ v = 0 := by rw [hAv, dotProduct_zero]
  rw [add_mulVec, one_mulVec, dotProduct_add] at h0
  have h1 := congrArg Complex.re h0
  rw [Complex.add_re, pivA_re_dot_self, Complex.zero_re] at h1
  have h2 := hq v
  have hS := pivA_normSq_nonneg v
  have hS0 : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have := neg_abs_le (star v ⬝ᵥ A *ᵥ v).re
    nlinarith
  apply hv
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).1 hS0 i (Finset.mem_univ _)
  simpa using this

/-- `0 ≤ b† A² (1+A)⁻¹ b ≤ |A b|² / (1 − ε)` for Hermitian `A` with `|x† A x| ≤ ε |x|²`, `ε < 1` -/
lemma pivA_R_generic (A : Matrix n n ℂ) (hH : Matrix.IsHermitian A) {ε : ℝ} (hε1 : ε < 1)
    (hq : ∀ x : n → ℂ, |(star x ⬝ᵥ A *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2) (b : n → ℂ) :
    0 ≤ (star b ⬝ᵥ (A * A * (1 + A)⁻¹) *ᵥ b).re ∧
      (star b ⬝ᵥ (A * A * (1 + A)⁻¹) *ᵥ b).re ≤ (∑ i, ‖(A *ᵥ b) i‖ ^ 2) / (1 - ε) := by
  have hdet : IsUnit (1 + A).det := isUnit_iff_ne_zero.2 (pivA_det_ne_zero A hε1 hq)
  have h1 : (1 + A) * (1 + A)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h2 : (1 + A)⁻¹ * (1 + A) = 1 := nonsing_inv_mul _ hdet
  set B := 1 + A with hB
  set Bi := B⁻¹
  have hcomm : A * Bi = Bi * A := by
    have hAB : A * B = B * A := by rw [hB]; noncomm_ring
    calc A * Bi = Bi * B * A * Bi := by rw [h2, Matrix.one_mul]
      _ = Bi * (A * B) * Bi := by rw [hAB]; simp only [Matrix.mul_assoc]
      _ = Bi * A * (B * Bi) := by simp only [Matrix.mul_assoc]
      _ = Bi * A := by rw [h1, Matrix.mul_one]
  set w := A *ᵥ b with hw
  set z := Bi *ᵥ w with hz
  have hBz : B *ᵥ z = w := by rw [hz, mulVec_mulVec, h1, one_mulVec]
  have e1 : (A * A * Bi) *ᵥ b = A *ᵥ z := by
    rw [Matrix.mul_assoc, hcomm, hz, hw, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have e2 : star b ⬝ᵥ A *ᵥ z = star w ⬝ᵥ z := by
    rw [dotProduct_mulVec, hw, star_mulVec, hH.eq]
  have e3 : star w ⬝ᵥ z = star z ⬝ᵥ B *ᵥ z := by
    rw [← hBz, star_mulVec, ← dotProduct_mulVec]
    congr 2
    rw [hB, conjTranspose_add, conjTranspose_one, hH.eq]
  have hRw : star b ⬝ᵥ (A * A * Bi) *ᵥ b = star w ⬝ᵥ z := by rw [e1, e2]
  have hR : star b ⬝ᵥ (A * A * Bi) *ᵥ b = star z ⬝ᵥ z + star z ⬝ᵥ A *ᵥ z := by
    rw [hRw, e3, hB, add_mulVec, one_mulVec, dotProduct_add]
  set Z := ∑ i, ‖z i‖ ^ 2
  set W := ∑ i, ‖w i‖ ^ 2
  set R := (star b ⬝ᵥ (A * A * Bi) *ᵥ b).re with hRdef
  have hZ : 0 ≤ Z := pivA_normSq_nonneg z
  have hlow : (1 - ε) * Z ≤ R := by
    rw [hRdef, hR, Complex.add_re, pivA_re_dot_self]
    have := hq z
    have := neg_abs_le (star z ⬝ᵥ A *ᵥ z).re
    nlinarith
  have hs : 0 < 1 - ε := by linarith
  refine ⟨le_trans (mul_nonneg hs.le hZ) hlow, ?_⟩
  have hamgm := pivA_two_mul_re_le w z (le_of_lt (one_div_pos.2 hs))
  rw [← hRw, ← hRdef] at hamgm
  rw [le_div_iff₀ hs]
  -- `2R/s ≤ W/s² + Z`, `s Z ≤ R`
  have key : 2 * R * (1 - ε) ≤ W + Z * (1 - ε) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hamgm (sq_nonneg (1 - ε))
    field_simp at this
    nlinarith
  nlinarith

end generic

/-! ## Compressions to the top-left `k × k` block -/

section compression

variable {d : ℕ}

/-- extension by zero of `v : Fin k → ℂ` to `Fin d` (the isometric inclusion `J`) -/
def pivExt (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) : Fin d → ℂ := Function.extend (Fin.castLE hk) v 0

lemma pivA_ext_castLE (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) (i : Fin k) :
    pivExt k hk v (Fin.castLE hk i) = v i :=
  (Fin.castLE_injective hk).extend_apply v 0 i

lemma pivA_ext_of_not_mem (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) (j : Fin d)
    (hj : j ∉ Set.range (Fin.castLE hk)) : pivExt k hk v j = 0 := by
  unfold pivExt
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hj ⟨a, ha⟩)]
  rfl

lemma pivA_sum_castLE {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : k ≤ d) (h : Fin d → M)
    (h0 : ∀ j ∉ Set.range (Fin.castLE hk), h j = 0) :
    ∑ j, h j = ∑ i : Fin k, h (Fin.castLE hk i) :=
  (Fintype.sum_of_injective _ (Fin.castLE_injective hk) _ h h0 (fun _ => rfl)).symm

lemma pivA_sum_castLE_le (k : ℕ) (hk : k ≤ d) (g : Fin d → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i : Fin k, g (Fin.castLE hk i) ≤ ∑ j, g j := by
  classical
  rw [Fintype.sum_of_injective _ (Fin.castLE_injective hk) _
    (fun j => if j ∈ Set.range (Fin.castLE hk) then g j else 0) (fun j hj => by rw [ite_eq_right_iff]; exact fun h => absurd h hj)
    (fun i => by simp)]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp [hg j]

lemma pivA_ext_normSq (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) :
    ∑ j, ‖pivExt k hk v j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [pivA_sum_castLE k hk _ (fun j hj => by simp [pivA_ext_of_not_mem k hk v j hj])]
  simp only [pivA_ext_castLE]

lemma pivA_topLeft_mulVec (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin k → ℂ)
    (i : Fin k) : (topLeft k hk M *ᵥ v) i = (M *ᵥ pivExt k hk v) (Fin.castLE hk i) := by
  simp only [mulVec, dotProduct]
  rw [pivA_sum_castLE k hk _ (fun j hj => by simp [pivA_ext_of_not_mem k hk v j hj])]
  simp only [pivA_ext_castLE, topLeft]

lemma pivA_topLeft_quad (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) (u : Fin k → ℂ) :
    star u ⬝ᵥ topLeft k hk M *ᵥ u = star (pivExt k hk u) ⬝ᵥ M *ᵥ pivExt k hk u := by
  conv_rhs => rw [dotProduct, pivA_sum_castLE k hk _
    (fun j hj => by simp [Pi.star_apply, pivA_ext_of_not_mem k hk u j hj])]
  simp only [dotProduct, Pi.star_apply, pivA_ext_castLE, pivA_topLeft_mulVec]

lemma pivA_colAbove_eq (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin k) :
    colAbove k hk M i = (M *ᵥ Pi.single ⟨k, hk⟩ 1) (Fin.castLE hk.le i) := by
  rw [mulVec_single_one]; rfl

lemma pivA_topLeft_one_add (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    topLeft k hk (1 + M) = 1 + topLeft k hk M := by
  ext i j
  simp only [topLeft, Matrix.add_apply, Matrix.one_apply, Fin.castLE_inj]

lemma pivA_colAbove_one_add (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    colAbove k hk (1 + M) = colAbove k hk M := by
  ext i
  have hne : Fin.castLE hk.le i ≠ ⟨k, hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castLE] at this
    exact absurd this (Nat.ne_of_lt i.isLt)
  simp [colAbove, hne]

lemma pivA_single_normSq (j : Fin d) : ∑ i, ‖(Pi.single j (1 : ℂ) : Fin d → ℂ) i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma pivA_star_single (j : Fin d) : star (Pi.single j (1 : ℂ) : Fin d → ℂ) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end compression

/-! ## The matrix `Ct = U diag(c) U†` -/

section Ct

variable {d : ℕ} (U : HaarTwirl.UG d) (c : Fin d → ℝ)

lemma pivA_star_U_mul : star (U : Matrix (Fin d) (Fin d) ℂ) * U = 1 := Unitary.coe_star_mul_self U

lemma pivA_U_mul_star : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
  Unitary.coe_mul_star_self U

lemma pivA_normSq_U (x : Fin d → ℂ) :
    ∑ i, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  pivA_norm_mulVec_of_isometry _ (by rw [← star_eq_conjTranspose, pivA_star_U_mul]) x

lemma pivA_normSq_starU (x : Fin d → ℂ) :
    ∑ i, ‖(star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  pivA_norm_mulVec_of_isometry _ (by rw [← star_eq_conjTranspose, star_star, pivA_U_mul_star]) x

lemma pivA_Ct_mulVec (x : Fin d → ℂ) :
    pivCt U c *ᵥ x = (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      (fun i => (c i : ℂ) * (star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i) := by
  simp only [pivCt, HaarTwirl.cj, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal]

/-- `x† Ct x = Σ c_i |(U† x)_i|²` -/
lemma pivA_quad_eq (x : Fin d → ℂ) :
    star x ⬝ᵥ pivCt U c *ᵥ x =
      ((∑ i, c i * ‖(star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [pivA_Ct_mulVec, dotProduct_mulVec]
  have : star x ᵥ* (U : Matrix (Fin d) (Fin d) ℂ) = star (star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) := by
    rw [star_mulVec, star_eq_conjTranspose (U : Matrix (Fin d) (Fin d) ℂ), conjTranspose_conjTranspose]
  rw [this]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul']

theorem pivA_Ct_isHermitian : Matrix.IsHermitian (pivCt U c) := by
  have hD : Matrix.IsHermitian (diagonal fun i => (c i : ℂ)) :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  have := isHermitian_mul_mul_conjTranspose (U : Matrix (Fin d) (Fin d) ℂ) hD
  rwa [← star_eq_conjTranspose] at this

theorem pivA_topLeft_isHermitian (k : ℕ) (hk : k ≤ d) :
    Matrix.IsHermitian (topLeft k hk (pivCt U c)) :=
  (pivA_Ct_isHermitian U c).submatrix (Fin.castLE hk)

variable {ε : ℝ}

/-- `|Re x† Ct x| ≤ ε |x|²` -/
theorem pivA_quad_re_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ pivCt U c *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2 := by
  rw [pivA_quad_eq, Complex.ofReal_re, ← pivA_normSq_starU U x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, abs_norm]
  exact mul_le_mul_of_nonneg_right (hε i) (sq_nonneg _)

/-- `|x† Ct x| ≤ ε |x|²` (the form is real) -/
theorem pivA_quad_norm_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    ‖star x ⬝ᵥ pivCt U c *ᵥ x‖ ≤ ε * ∑ i, ‖x i‖ ^ 2 := by
  have h := pivA_quad_re_le U c hε x
  rw [pivA_quad_eq, Complex.ofReal_re] at h
  rw [pivA_quad_eq, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- `|Ct x|² ≤ ε² |x|²` -/
theorem pivA_mulVec_normSq_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    ∑ i, ‖(pivCt U c *ᵥ x) i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  rw [pivA_Ct_mulVec, pivA_normSq_U, ← pivA_normSq_starU U x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hε i) 2) (sq_nonneg _)

/-- compression: `|Re u† C' u| ≤ ε |u|²` -/
theorem pivA_topLeft_quad_re_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    |(star u ⬝ᵥ topLeft k hk (pivCt U c) *ᵥ u).re| ≤ ε * ∑ i, ‖u i‖ ^ 2 := by
  rw [pivA_topLeft_quad, ← pivA_ext_normSq k hk u]
  exact pivA_quad_re_le U c hε _

/-- compression: `|u† C' u| ≤ ε |u|²` -/
theorem pivA_topLeft_quad_norm_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    ‖star u ⬝ᵥ topLeft k hk (pivCt U c) *ᵥ u‖ ≤ ε * ∑ i, ‖u i‖ ^ 2 := by
  rw [pivA_topLeft_quad, ← pivA_ext_normSq k hk u]
  exact pivA_quad_norm_le U c hε _

/-- compression: `|C' u|² ≤ ε² |u|²` -/
theorem pivA_topLeft_mulVec_normSq_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    ∑ i, ‖(topLeft k hk (pivCt U c) *ᵥ u) i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
  simp only [pivA_topLeft_mulVec]
  refine (pivA_sum_castLE_le k hk (fun j => ‖(pivCt U c *ᵥ pivExt k hk u) j‖ ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [← pivA_ext_normSq k hk u]
  exact pivA_mulVec_normSq_le U c hε _

/-- `|b|² ≤ ε²` -/
theorem pivA_colAbove_normSq_le (hε : ∀ i, |c i| ≤ ε) (k : ℕ) (hk : k < d) :
    ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤ ε ^ 2 := by
  simp only [pivA_colAbove_eq]
  refine (pivA_sum_castLE_le k hk.le (fun j => ‖(pivCt U c *ᵥ Pi.single ⟨k, hk⟩ 1) j‖ ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  refine (pivA_mulVec_normSq_le U c hε _).trans (le_of_eq ?_)
  rw [pivA_single_normSq, mul_one]

/-- `|Re Ct_jj| ≤ ε` -/
theorem pivA_diag_re_le (hε : ∀ i, |c i| ≤ ε) (j : Fin d) : |(pivCt U c j j).re| ≤ ε := by
  have h := pivA_quad_re_le U c hε (Pi.single j 1)
  rwa [pivA_star_single, single_one_dotProduct, mulVec_single_one, pivA_single_normSq, mul_one] at h

/-- the `y`-form: `U diag(1 + c) U† = 1 + Ct` -/
theorem pivA_cj_one_add :
    HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ)) = 1 + pivCt U c := by
  have : (diagonal fun i => ((1 + c i : ℝ) : ℂ)) = 1 + diagonal fun i => (c i : ℂ) := by
    rw [← diagonal_one, diagonal_add]
    congr 1
    ext i
    simp
  rw [this, pivCt, HaarTwirl.cj, HaarTwirl.cj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    pivA_U_mul_star]

end Ct

/-! ## The pivot identity and bounds -/

section pivot

variable {d : ℕ}

/-- Schur-complement identity for any `Ct` with `1 + C'` invertible:
`π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − b† C'² (1 + C')⁻¹ b` (real parts) -/
theorem pivA_pivot_identity_gen (k : ℕ) (hk : k < d) (Ct : Matrix (Fin d) (Fin d) ℂ)
    (hdet : (1 + topLeft k hk.le Ct).det ≠ 0) :
    schurPivot k hk (1 + Ct) - 1 =
      (Ct ⟨k, hk⟩ ⟨k, hk⟩).re - ∑ i, ‖colAbove k hk Ct i‖ ^ 2
        + (star (colAbove k hk Ct) ⬝ᵥ topLeft k hk.le Ct *ᵥ colAbove k hk Ct).re
        - (star (colAbove k hk Ct) ⬝ᵥ (topLeft k hk.le Ct * topLeft k hk.le Ct *
            (1 + topLeft k hk.le Ct)⁻¹) *ᵥ colAbove k hk Ct).re := by
  unfold schurPivot
  rw [pivA_topLeft_one_add, pivA_colAbove_one_add]
  set C' := topLeft k hk.le Ct
  set b := colAbove k hk Ct
  have h1 : (1 + C') * (1 + C')⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hinv : (1 + C')⁻¹ = 1 - C' + C' * C' * (1 + C')⁻¹ := by
    generalize (1 + C')⁻¹ = X at h1 ⊢
    have : C' * C' * X = (C' - 1) * ((1 + C') * X) + X := by noncomm_ring
    rw [this, h1]
    noncomm_ring
  conv_lhs => rw [hinv]
  rw [add_mulVec, sub_mulVec, one_mulVec, dotProduct_add, dotProduct_sub]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.add_re, Complex.one_re,
    pivA_re_dot_self]
  ring

variable (U : HaarTwirl.UG d) (c : Fin d → ℝ) {ε : ℝ}

/-- `1 + C'` is invertible -/
theorem pivA_det_topLeft_ne_zero (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k ≤ d) :
    (1 + topLeft k hk (pivCt U c)).det ≠ 0 :=
  pivA_det_ne_zero _ hε1 (pivA_topLeft_quad_re_le U c k hk hε)

/-- **Lemma schur (ii)**: `π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − R` -/
theorem pivA_pivot_identity (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    schurPivot k hk (1 + pivCt U c) - 1 =
      (pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re - ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2
        + (star (colAbove k hk (pivCt U c)) ⬝ᵥ topLeft k hk.le (pivCt U c) *ᵥ
            colAbove k hk (pivCt U c)).re
        - (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re :=
  pivA_pivot_identity_gen k hk _ (pivA_det_topLeft_ne_zero U c hε hε1 k hk.le)

/-- **Lemma schur (iii)**: `0 ≤ R ≤ ε²/(1−ε) |b|²` -/
theorem pivA_R_bounds (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    0 ≤ (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re ∧
    (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re
      ≤ ε ^ 2 / (1 - ε) * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := by
  obtain ⟨h0, h1⟩ := pivA_R_generic _ (pivA_topLeft_isHermitian U c k hk.le) hε1
    (pivA_topLeft_quad_re_le U c k hk.le hε) (colAbove k hk (pivCt U c))
  refine ⟨h0, h1.trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (pivA_topLeft_mulVec_normSq_le U c k hk.le hε _)
    (by linarith)

/-- the pivot of `1 + Ct` lies in `[1 − 2ε, 1 + ε]` for `ε ≤ 1/4` -/
theorem pivA_schurPivot_mem' (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 - 2 * ε ≤ schurPivot k hk (1 + pivCt U c) ∧ schurPivot k hk (1 + pivCt U c) ≤ 1 + ε := by
  have hε1 : ε < 1 := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ⟨k, hk⟩)
  have hid := pivA_pivot_identity U c hε hε1 k hk
  have ha := abs_le.1 (pivA_diag_re_le U c hε ⟨k, hk⟩)
  have hB := pivA_colAbove_normSq_le U c hε k hk
  have hB0 := pivA_normSq_nonneg (colAbove k hk (pivCt U c))
  have hq := abs_le.1 (pivA_topLeft_quad_re_le U c k hk.le hε (colAbove k hk (pivCt U c)))
  obtain ⟨hR0, hR1⟩ := pivA_R_bounds U c hε hε1 k hk
  have hc : ε ^ 2 / (1 - ε) ≤ 1 / 12 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hR2 := hR1.trans (mul_le_mul_of_nonneg_right hc hB0)
  have hεB : ε * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤
      1 / 4 * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := mul_le_mul_of_nonneg_right hε4 hB0
  have hεB' : ε * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤
      ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := by linarith
  have hε2 : ε ^ 2 ≤ ε / 4 := by nlinarith
  constructor <;> linarith

/-- **the pivot interval**: `1 − 2ε ≤ π_k(1 + Ct) ≤ 1 + 2ε` for `ε ≤ 1/4` -/
theorem pivA_schurPivot_mem (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 - 2 * ε ≤ schurPivot k hk (1 + pivCt U c) ∧ schurPivot k hk (1 + pivCt U c) ≤ 1 + 2 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ⟨k, hk⟩)
  obtain ⟨h1, h2⟩ := pivA_schurPivot_mem' U c hε hε4 k hk
  exact ⟨h1, by linarith⟩

/-- the same in the `y`-form used by `PivotFacts.psi_emLabel` -/
theorem pivA_schurPivot_mem_y (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 - 2 * ε ≤ schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) ∧
      schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) ≤ 1 + 2 * ε := by
  rw [pivA_cj_one_add]
  exact pivA_schurPivot_mem U c hε hε4 k hk

theorem pivA_schurPivot_pos (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 / 2 ≤ schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) := by
  have := (pivA_schurPivot_mem_y U c hε hε4 k hk).1
  linarith

end pivot

/-! ## Continuity and integrability over `U(d)` -/

section integrability

variable {d : ℕ}

/-- continuity of `U ↦ π_k(U D U†)` whenever the top-left `k × k` block stays invertible -/
theorem pivA_continuous_schurPivot_of_det (D : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : k < d)
    (hdet : ∀ U : HaarTwirl.UG d, (topLeft k hk.le (HaarTwirl.cj U D)).det ≠ 0) :
    Continuous fun U : HaarTwirl.UG d => schurPivot k hk (HaarTwirl.cj U D) := by
  have hM : Continuous fun U : HaarTwirl.UG d => HaarTwirl.cj U D := HaarTwirl.continuous_conj D
  have hT : Continuous fun U : HaarTwirl.UG d => topLeft k hk.le (HaarTwirl.cj U D) :=
    continuous_matrix fun i j => hM.matrix_elem _ _
  have hb : Continuous fun U : HaarTwirl.UG d => colAbove k hk (HaarTwirl.cj U D) :=
    continuous_pi fun i => hM.matrix_elem _ _
  have hI : Continuous fun U : HaarTwirl.UG d => (topLeft k hk.le (HaarTwirl.cj U D))⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro U
    exact ContinuousAt.comp (g := Inv.inv)
      (f := fun U : HaarTwirl.UG d => topLeft k hk.le (HaarTwirl.cj U D))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ (hdet U))))
      hT.continuousAt
  unfold schurPivot
  exact Complex.continuous_re.comp ((hM.matrix_elem _ _).sub (hb.star.dotProduct (hI.matrix_mulVec hb)))

variable (c : Fin d → ℝ) {ε : ℝ}

/-- `U ↦ π_k(U diag(1 + c) U†)` is continuous on `U(d)` -/
theorem pivA_continuous_schurPivot (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    Continuous fun U : HaarTwirl.UG d =>
      schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) := by
  refine pivA_continuous_schurPivot_of_det _ k hk fun U => ?_
  rw [pivA_cj_one_add, pivA_topLeft_one_add]
  exact pivA_det_topLeft_ne_zero U c hε hε1 k hk.le

theorem pivA_integrable_schurPivot (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    Integrable (fun U : HaarTwirl.UG d =>
      schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ)))) HaarTwirl.haarU :=
  (pivA_continuous_schurPivot c hε hε1 k hk).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- integrability of every real power `π_k^n` (`n : ℝ` arbitrary; the pivot is `≥ 1/2`) -/
theorem pivA_integrable_rpow (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) (n : ℝ) :
    Integrable (fun U : HaarTwirl.UG d =>
      schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) ^ n)
      HaarTwirl.haarU :=
  ((pivA_continuous_schurPivot c hε (by linarith) k hk).rpow_const fun U =>
    Or.inl (by have := pivA_schurPivot_pos U c hε hε4 k hk; positivity)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- integrability of `log π_k` -/
theorem pivA_integrable_log (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    Integrable (fun U : HaarTwirl.UG d =>
      Real.log (schurPivot k hk (HaarTwirl.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ)))))
      HaarTwirl.haarU :=
  ((pivA_continuous_schurPivot c hε (by linarith) k hk).log fun U =>
    (by have := pivA_schurPivot_pos U c hε hε4 k hk; positivity)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end integrability

end

end CChannel

#print axioms CChannel.pivA_quad_norm_le
#print axioms CChannel.pivA_topLeft_quad_norm_le
#print axioms CChannel.pivA_colAbove_normSq_le
#print axioms CChannel.pivA_pivot_identity
#print axioms CChannel.pivA_R_bounds
#print axioms CChannel.pivA_schurPivot_mem
#print axioms CChannel.pivA_schurPivot_mem_y
#print axioms CChannel.pivA_cj_one_add
#print axioms CChannel.pivA_continuous_schurPivot
#print axioms CChannel.pivA_integrable_rpow
#print axioms CChannel.pivA_integrable_log
