import Designs.KCopies.HilbertSchmidt.TraceMoments
import Designs.Model.Compose
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import RqcLean.Channel.Cascade.Register
import RqcLean.Matrix.Adjoint
import RqcLean.Probability.Integrable

/-!
# A Haar moment of two corners of a unitary

Let `i₀, i₁ : β → ι` be injective with disjoint ranges, and let `U₀₀` and `U₁₁` be the corresponding corners of a
unitary `U ∈ U(ι)`: `(U₀₀)_{y y'} = U_{i₀ y, i₀ y'}`, `(U₁₁)_{y y'} = U_{i₁ y, i₁ y'}`.

## Main result

* `integral_corner_pow_le`: `∫ |tr (U₁₁ U₀₀†)|^(2k) dU ≤ 4^k k!` for every `k` and every `β`.

## Proof

Let `C_W` act as `W ∈ U(β)` on the range of `i₁` and as the identity on its complement (`ctrl`). Replacing `U` by `C_W U`
does not change the Haar average and turns the trace into `tr (W M)`, where `M = U₁₁ U₀₀†` does not depend on `W`. So
one may average over `W` first, with `M` fixed. As a product of corners of unitaries `M` is a contraction, hence
`M = ∑_{i<4} c_i u_i` with unitary `u_i` and `|c_i| ≤ 1/2`. By convexity
`|tr (W M)|^(2k) ≤ 4^k · (1/4) ∑_i |tr (W u_i)|^(2k)`, and `∫ |tr (W u_i)|^(2k) dW = ∫ |tr W|^(2k) dW ≤ k!`
(`OrderLower.integral_norm_trace_pow_le`).
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.StrongRelativeOrder

open StrongDesign

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-! ## The moment for a fixed contraction -/

/-- A contraction is a combination of four unitaries with coefficients of modulus at most `1/2`. -/
theorem exists_four_unitary {M : Matrix β β ℂ} (hM : (1 - Mᴴ * M).PosSemidef) :
    ∃ u : Fin 4 → UG β, ∃ c : Fin 4 → ℂ, M = ∑ i, c i • (u i : Matrix β β ℂ) ∧ ∀ i, ‖c i‖ ≤ 1 / 2 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨u, c, h, hc⟩ := CStarAlgebra.exists_sum_four_unitary M
  exact ⟨u, c, h, fun i =>
    (hc i).trans (div_le_div_of_nonneg_right ((Rqc.Cascade.l2_opNorm_le_one_iff M).2 hM) (by norm_num))⟩

theorem norm_trace_mul_pow_le {M : Matrix β β ℂ} (hM : (1 - Mᴴ * M).PosSemidef) :
    ∃ u : Fin 4 → UG β, ∀ (W : Matrix β β ℂ) (k : ℕ),
      ‖(W * M).trace‖ ^ (2 * k) ≤ 4 ^ k * ∑ i, (1 / 4 : ℝ) * ‖(W * (u i : Matrix β β ℂ)).trace‖ ^ (2 * k) := by
  obtain ⟨u, c, h, hc⟩ := exists_four_unitary hM
  refine ⟨u, fun W k => ?_⟩
  have h1 : (W * M).trace = ∑ i, c i * (W * (u i : Matrix β β ℂ)).trace := by
    rw [h, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h2 : ‖(W * M).trace‖ ≤ ∑ i, (1 / 4 : ℝ) * (2 * ‖(W * (u i : Matrix β β ℂ)).trace‖) := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have h3 := mul_le_mul_of_nonneg_right (hc i) (norm_nonneg ((W * (u i : Matrix β β ℂ)).trace))
    linarith only [h3]
  have h4 : (∑ i, (1 / 4 : ℝ) * (2 * ‖(W * (u i : Matrix β β ℂ)).trace‖)) ^ (2 * k)
      ≤ ∑ i, (1 / 4 : ℝ) * (2 * ‖(W * (u i : Matrix β β ℂ)).trace‖) ^ (2 * k) :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (1 / 4 : ℝ))
      (fun i => 2 * ‖(W * (u i : Matrix β β ℂ)).trace‖) (fun _ _ => by norm_num)
      (by rw [Fin.sum_univ_four]; norm_num) (fun _ _ => mul_nonneg zero_le_two (norm_nonneg _)) (2 * k)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 (2 * k)).trans (h4.trans (le_of_eq ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num]
  ring

theorem continuous_norm_trace_mul (M : Matrix β β ℂ) (m : ℕ) :
    Continuous fun W : UG β => ‖((W : Matrix β β ℂ) * M).trace‖ ^ m :=
  (continuous_subtype_val.matrix_mul continuous_const).matrix_trace.norm.pow m

/-- **`∫ |tr (W M)|^(2k) dW ≤ 4^k k!`** for a contraction `M`. -/
theorem integral_norm_trace_mul_pow_le {M : Matrix β β ℂ} (hM : (1 - Mᴴ * M).PosSemidef) (k : ℕ) :
    ∫ W : UG β, ‖((W : Matrix β β ℂ) * M).trace‖ ^ (2 * k) ∂haar β ≤ 4 ^ k * (k.factorial : ℝ) := by
  obtain ⟨u, hu⟩ := norm_trace_mul_pow_le hM
  have hint : ∀ i : Fin 4, Integrable (fun W : UG β =>
      (1 / 4 : ℝ) * ‖((W : Matrix β β ℂ) * (u i : Matrix β β ℂ)).trace‖ ^ (2 * k)) (haar β) :=
    fun i => (Rqc.integrable_of_continuous _ (continuous_norm_trace_mul (u i : Matrix β β ℂ) (2 * k))).const_mul _
  have hone : ∀ i : Fin 4, ∫ W : UG β, ‖((W : Matrix β β ℂ) * (u i : Matrix β β ℂ)).trace‖ ^ (2 * k) ∂haar β
      ≤ (k.factorial : ℝ) := by
    intro i
    have h := integral_mul_right_eq_self (μ := haar β)
      (fun W : UG β => ‖(W : Matrix β β ℂ).trace‖ ^ (2 * k)) (u i)
    exact h.trans_le (OrderLower.integral_norm_trace_pow_le β k)
  calc ∫ W : UG β, ‖((W : Matrix β β ℂ) * M).trace‖ ^ (2 * k) ∂haar β
      ≤ ∫ W : UG β, (4 : ℝ) ^ k *
          ∑ i, (1 / 4 : ℝ) * ‖((W : Matrix β β ℂ) * (u i : Matrix β β ℂ)).trace‖ ^ (2 * k) ∂haar β :=
        integral_mono_of_nonneg (.of_forall fun W => pow_nonneg (norm_nonneg _) _)
          ((integrable_finsetSum _ fun i _ => hint i).const_mul _) (.of_forall fun W => hu _ k)
    _ = (4 : ℝ) ^ k * ∑ i, (1 / 4 : ℝ) *
          ∫ W : UG β, ‖((W : Matrix β β ℂ) * (u i : Matrix β β ℂ)).trace‖ ^ (2 * k) ∂haar β := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
        simp only [integral_const_mul]
    _ ≤ (4 : ℝ) ^ k * ∑ _i : Fin 4, (1 / 4 : ℝ) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hone i) (by norm_num)) (by positivity)
    _ = 4 ^ k * (k.factorial : ℝ) := by
        rw [Fin.sum_univ_four]
        ring

/-! ## Corners -/

/-- The isometry `|y⟩ ↦ |i y⟩`. -/
def inc (i : β → ι) : Matrix ι β ℂ := Matrix.of fun x y => if x = i y then 1 else 0

omit [Fintype β] [DecidableEq β] in
theorem inc_conjTranspose_mul_apply {γ : Type*} (i : β → ι) (A : Matrix ι γ ℂ) (y : β) (x : γ) :
    ((inc i)ᴴ * A) y x = A (i y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i y)]
  · simp [inc, Matrix.conjTranspose_apply]
  · intro z _ hz
    simp [inc, Matrix.conjTranspose_apply, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype β] [DecidableEq β] in
theorem mul_inc_apply {γ : Type*} (i : β → ι) (A : Matrix γ ι ℂ) (x : γ) (y : β) : (A * inc i) x y = A x (i y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i y)]
  · simp [inc]
  · intro z _ hz
    simp [inc, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype β] in
theorem inc_conjTranspose_mul_self {i : β → ι} (hi : Function.Injective i) : (inc i)ᴴ * inc i = 1 := by
  ext y y'
  rw [inc_conjTranspose_mul_apply]
  by_cases h : y = y'
  · subst h
    simp [inc]
  · have h' : i y ≠ i y' := fun e => h (hi e)
    simp [inc, Matrix.one_apply, h, h']

omit [Fintype β] [DecidableEq β] in
theorem inc_conjTranspose_mul_of_disjoint {i₀ i₁ : β → ι} (h : ∀ y y', i₀ y ≠ i₁ y') : (inc i₀)ᴴ * inc i₁ = 0 := by
  ext y y'
  rw [inc_conjTranspose_mul_apply]
  simp [inc, h y y']

/-- The corner `(y, y') ↦ U (i y) (i y')` of a matrix. -/
def corner (i : β → ι) (U : Matrix ι ι ℂ) : Matrix β β ℂ := (inc i)ᴴ * U * inc i

omit [Fintype β] [DecidableEq β] in
theorem corner_apply (i : β → ι) (U : Matrix ι ι ℂ) (y y' : β) : corner i U y y' = U (i y) (i y') := by
  rw [corner, mul_inc_apply, inc_conjTranspose_mul_apply]

omit [Fintype β] [DecidableEq β] in
theorem corner_conjTranspose (i : β → ι) (U : Matrix ι ι ℂ) : corner i Uᴴ = (corner i U)ᴴ := by
  unfold corner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- A corner of a unitary is a contraction. -/
theorem contraction_corner {i : β → ι} (hi : Function.Injective i) {V : Matrix ι ι ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) : (1 - (corner i V)ᴴ * corner i V).PosSemidef := by
  have hJ : (1 - (inc i)ᴴ * inc i).PosSemidef := by
    rw [inc_conjTranspose_mul_self hi, sub_self]
    exact PosSemidef.zero
  have hV' : (1 - Vᴴ * V).PosSemidef := by
    rw [Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hV, sub_self]
    exact PosSemidef.zero
  have h := Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul
    (Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul hV' hJ) hJ
  have e : (Vᴴ * inc i)ᴴ * inc i = corner i V := by
    unfold corner
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rwa [e] at h

/-- `U₁₁ U₀₀†` is a contraction. -/
theorem contraction_corner_mul {i₀ i₁ : β → ι} (h₀ : Function.Injective i₀) (h₁ : Function.Injective i₁)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (1 - (corner i₁ U * (corner i₀ U)ᴴ)ᴴ * (corner i₁ U * (corner i₀ U)ᴴ)).PosSemidef := by
  have hU' := Rqc.conjTranspose_mem_unitaryGroup hU
  have h := Rqc.Cascade.posSemidef_one_sub_conjTranspose_mul (contraction_corner h₁ hU') (contraction_corner h₀ hU')
  have e : (corner i₁ Uᴴ)ᴴ * corner i₀ Uᴴ = corner i₁ U * (corner i₀ U)ᴴ := by
    rw [corner_conjTranspose i₁, corner_conjTranspose i₀, Matrix.conjTranspose_conjTranspose]
  rwa [e] at h

omit [DecidableEq β] in
theorem sum_corner_eq_trace (i₀ i₁ : β → ι) (U : Matrix ι ι ℂ) :
    ∑ p : β × β, U (i₁ p.1) (i₁ p.2) * star (U (i₀ p.1) (i₀ p.2)) = (corner i₁ U * (corner i₀ U)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, corner_apply,
    Fintype.sum_prod_type]

/-! ## A unitary on one corner -/

/-- `W` on the range of the isometry `J`, and the identity on its complement. -/
def ctrl (J : Matrix ι β ℂ) (W : Matrix β β ℂ) : Matrix ι ι ℂ := J * W * Jᴴ + (1 - J * Jᴴ)

theorem conjTranspose_mul_ctrl {J : Matrix ι β ℂ} (hJ : Jᴴ * J = 1) (W : Matrix β β ℂ) :
    Jᴴ * ctrl J W = W * Jᴴ := by
  simp only [ctrl, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul, sub_self,
    add_zero]

omit [DecidableEq β] in
theorem conjTranspose_mul_ctrl_of_eq_zero {J₀ J : Matrix ι β ℂ} (h : J₀ᴴ * J = 0) (W : Matrix β β ℂ) :
    J₀ᴴ * ctrl J W = J₀ᴴ := by
  simp only [ctrl, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.zero_mul, sub_zero,
    zero_add]

theorem ctrl_mul {J : Matrix ι β ℂ} (hJ : Jᴴ * J = 1) (A B : Matrix β β ℂ) :
    ctrl J A * ctrl J B = ctrl J (A * B) := by
  have e : ∀ W : Matrix β β ℂ, ctrl J W = J * W * Jᴴ + (1 - J * Jᴴ) := fun _ => rfl
  have h1 : ctrl J A * ctrl J B = J * A * (Jᴴ * ctrl J B) + (ctrl J B - J * (Jᴴ * ctrl J B)) := by
    rw [e A, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (J * A) Jᴴ, Matrix.mul_assoc J Jᴴ]
  rw [h1, conjTranspose_mul_ctrl hJ B, e B, e (A * B)]
  simp only [← Matrix.mul_assoc]
  abel

omit [Fintype ι] [DecidableEq β] in
theorem ctrl_conjTranspose (J : Matrix ι β ℂ) (W : Matrix β β ℂ) : (ctrl J W)ᴴ = ctrl J Wᴴ := by
  simp only [ctrl, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem ctrl_mem_unitaryGroup {J : Matrix ι β ℂ} (hJ : Jᴴ * J = 1) {W : Matrix β β ℂ}
    (hW : W ∈ Matrix.unitaryGroup β ℂ) : ctrl J W ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, ctrl_conjTranspose, ctrl_mul hJ,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hW]
  simp only [ctrl, Matrix.mul_one]
  abel

theorem corner_ctrl_mul {i : β → ι} (hi : Function.Injective i) (W : Matrix β β ℂ) (U : Matrix ι ι ℂ) :
    corner i (ctrl (inc i) W * U) = W * corner i U := by
  unfold corner
  rw [← Matrix.mul_assoc (inc i)ᴴ (ctrl (inc i) W) U, conjTranspose_mul_ctrl (inc_conjTranspose_mul_self hi)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq β] in
theorem corner_ctrl_mul_of_disjoint {i₀ i₁ : β → ι} (h : ∀ y y', i₀ y ≠ i₁ y') (W : Matrix β β ℂ)
    (U : Matrix ι ι ℂ) : corner i₀ (ctrl (inc i₁) W * U) = corner i₀ U := by
  unfold corner
  rw [← Matrix.mul_assoc (inc i₀)ᴴ (ctrl (inc i₁) W) U,
    conjTranspose_mul_ctrl_of_eq_zero (inc_conjTranspose_mul_of_disjoint h)]

/-! ## The average -/

/-- `|tr (W U₁₁ U₀₀†)|^(2k)`. -/
def cornerPow (i₀ i₁ : β → ι) (k : ℕ) (W : UG β) (U : UG ι) : ℝ :=
  ‖((W : Matrix β β ℂ) * (corner i₁ (U : Matrix ι ι ℂ) * (corner i₀ (U : Matrix ι ι ℂ))ᴴ)).trace‖ ^ (2 * k)

theorem continuous_cornerPow (i₀ i₁ : β → ι) (k : ℕ) : Continuous (Function.uncurry (cornerPow i₀ i₁ k)) := by
  have hU : Continuous fun p : UG β × UG ι => (p.2 : Matrix ι ι ℂ) := continuous_subtype_val.comp continuous_snd
  have hc : ∀ i : β → ι, Continuous fun p : UG β × UG ι => corner i (p.2 : Matrix ι ι ℂ) := by
    intro i
    have hJ : Continuous fun _ : UG β × UG ι => (inc i)ᴴ := continuous_const
    have hJ' : Continuous fun _ : UG β × UG ι => inc i := continuous_const
    exact (hJ.matrix_mul hU).matrix_mul hJ'
  have hW : Continuous fun p : UG β × UG ι => (p.1 : Matrix β β ℂ) := continuous_subtype_val.comp continuous_fst
  exact (hW.matrix_mul ((hc i₁).matrix_mul (hc i₀).matrix_conjTranspose)).matrix_trace.norm.pow (2 * k)

/-- **The Haar moment of two corners**: `∫ |∑_{y, y'} U_{i₁ y, i₁ y'} conj U_{i₀ y, i₀ y'}|^(2k) dU ≤ 4^k k!`. -/
theorem integral_corner_pow_le (i₀ i₁ : β → ι) (h₀ : Function.Injective i₀) (h₁ : Function.Injective i₁)
    (h : ∀ y y', i₀ y ≠ i₁ y') (k : ℕ) :
    ∫ U : UG ι, ‖∑ p : β × β, (U : Matrix ι ι ℂ) (i₁ p.1) (i₁ p.2) *
      star ((U : Matrix ι ι ℂ) (i₀ p.1) (i₀ p.2))‖ ^ (2 * k) ∂haar ι ≤ 4 ^ k * (k.factorial : ℝ) := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ U : UG ι, ‖∑ p : β × β, (U : Matrix ι ι ℂ) (i₁ p.1) (i₁ p.2) *
    star ((U : Matrix ι ι ℂ) (i₀ p.1) (i₀ p.2))‖ ^ (2 * k) ∂haar ι := ⟨_, rfl⟩
  rw [← hI]
  -- invariance under `U ↦ C_W U`
  have hinv : ∀ W : UG β, I = ∫ U, cornerPow i₀ i₁ k W U ∂haar ι := by
    intro W
    have h2 := integral_mul_left_eq_self (μ := haar ι)
      (fun U : UG ι => ‖∑ p : β × β, (U : Matrix ι ι ℂ) (i₁ p.1) (i₁ p.2) *
        star ((U : Matrix ι ι ℂ) (i₀ p.1) (i₀ p.2))‖ ^ (2 * k))
      ⟨ctrl (inc i₁) (W : Matrix β β ℂ), ctrl_mem_unitaryGroup (inc_conjTranspose_mul_self h₁) W.2⟩
    refine hI.trans (h2.symm.trans (integral_congr_ae (.of_forall fun U => ?_)))
    change ‖∑ p : β × β, (ctrl (inc i₁) (W : Matrix β β ℂ) * (U : Matrix ι ι ℂ)) (i₁ p.1) (i₁ p.2) *
        star ((ctrl (inc i₁) (W : Matrix β β ℂ) * (U : Matrix ι ι ℂ)) (i₀ p.1) (i₀ p.2))‖ ^ (2 * k)
      = ‖((W : Matrix β β ℂ) * (corner i₁ (U : Matrix ι ι ℂ) * (corner i₀ (U : Matrix ι ι ℂ))ᴴ)).trace‖ ^ (2 * k)
    rw [sum_corner_eq_trace, corner_ctrl_mul h₁, corner_ctrl_mul_of_disjoint h, Matrix.mul_assoc]
  calc I = ∫ _W : UG β, I ∂haar β := by rw [integral_const, probReal_univ, one_smul]
    _ = ∫ W : UG β, ∫ U : UG ι, cornerPow i₀ i₁ k W U ∂haar ι ∂haar β := integral_congr_ae (.of_forall hinv)
    _ = ∫ U : UG ι, ∫ W : UG β, cornerPow i₀ i₁ k W U ∂haar β ∂haar ι :=
        integral_integral_swap (Rqc.integrable_of_continuous _ (continuous_cornerPow i₀ i₁ k))
    _ ≤ ∫ _U : UG ι, (4 : ℝ) ^ k * (k.factorial : ℝ) ∂haar ι :=
        integral_mono_of_nonneg (.of_forall fun U => integral_nonneg fun W => pow_nonneg (norm_nonneg _) _)
          (integrable_const _)
          (.of_forall fun U => integral_norm_trace_mul_pow_le (contraction_corner_mul h₀ h₁ U.2) k)
    _ = 4 ^ k * (k.factorial : ℝ) := by rw [integral_const, probReal_univ, one_smul]

end StrongKDesign.StrongRelativeOrder

end
