import Designs.TwoCopies.VoterReduction.MixedMain

/-!
# Strong designs, mixed types: the optimal experiments

Ingredients for the experiments that attain the bound of Theorem 1 (mixed types):

* `cc = √(q^n)` and the maximally entangled vector `omega0 z = [z.1 = z.2]`;
* the Bell-type families `bellA s = (P_s(a, i) / cc)_{(a,i)}` and `bellT s = (P_s(i, a) / cc)_{(a,i)}`, orthonormal
  (`orth_bellA`, `orth_bellT`);
* `mkExp φ V`: the experiment with state `|φ⟩⟨φ|`, unitary `V` and the trivial effect `E = 0`;
* `swapMat`, the swap of two registers, unitary (`swapMat_mem_unitary`);
* `cond_of_vectors`: `(W R) |φ⟩⟨φ| (W R)† = [s = s₀] |W φ₀⟩⟨W φ₀|` when `R φ = [s = s₀] φ₀`.
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ} [NeZero q]

/-- `√(q^n)` as a complex number. -/
def cc (n q : ℕ) : ℂ := ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ)

omit [NeZero q] in
theorem cc_mul_cc : cc n q * cc n q = (q : ℂ) ^ n := by
  unfold cc
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

theorem cc_ne_zero : cc n q ≠ 0 := by
  intro h
  have := cc_mul_cc (n := n) (q := q)
  rw [h, mul_zero] at this
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)) this.symm

omit [NeZero q] in
theorem star_cc : star (cc n q) = cc n q := by
  unfold cc
  exact Complex.conj_ofReal _

theorem sum_star_pauli_mul (t s : PString n q) :
    ∑ z : Reg n q × Reg n q, star (pauli t z.1 z.2) * pauli s z.1 z.2 = if t = s then (q : ℂ) ^ n else 0 := by
  have h := Rqc.trace_conjTranspose_pauliStr_mul t s
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

theorem sum_star_pauli_mul_swap (t s : PString n q) :
    ∑ z : Reg n q × Reg n q, star (pauli t z.2 z.1) * pauli s z.2 z.1 = if t = s then (q : ℂ) ^ n else 0 := by
  rw [← sum_star_pauli_mul t s, ← Equiv.sum_comp (Equiv.prodComm (Reg n q) (Reg n q))]
  rfl

/-- The vector `(P_s(a, i) / √(q^n))_{(a, i)}`. -/
def bellA (s : PString n q) : Reg n q × Reg n q → ℂ := fun z => pauli s z.1 z.2 / cc n q

/-- The vector `(P_s(i, a) / √(q^n))_{(a, i)}`. -/
def bellT (s : PString n q) : Reg n q × Reg n q → ℂ := fun z => pauli s z.2 z.1 / cc n q

theorem orth_bellA : Orth (bellA (n := n) (q := q)) := by
  intro t s
  have h : ∀ z : Reg n q × Reg n q, star (bellA t z) * bellA s z =
      (cc n q * cc n q)⁻¹ * (star (pauli t z.1 z.2) * pauli s z.1 z.2) := by
    intro z
    simp only [bellA, star_div₀, star_cc]
    field_simp [cc_ne_zero (n := n) (q := q)]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_star_pauli_mul, cc_mul_cc]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · simp

theorem orth_bellT : Orth (bellT (n := n) (q := q)) := by
  intro t s
  have h : ∀ z : Reg n q × Reg n q, star (bellT t z) * bellT s z =
      (cc n q * cc n q)⁻¹ * (star (pauli t z.2 z.1) * pauli s z.2 z.1) := by
    intro z
    simp only [bellT, star_div₀, star_cc]
    field_simp [cc_ne_zero (n := n) (q := q)]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_star_pauli_mul_swap, cc_mul_cc]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · simp

/-- The maximally entangled vector (unnormalised). -/
def omega0 (n q : ℕ) : Reg n q × Reg n q → ℂ := fun z => if z.1 = z.2 then 1 else 0

theorem sum_omega0 : ∑ z : Reg n q × Reg n q, (omega0 n q z / cc n q) * star (omega0 n q z / cc n q) = 1 := by
  have h : ∀ z : Reg n q × Reg n q, (omega0 n q z / cc n q) * star (omega0 n q z / cc n q) =
      (cc n q * cc n q)⁻¹ * (if z.1 = z.2 then 1 else 0) := by
    intro z
    simp only [omega0, star_div₀, star_cc]
    split_ifs <;> field_simp [cc_ne_zero (n := n) (q := q)] <;> simp
  simp_rw [h]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [cc_mul_cc]
  have : (Fintype.card (Reg n q) : ℂ) = (q : ℂ) ^ n := by simp
  rw [this]
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q)))

/-- The experiment with state `|φ⟩⟨φ|`, unitary `V` and effect `0`. -/
def mkExp {α : Type} [Fintype α] [DecidableEq α] (φ : Reg n q × α → ℂ)
    (hφ : ∑ z, φ z * star (φ z) = 1) (V : Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (hV : V ∈ unitary (Matrix (Reg n q × α) (Reg n q × α) ℂ)) : Experiment n q α where
  ρ := proj φ
  ρ_psd := proj_posSemidef φ
  ρ_trace := by rw [proj_trace, hφ]
  V := V
  V_unitary := hV
  E := 0
  E_psd := Matrix.PosSemidef.zero
  E_le_one := by simpa using Matrix.PosSemidef.one

theorem cond_of_vectors {B : Type*} [Fintype B] [DecidableEq B] {σ : Type*} [DecidableEq σ]
    (W : σ → Matrix B B ℂ) (R : σ → Matrix B B ℂ) (φ φ₀ : B → ℂ) (s₀ : σ) (e : σ → B → ℂ)
    (hR : ∀ s, R s *ᵥ φ = if s = s₀ then φ₀ else 0) (hW : ∀ s', W s' *ᵥ φ₀ = e s') (s s' : σ) :
    (W s' * R s) * proj φ * (W s' * R s)ᴴ = if s = s₀ then proj (e s') else 0 := by
  rw [conj_proj, ← Matrix.mulVec_mulVec, hR]
  split_ifs
  · rw [hW]
  · ext i j
    simp [proj, Matrix.vecMulVec]

/-- The swap of two registers. -/
def swapMat (n q : ℕ) : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ :=
  Matrix.of fun z w => if w = z.swap then 1 else 0

omit [NeZero q] in
theorem swapMat_mem_unitary : swapMat n q ∈ unitary (Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
  constructor
  · ext z z'
    simp only [swapMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    simp only [mul_ite, mul_one, mul_zero, apply_ite star, star_one, star_zero]
    by_cases h : z = z'
    · subst h
      rw [Finset.sum_eq_single z.swap]
      · simp
      · intro j _ hj
        have : z ≠ j.swap := fun e => hj (by rw [e]; simp)
        simp [this]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : z' = j.swap
      · have : z ≠ j.swap := fun h2 => h (h2.trans h1.symm)
        simp [h1, this]
      · simp [h1]
  · ext z z'
    simp [swapMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

end StrongDesign
