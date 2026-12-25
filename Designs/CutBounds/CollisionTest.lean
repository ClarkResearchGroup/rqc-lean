import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.CircuitMeasure
import RqcLean.Pauli.Weyl

/-!
# Depth lower bound for weak designs: the two-copy collision test

Paper: "Weak unitary designs on bounded-degree graphs" (4 Dec 2026), proof of Theorem 8.1. The test prepares
`|0⟩` in both copies of the sector `(2, 0)`, applies `U ⊗ U` and measures both copies in the computational basis;
the outcome is a function `acc` of the two strings `(x, y)`.

## Main results

* `collTest acc`: the test, and `parProb_collTest`: outcome `o` has probability
  `∑_{x,y} [acc (x, y) = o] |U_{x0}|² |U_{y0}|²`.
* `IsLinAvg`: an ensemble functional that is linear on finite sums of continuous functions and nonnegative on
  nonnegative continuous functions; `isLinAvg_lawAvg`, `isLinAvg_haarLaw`.
* `sum_collision_eq`: the collision moments as Pauli second moments,
  `∑_{x,y} |U_{x0}|² |U_{y0}|² ∏_{i ∈ T} [xᵢ = yᵢ] = ∑_b w_T(b) |⟨0|U† Z^b U|0⟩|²` with the weights
  `w_T(b) = ∏ᵢ (1/q if i ∈ T, else [bᵢ = 0])` (a character sum over `(ℤ/q)^T`).
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.WeakLower

open StrongDesign

variable {n q : ℕ}

/-! ## Ensembles as linear functionals -/

/-- `μ` is linear on finite sums of continuous functions and nonnegative on nonnegative continuous functions. -/
def IsLinAvg (μ : Avg n q) : Prop :=
  (∀ (ι : Type) [Fintype ι] (a : ι → ℝ) (f : ι → Matrix (Reg n q) (Reg n q) ℂ → ℝ), (∀ i, Continuous (f i)) →
      μ (fun U => ∑ i, a i * f i U) = ∑ i, a i * μ (f i)) ∧
    ∀ f : Matrix (Reg n q) (Reg n q) ℂ → ℝ, Continuous f → (∀ U, 0 ≤ f U) → 0 ≤ μ f

theorem isLinAvg_lawAvg {L : ℕ} (S : Fin L → Edge n) : IsLinAvg (lawAvg (q := q) S) := by
  refine ⟨fun ι _ a f hf => ?_, fun f _ h0 => ?_⟩
  · unfold lawAvg
    dsimp only
    rw [integral_finsetSum _ fun i _ => (show Integrable (fun g => a i * f i (circuit S g)) (gateMeasure q L) from
      (integrable_gate_of_continuous ((hf i).comp (continuous_circuit S))).const_mul (a i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · unfold lawAvg
    exact integral_nonneg fun g => h0 _

theorem isLinAvg_haarLaw : IsLinAvg (haarLaw (n := n) (q := q)) := by
  refine ⟨fun ι _ a f hf => ?_, fun f _ h0 => ?_⟩
  · unfold haarLaw
    dsimp only
    rw [integral_finsetSum _ fun i _ => (show Integrable (fun U : UG (Reg n q) =>
      a i * f i (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q)) from
      (integrable_haar_of_continuous ((hf i).comp continuous_subtype_val)).const_mul (a i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  · unfold haarLaw
    exact integral_nonneg fun g => h0 _

section Test

variable [NeZero q]

/-! ## The test -/

/-- `|U_{x0}|²`. -/
def nsq (U : Matrix (Reg n q) (Reg n q) ℂ) (x : Reg n q) : ℝ := Complex.normSq (U x 0)

theorem continuous_nsq (x : Reg n q) : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => nsq U x :=
  Complex.continuous_normSq.comp (continuous_id.matrix_elem x 0)

/-- The input index: `|0⟩` in both copies. -/
def zIdx : PReg n q 2 0 × Unit := (0, ())

/-- The two measured strings of a basis index. -/
def keyOf (a : PReg n q 2 0 × Unit) : Reg n q × Reg n q := (a.1.1 0, a.1.1 1)

/-- The collision test: input `|0⟩ ⊗ |0⟩`, computational-basis measurement of both copies, outcome
`acc (x, y)`. -/
def collTest (acc : Reg n q × Reg n q → Bool) : ParTest n q 2 0 Unit Bool where
  ρ := diagonal fun a => if a = zIdx then 1 else 0
  ρ_psd := PosSemidef.diagonal fun a => by
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  ρ_trace := by simp [trace_diagonal]
  M o := diagonal fun a => if acc (keyOf a) = o then 1 else 0
  M_psd o := PosSemidef.diagonal fun a => by
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  M_sum := by
    rw [Fintype.sum_bool, diagonal_add, ← diagonal_one]
    congr 1
    funext a
    cases acc (keyOf a) <;> simp

omit [NeZero q] in
theorem sum_keyOf (f : Reg n q × Reg n q → ℝ) :
    ∑ a : PReg n q 2 0 × Unit, f (keyOf a) = ∑ x, ∑ y, f (x, y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, keyOf]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Reg n q) _ _ fun v => rfl

/-- **Outcome probabilities of the collision test.** -/
theorem parProb_collTest (acc : Reg n q × Reg n q → Bool) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Bool) :
    parProb (collTest acc) U o = ∑ x, ∑ y, (if acc (x, y) = o then 1 else 0) * (nsq U x * nsq U y) := by
  unfold parProb collTest
  simp only
  set Y := parRep 2 0 U ⊗ₖ (1 : Matrix Unit Unit ℂ)
  have hY : ∀ a, Y a zIdx = U (a.1.1 0) 0 * U (a.1.1 1) 0 := by
    intro a
    simp [Y, parRep, zIdx, kroneckerMap_apply, Fin.prod_univ_two]
  have hX : ∀ a, (Y * (diagonal fun b => if b = zIdx then (1 : ℂ) else 0) * Yᴴ :
      Matrix (PReg n q 2 0 × Unit) (PReg n q 2 0 × Unit) ℂ) a a = Y a zIdx * star (Y a zIdx) := by
    intro a
    simp [Matrix.mul_apply, diagonal, conjTranspose_apply]
  rw [Matrix.trace]
  have hX' : ∀ a, (Y * (diagonal fun b => if b = zIdx then (1 : ℂ) else 0) * Yᴴ :
      Matrix (PReg n q 2 0 × Unit) (PReg n q 2 0 × Unit) ℂ) a a =
        ((nsq U (keyOf a).1 * nsq U (keyOf a).2 : ℝ) : ℂ) := by
    intro a
    rw [hX, hY, star_mul', keyOf, nsq, nsq, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  simp only [Matrix.diag, diagonal_mul, hX']
  rw [Complex.re_sum]
  rw [← sum_keyOf (fun p => (if acc p = o then 1 else 0) * (nsq U p.1 * nsq U p.2))]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-! ## Collision moments as Pauli second moments -/

/-- The diagonal string `Z^b = ⊗ᵢ Z^{bᵢ}`. -/
def zstr (b : Reg n q) : PString n q := fun i => (0, b i)

/-- The weights `w_T(b) = ∏ᵢ (1/q if i ∈ T, else [bᵢ = 0])`. -/
def wT (T : Finset (Fin n)) (b : Reg n q) : ℝ := ∏ i, if i ∈ T then 1 / (q : ℝ) else if b i = 0 then 1 else 0

/-- `|⟨0|U† Z^b U|0⟩|²`. -/
def zsq (b : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : ℝ := Complex.normSq ((Uᴴ * pauli (zstr b) * U) 0 0)

theorem continuous_zsq (b : Reg n q) : Continuous (zsq (n := n) (q := q) b) := by
  unfold zsq
  refine Complex.continuous_normSq.comp ?_
  exact ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id).matrix_elem 0 0

/-- The character `x ↦ ∏ᵢ ω^{bᵢ xᵢ}`. -/
def chi (b x : Reg n q) : ℂ := ∏ i, omega q ^ ((b i : ℕ) * (x i : ℕ))

theorem pauli_zstr_apply (b x y : Reg n q) : pauli (zstr b) x y = if x = y then chi b y else 0 := by
  unfold pauli zstr chi weyl
  simp only [Matrix.of_apply, add_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem conj_pauli_zstr_apply (b : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (Uᴴ * pauli (zstr b) * U) 0 0 = ∑ x, (nsq U x : ℂ) * chi b x := by
  simp only [Matrix.mul_apply, pauli_zstr_apply, conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [nsq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  ring

/-- The character sum over the weights. -/
theorem sum_wT_chi (T : Finset (Fin n)) (x y : Reg n q) :
    ∑ b, (wT T b : ℂ) * (chi b x * star (chi b y)) = ∏ i ∈ T, if x i = y i then (1 : ℂ) else 0 := by
  set F : Fin n → Fin q → ℂ := fun i β => ((if i ∈ T then 1 / (q : ℝ) else if β = 0 then 1 else 0 : ℝ) : ℂ) *
    (omega q ^ ((β : ℕ) * (x i : ℕ)) * star (omega q ^ ((β : ℕ) * (y i : ℕ)))) with hF
  have hfac : ∀ b : Reg n q, (wT T b : ℂ) * (chi b x * star (chi b y)) = ∏ i, F i (b i) := by
    intro b
    simp only [hF, wT, chi, Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun b _ => hfac b, ← Fintype.prod_sum F]
  rw [show (∏ i ∈ T, if x i = y i then (1 : ℂ) else 0) =
      ∏ i, if i ∈ T then (if x i = y i then (1 : ℂ) else 0) else 1 by
    rw [Finset.prod_ite_mem, Finset.univ_inter]]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · simp only [hF, hi, ite_true]
    rw [← Finset.mul_sum]
    have := Rqc.sum_omega_pow_mul_star (q := q) (x i) (y i)
    have hω : omega q = Rqc.omega q := rfl
    rw [hω, this]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    push_cast
    split_ifs
    · field_simp
    · simp
  · simp only [hF, hi, ite_false]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro β _ hβ; simp [hβ]
    · simp

/-- **Collision moments as Pauli second moments.** -/
theorem sum_collision_eq (T : Finset (Fin n)) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ x, ∑ y, nsq U x * nsq U y * ∏ i ∈ T, (if x i = y i then (1 : ℝ) else 0) = ∑ b, wT T b * zsq b U := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  have hz : ∀ b, (zsq b U : ℂ) = ∑ x, ∑ y, (nsq U x : ℂ) * nsq U y * (chi b x * star (chi b y)) := by
    intro b
    rw [zsq, Complex.normSq_eq_conj_mul_self, conj_pauli_zstr_apply, ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hr : star ((nsq U y : ℝ) : ℂ) = (nsq U y : ℂ) := Complex.conj_ofReal _
    rw [star_mul', hr]
    ring
  simp_rw [hz]
  symm
  calc ∑ b, (wT T b : ℂ) * ∑ x, ∑ y, (nsq U x : ℂ) * nsq U y * (chi b x * star (chi b y))
      = ∑ x, ∑ y, (nsq U x : ℂ) * nsq U y * ∑ b, (wT T b : ℂ) * (chi b x * star (chi b y)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [sum_wT_chi]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

end Test

end StrongKDesign.WeakLower
