import Designs.Weak.Relative.HigherMoments.TwoCopyControl.Statement
import Designs.Weak.Relative.SecondMoments.WindowGap

/-!
# The average over a random list of gates

`schedCE t t' α S` is the average over a random circuit, `Φ X = Σ_ω p_ω M_ω X`, where `M_ω` is the average over the list
of gates `S.sched ω`. The circuit has `t` copies of the unitary and `t'` copies of its complex conjugate, and a
reference `α`.

1. *The adjoint* of `Φ` is the average over the reversed lists (`hsRe_schedCE`), and it has the same norm on the matrices
   with `E X = 0` (`hsN_schedCE_reversed_le`). Let `Ψ = Φ† Φ` (`schedSq`).
2. *The constant disappears* (`hsN_schedCE_le_of_pow`). If `‖Ψ^m X‖² ≤ C lam^(2m) ‖X‖²` for every `m`, then
   `‖Φ X‖² ≤ lam ‖X‖²`, because `‖Φ X‖² = ⟨X, Ψ X⟩` and `‖Ψ^m X‖² = ⟨X, Ψ^(2m) X⟩`.
3. *Two copies.* Let `Z₀` be the state `|0…0⟩⟨0…0|` on both copies minus its Haar average (`purityExcess`). Its pairing
   with the swap of the two copies outside a set `A` of sites is positive, unless `A` is empty or contains all sites.
   After a circuit this pairing is the mean purity of the output state on `Aᶜ` minus the mean purity for a Haar random
   unitary. If `‖Φ Z‖ ≤ δ ‖Z‖` for all `Z` on two copies with `E Z = 0`, then the pairings of `Ψ^m Z₀` are at most
   `C δ^(2m)` (`exists_wallPair_schedSq_pow_le`).

The last section writes the averages of the statements in terms of `schedCE`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment scheduleLaw circuitLaw fwdEquiv)

variable {n q : ℕ}

/-- The random list of gates with every list reversed. -/
def reversedSchedule (S : RandomSchedule n) : RandomSchedule n where
  Ω := S.Ω
  prob := S.prob
  prob_nonneg := S.prob_nonneg
  sum_prob := S.sum_prob
  sched ω := (S.sched ω).reverse

theorem reversedSchedule_reversedSchedule (S : RandomSchedule n) : reversedSchedule (reversedSchedule S) = S := by
  obtain ⟨Ω, p, h0, h1, s⟩ := S
  simp only [reversedSchedule, List.reverse_reverse]

theorem sum_prob_smul (S : RandomSchedule n) {ι : Type*} (X : Matrix ι ι ℂ) :
    ∑ ω, ((S.prob ω : ℝ) : ℂ) • X = X := by
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, S.sum_prob, Complex.ofReal_one, one_smul]

/-! ## The average and its adjoint -/

section Average

variable (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The average over a circuit with a random list of gates. -/
def schedCE (S : RandomSchedule n) : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ :=
  ∑ ω, ((S.prob ω : ℝ) : ℂ) • chanList t t' α (S.sched ω)

theorem schedCE_apply (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedCE t t' α S X = ∑ ω, ((S.prob ω : ℝ) : ℂ) • chanList t t' α (S.sched ω) X := by
  simp [schedCE, LinearMap.sum_apply]

/-- `E (Φ X) = E X`. -/
theorem haarCE_schedCE (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    haarCE t t' α (schedCE t t' α S X) = haarCE t t' α X := by
  rw [schedCE_apply, map_sum]
  simp only [map_smul, haarCE_chanList]
  exact sum_prob_smul S _

/-- `Φ (E X) = E X`. -/
theorem schedCE_haarCE (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedCE t t' α S (haarCE t t' α X) = haarCE t t' α X := by
  rw [schedCE_apply]
  simp only [chanList_haarCE]
  exact sum_prob_smul S _

/-- The adjoint of the average is the average over the reversed lists. -/
theorem hsRe_schedCE (S : RandomSchedule n) (X Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    Rqc.hsRe X (schedCE t t' α S Y) = Rqc.hsRe (schedCE t t' α (reversedSchedule S) X) Y := by
  have h : ∀ (S' : RandomSchedule n) (V W : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ),
      Rqc.hsRe V (schedCE t t' α S' W) = ∑ ω, S'.prob ω * Rqc.hsRe V (chanList t t' α (S'.sched ω) W) := by
    intro S' V W
    rw [schedCE_apply, Rqc.hsRe, Matrix.mul_sum, trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun ω _ => Rqc.hsRe_smul_right _ _ _
  rw [h, Rqc.hsRe_symm, h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hsRe_chanList, Rqc.hsRe_symm]
  rfl

/-- `Ψ = Φ† Φ`. -/
def schedSq (S : RandomSchedule n) : Module.End ℂ (Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :=
  schedCE t t' α (reversedSchedule S) ∘ₗ schedCE t t' α S

theorem schedSq_apply (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    schedSq t t' α S X = schedCE t t' α (reversedSchedule S) (schedCE t t' α S X) := rfl

theorem schedSq_pow_succ (S : RandomSchedule n) (m : ℕ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    (schedSq t t' α S ^ (m + 1)) X =
      schedCE t t' α (reversedSchedule S) (schedCE t t' α S ((schedSq t t' α S ^ m) X)) := by
  rw [pow_succ', Module.End.mul_apply, schedSq_apply]

theorem haarCE_schedSq_pow (S : RandomSchedule n) (m : ℕ) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    haarCE t t' α ((schedSq t t' α S ^ m) X) = haarCE t t' α X := by
  induction m with
  | zero => rfl
  | succ m ih => rw [schedSq_pow_succ, haarCE_schedCE, haarCE_schedCE, ih]

theorem hsRe_schedSq_pow (S : RandomSchedule n) (m : ℕ) (X Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    Rqc.hsRe X ((schedSq t t' α S ^ m) Y) = Rqc.hsRe ((schedSq t t' α S ^ m) X) Y := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    rw [schedSq_pow_succ, hsRe_schedCE, reversedSchedule_reversedSchedule, hsRe_schedCE, ih, ← schedSq_apply,
      pow_succ, Module.End.mul_apply]

/-- `‖Φ X‖⁴ ≤ ‖X‖² ‖Ψ X‖²`. -/
theorem hsN_schedCE_sq_le (S : RandomSchedule n) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN (schedCE t t' α S X) ^ 2 ≤ hsN X * hsN (schedSq t t' α S X) := by
  have e : hsN (schedCE t t' α S X) = Rqc.hsRe X (schedSq t t' α S X) := by
    rw [schedSq_apply, hsRe_schedCE, reversedSchedule_reversedSchedule]
    rfl
  rw [e]
  exact Rqc.sq_hsRe_le_mul X _

/-- `‖Ψ^m X‖⁴ ≤ ‖X‖² ‖Ψ^(2m) X‖²`. -/
theorem hsN_schedSq_pow_sq_le (S : RandomSchedule n) (m : ℕ)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    hsN ((schedSq t t' α S ^ m) X) ^ 2 ≤ hsN X * hsN ((schedSq t t' α S ^ (m * 2)) X) := by
  have e : hsN ((schedSq t t' α S ^ m) X) = Rqc.hsRe X ((schedSq t t' α S ^ (m * 2)) X) := by
    rw [mul_two, pow_add, Module.End.mul_apply, hsRe_schedSq_pow]
    rfl
  rw [e]
  exact Rqc.sq_hsRe_le_mul X _

/-- **The constant disappears.** If `‖Ψ^m X‖² ≤ C lam^(2m)` for every `m`, then `‖Φ X‖² ≤ lam ‖X‖²`. -/
theorem hsN_schedCE_le_of_pow {lam C : ℝ} (hlam : 0 ≤ lam) (S : RandomSchedule n)
    (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)
    (h : ∀ m : ℕ, hsN ((schedSq t t' α S ^ m) X) ≤ C * lam ^ (2 * m)) : hsN (schedCE t t' α S X) ≤ lam * hsN X := by
  have h1 : hsN (schedSq t t' α S X) ≤ lam ^ 2 * hsN X ∨ hsN X = 0 := by
    rcases (hsN_nonneg X).eq_or_lt with hx | hx
    · exact Or.inr hx.symm
    refine Or.inl ?_
    rcases hlam.eq_or_lt with rfl | hlam
    · have h2 := h 1
      rwa [pow_one, mul_one, zero_pow two_ne_zero, mul_zero, ← zero_mul (hsN X), ← zero_pow two_ne_zero] at h2
    have h2 := le_mul_of_sq_le_mul_succ (C := C / hsN X) (y := fun r => hsN ((schedSq t t' α S ^ 2 ^ r) X))
      (pow_pos hlam 2) hx (fun r => hsN_nonneg _) (fun r => ?_) fun r => ?_
    · rwa [pow_zero, pow_one] at h2
    · rw [pow_succ]
      exact hsN_schedSq_pow_sq_le t t' α S _ X
    · refine (h _).trans (le_of_eq ?_)
      rw [← pow_mul, mul_right_comm, div_mul_cancel₀ _ hx.ne']
  have h0 := hsN_schedCE_sq_le t t' α S X
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hlam (hsN_nonneg X))).2
  rcases h1 with h1 | hx
  · refine h0.trans ((mul_le_mul_of_nonneg_left h1 (hsN_nonneg X)).trans (le_of_eq ?_))
    ring
  · rw [hx, zero_mul] at h0
    exact h0.trans (sq_nonneg _)

/-- The average over the reversed lists has the same norm on the matrices with `E X = 0`. -/
theorem hsN_schedCE_reversed_le {S : RandomSchedule n} {δ : ℝ}
    (h : ∀ X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ, haarCE t t' α X = 0 →
      hsN (schedCE t t' α S X) ≤ δ ^ 2 * hsN X)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) :
    hsN (schedCE t t' α (reversedSchedule S) X) ≤ δ ^ 2 * hsN X := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = schedCE t t' α (reversedSchedule S) X := ⟨_, rfl⟩
  have e : hsN Y = Rqc.hsRe X (schedCE t t' α S Y) := by
    rw [hsRe_schedCE, ← hY]
    rfl
  have h1 := Rqc.sq_hsRe_le_mul X (schedCE t t' α S Y)
  have h2 := mul_le_mul_of_nonneg_left (h Y (by rw [hY, haarCE_schedCE, hX])) (hsN_nonneg X)
  rw [← e] at h1
  rw [← hY]
  rcases (hsN_nonneg Y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg δ) (hsN_nonneg X)
  · refine le_of_mul_le_mul_right ?_ h0
    calc hsN Y * hsN Y = hsN Y ^ 2 := (sq _).symm
      _ ≤ hsN X * hsN (schedCE t t' α S Y) := h1
      _ ≤ hsN X * (δ ^ 2 * hsN Y) := h2
      _ = δ ^ 2 * hsN X * hsN Y := by ring

/-- `‖Ψ^m X‖² ≤ δ^(4m) ‖X‖²` if `‖Φ X‖ ≤ δ ‖X‖` for all `X` with `E X = 0`. -/
theorem hsN_schedSq_pow_le {S : RandomSchedule n} {δ : ℝ}
    (h : ∀ X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ, haarCE t t' α X = 0 →
      hsN (schedCE t t' α S X) ≤ δ ^ 2 * hsN X)
    {X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ} (hX : haarCE t t' α X = 0) (m : ℕ) :
    hsN ((schedSq t t' α S ^ m) X) ≤ (δ ^ (2 * m)) ^ 2 * hsN X := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : haarCE t t' α ((schedSq t t' α S ^ m) X) = 0 := (haarCE_schedSq_pow t t' α S m X).trans hX
    have h1 := h _ h0
    have h2 := hsN_schedCE_reversed_le t t' α h ((haarCE_schedCE t t' α S _).trans h0)
    rw [schedSq_pow_succ]
    refine h2.trans ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg δ)))
      (sq_nonneg δ)).trans (le_of_eq ?_))
    ring

end Average

/-! ## The purity on two copies -/

section Purity

variable [NeZero q]

/-- The state `|0…0⟩⟨0…0|` on both copies minus its Haar average. -/
def purityExcess (n q : ℕ) [NeZero q] : TwoMat n q :=
  pure (zeroTwo n q) - haarCE 2 0 Unit (pure (zeroTwo n q))

theorem haarCE_purityExcess : haarCE 2 0 Unit (purityExcess n q) = 0 := by
  rw [purityExcess, map_sub, (isCondExp_haarCE (n := n) (q := q) 2 0 Unit).idem, sub_self]

/-- The pairing of `Z₀` with the swap outside `A` is `1` minus the mean purity of a Haar random state on `Aᶜ`. -/
theorem wallPair_purityExcess (hq : 2 ≤ q) (hn : 1 ≤ n) (A : Finset (Fin n)) :
    (wallPair (purityExcess n q) A).re = 1 - haarSwap n q Aᶜ.card := by
  have h := trace_wallOp_haarCE hq hn Aᶜ (pure (zeroTwo n q)) (trace_pure _) (trace_wallOp_zero _)
  rw [compl_compl] at h
  rw [wallPair, purityExcess, Matrix.mul_sub, trace_sub, Complex.sub_re, h, trace_wallOp_zero, Complex.one_re]

theorem wallPair_purityExcess_pos (hq : 2 ≤ q) {A : Finset (Fin n)} (hA : ¬ Absorbed A) :
    0 < (wallPair (purityExcess n q) A).re := by
  have h0 : 1 ≤ Aᶜ.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h =>
    hA (Or.inr (Finset.compl_eq_empty_iff A |>.1 h)))
  have h1 : Aᶜ.card < n := by
    have h2 : 0 < A.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h))
    have h3 := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at h3
    omega
  rw [wallPair_purityExcess hq (by omega), sub_pos]
  refine (haarSwap_le hq h0 h1).trans_lt ((div_lt_one (by positivity)).2 ?_)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith only [hq2]

theorem wallPair_purityExcess_nonneg (hq : 2 ≤ q) (A : Finset (Fin n)) :
    0 ≤ (wallPair (purityExcess n q) A).re := by
  by_cases hA : Absorbed A
  · rw [wallPair_eq_zero_of_absorbed haarCE_purityExcess hA, Complex.zero_re]
  · exact (wallPair_purityExcess_pos hq hA).le

end Purity

/-- A pairing is at most the norm of the matrix, up to a constant. -/
theorem abs_re_wallPair_le (Z : TwoMat n q) (A : Finset (Fin n)) :
    |(wallPair Z A).re| ≤ hsNorm (wallOp (q := q) A) * hsNorm Z := by
  have h := abs_re_trace_le (wallOp (q := q) A) Z
  rwa [wallOp_conjTranspose] at h

/-- The pairings of `Ψ^m Z` are at most `C δ^(2m)`. -/
theorem exists_wallPair_schedSq_pow_le {S : RandomSchedule n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ Z : TwoMat n q, haarCE 2 0 Unit Z = 0 → hsN (schedCE 2 0 Unit S Z) ≤ δ ^ 2 * hsN Z)
    {Z : TwoMat n q} (hZ : haarCE 2 0 Unit Z = 0) : ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (A : Finset (Fin n)),
      (wallPair ((schedSq 2 0 Unit S ^ m) Z) A).re ≤ C * δ ^ (2 * m) := by
  have h0 : ∀ A : Finset (Fin n), 0 ≤ hsNorm (wallOp (q := q) A) := fun A => hsNorm_nonneg _
  refine ⟨(∑ A : Finset (Fin n), hsNorm (wallOp (q := q) A)) * hsNorm Z,
    mul_nonneg (Finset.sum_nonneg fun A _ => h0 A) (hsNorm_nonneg Z), fun m A => ?_⟩
  have h1 : hsNorm ((schedSq 2 0 Unit S ^ m) Z) ≤ δ ^ (2 * m) * hsNorm Z := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (pow_nonneg hδ _) (hsNorm_nonneg Z))).2
    rw [hsNorm_sq, mul_pow, hsNorm_sq]
    exact hsN_schedSq_pow_le 2 0 Unit h hZ m
  have h2 : hsNorm (wallOp (q := q) A) ≤ ∑ B : Finset (Fin n), hsNorm (wallOp (q := q) B) :=
    Finset.single_le_sum (f := fun B : Finset (Fin n) => hsNorm (wallOp (q := q) B)) (fun B _ => h0 B)
      (Finset.mem_univ A)
  calc (wallPair ((schedSq 2 0 Unit S ^ m) Z) A).re
      ≤ hsNorm (wallOp (q := q) A) * hsNorm ((schedSq 2 0 Unit S ^ m) Z) :=
        (le_abs_self _).trans (abs_re_wallPair_le _ A)
    _ ≤ (∑ B : Finset (Fin n), hsNorm (wallOp (q := q) B)) * (δ ^ (2 * m) * hsNorm Z) :=
        mul_le_mul h2 h1 (hsNorm_nonneg _) (Finset.sum_nonneg fun B _ => h0 B)
    _ = _ := by ring

/-- The pairings of an average over a random list are the means of the pairings. -/
theorem re_wallPair_schedCE (S : RandomSchedule n) (Z : TwoMat n q) (A : Finset (Fin n)) :
    (wallPair (schedCE 2 0 Unit S Z) A).re = ∑ ω, S.prob ω * (wallPair (chanList 2 0 Unit (S.sched ω) Z) A).re := by
  rw [wallPair, schedCE_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- A gate keeps all pairings nonnegative. -/
theorem re_wallPair_gateCE_nonneg (hq : 2 ≤ q) {Z : TwoMat n q} (h : ∀ A, 0 ≤ (wallPair Z A).re) (e : Edge n)
    (A : Finset (Fin n)) : 0 ≤ (wallPair (gateCE 2 0 Unit e Z) A).re := by
  by_cases he : IsConflict A e
  · rw [wallPair_gateCE_of_isConflict hq he, Complex.re_ofReal_mul, Complex.add_re]
    exact mul_nonneg (by positivity) (add_nonneg (h _) (h _))
  · rw [wallPair_gateCE_of_not_isConflict he]
    exact h A

/-- A list of gates keeps all pairings nonnegative. -/
theorem re_wallPair_chanList_nonneg (hq : 2 ≤ q) (l : List (Edge n)) {Z : TwoMat n q}
    (h : ∀ A, 0 ≤ (wallPair Z A).re) (A : Finset (Fin n)) : 0 ≤ (wallPair (chanList 2 0 Unit l Z) A).re := by
  induction l generalizing Z with
  | nil => exact h A
  | cons e l ih => exact ih (re_wallPair_gateCE_nonneg hq h e)

/-- The average over a random list of gates keeps all pairings nonnegative. -/
theorem re_wallPair_schedCE_nonneg (hq : 2 ≤ q) (S : RandomSchedule n) {Z : TwoMat n q}
    (h : ∀ A, 0 ≤ (wallPair Z A).re) (A : Finset (Fin n)) : 0 ≤ (wallPair (schedCE 2 0 Unit S Z) A).re := by
  rw [re_wallPair_schedCE]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (S.prob_nonneg ω) (re_wallPair_chanList_nonneg hq _ h A)

/-! ## The averages of the statements -/

section Bridge

variable {k : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The twirl over the law of a random circuit is the average `schedCE`. -/
theorem groupTwirl_scheduleLaw_parRepA (t t' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (S : RandomSchedule n)
    (Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    Rqc.groupTwirl (scheduleLaw q S) (parRepA t t' α) Y = schedCE t t' α S Y := by
  rw [schedCE_apply]
  ext i j
  have hc : Continuous fun U : UG (Reg n q) => ((parRepA t t' α U : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) *
      Y * (parRepA t t' α U : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)ᴴ) i j :=
    (Rqc.continuous_conj_rep (parRepA t t' α) Y).matrix_elem i j
  have hint : ∀ ω, Integrable (fun U : UG (Reg n q) =>
      ((parRepA t t' α U : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) * Y *
        (parRepA t t' α U : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ)ᴴ) i j) (circuitLaw q (S.sched ω).get) :=
    fun ω => Rqc.integrable_of_continuous _ hc
  rw [Rqc.groupTwirl_apply, Rqc.mint, Matrix.of_apply, scheduleLaw,
    integral_finsetSum_measure fun ω _ => (hint ω).smul_measure ENNReal.ofReal_ne_top, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h := groupTwirl_circuitLaw_parRepA t t' α (S.sched ω).get Y
  rw [List.ofFn_get] at h
  rw [integral_smul_measure, ENNReal.toReal_ofReal (S.prob_nonneg ω), Matrix.smul_apply, ← h, Rqc.groupTwirl_apply,
    Rqc.mint, Matrix.of_apply, smul_eq_mul, Complex.real_smul]

/-- The difference of the two averages of the statements is `Φ Y - E Y`. -/
theorem sqNorm_moment_scheduleLaw_sub_eq (S : RandomSchedule n) (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) :
    sqNorm (moment (scheduleLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))) =
      hsN (schedCE k 0 R S Y - haarCE k 0 R Y) := by
  have e : moment (scheduleLaw q S) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) -
        moment (haar (Reg n q)) k (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) =
      (schedCE k 0 R S Y - haarCE k 0 R Y).submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) := by
    rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_scheduleLaw_parRepA]
    rfl
  rw [e]
  exact hsN_submatrix_relabel _ _

/-- A bound for the averages of the statements on two copies is a bound for `Φ` on the matrices with `E Z = 0`. -/
theorem hsN_schedCE_le_of_sqNorm {S : RandomSchedule n} {C : ℝ}
    (h : ∀ X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ,
      sqNorm (moment (scheduleLaw q S) k X - moment (haar (Reg n q)) k X) ≤ C * sqNorm X)
    (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) (hY : haarCE k 0 R Y = 0) :
    hsN (schedCE k 0 R S Y) ≤ C * hsN Y := by
  have h1 := h (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R))
  rw [sqNorm_moment_scheduleLaw_sub_eq, hY, sub_zero] at h1
  exact h1.trans_eq (congrArg (C * ·) (hsN_submatrix_relabel _ _))

/-- A bound for `Φ` on the matrices with `E Y = 0` is a bound for the averages of the statements. -/
theorem sqNorm_le_of_hsN_schedCE_le {S : RandomSchedule n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ, haarCE k 0 R Y = 0 →
      hsN (schedCE k 0 R S Y) ≤ C * hsN Y)
    (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ) :
    sqNorm (moment (scheduleLaw q S) k X - moment (haar (Reg n q)) k X) ≤ C * sqNorm X := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ,
      X = Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R) :=
    ⟨X.submatrix (fwdEquiv n q k R).symm (fwdEquiv n q k R).symm, by
      rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
  have hE := isCondExp_haarCE (n := n) (q := q) k 0 R
  have e : sqNorm (Y.submatrix (fwdEquiv n q k R) (fwdEquiv n q k R)) = hsN Y := hsN_submatrix_relabel _ _
  have h1 := h (Y - haarCE k 0 R Y) (by rw [map_sub, hE.idem, sub_self])
  rw [map_sub, schedCE_haarCE] at h1
  rw [sqNorm_moment_scheduleLaw_sub_eq, e]
  exact h1.trans (mul_le_mul_of_nonneg_left (hsN_sub_map_le hE Y) hC)

end Bridge

end StrongKDesign

end
