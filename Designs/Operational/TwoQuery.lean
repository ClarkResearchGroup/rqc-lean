import Designs.TwoCopies.MeasurableError.Proof
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountUpper
import Designs.Model.RandomSchedule

/-!
# The strong error at `k = 2` is the largest two-query advantage

The library `StrongDesign` bounds the advantage of an `Experiment`: two queries, a unitary between them, one yes/no
measurement. The strong error `SErrLe μ k ε` of `Designs/Model/ErrorStatement.lean` allows channels before every query
and any number of outcomes. At `k = 2` the two notions have the same upper bounds, for every random schedule.

* From advantages to `SErrLe`: dilate the channel and split the outcomes into two sets (`StrongDesign.dilExp`), then
  use `k2w_sErrLe_two`.
* From `SErrLe` to advantages: an `Experiment` is a two-query `KComb` whose first channel is the identity
  (`expKComb`), and its error is the advantage (`wordErr_expKComb`).

## Main results

* **`sErrLe_randLaw_two_iff`**: `SErrLe (randLaw q X) 2 ε` iff `X.advantage Q₁ Q₂ x ≤ ε` for all `Q₁`, `Q₂`, `x`.
* `sErrLe_lawAvg_two_iff`: the same for a fixed schedule and `StrongDesign.advantage`.
* `isStrongTwoDesign_ofFn_iff`: `StrongDesign.IsStrongTwoDesign` is the strong 2-error of the schedule.
* `sErrLe_iidLawW_two_iff`: the same for i.i.d. random edges and `StrongDesign.annAdvantage`.
* `mErrLe_of_sErrLe_two`: `SErrLe (lawAvg S) 2 ε` implies `MErrLe S ε`.

The case of independent random matchings is in `Designs/Strong/Additive/SecondMoments/Matchings/TwoQuery.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## An experiment as a two-query `KComb` -/

section Exp

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An experiment as a two-query `KComb`: no channel before the first query, the unitary `V` before the second one, and
the outcomes `E` (`true`) and `1 − E` (`false`). -/
def expKComb (x : Experiment n q α) : KComb n q 2 α Unit Bool where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := fun j _ => if j = 0 then 1 else x.V
  K_tp := fun j => by
    rw [Fintype.sum_unique]
    split_ifs
    · simp
    · exact Unitary.star_mul_self_of_mem x.V_unitary
  M := fun o => if o then x.E else 1 - x.E
  M_psd := fun o => by
    cases o
    exacts [x.E_le_one, x.E_psd]
  M_sum := by simp

theorem kOutput_expKComb (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kOutput (![Q₁, Q₂] : Word 2) (expKComb x) U = output Q₁ Q₂ x U := by
  simp [kOutput, Fin.foldl_succ, queryStep, krausApply, output, expKComb, conjTranspose_mul, Matrix.mul_assoc]

theorem kProb_expKComb_true (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kProb (![Q₁, Q₂] : Word 2) (expKComb x) U true = accept Q₁ Q₂ x U := by
  unfold kProb accept
  rw [kOutput_expKComb]
  rfl

theorem kProb_expKComb_false (Q₁ Q₂ : Query) (x : Experiment n q α) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kProb (![Q₁, Q₂] : Word 2) (expKComb x) U false = accept Q₁ Q₂ x.compl U := by
  unfold kProb accept
  rw [kOutput_expKComb]
  rfl

theorem haarLaw_accept_compl (Q₁ Q₂ : Query) (x : Experiment n q α) :
    haarLaw (n := n) (q := q) (fun U => accept Q₁ Q₂ x.compl U) =
      1 - haarLaw (n := n) (q := q) (fun U => accept Q₁ Q₂ x U) :=
  integral_accept_compl_haar Q₁ Q₂ x

theorem randLaw_accept_compl (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    randLaw q X (fun U => accept Q₁ Q₂ x.compl U) = 1 - randLaw q X (fun U => accept Q₁ Q₂ x U) := by
  have h : ∀ ω, lawAvg (q := q) (X.sched ω).get (fun U => accept Q₁ Q₂ x.compl U) =
      1 - lawAvg (q := q) (X.sched ω).get (fun U => accept Q₁ Q₂ x U) := fun ω =>
    integral_accept_compl_circuit Q₁ Q₂ x (X.sched ω).get
  change ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => accept Q₁ Q₂ x.compl U) =
    1 - ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get (fun U => accept Q₁ Q₂ x U)
  simp only [h, mul_sub, mul_one, Finset.sum_sub_distrib, X.sum_prob]

/-- The advantage in terms of the laws `randLaw` and `haarLaw`. -/
theorem advantage_eq_randLaw (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x = |randLaw q X (fun U => accept Q₁ Q₂ x U) -
      haarLaw (n := n) (q := q) (fun U => accept Q₁ Q₂ x U)| := rfl

/-- The error of `expKComb x` on the word `Q₁ Q₂` is the advantage of `x`. -/
theorem wordErr_expKComb (X : RandomSchedule n) (Q₁ Q₂ : Query) (x : Experiment n q α) :
    wordErr (randLaw q X) (![Q₁, Q₂] : Word 2) (expKComb x) = X.advantage Q₁ Q₂ x := by
  have h : ∀ a b : ℝ, 1 / 2 * (|a - b| + |(1 - a) - (1 - b)|) = |a - b| := fun a b => by
    rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
    ring
  rw [advantage_eq_randLaw]
  unfold wordErr tv
  simp only [Fintype.sum_bool, kProb_expKComb_true, kProb_expKComb_false, randLaw_accept_compl, haarLaw_accept_compl]
  exact h _ _

end Exp

/-! ## Two-query advantages bound the strong error -/

/-- The law of a random circuit only sees the values of test functions on unitaries. -/
theorem unitarySupp_randLaw (X : RandomSchedule n) : UnitarySupp (randLaw q X) := by
  intro f g h
  change ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get f = ∑ ω, X.prob ω * lawAvg (q := q) (X.sched ω).get g
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [unitarySupp_lawAvg (X.sched ω).get f g h]

/-- The transfer from advantages to combs with channels and many outcomes, for a random schedule. -/
theorem k2wMeasErrLe_randLaw {X : RandomSchedule n} {ε : ℝ}
    (h : ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), X.advantage Q₁ Q₂ x ≤ ε) :
    K2wMeasErrLe (randLaw q X) ε := by
  intro Q₁ Q₂ α κ Ω _ _ _ _ _ c
  unfold tv
  refine half_sum_abs_le _ ε fun B => ?_
  have e1 : ∑ o ∈ B, randLaw q X (fun U => combProb Q₁ Q₂ c U o) =
      randLaw q X (fun U => accept Q₁ Q₂ (dilExp c B) U) := by
    change ∑ o ∈ B, ∑ ω, X.prob ω * ∫ g, combProb Q₁ Q₂ c (circuit (X.sched ω).get g) o
        ∂gateMeasure q (X.sched ω).length =
      ∑ ω, X.prob ω * ∫ g, accept Q₁ Q₂ (dilExp c B) (circuit (X.sched ω).get g) ∂gateMeasure q (X.sched ω).length
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, sum_integral_combProb_circuit]
  have e2 : ∑ o ∈ B, haarLaw (n := n) (q := q) (fun U => combProb Q₁ Q₂ c U o) =
      haarLaw (n := n) (q := q) (fun U => accept Q₁ Q₂ (dilExp c B) U) :=
    sum_integral_combProb_haar Q₁ Q₂ c B
  have h1 : |∑ o ∈ B, randLaw q X (fun U => combProb Q₁ Q₂ c U o) -
      ∑ o ∈ B, haarLaw (n := n) (q := q) (fun U => combProb Q₁ Q₂ c U o)| ≤ ε := by
    rw [e1, e2]
    exact h Q₁ Q₂ _ (dilExp c B)
  rw [Finset.sum_sub_distrib]
  exact h1

/-! ## The equivalence -/

/-- **The strong error at `k = 2` is the largest two-query advantage**, for every random schedule. -/
theorem sErrLe_randLaw_two_iff {X : RandomSchedule n} {ε : ℝ} :
    SErrLe (randLaw q X) 2 ε ↔
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), X.advantage Q₁ Q₂ x ≤ ε := by
  constructor
  · intro h Q₁ Q₂ α _ _ x
    exact (wordErr_expKComb X Q₁ Q₂ x).symm.trans_le (h 2 le_rfl ![Q₁, Q₂] α Unit Bool (expKComb x))
  · intro h
    exact k2w_sErrLe_two (unitarySupp_randLaw X) (k2wMeasErrLe_randLaw h)

/-- The equivalence for an ensemble that is known to be the law of a random schedule. -/
theorem sErrLe_two_iff_of_randLaw {X : RandomSchedule n} {μ : Avg n q} (hX : randLaw q X = μ) {ε : ℝ} :
    SErrLe μ 2 ε ↔
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        |μ (fun U => accept Q₁ Q₂ x U) - haarLaw (n := n) (q := q) (fun U => accept Q₁ Q₂ x U)| ≤ ε := by
  subst hX
  exact sErrLe_randLaw_two_iff

/-- **Fixed schedules.** -/
theorem sErrLe_lawAvg_two_iff {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} :
    SErrLe (lawAvg (q := q) S) 2 ε ↔
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε :=
  sErrLe_two_iff_of_randLaw (randLaw_fixed S)

/-- The predicate `IsStrongTwoDesign` of `Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean` is the strong
2-error of the schedule. -/
theorem isStrongTwoDesign_ofFn_iff [NeZero q] {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} :
    IsStrongTwoDesign q (List.ofFn S) ε ↔ SErrLe (lawAvg (q := q) S) 2 ε := by
  rw [← lawAvg_get_ofFn S]
  exact sErrLe_lawAvg_two_iff.symm

/-- **Independent random edges** drawn from a probability vector `w`. -/
theorem sErrLe_iidLawW_two_iff [NeZero q] {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ} :
    SErrLe (iidLawW n q w T) 2 ε ↔
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε :=
  sErrLe_two_iff_of_randLaw (randLaw_iidSchedule w h0 h1 T)

/-! ## Consequences for a fixed schedule -/

/-- A strong 2-design bounds the advantage of every two-query experiment. -/
theorem advantage_le_of_sErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : SErrLe (lawAvg (q := q) S) 2 ε)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) : advantage S Q₁ Q₂ x ≤ ε :=
  sErrLe_lawAvg_two_iff.1 h Q₁ Q₂ α x

/-- The strong 2-error bounds the `(1,1)` sector, for the law of `S` and for its inverse law. -/
theorem mErrLe_of_sErrLe_two {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : SErrLe (lawAvg (q := q) S) 2 ε) :
    MErrLe (q := q) S ε :=
  mErrLe_of_measErrLe (measErrLe_of_advantage fun Q₁ Q₂ _ _ _ x => advantage_le_of_sErrLe h Q₁ Q₂ x)

end StrongKDesign

end
