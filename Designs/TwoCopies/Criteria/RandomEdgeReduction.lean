import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.TwoCopies.VoterReduction.ReductionProof
import Designs.TwoCopies.VoterReduction.Coins
import Designs.TwoCopies.VoterReduction.MixedUnitary

/-!
# The annealed reduction: Theorems 1 and 2 averaged over independent edges

Proof of `AnnealedReduction` (`RandomEdgeStatement.lean`) from Theorem 1 (mixed types) and Theorem 2.

## Main results

* `StrongDesign.sum_schedWeight`: the schedule weights `∏_t w(S t)` sum to `1`.
* `StrongDesign.sum_schedWeight_voterKernel`: `∑_S schedWeight w S • voterKernel q S = (annVoter q w)^T`.
* `StrongDesign.sum_schedWeight_voterKernel_rev`: the same with `rev S`.
* `StrongDesign.advantage_le_sum_alphaAt`: for every schedule (touching every site or not) a mixed-type experiment has
  advantage at most `∑_y α_y(S')`, `S'` being `S` or `S^rev` according to the last query.
* `StrongDesign.annAdvantage_le_sum_abar`, `StrongDesign.annealedReduction : AnnealedReduction`.
-/

open Finset MeasureTheory

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Schedule weights -/

/-- The schedule weights of a probability vector `w` sum to `1`. -/
theorem sum_schedWeight (w : Edge n → ℝ) (T : ℕ) (hw : ∑ e, w e = 1) :
    ∑ S : Fin T → Edge n, schedWeight w S = 1 := by
  unfold schedWeight
  have := Finset.prod_univ_sum (fun (_ : Fin T) => (Finset.univ : Finset (Edge n))) (fun _ e => w e)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [hw]

theorem schedWeight_nonneg (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) {T : ℕ} (S : Fin T → Edge n) :
    0 ≤ schedWeight w S := Finset.prod_nonneg fun _ _ => hw _

theorem schedWeight_succ (w : Edge n → ℝ) {T : ℕ} (S : Fin (T + 1) → Edge n) :
    schedWeight w S = w (S 0) * schedWeight w (fun k => S k.succ) := by
  unfold schedWeight; rw [Fin.prod_univ_succ]

/-- `S ↦ S^rev` as an equivalence of schedules. -/
def revEquiv (T : ℕ) : (Fin T → Edge n) ≃ (Fin T → Edge n) where
  toFun := rev
  invFun := rev
  left_inv S := by funext k; simp [rev]
  right_inv S := by funext k; simp [rev]

theorem schedWeight_rev (w : Edge n → ℝ) {T : ℕ} (S : Fin T → Edge n) :
    schedWeight w (rev S) = schedWeight w S := by
  unfold schedWeight rev
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k => rfl

/-- The averaged voter kernel of the i.i.d. ensemble is the `T`-th power of the annealed voter model. -/
theorem sum_schedWeight_voterKernel (q : ℕ) (w : Edge n → ℝ) (T : ℕ) :
    ∑ S : Fin T → Edge n, schedWeight w S • voterKernel q S = annVoter q w ^ T := by
  induction T with
  | zero =>
    simp [schedWeight, voterKernel]
  | succ T ih =>
    rw [pow_succ']
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)).sum_comp]
    rw [Fintype.sum_prod_type]
    unfold annVoter at ih ⊢
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hk : voterKernel q (Fin.cons e S : Fin (T + 1) → Edge n) = voterGate q e * voterKernel q S := by
      simp [voterKernel, List.ofFn_succ]
    have hc : (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S) = Fin.cons e S := rfl
    rw [hc, hk, schedWeight_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- The same for the reversed schedules. -/
theorem sum_schedWeight_voterKernel_rev (q : ℕ) (w : Edge n → ℝ) (T : ℕ) :
    ∑ S : Fin T → Edge n, schedWeight w S • voterKernel q (rev S) = annVoter q w ^ T := by
  rw [← sum_schedWeight_voterKernel q w T]
  refine Fintype.sum_equiv (revEquiv T) _ _ fun S => ?_
  show _ = schedWeight w (rev S) • voterKernel q (rev S)
  rw [schedWeight_rev]

/-! ## Advantage of one schedule -/

/-- The schedule whose voter model bounds the advantage of an experiment with last query `Q₂`. -/
def schedFor {L : ℕ} : Query → (Fin L → Edge n) → (Fin L → Edge n)
  | .adj, S => S
  | .trans, S => S
  | .fwd, S => rev S
  | .conj, S => rev S

theorem tauFor_eq [NeZero q] {L : ℕ} (S : Fin L → Edge n) (Q₂ : Query) :
    tauFor (q := q) S Q₂ = tau (q := q) (schedFor Q₂ S) := by
  cases Q₂ <;> rfl

theorem rev_rev {L : ℕ} (S : Fin L → Edge n) : rev (rev S) = S := by
  funext k; simp [rev]

theorem everyTouched_rev {L : ℕ} {S : Fin L → Edge n} (h : EveryTouched S) : EveryTouched (rev S) := by
  intro k
  obtain ⟨i, hi⟩ := h k
  exact ⟨Fin.rev i, by simpa [rev] using hi⟩

theorem everyTouched_schedFor {L : ℕ} {S : Fin L → Edge n} (h : EveryTouched S) (Q₂ : Query) :
    EveryTouched (schedFor Q₂ S) := by
  cases Q₂
  · exact everyTouched_rev h
  · exact h
  · exact h
  · exact everyTouched_rev h

theorem not_everyTouched_schedFor {L : ℕ} {S : Fin L → Edge n} (h : ¬ EveryTouched S) (Q₂ : Query) :
    ¬ EveryTouched (schedFor Q₂ S) := by
  intro h'
  apply h
  cases Q₂
  · simpa [schedFor, rev_rev] using everyTouched_rev h'
  · exact h'
  · exact h'
  · simpa [schedFor, rev_rev] using everyTouched_rev h'

/-- A site touched by no gate is never absorbed: the voter started there stays put. -/
theorem alphaAt_untouched (hn : 2 ≤ n) {L : ℕ} (S : Fin L → Edge n) (y : Fin n)
    (hy : ∀ i, (S i).1.1 ≠ y ∧ (S i).1.2 ≠ y) : alphaAt q S y = 1 := by
  have key : ∀ (B : List (Edge n)), (∀ e ∈ B, e.1.1 ≠ y ∧ e.1.2 ≠ y) →
      Coins.ex q B {y} Coins.notAbs = 1 := by
    intro B
    induction B with
    | nil =>
      intro _
      have h1 : ¬ Absorbed ({y} : Finset (Fin n)) := by
        rintro (h | h)
        · simp at h
        · have : (Finset.univ : Finset (Fin n)).card = 1 := by rw [← h]; simp
          simp at this; omega
      simp [Coins.ex, Coins.notAbs, h1]
    | cons e B ih =>
      intro h
      have hc : ¬ IsConflict ({y} : Finset (Fin n)) e := by
        have := h e (by simp)
        unfold IsConflict
        simp [this.1, this.2]
      rw [Coins.ex_cons, Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc,
        ih fun e he => h e (by simp [he])]
      ring
  rw [Coins.alphaAt_eq_alphaFrom, Coins.alphaFrom_eq_ex]
  refine key _ fun e he => ?_
  rw [List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  exact hy i

theorem alphaAt_nonneg {L : ℕ} (S : Fin L → Edge n) (y : Fin n) : 0 ≤ alphaAt q S y := by
  rw [Coins.alphaAt_eq_alphaFrom, Coins.alphaFrom_eq_ex]
  refine Coins.ex_nonneg q _ _ fun D => ?_
  unfold Coins.notAbs; split_ifs <;> simp

/-- A mixed-type experiment has advantage at most `∑_y α_y(S')`, `S' = S` or `S^rev`, whether or not every site is
touched. -/
theorem advantage_le_sum_alphaAt [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {L : ℕ} (S : Fin L → Edge n)
    (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) (α : Type) [Fintype α] [DecidableEq α]
    (x : Experiment n q α) :
    advantage S Q₁ Q₂ x ≤ ∑ y, alphaAt q (schedFor Q₂ S) y := by
  by_cases hS : EveryTouched S
  · have h1 := (theorem1Mixed n q hq L S hS Q₁ Q₂ hQ).1 α x
    rw [tauFor_eq] at h1
    exact h1.trans (theorem2 n q hq hn L _ (everyTouched_schedFor hS Q₂)).2.1
  · have hy : ∃ y, ∀ i, (S i).1.1 ≠ y ∧ (S i).1.2 ≠ y := by
      unfold EveryTouched at hS
      push Not at hS
      exact hS
    obtain ⟨y, hy⟩ := hy
    have hy' : ∀ i, ((schedFor Q₂ S) i).1.1 ≠ y ∧ ((schedFor Q₂ S) i).1.2 ≠ y := by
      intro i
      cases Q₂
      · exact hy _
      · exact hy i
      · exact hy i
      · exact hy _
    have hsum : 1 ≤ ∑ y, alphaAt q (schedFor Q₂ S) y := by
      rw [← alphaAt_untouched hn _ y hy']
      exact Finset.single_le_sum (f := fun y => alphaAt q (schedFor Q₂ S) y)
        (fun y _ => alphaAt_nonneg _ y) (Finset.mem_univ y)
    refine le_trans ?_ hsum
    -- both averages lie in `[0, 1]`
    have hG0 : 0 ≤ ∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q L :=
      integral_nonneg fun g => accept_nonneg Q₁ Q₂ x _
    have hG1 : ∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q L ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := gateMeasure q L)
        (f := fun g => accept Q₁ Q₂ x (circuit S g)) (C := 1)
        (Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg Q₁ Q₂ x _)]
          exact accept_le_one Q₁ Q₂ x (circuit_mem_unitary S g))
      simpa using (le_abs_self _).trans this
    have hH0 : 0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q) :=
      integral_nonneg fun U => accept_nonneg Q₁ Q₂ x _
    have hH1 : ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q) ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := haar (Reg n q))
        (f := fun U : UG (Reg n q) => accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ)) (C := 1)
        (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg Q₁ Q₂ x _)]
          exact accept_le_one Q₁ Q₂ x U.2)
      simpa using (le_abs_self _).trans this
    unfold advantage
    rw [abs_le]
    constructor <;> linarith

/-! ## Averaging over schedules -/

/-- The averaged `α_y` is the annealed non-absorption probability. -/
theorem sum_schedWeight_alphaAt (w : Edge n → ℝ) (T : ℕ) (Q₂ : Query) (y : Fin n) :
    ∑ S : Fin T → Edge n, schedWeight w S * alphaAt q (schedFor Q₂ S) y = abarFrom q w T {y} := by
  have hmat : ∀ D, ∑ S : Fin T → Edge n, schedWeight w S * voterKernel q (schedFor Q₂ S) {y} D =
      (annVoter q w ^ T) {y} D := by
    intro D
    have h : ∑ S : Fin T → Edge n, schedWeight w S • voterKernel q (schedFor Q₂ S) = annVoter q w ^ T := by
      cases Q₂
      · exact sum_schedWeight_voterKernel_rev q w T
      · exact sum_schedWeight_voterKernel q w T
      · exact sum_schedWeight_voterKernel q w T
      · exact sum_schedWeight_voterKernel_rev q w T
    rw [← h]
    simp [Matrix.sum_apply]
  unfold abarFrom
  simp_rw [Coins.alphaAt_eq_alphaFrom, alphaFrom, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => hmat D

/-- The i.i.d. ensemble's advantage is at most the `w`-average of the advantages of its schedules. -/
theorem annAdvantage_le_sum_abar [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (T : ℕ) (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) (α : Type) [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    annAdvantage (q := q) w T Q₁ Q₂ x ≤ ∑ y, abarFrom q w T {y} := by
  have h1 : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ∑ S : Fin T → Edge n, schedWeight w S * advantage S Q₁ Q₂ x := by
    unfold annAdvantage advantage
    have : (∑ S : Fin T → Edge n, schedWeight w S * ∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q T) -
        ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q) =
        ∑ S : Fin T → Edge n, schedWeight w S * ((∫ g, accept Q₁ Q₂ x (circuit S g) ∂ gateMeasure q T) -
          ∫ U, accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂ haar (Reg n q)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_schedWeight w T hw1, one_mul]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [abs_mul, abs_of_nonneg (schedWeight_nonneg w hw S)]
  refine h1.trans ?_
  calc ∑ S : Fin T → Edge n, schedWeight w S * advantage S Q₁ Q₂ x
      ≤ ∑ S : Fin T → Edge n, schedWeight w S * ∑ y, alphaAt q (schedFor Q₂ S) y :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
          (advantage_le_sum_alphaAt hq hn S Q₁ Q₂ hQ α x) (schedWeight_nonneg w hw S)
    _ = ∑ y, ∑ S : Fin T → Edge n, schedWeight w S * alphaAt q (schedFor Q₂ S) y := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ y, abarFrom q w T {y} := Finset.sum_congr rfl fun y _ => sum_schedWeight_alphaAt w T Q₂ y

/-- Theorems 1 and 2 for the i.i.d. ensemble: mixed-type advantage `≤ ∑_y ᾱ_y(T)`. -/
theorem annealedReduction : AnnealedReduction := by
  intro n q _ hq hn w hw hw1 T Q₁ Q₂ hQ α _ _ x
  exact annAdvantage_le_sum_abar hq hn w hw hw1 T Q₁ Q₂ hQ α x

end StrongDesign
