import Designs.TwoCopies.ConflictCounts.BlockCriterionProof

/-!
# `wallBlocks` for one fixed schedule with windows

A fixed schedule `W₀ B₁ W₁ ⋯ B_R W_R` is a concatenation of `2R + 1` deterministic blocks, of which the `R` windows
`B_k` meet the hypothesis of `wallBlocks`.

## Main results

* `StrongDesign.FixedSchedule.advantage_le_of_windows`: if each of `R` windows meets at least
  `f (min |A| (n − |A|))` conflicts from every non-absorbed `A`, and `16 Σ_f + 18 log (2n/ε) ≤ R log 2`, then every
  two-query experiment has advantage at most `ε`.
* `StrongDesign.FixedSchedule.advantage_same_le_of_windows`: `connectivityWindows` for `R` connected windows.
* `StrongDesign.FixedSchedule.advantage_mixed_le_inactive`: the influence criterion for one fixed schedule.
-/

open Real

noncomputable section

namespace StrongDesign.FixedSchedule

open RandomSchedule

variable {n q : ℕ}

theorem mean_concat_fixed (Ls : List (List (Edge n))) (f : List (Edge n) → ℝ) :
    (concat (Ls.map RandomSchedule.fixed)).mean f = f Ls.flatten := by
  induction Ls generalizing f with
  | nil => exact mean_concat_nil f
  | cons L Ls ih =>
    change ((RandomSchedule.fixed L).append (concat (Ls.map RandomSchedule.fixed))).mean f = _
    rw [mean_append, mean_fixed, ih, List.flatten_cons]

theorem advantage_concat_fixed [NeZero q] {M : ℕ} (S : Fin M → Edge n) (Ls : List (List (Edge n)))
    (h : List.ofFn S = Ls.flatten) (Q₁ Q₂ : Query) {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (concat (Ls.map RandomSchedule.fixed)).advantage Q₁ Q₂ x = StrongDesign.advantage S Q₁ Q₂ x := by
  have key : ∀ F : (M : ℕ) → (Fin M → Edge n) → ℝ, F (List.ofFn S).length (List.ofFn S).get = F M S := fun F =>
    congrArg (fun p : Σ M, Fin M → Edge n => F p.1 p.2) (List.equivSigmaTuple.right_inv ⟨M, S⟩)
  unfold RandomSchedule.advantage StrongDesign.advantage
  rw [mean_concat_fixed, ← h]
  congr 2
  exact key fun M R => ∫ g, accept Q₁ Q₂ x (circuit R g) ∂ gateMeasure q M

theorem le_countBlocks_windows {P : RandomSchedule n → Prop} : ∀ (R : ℕ) (Bw G : Fin R → List (Edge n)),
    (∀ k, P (RandomSchedule.fixed (Bw k))) →
    R ≤ countBlocks P ((List.ofFn fun k => [Bw k, G k]).flatten.map RandomSchedule.fixed)
  | 0, _, _, _ => Nat.zero_le _
  | R + 1, Bw, G, h => by
    classical
    have ih := le_countBlocks_windows R (fun k => Bw k.succ) (fun k => G k.succ) fun k => h k.succ
    unfold countBlocks at ih ⊢
    simp only [List.ofFn_succ, List.flatten_cons, List.map_append, List.countP_append, List.map_cons, List.map_nil,
      List.countP_cons, List.countP_nil, h 0, decide_true, ite_true]
    omega

/-- `wallBlocks` for one fixed schedule with `R` windows that each meet `f (min |A| (n − |A|))` conflicts. -/
theorem advantage_le_of_windows [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M R : ℕ} (S : Fin M → Edge n)
    (f : ℕ → ℝ) (hf : AdmissibleF n f) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : HasWindows S R fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      f (min A.card (n - A.card)) ≤ wallCost B A)
    (hR : 16 * sigmaF n f + 18 * log (2 * n / ε) ≤ log 2 * R) (Q₁ Q₂ : Query) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) : StrongDesign.advantage S Q₁ Q₂ x ≤ ε := by
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  rw [← advantage_concat_fixed S _ hflat]
  refine wallBlocks n q hq hn f ε _ R hf hε hε1 ?_ hR Q₁ Q₂ α x
  have hc := le_countBlocks_windows (P := fun B => ∀ ω : B.Ω, B.prob ω ≠ 0 → ∀ A : Finset (Fin n), ¬ Absorbed A →
    f (min A.card (n - A.card)) ≤ wallCost (B.sched ω) A) R Bw (fun k => W k.succ) fun k _ _ => hP k
  refine hc.trans ?_
  classical
  unfold countBlocks
  rw [List.map_cons, List.countP_cons]
  exact Nat.le_add_right _ _

/-- `connectivityWindows` for one fixed schedule with `R` connected windows, with the weaker rate `4q/(q + 1)²`. -/
theorem advantage_same_le_of_windows [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M R : ℕ} (S : Fin M → Edge n)
    (hW : HasWindows S R IsWindow) (Q₁ Q₂ : Query) (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ ((n : ℝ) - 1) * (4 * q / ((q : ℝ) + 1) ^ 2) ^ R := by
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  rw [← advantage_concat_fixed S _ hflat]
  refine (connectivityWindows n q hq hn _ R ?_ Q₁ Q₂ hQ α x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sameVal_rate_bounds hq).1 (sameVal_rate_le q) R)
    (sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ n))))
  refine (le_countBlocks_windows (P := RandomSchedule.AlwaysConnected) R Bw (fun k => W k.succ)
    fun k _ _ => hP k).trans ?_
  classical
  unfold countBlocks
  rw [List.map_cons, List.countP_cons]
  exact Nat.le_add_right _ _

theorem advantage_fixed [NeZero q] {M : ℕ} (S : Fin M → Edge n) (Q₁ Q₂ : Query) {α : Type*} [Fintype α]
    [DecidableEq α] (x : Experiment n q α) :
    (RandomSchedule.fixed (List.ofFn S)).advantage Q₁ Q₂ x = StrongDesign.advantage S Q₁ Q₂ x := by
  unfold RandomSchedule.advantage
  rw [RandomSchedule.mean_fixed]
  exact congrArg (fun p : Σ M, Fin M → Edge n => StrongDesign.advantage p.2 Q₁ Q₂ x)
    (List.equivSigmaTuple.right_inv ⟨M, S⟩)

/-- The influence criterion for one fixed schedule, in terms of the voter model from single sites. -/
theorem advantage_mixed_le_inactive [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {M : ℕ} (S : Fin M → Edge n) (Q₁ Q₂ : Query)
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    StrongDesign.advantage S Q₁ Q₂ x ≤ 5 / 3 * ∑ y, Coins.ex q (List.ofFn S) {y} inactive := by
  have h := (RandomSchedule.fixed (List.ofFn S)).advantage_mixed_le_inactive hq hn Q₁ Q₂ hQ x
  simp only [RandomSchedule.mean_fixed] at h
  rwa [advantage_fixed] at h

end StrongDesign.FixedSchedule
