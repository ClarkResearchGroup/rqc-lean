import Misc.Designs.Sharpenings.GridStrongRel.RowSum
import Misc.Designs.Sharpenings.GridWeak.Conflicts

/-!
# Row sums of the grid brickwork from the number of conflicts on a path

## Main definitions

* `IsRun σ T A`: `A 0, …, A T` is a possible sequence of sets of the two-copy process, one step for each layer.
* `runConf σ A t`: the number of conflicts of `A t` with the layer `t`.

## Main results

* `schedAct_conf_le`: a layer of disjoint gates gives the factor `eta q ^ conf G A`.
* `rowLe_of_run`: if every run that ends at a nontrivial set has at least `N` conflicts, the row sums are at most
  `eta q ^ N`.
-/

open Finset

noncomputable section

namespace StrongDesign.GridBounds

open BlockEquilibration (eta)
open StrongDesign (brickLayer brickwork GateDisjoint)
open WeakRelativeLower (schedAct)
open GridSharp (RowLe)
open GridWeak (conf Succ)

variable {n L D : ℕ}

/-- `A 0, …, A T` is a possible sequence of sets: `A (t + 1)` comes from `A t` by the layer `t`. -/
def IsRun (σ : ℕ → Fin D × Fin 2) (T : ℕ) (A : ℕ → Finset (Fin (L ^ D))) : Prop :=
  ∀ t < T, Succ (brickLayer L D (σ t).1 (σ t).2) (A t) (A (t + 1))

/-- The number of conflicts of `A t` with the layer `t`. -/
def runConf (σ : ℕ → Fin D × Fin 2) (A : ℕ → Finset (Fin (L ^ D))) (t : ℕ) : ℕ :=
  conf (brickLayer L D (σ t).1 (σ t).2) (A t)

private theorem schedAct_conf_aux {q b : ℝ} (hq : 1 < q) {W : List (Edge n)} {F : Finset (Fin n) → ℝ} :
    ∀ {G : List (Edge n)}, G.Pairwise GateDisjoint → ∀ {A : Finset (Fin n)},
      (∀ A', Succ G A A' → schedAct q W F A' ≤ b) → schedAct q (G ++ W) F A ≤ eta q ^ conf G A * b
  | [], _, A, h => by simpa [conf] using h A ⟨by simp, by simp, by simp⟩
  | e :: G, hG, A, h => by
    obtain ⟨hG1, hG2⟩ := List.pairwise_cons.1 hG
    have key : ∀ B : Finset (Fin n), (∀ x, x ≠ e.1.1 → x ≠ e.1.2 → (x ∈ B ↔ x ∈ A)) → (e.1.1 ∈ B ↔ e.1.2 ∈ B) →
        ((e.1.1 ∈ A ↔ e.1.2 ∈ A) → (e.1.1 ∈ B ↔ e.1.1 ∈ A)) →
        schedAct q (G ++ W) F B ≤ eta q ^ conf G A * b := by
      intro B h1 h2 h3
      obtain ⟨hc, hs⟩ := GridWeak.succ_cons hG1 h1 h2 h3
      rw [← hc]
      exact schedAct_conf_aux hq hG2 fun A' hA' => h A' (hs A' hA')
    have hm : ∀ u v x, x ∈ BlockEquilibration.pullback A u v ↔ (if x = u then v else x) ∈ A := fun u v x => by
      simp [BlockEquilibration.pullback, BlockEquilibration.relabel, Function.update_apply]
    have h1 := key (BlockEquilibration.pullback A e.1.1 e.1.2) (fun x h1 _ => by simp [hm, h1]) (by simp [hm])
      fun h => by simp [hm, h]
    have h2 := key (BlockEquilibration.pullback A e.1.2 e.1.1) (fun x _ h2 => by simp [hm, h2]) (by simp [hm])
      fun _ => by simp [hm]
    rw [List.cons_append, WeakRelativeLower.schedAct_cons, WeakRelativeLower.gateAct, conf, List.countP_cons, ← conf]
    by_cases hc : e.1.1 ∈ A ↔ e.1.2 ∈ A
    · simp only [BlockEquilibration.Crosses, hc, not_true_eq_false, decide_false, ite_false, Bool.false_eq_true,
        one_mul, add_zero]
      linarith only [h1, h2]
    · simp only [BlockEquilibration.Crosses, hc, not_false_eq_true, decide_true, ite_true, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (BlockEquilibration.zero_lt_eta hq).le]

/-- One layer of disjoint gates, for any function `F` at the end. -/
theorem schedAct_conf_le {q b : ℝ} (hq : 1 < q) {W : List (Edge n)} {F : Finset (Fin n) → ℝ} {G : List (Edge n)}
    (hG : G.Pairwise GateDisjoint) {A : Finset (Fin n)} (h : ∀ A', Succ G A A' → schedAct q W F A' ≤ b) :
    schedAct q (G ++ W) F A ≤ eta q ^ conf G A * b :=
  schedAct_conf_aux hq hG h

private theorem layers_succ (σ : ℕ → Fin D × Fin 2) (m k : ℕ) :
    GridWeak.slab L D σ m (k + 1) = brickLayer L D (σ m).1 (σ m).2 ++ GridWeak.slab L D σ (m + 1) k := by
  unfold GridWeak.slab
  rw [List.range'_succ, List.flatMap_cons]

/-- The layers `m, …, T - 1` after the first `m` steps of a run. -/
private theorem run_bound {q : ℝ} (hq : 1 < q) {σ : ℕ → Fin D × Fin 2} {T N : ℕ}
    (h : ∀ A : ℕ → Finset (Fin (L ^ D)), IsRun σ T A → ¬ (A T = ∅ ∨ A T = univ) → N ≤ ∑ t ∈ range T, runConf σ A t)
    (k : ℕ) : ∀ (m : ℕ) (A : ℕ → Finset (Fin (L ^ D))), m + k = T → IsRun σ m A →
      schedAct q (GridWeak.slab L D σ m k) GridSharp.nontriv (A m) ≤ eta q ^ (N - ∑ t ∈ range m, runConf σ A t) := by
  have h0 : 0 ≤ eta q := (BlockEquilibration.zero_lt_eta hq).le
  induction k with
  | zero =>
    intro m A hm hA
    have hmT : m = T := by omega
    change GridSharp.nontriv (A m) ≤ _
    by_cases htr : A m = ∅ ∨ A m = univ
    · rw [GridSharp.nontriv_of_trivial htr]
      exact pow_nonneg h0 _
    · have h1 : N ≤ ∑ t ∈ range m, runConf σ A t := by
        rw [hmT] at hA htr ⊢
        exact h A hA htr
      rw [Nat.sub_eq_zero_of_le h1, pow_zero]
      exact GridSharp.nontriv_le_one _
  | succ k ih =>
    intro m A hm hA
    rw [layers_succ]
    refine (schedAct_conf_le hq (GridDBrick.brickLayer_pairwise (L := L) (σ m).1 (σ m).2)
      (b := eta q ^ (N - ∑ t ∈ range (m + 1), runConf σ A t)) fun A' hA' => ?_).trans ?_
    · obtain ⟨B, hB⟩ : ∃ B : ℕ → Finset (Fin (L ^ D)), B = Function.update A (m + 1) A' := ⟨_, rfl⟩
      have hB1 : B (m + 1) = A' := by rw [hB, Function.update_self]
      have hB2 : ∀ t, t ≤ m → B t = A t := fun t ht => by
        rw [hB, Function.update_of_ne (show t ≠ m + 1 by omega)]
      have hrun : IsRun σ (m + 1) B := by
        intro t ht
        by_cases htm : t = m
        · rw [htm, hB1, hB2 m le_rfl]
          exact hA'
        · rw [hB2 t (by omega), hB2 (t + 1) (by omega)]
          exact hA t (by omega)
      have hsum : ∑ t ∈ range (m + 1), runConf σ B t = ∑ t ∈ range (m + 1), runConf σ A t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := mem_range.1 ht
        unfold runConf
        rw [hB2 t (by omega)]
      have h1 := ih (m + 1) B (by omega) hrun
      rw [hB1, hsum] at h1
      exact h1
    · have h1 : ∑ t ∈ range (m + 1), runConf σ A t = ∑ t ∈ range m, runConf σ A t + runConf σ A m :=
        Finset.sum_range_succ _ _
      have h2 : runConf σ A m = conf (brickLayer L D (σ m).1 (σ m).2) (A m) := rfl
      rw [← pow_add, h1, h2]
      exact pow_le_pow_of_le_one h0 (BlockEquilibration.eta_le_one hq) (by omega)

/-- **From conflicts to row sums.** -/
theorem rowLe_of_run {q : ℝ} (hq : 1 < q) {σ : ℕ → Fin D × Fin 2} {T N : ℕ}
    (h : ∀ A : ℕ → Finset (Fin (L ^ D)), IsRun σ T A → ¬ (A T = ∅ ∨ A T = univ) → N ≤ ∑ t ∈ range T, runConf σ A t) :
    RowLe q (brickwork L D T σ) (eta q ^ N) := by
  intro A
  have h1 : brickwork L D T σ = GridWeak.slab L D σ 0 T := by
    unfold brickwork GridWeak.slab
    rw [List.range_eq_range']
  have h2 := run_bound hq h T 0 (fun _ => A) (Nat.zero_add T) fun t ht => absurd ht (Nat.not_lt_zero t)
  rw [Finset.range_zero, Finset.sum_empty, Nat.sub_zero] at h2
  rw [h1]
  exact h2

end StrongDesign.GridBounds

end
