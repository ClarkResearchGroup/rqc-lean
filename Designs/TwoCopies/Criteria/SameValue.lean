import Designs.TwoCopies.ConnectedBlocks.ClusterProcess
import Designs.TwoCopies.Criteria.ClassValue

/-!
# The value `sameVal` of a schedule: connectivity bounds

The quantity `sameVal th S t` is the expected number of classes minus one after the partition `t` is run through the
gates of `S`. All results below are combinatorics of set partitions, for `0 ≤ th ≤ 1`.

## Main results

* `sameVal_le_join`: `sameVal th S t` is at most `th (N t - 1) + (1 - th) (N (joinGates S t) - 1)`, where `N` counts
  classes and `joinGates S t` joins `t` along all gates of `S`.
* `mean_sameVal_append_le`: a linear bound for a random schedule `Y` composes with any deterministic prefix.
* `mean_sameVal_le_of_crossesCuts`, `mean_sameVal_le_of_alwaysConnected`: the contraction of one block, with factor
  `1 - (1 - th) c / 2`, respectively `th`. The first one follows one class at a time (`ClassValue.lean`).
* `mean_concat_replicate_sameVal_le`: `T` independent copies of a block that contracts the value.
* `mean_concat_sameVal_le_of_crossesCuts`, `mean_concat_sameVal_le_of_alwaysConnected`: `R` such blocks among
  independent blocks give `(n - 1)` times the `R`-th power of the factor.
* `mean_concat_rev_sameVal_le_of_crossesCuts`, `mean_concat_rev_sameVal_le_of_alwaysConnected`: the same bounds for
  the reversed schedule.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ}

/-- The partition `t` joined along all gates of `S`. -/
def joinGates (S : List (Edge n)) (t : Setoid (Fin n)) : Setoid (Fin n) := joinAll (S.map fun e => e.1) t

theorem joinGates_nil (t : Setoid (Fin n)) : joinGates [] t = t := rfl

theorem joinGates_cons (e : Edge n) (S : List (Edge n)) (t : Setoid (Fin n)) :
    joinGates (e :: S) t = joinGates S (t ⊔ pairS e.1.1 e.1.2) := rfl

theorem joinGates_sup_pairS (S : List (Edge n)) (s : Setoid (Fin n)) (a b : Fin n) :
    joinGates S (s ⊔ pairS a b) = joinGates S s ⊔ pairS a b := by
  induction S generalizing s with
  | nil => rfl
  | cons e S ih => rw [joinGates_cons, joinGates_cons, sup_right_comm, ih]

theorem le_joinGates (S : List (Edge n)) (t : Setoid (Fin n)) : t ≤ joinGates S t := by
  induction S generalizing t with
  | nil => exact le_rfl
  | cons e S ih => exact le_sup_left.trans (ih _)

theorem joinGates_rel_of_mem {S : List (Edge n)} {e : Edge n} (he : e ∈ S) (t : Setoid (Fin n)) :
    joinGates S t e.1.1 e.1.2 := by
  induction S generalizing t with
  | nil => simp at he
  | cons d S ih =>
    rw [joinGates_cons]
    rcases List.mem_cons.1 he with rfl | h
    · exact le_joinGates S _ (pairS_le.1 (le_sup_right : pairS e.1.1 e.1.2 ≤ t ⊔ pairS e.1.1 e.1.2))
    · exact ih h _

theorem joinGates_eq_top_of_isWindow {S : List (Edge n)} (hS : IsWindow S) (t : Setoid (Fin n)) :
    joinGates S t = ⊤ := by
  refine top_le_iff.1 fun x y _ => ?_
  have h := (SimpleGraph.reachable_iff_reflTransGen x y).1 (hS.preconnected x y)
  induction h with
  | refl => exact (joinGates S t).refl' x
  | @tail b c _ hbc ih =>
    refine (joinGates S t).trans' (ih trivial) ?_
    obtain ⟨⟨e, he, hz⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hbc
    have hr := joinGates_rel_of_mem he t
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr
    · exact (joinGates S t).symm' hr

private theorem pairS_comm (a b : Fin n) : pairS a b = pairS b a :=
  le_antisymm (pairS_le.2 ((pairS b a).symm' (pairS_le.1 le_rfl)))
    (pairS_le.2 ((pairS a b).symm' (pairS_le.1 le_rfl)))

/-- Joining after a single move loses at most one merge compared with joining after the merge. -/
private theorem numClasses_joinGates_moveS_le (S : List (Edge n)) (t : Setoid (Fin n)) (u v : Fin n) :
    (numClasses (joinGates S (moveS t u v)) : ℝ) ≤ numClasses (joinGates S (t ⊔ pairS u v)) + 1 := by
  obtain ⟨a, b, hab⟩ := exists_moveS_sup_pairS t u v
  have : numClasses (joinGates S (moveS t u v)) ≤ numClasses (joinGates S (t ⊔ pairS u v)) + 1 := by
    rw [← hab, joinGates_sup_pairS]
    exact numClasses_le_sup_pairS_add_one _ a b
  exact_mod_cast this

/-- The core inequality: the value is at most the interpolation between `t` and its join along `S`. -/
theorem sameVal_le_join {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (t : Setoid (Fin n)) :
    sameVal th S t ≤
      th * ((numClasses t : ℝ) - 1) + (1 - th) * ((numClasses (joinGates S t) : ℝ) - 1) := by
  induction S generalizing t with
  | nil =>
    simp only [sameVal, joinGates_nil]
    linarith
  | cons e S ih =>
    rw [joinGates_cons]
    simp only [sameVal]
    generalize e.1.1 = u
    generalize e.1.2 = v
    by_cases h : t u v
    · rw [sup_pairS_eq_self h, moveS_eq_self h, moveS_eq_self (t.symm' h)]
      have := ih t
      linarith
    · have h1' : 0 ≤ 1 - th := by linarith
      have hP : (numClasses (t ⊔ pairS u v) : ℝ) = numClasses t - 1 := by
        rw [← numClasses_sup_pairS_of_not_rel h]
        push_cast
        ring
      have i1 := ih (t ⊔ pairS u v)
      rw [hP] at i1
      have move : ∀ a b : Fin n, t ⊔ pairS a b = t ⊔ pairS u v →
          sameVal th S (moveS t a b) ≤ th * ((numClasses t : ℝ) - 1) +
            (1 - th) * (((numClasses (joinGates S (t ⊔ pairS u v)) : ℝ) + 1) - 1) := by
        intro a b hab
        have hM : (numClasses (moveS t a b) : ℝ) ≤ numClasses t := by
          exact_mod_cast numClasses_moveS_le t a b
        have hJ := numClasses_joinGates_moveS_le S t a b
        rw [hab] at hJ
        exact (ih (moveS t a b)).trans (add_le_add
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hM 1) h0)
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hJ 1) h1'))
      have m1 := mul_le_mul_of_nonneg_left i1 h1'
      have m2 := mul_le_mul_of_nonneg_left (add_le_add (move u v rfl) (move v u (by rw [pairS_comm]))) h0
      linarith

theorem sameVal_le_excess {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (t : Setoid (Fin n)) :
    sameVal th S t ≤ (numClasses t : ℝ) - 1 := by
  have h : (numClasses (joinGates S t) : ℝ) ≤ numClasses t := by
    exact_mod_cast numClasses_anti (le_joinGates S t)
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (sub_nonneg.2 h1)
  have := sameVal_le_join h0 h1 S t
  linarith

/-- A linear bound for the random schedule `Y` composes with any deterministic prefix `S`. -/
theorem mean_sameVal_append_le {th k : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (Y : RandomSchedule n)
    (hY : ∀ t, Y.mean (fun T => sameVal th T t) ≤ k * ((numClasses t : ℝ) - 1))
    (S : List (Edge n)) (t : Setoid (Fin n)) :
    Y.mean (fun T => sameVal th (S ++ T) t) ≤ k * sameVal th S t := by
  induction S generalizing t with
  | nil => exact hY t
  | cons e S ih =>
    have h1' : 0 ≤ 1 - th := by linarith
    simp only [List.cons_append, sameVal, div_eq_inv_mul, RandomSchedule.mean_add,
      RandomSchedule.mean_const_mul]
    have m1 := mul_le_mul_of_nonneg_left (ih (t ⊔ pairS e.1.1 e.1.2)) h1'
    have m2 := mul_le_mul_of_nonneg_left (add_le_add (ih (moveS t e.1.1 e.1.2)) (ih (moveS t e.1.2 e.1.1))) h0
    linarith

/-! ## One block -/

/-- One block that crosses every cut with probability at least `c` contracts the value. -/
theorem mean_sameVal_le_of_crossesCuts (hn : 1 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hc : 0 ≤ c)
    {B : RandomSchedule n} (hB : B.CrossesCuts c) (t : Setoid (Fin n)) :
    B.mean (fun S => sameVal th S t) ≤ (1 - (1 - th) * c / 2) * ((numClasses t : ℝ) - 1) := by
  classical
  have h1' : 0 ≤ 1 - th := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine mean_sameVal_le_of_oneClassVal hn h0 h1 (fun A hA => ?_) t
  by_cases hU : A = Finset.univ
  · refine (B.mean_mono fun S => (oneClassVal_bounds h0 h1 S A).2).trans ?_
    rw [B.mean_const, hU, Finset.card_univ, Fintype.card_fin, div_self hn0.ne']
    linarith
  have hcut : c ≤ B.mean fun S => if ∃ e ∈ S, IsConflict A e then 1 else 0 :=
    (hB A hA hU).trans_eq (congrArg B.mean (funext fun S => by split_ifs <;> rfl))
  have hpt : ∀ S : List (Edge n), oneClassVal th S A ≤
      1 + (-((1 - th) / 2)) * if ∃ e ∈ S, IsConflict A e then (1 : ℝ) else 0 := by
    intro S
    split_ifs with h
    · have := oneClassVal_le_of_crossed h0 h1 h
      linarith
    · have := (oneClassVal_bounds h0 h1 S A).2
      linarith
  refine (B.mean_mono hpt).trans ?_
  rw [B.mean_add, B.mean_const, B.mean_const_mul]
  have := mul_le_mul_of_nonneg_left hcut (div_nonneg h1' zero_le_two)
  have := mul_nonneg (mul_nonneg h1' hc) (div_nonneg (Nat.cast_nonneg A.card) hn0.le)
  linarith

/-- One block that is connected with probability one contracts the value by `th`. -/
theorem mean_sameVal_le_of_alwaysConnected (hn : 1 ≤ n) {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    {B : RandomSchedule n} (hB : B.AlwaysConnected) (t : Setoid (Fin n)) :
    B.mean (fun S => sameVal th S t) ≤ th * ((numClasses t : ℝ) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_trans ?_ (B.mean_const _).le
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : B.prob ω = 0
  · simp [hω]
  refine mul_le_mul_of_nonneg_left ?_ (B.prob_nonneg ω)
  have := sameVal_le_join h0 h1 (B.sched ω) t
  rw [joinGates_eq_top_of_isWindow (hB ω hω), numClasses_top] at this
  simpa using this

/-! ## Independent blocks -/

open Classical in
private theorem mean_concat_sameVal_le {th ρ : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hρ : 0 ≤ ρ)
    (P : RandomSchedule n → Prop)
    (hP : ∀ B, P B → ∀ t, B.mean (fun S => sameVal th S t) ≤ ρ * ((numClasses t : ℝ) - 1))
    (Bs : List (RandomSchedule n)) (t : Setoid (Fin n)) :
    (RandomSchedule.concat Bs).mean (fun S => sameVal th S t) ≤
      ρ ^ countBlocks P Bs * ((numClasses t : ℝ) - 1) := by
  induction Bs generalizing t with
  | nil =>
    rw [RandomSchedule.mean_concat_nil]
    simp [countBlocks, sameVal]
  | cons B Bs ih =>
    rw [RandomSchedule.mean_concat_cons]
    refine (B.mean_mono fun S => mean_sameVal_append_le h0 h1 _ ih S t).trans ?_
    rw [B.mean_const_mul]
    have hk : 0 ≤ ρ ^ countBlocks P Bs := pow_nonneg hρ _
    by_cases h : P B
    · have hcount : countBlocks P (B :: Bs) = countBlocks P Bs + 1 := by simp [countBlocks, h]
      rw [hcount, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hP B h t) hk
    · have hcount : countBlocks P (B :: Bs) = countBlocks P Bs := by simp [countBlocks, h]
      rw [hcount]
      refine mul_le_mul_of_nonneg_left ?_ hk
      exact (B.mean_mono fun S => sameVal_le_excess h0 h1 S t).trans (B.mean_const _).le

/-- A probability bound: if some schedule crosses every cut with probability at least `c`, then `c ≤ 1`. -/
theorem le_one_of_crossesCuts (hn : 2 ≤ n) {c : ℝ} {B : RandomSchedule n} (hB : B.CrossesCuts c) : c ≤ 1 := by
  classical
  have hne : ({⟨0, by omega⟩} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  refine (hB _ (Finset.singleton_nonempty _) hne).trans ((B.mean_mono fun S => ?_).trans (B.mean_const 1).le)
  split <;> norm_num

/-- `T` independent copies of a block that contracts the value by `ρ`. -/
theorem mean_concat_replicate_sameVal_le {th ρ : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hρ : 0 ≤ ρ) (B : RandomSchedule n)
    (hB : ∀ t, B.mean (fun S => sameVal th S t) ≤ ρ * ((numClasses t : ℝ) - 1)) (T : ℕ) (t : Setoid (Fin n)) :
    (RandomSchedule.concat (List.replicate T B)).mean (fun S => sameVal th S t) ≤
      ρ ^ T * ((numClasses t : ℝ) - 1) := by
  induction T generalizing t with
  | zero =>
    rw [List.replicate_zero, RandomSchedule.mean_concat_nil, pow_zero, one_mul]
    exact le_rfl
  | succ T ih =>
    rw [List.replicate_succ, RandomSchedule.mean_concat_cons]
    refine (B.mean_mono fun S => mean_sameVal_append_le h0 h1 _ ih S t).trans ?_
    rw [B.mean_const_mul, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB t) (pow_nonneg hρ T)

/-- `R` blocks that cross every cut, among independent blocks. -/
theorem mean_concat_sameVal_le_of_crossesCuts (hn : 2 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hc : 0 ≤ c)
    (Bs : List (RandomSchedule n)) {R : ℕ} (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs) :
    (RandomSchedule.concat Bs).mean (fun S => sameVal th S ⊥) ≤
      ((n : ℝ) - 1) * (1 - (1 - th) * c / 2) ^ R := by
  classical
  have hbot : (numClasses (⊥ : Setoid (Fin n)) : ℝ) = n := by rw [numClasses_bot, Fintype.card_fin]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · rw [pow_zero, mul_one, ← hbot]
    exact ((RandomSchedule.concat Bs).mean_mono fun S => sameVal_le_excess h0 h1 S ⊥).trans
      (RandomSchedule.mean_const _ _).le
  have hc1 : c ≤ 1 := by
    obtain ⟨B, _, hB⟩ := List.countP_pos_iff.1 (hRpos.trans_le hR)
    exact le_one_of_crossesCuts hn (of_decide_eq_true hB)
  have hx0 : 0 ≤ (1 - th) * c := mul_nonneg (by linarith) hc
  have hx1 : (1 - th) * c ≤ 1 := (mul_le_mul (by linarith : 1 - th ≤ 1) hc1 hc zero_le_one).trans_eq (one_mul 1)
  have hρ0 : 0 ≤ 1 - (1 - th) * c / 2 := by linarith
  have hρ1 : 1 - (1 - th) * c / 2 ≤ 1 := by linarith
  have := mean_concat_sameVal_le h0 h1 hρ0 (RandomSchedule.CrossesCuts c)
    (fun B hB t => mean_sameVal_le_of_crossesCuts (by omega) h0 h1 hc hB t) Bs ⊥
  rw [hbot, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 hR) hn1)

/-- `R` always connected blocks, among independent blocks. -/
theorem mean_concat_sameVal_le_of_alwaysConnected (hn : 2 ≤ n) {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (Bs : List (RandomSchedule n)) {R : ℕ} (hR : R ≤ countBlocks RandomSchedule.AlwaysConnected Bs) :
    (RandomSchedule.concat Bs).mean (fun S => sameVal th S ⊥) ≤ ((n : ℝ) - 1) * th ^ R := by
  have hbot : (numClasses (⊥ : Setoid (Fin n)) : ℝ) = n := by rw [numClasses_bot, Fintype.card_fin]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have := mean_concat_sameVal_le h0 h1 h0 RandomSchedule.AlwaysConnected
    (fun B hB t => mean_sameVal_le_of_alwaysConnected (by omega) h0 h1 hB t) Bs ⊥
  rw [hbot, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 hR) hn1)

/-! ## Reversed schedules -/

namespace RandomSchedule

theorem mean_comm (X Y : RandomSchedule n) (f : List (Edge n) → List (Edge n) → ℝ) :
    (X.mean fun S => Y.mean fun T => f S T) = Y.mean fun T => X.mean fun S => f S T := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mean_concat_append (As Bs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat (As ++ Bs)).mean f = (concat As).mean fun S => (concat Bs).mean fun T => f (S ++ T) := by
  induction As generalizing f with
  | nil => simp [mean_concat_nil]
  | cons A As ih =>
    rw [List.cons_append, mean_concat_cons, mean_concat_cons]
    simp only [ih, List.append_assoc]

/-- Reversing a concatenation of independent blocks reverses the order of the blocks and each block. -/
theorem mean_rev_concat (Bs : List (RandomSchedule n)) (f : List (Edge n) → ℝ) :
    (concat Bs).rev.mean f = (concat (Bs.map rev).reverse).mean f := by
  induction Bs generalizing f with
  | nil => simp [mean_rev, mean_concat_nil]
  | cons B Bs ih =>
    rw [mean_rev, mean_concat_cons, List.map_cons, List.reverse_cons, mean_concat_append]
    simp only [mean_concat_cons, mean_concat_nil, List.append_nil, List.reverse_append]
    rw [mean_comm, ← ih, mean_rev]
    simp only [mean_rev]

theorem crossesCuts_rev (c : ℝ) (B : RandomSchedule n) : B.rev.CrossesCuts c ↔ B.CrossesCuts c := by
  unfold CrossesCuts
  refine forall_congr' fun A => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [mean_rev]
  refine iff_of_eq (congrArg (fun f => c ≤ B.mean f) (funext fun S => ?_))
  split_ifs with h h' h'
  · rfl
  · exact absurd (h.imp fun e he => ⟨List.mem_reverse.1 he.1, he.2⟩) h'
  · exact absurd (h'.imp fun e he => ⟨List.mem_reverse.2 he.1, he.2⟩) h
  · rfl

theorem alwaysConnected_rev (B : RandomSchedule n) : B.rev.AlwaysConnected ↔ B.AlwaysConnected := by
  have h : ∀ S : List (Edge n), IsWindow S.reverse ↔ IsWindow S := fun S => by
    simp only [IsWindow, gateGraph, List.mem_reverse]
  exact forall_congr' fun ω => imp_congr_right fun _ => h _

end RandomSchedule

private theorem countBlocks_reverse_map_rev (P : RandomSchedule n → Prop) (hP : ∀ B, P B.rev ↔ P B)
    (Bs : List (RandomSchedule n)) : countBlocks P (Bs.map RandomSchedule.rev).reverse = countBlocks P Bs := by
  classical
  unfold countBlocks
  rw [List.countP_reverse, List.countP_map]
  exact List.countP_congr fun B _ => by simp [hP]

/-- `R` blocks that cross every cut, for the reversed schedule. -/
theorem mean_concat_rev_sameVal_le_of_crossesCuts (hn : 2 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hc : 0 ≤ c) (Bs : List (RandomSchedule n)) {R : ℕ}
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs) :
    (RandomSchedule.concat Bs).rev.mean (fun S => sameVal th S ⊥) ≤
      ((n : ℝ) - 1) * (1 - (1 - th) * c / 2) ^ R := by
  rw [RandomSchedule.mean_rev_concat]
  refine mean_concat_sameVal_le_of_crossesCuts hn h0 h1 hc _ ?_
  rwa [countBlocks_reverse_map_rev _ (RandomSchedule.crossesCuts_rev c)]

/-- `R` always connected blocks, for the reversed schedule. -/
theorem mean_concat_rev_sameVal_le_of_alwaysConnected (hn : 2 ≤ n) {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (Bs : List (RandomSchedule n)) {R : ℕ} (hR : R ≤ countBlocks RandomSchedule.AlwaysConnected Bs) :
    (RandomSchedule.concat Bs).rev.mean (fun S => sameVal th S ⊥) ≤ ((n : ℝ) - 1) * th ^ R := by
  rw [RandomSchedule.mean_rev_concat]
  refine mean_concat_sameVal_le_of_alwaysConnected hn h0 h1 _ ?_
  rwa [countBlocks_reverse_map_rev _ RandomSchedule.alwaysConnected_rev]

end StrongDesign
