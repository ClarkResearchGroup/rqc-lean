import Designs.TwoCopies.Criteria.CriteriaProof
import Misc.Designs.Sharpenings.ConnectivityStatement

/-!
# The connectivity criterion with a faster rate

Proof of `Misc/Designs/Sharpenings/ConnectivityStatement.lean`. The main-line proof
(`Designs/TwoCopies/Criteria/SameValue.lean`) follows the expected number of classes in the merge/move process on
partitions of the sites. Here the expected number of pairs of classes is followed instead. If a block can cause `d`
merges of `m` classes and each happens with probability at least `γ`, the expected number of pairs is at most that of
`m - Bin(d, γ)` classes (`classVal_pairs_le_join`), and a block that crosses `T ≤ min(2d, m)` classes removes at least
`T γ (1 - γ/4)(m - 1)/2` pairs (`binPairs_le_of_crossed`).

## Main results

* `connectivityPairs`: the statement `ConnectivityPairs`.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration
open private pairS_comm numClasses_joinGates_moveS_le countBlocks_reverse_map_rev from
  Designs.TwoCopies.Criteria.SameValue

variable {n q : ℕ}

/-! ## A general terminal cost -/

/-- Expected cost `F` of the final partition when `t` is run through the gates of `S` (same process as in `sameVal`,
where `F` is the number of classes minus one). -/
def classVal (th : ℝ) (F : Setoid (Fin n) → ℝ) : List (Edge n) → Setoid (Fin n) → ℝ
  | [], t => F t
  | e :: S, t => (1 - th) * classVal th F S (t ⊔ pairS e.1.1 e.1.2) +
      th * ((classVal th F S (moveS t e.1.1 e.1.2) + classVal th F S (moveS t e.1.2 e.1.1)) / 2)

/-- Number of pairs of classes. -/
def classPairs (t : Setoid (Fin n)) : ℝ := (numClasses t : ℝ) * ((numClasses t : ℝ) - 1) / 2

theorem sameVal_eq_classVal (th : ℝ) (S : List (Edge n)) (t : Setoid (Fin n)) :
    sameVal th S t = classVal th (fun s => (numClasses s : ℝ) - 1) S t := by
  induction S generalizing t with
  | nil => rfl
  | cons e S ih => simp only [sameVal, classVal, ih]

theorem classVal_mono {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) {F G : Setoid (Fin n) → ℝ} (hFG : ∀ t, F t ≤ G t)
    (S : List (Edge n)) (t : Setoid (Fin n)) : classVal th F S t ≤ classVal th G S t := by
  induction S generalizing t with
  | nil => exact hFG t
  | cons e S ih =>
    simp only [classVal]
    have h1' : 0 ≤ 1 - th := by linarith only [h1]
    have m1 := mul_le_mul_of_nonneg_left (ih (t ⊔ pairS e.1.1 e.1.2)) h1'
    have m2 := mul_le_mul_of_nonneg_left (add_le_add (ih (moveS t e.1.1 e.1.2)) (ih (moveS t e.1.2 e.1.1))) h0
    linarith only [m1, m2]

/-- The number of classes minus one is at most the number of pairs of classes. -/
theorem sameVal_le_classVal_pairs (hn : 1 ≤ n) {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n))
    (t : Setoid (Fin n)) : sameVal th S t ≤ classVal th classPairs S t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sameVal_eq_classVal]
  refine classVal_mono h0 h1 (fun s => ?_) S t
  unfold classPairs
  have hm : 1 ≤ numClasses s := numClasses_pos s
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have h' : (2 : ℝ) ≤ numClasses s := by exact_mod_cast h
    nlinarith only [h']

/-- A linear bound for the random schedule `Y` composes with any deterministic prefix `S`. -/
theorem mean_classVal_append_le {th k : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (F : Setoid (Fin n) → ℝ)
    (Y : RandomSchedule n) (hY : ∀ t, Y.mean (fun T => classVal th F T t) ≤ k * F t)
    (S : List (Edge n)) (t : Setoid (Fin n)) :
    Y.mean (fun T => classVal th F (S ++ T) t) ≤ k * classVal th F S t := by
  induction S generalizing t with
  | nil => exact hY t
  | cons e S ih =>
    have h1' : 0 ≤ 1 - th := by linarith only [h1]
    simp only [List.cons_append, classVal, div_eq_inv_mul, RandomSchedule.mean_add,
      RandomSchedule.mean_const_mul]
    have m1 := mul_le_mul_of_nonneg_left (ih (t ⊔ pairS e.1.1 e.1.2)) h1'
    have m2 := mul_le_mul_of_nonneg_left (add_le_add (ih (moveS t e.1.1 e.1.2)) (ih (moveS t e.1.2 e.1.1))) h0
    linarith only [m1, m2]

open Classical in
/-- Independent blocks: every block with the property `P` contracts the cost by `ρ`, the others do not increase it. -/
theorem mean_concat_classVal_le {th ρ : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (hρ : 0 ≤ ρ) (F : Setoid (Fin n) → ℝ)
    (hF : ∀ S t, classVal th F S t ≤ F t) (P : RandomSchedule n → Prop)
    (hP : ∀ B, P B → ∀ t, B.mean (fun S => classVal th F S t) ≤ ρ * F t)
    (Bs : List (RandomSchedule n)) (t : Setoid (Fin n)) :
    (RandomSchedule.concat Bs).mean (fun S => classVal th F S t) ≤ ρ ^ countBlocks P Bs * F t := by
  induction Bs generalizing t with
  | nil =>
    rw [RandomSchedule.mean_concat_nil]
    simp [countBlocks, classVal]
  | cons B Bs ih =>
    rw [RandomSchedule.mean_concat_cons]
    refine (B.mean_mono fun S => mean_classVal_append_le h0 h1 F _ ih S t).trans ?_
    rw [B.mean_const_mul]
    have hk : 0 ≤ ρ ^ countBlocks P Bs := pow_nonneg hρ _
    by_cases h : P B
    · have hcount : countBlocks P (B :: Bs) = countBlocks P Bs + 1 := by simp [countBlocks, h]
      rw [hcount, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hP B h t) hk
    · have hcount : countBlocks P (B :: Bs) = countBlocks P Bs := by simp [countBlocks, h]
      rw [hcount]
      refine mul_le_mul_of_nonneg_left ?_ hk
      exact (B.mean_mono fun S => hF S t).trans (B.mean_const _).le

/-! ## Pairs of classes -/

/-- `E K(K - 1)/2` for `K = m - Bin(d, g)`. -/
def binPairs (g m d : ℝ) : ℝ := m * (m - 1) / 2 - g * d * (m - 1) + g ^ 2 * (d * (d - 1)) / 2

theorem binPairs_succ (g m d : ℝ) :
    binPairs g m d = g * binPairs g (m - 1) (d - 1) + (1 - g) * binPairs g m (d - 1) := by
  unfold binPairs
  ring

theorem binPairs_anti {g m a b : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (ha : a ≤ m - 1) (hab : a ≤ b) (hb : b ≤ m - 1)
    (hm : 1 ≤ m) : binPairs g m b ≤ binPairs g m a := by
  have h1 : g * ((a + b - 1) / 2) ≤ m - 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [ha, hb] : (a + b - 1) / 2 ≤ m - 1) hg0).trans
      (mul_le_of_le_one_left (by linarith only [hm]) hg1)
  have h2 := mul_nonneg (mul_nonneg hg0 (sub_nonneg.2 hab)) (sub_nonneg.2 h1)
  unfold binPairs
  linear_combination h2

theorem binPairs_pred_le {g m d : ℝ} (hg1 : g ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ m - 1) :
    binPairs g (m - 1) d ≤ binPairs g m d := by
  have h := mul_le_of_le_one_left hd0 hg1
  unfold binPairs
  linear_combination h + hd

/-- If `T ≤ 2d` and `T ≤ m`, the expected number of pairs drops by at least `T g (1 - g/4)(m - 1)/2`. -/
theorem binPairs_le_of_crossed {g m d T : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hm : 2 ≤ m) (hd0 : 0 ≤ d)
    (hd : d ≤ m - 1) (hT : T ≤ 2 * d) (hTm : T ≤ m) :
    binPairs g m d ≤ m * (m - 1) / 2 - T * (g * (1 - g / 4) * (m - 1) / 2) := by
  have hr : 0 ≤ g * (1 - g / 4) * (m - 1) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hg0 (by linarith only [hg1])) (by linarith only [hm])) zero_le_two
  -- the case `d ≤ m/2`
  have key : ∀ e : ℝ, 0 ≤ e → 2 * e ≤ m →
      binPairs g m e ≤ m * (m - 1) / 2 - 2 * e * (g * (1 - g / 4) * (m - 1) / 2) := by
    intro e he hem
    have h : 0 ≤ g ^ 2 * e * (m + 1 - 2 * e) :=
      mul_nonneg (mul_nonneg (sq_nonneg g) he) (by linarith only [hem])
    unfold binPairs
    linear_combination h / 4
  by_cases h : 2 * d ≤ m
  · have := mul_le_mul_of_nonneg_right hT hr
    linarith only [this, key d hd0 h]
  · have h1 := binPairs_anti hg0 hg1 (by linarith only [hm] : m / 2 ≤ m - 1) (by linarith only [h] : m / 2 ≤ d) hd
      (by linarith only [hm])
    have h2 := key (m / 2) (by linarith only [hm]) (by linarith only)
    have := mul_le_mul_of_nonneg_right hTm hr
    linarith only [h1, h2, this]

/-- A single move keeps the number of classes, or gives the merged partition. -/
theorem moveS_eq_or (t : Setoid (Fin n)) (u v : Fin n) (h : ¬ t u v) :
    numClasses (moveS t u v) = numClasses t ∨ moveS t u v = t ⊔ pairS u v := by
  obtain ⟨a, b, hab⟩ := exists_moveS_sup_pairS t u v
  by_cases hr : moveS t u v a b
  · exact .inr (by rw [← hab, sup_pairS_eq_self hr])
  · have h1 := numClasses_sup_pairS_of_not_rel hr
    have h2 := numClasses_sup_pairS_of_not_rel h
    rw [hab] at h1
    exact .inl (by omega)

/-- One fixed block: each of the `d` merges in the join of `t` along `S` counts with probability `1 - th`. -/
theorem classVal_pairs_le_join {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (t : Setoid (Fin n)) :
    classVal th classPairs S t ≤
      binPairs (1 - th) (numClasses t) ((numClasses t : ℝ) - numClasses (joinGates S t)) := by
  induction S generalizing t with
  | nil =>
    simp only [classVal, classPairs, joinGates_nil, binPairs]
    exact le_of_eq (by ring)
  | cons e S ih =>
    have : Nonempty (Fin n) := ⟨e.1.1⟩
    rw [joinGates_cons]
    simp only [classVal]
    generalize e.1.1 = u
    generalize e.1.2 = v
    by_cases h : t u v
    · rw [sup_pairS_eq_self h, moveS_eq_self h, moveS_eq_self (t.symm' h)]
      have := ih t
      linarith only [this]
    · have hg0 : 0 ≤ 1 - th := by linarith only [h1]
      have hg1 : 1 - th ≤ 1 := by linarith only [h0]
      have hP : (numClasses (t ⊔ pairS u v) : ℝ) = numClasses t - 1 := by
        rw [← numClasses_sup_pairS_of_not_rel h]
        push_cast
        ring
      have hj1 : (1 : ℝ) ≤ numClasses (joinGates S (t ⊔ pairS u v)) := by
        exact_mod_cast numClasses_pos (joinGates S (t ⊔ pairS u v))
      have hj2 : (numClasses (joinGates S (t ⊔ pairS u v)) : ℝ) ≤ numClasses t - 1 := by
        rw [← hP]
        exact_mod_cast numClasses_anti (le_joinGates S (t ⊔ pairS u v))
      have i1 := ih (t ⊔ pairS u v)
      rw [hP, sub_right_comm] at i1
      set m : ℝ := (numClasses t : ℝ)
      set j : ℝ := (numClasses (joinGates S (t ⊔ pairS u v)) : ℝ) with hj
      have move : ∀ a b : Fin n, ¬ t a b → t ⊔ pairS a b = t ⊔ pairS u v →
          classVal th classPairs S (moveS t a b) ≤ binPairs (1 - th) m (m - j - 1) := by
        intro a b hn hab
        rcases moveS_eq_or t a b hn with hk | hk
        · have i2 := ih (moveS t a b)
          have hJ := numClasses_joinGates_moveS_le S t a b
          have hJ1 : (1 : ℝ) ≤ numClasses (joinGates S (moveS t a b)) := by
            exact_mod_cast numClasses_pos (joinGates S (moveS t a b))
          rw [hab, ← hj] at hJ
          rw [hk] at i2
          exact i2.trans (binPairs_anti hg0 hg1 (by linarith only [hj1]) (by linarith only [hJ])
            (by linarith only [hJ1]) (by linarith only [hj1, hj2]))
        · rw [hk, hab]
          exact i1.trans (binPairs_pred_le hg1 (by linarith only [hj2]) (by linarith only [hj1]))
      have m1 := mul_le_mul_of_nonneg_left i1 hg0
      have m2 := mul_le_mul_of_nonneg_left
        (add_le_add (move u v h rfl) (move v u (fun h' => h (t.symm' h')) (by rw [pairS_comm]))) h0
      rw [binPairs_succ (1 - th) m (m - j)]
      linarith only [m1, m2]

theorem classVal_pairs_le {th : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1) (S : List (Edge n)) (t : Setoid (Fin n)) :
    classVal th classPairs S t ≤ classPairs t := by
  induction S generalizing t with
  | nil => exact le_rfl
  | cons e S ih =>
    have : Nonempty (Fin n) := ⟨e.1.1⟩
    have mono : ∀ s : Setoid (Fin n), numClasses s ≤ numClasses t → classVal th classPairs S s ≤ classPairs t := by
      intro s hs
      have h2 : (1 : ℝ) ≤ numClasses s := by exact_mod_cast numClasses_pos s
      have h3 : (numClasses s : ℝ) ≤ numClasses t := by exact_mod_cast hs
      refine (ih s).trans ?_
      unfold classPairs
      nlinarith only [h2, h3]
    have a1 := mul_le_mul_of_nonneg_left (mono _ (numClasses_anti (le_sup_left : t ≤ t ⊔ pairS e.1.1 e.1.2)))
      (sub_nonneg.2 h1)
    have a2 := mul_le_mul_of_nonneg_left
      (add_le_add (mono _ (numClasses_moveS_le t e.1.1 e.1.2)) (mono _ (numClasses_moveS_le t e.1.2 e.1.1))) h0
    simp only [classVal]
    linarith only [a1, a2]

/-- The class `p` of `t`, as a set of sites. -/
private def classSet (t : Setoid (Fin n)) (p : Quotient t) : Finset (Fin n) :=
  letI := Classical.decEq (Quotient t)
  Finset.univ.filter fun x => Quotient.mk t x = p

private theorem mem_classSet {t : Setoid (Fin n)} {p : Quotient t} {x : Fin n} :
    x ∈ classSet t p ↔ Quotient.mk t x = p := by
  simp [classSet]

/-- Some gate of `S` crosses the class `p` of `t`. -/
private def Crossed (S : List (Edge n)) (t : Setoid (Fin n)) (p : Quotient t) : Prop :=
  ∃ e ∈ S, IsConflict (classSet t p) e

open Classical in
/-- A class that is crossed by a gate of `S` is merged with another one, so every two such classes cost at least
one class. -/
private theorem numClasses_joinGates_add_le (S : List (Edge n)) (t : Setoid (Fin n)) [Fintype (Quotient t)] :
    2 * numClasses (joinGates S t) + (Finset.univ.filter (Crossed S t)).card ≤ 2 * numClasses t := by
  classical
  set s := joinGates S t with hs
  let f : Quotient t → Quotient s :=
    Quotient.lift (Quotient.mk s) (fun _ _ h => Quotient.sound (le_joinGates S t h))
  have hf : ∀ x, f (Quotient.mk t x) = Quotient.mk s x := fun _ => rfl
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk t x, rfl⟩
  set M := Finset.univ.filter (Crossed S t) with hM
  have key : ∀ y : Quotient s,
      2 + (M.filter fun p => f p = y).card ≤ 2 * (Finset.univ.filter fun p => f p = y).card := by
    intro y
    have hsub : M.filter (fun p => f p = y) ⊆ Finset.univ.filter fun p => f p = y :=
      Finset.filter_subset_filter _ (Finset.subset_univ M)
    have hle := Finset.card_le_card hsub
    have hpos : 0 < (Finset.univ.filter fun p => f p = y).card := by
      obtain ⟨p, hp⟩ := hsurj y
      exact Finset.card_pos.2 ⟨p, by simp [hp]⟩
    rcases (M.filter fun p => f p = y).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h, Finset.card_empty]
      omega
    obtain ⟨hpM, rfl⟩ := Finset.mem_filter.1 hp
    obtain ⟨e, he, hc⟩ := (Finset.mem_filter.1 hpM).2
    have hr : f (Quotient.mk t e.1.1) = f (Quotient.mk t e.1.2) := by
      rw [hf, hf]
      exact Quotient.sound (joinGates_rel_of_mem he t)
    simp only [IsConflict, mem_classSet] at hc
    have htwo : 1 < (Finset.univ.filter fun p' => f p' = f p).card := by
      rw [Finset.one_lt_card]
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨p, by simp, Quotient.mk t e.1.2, ?_, fun h => hb h.symm⟩
        rw [Finset.mem_filter, ← hr, ha]
        exact ⟨Finset.mem_univ _, rfl⟩
      · refine ⟨p, by simp, Quotient.mk t e.1.1, ?_, fun h => ha h.symm⟩
        rw [Finset.mem_filter, hr, hb]
        exact ⟨Finset.mem_univ _, rfl⟩
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun y _ => key y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hfib : ∀ A : Finset (Quotient t), ∑ y : Quotient s, (A.filter fun p => f p = y).card = A.card :=
    fun A => (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  rw [hfib, hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_univ] at hsum
  rw [numClasses, numClasses, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The probabilities that a block crosses the classes of `t` add up to at least `c` times their number. -/
private theorem le_mean_card_crossed {c : ℝ} {B : RandomSchedule n} (hB : B.CrossesCuts c) (t : Setoid (Fin n))
    (hm : 2 ≤ numClasses t) [Fintype (Quotient t)] :
    (numClasses t : ℝ) * c ≤ ∑ p : Quotient t, B.mean fun S => open Classical in if Crossed S t p then 1 else 0 := by
  classical
  have hcut : ∀ p : Quotient t, c ≤ B.mean fun S => if Crossed S t p then 1 else 0 := by
    intro p
    have hA : (classSet t p).Nonempty ∧ classSet t p ≠ Finset.univ := by
      refine ⟨?_, fun h => ?_⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep p
        exact ⟨x, mem_classSet.2 rfl⟩
      · have hall : ∀ q : Quotient t, q = p := fun q => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          exact mem_classSet.1 (h ▸ Finset.mem_univ x)
        have : numClasses t ≤ 1 := by
          have : Subsingleton (Quotient t) := ⟨fun a b => (hall a).trans (hall b).symm⟩
          exact Finite.card_le_one_iff_subsingleton.2 this
        omega
    refine (hB (classSet t p) hA.1 hA.2).trans_eq (congrArg B.mean (funext fun S => ?_))
    unfold Crossed
    split_ifs <;> rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hcut p
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hsum
  refine le_trans hsum (le_of_eq (Finset.sum_congr rfl fun p _ => congrArg B.mean (funext fun S => ?_)))
  split_ifs <;> rfl

/-- One block that crosses every cut with probability at least `c` contracts the number of pairs of classes. -/
theorem mean_classVal_pairs_le_of_crossesCuts (hn : 1 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    {B : RandomSchedule n} (hB : B.CrossesCuts c) (t : Setoid (Fin n)) :
    B.mean (fun S => classVal th classPairs S t) ≤
      (1 - c * ((1 - th) * (1 - (1 - th) / 4))) * classPairs t := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hg0 : 0 ≤ 1 - th := by linarith only [h1]
  have hg1 : 1 - th ≤ 1 := by linarith only [h0]
  rcases (numClasses_pos t).eq_or_lt with hm1 | hm2
  · refine (B.mean_mono fun S => classVal_pairs_le h0 h1 S t).trans ?_
    rw [B.mean_const, classPairs, ← hm1]
    simp
  have : Fintype (Quotient t) := Fintype.ofFinite _
  have hm : (2 : ℝ) ≤ numClasses t := by exact_mod_cast hm2
  set r : ℝ := (1 - th) * (1 - (1 - th) / 4) * ((numClasses t : ℝ) - 1) / 2 with hr
  have hr0 : 0 ≤ r :=
    div_nonneg (mul_nonneg (mul_nonneg hg0 (by linarith only [hg1])) (by linarith only [hm])) zero_le_two
  have hpt : ∀ S : List (Edge n), classVal th classPairs S t ≤
      classPairs t + (-r) * ∑ p : Quotient t, if Crossed S t p then (1 : ℝ) else 0 := by
    intro S
    rw [Finset.sum_boole]
    have hJ : (2 : ℝ) * numClasses (joinGates S t) +
        (Finset.univ.filter (Crossed S t)).card ≤ 2 * numClasses t := by
      exact_mod_cast numClasses_joinGates_add_le S t
    have hT : ((Finset.univ.filter (Crossed S t)).card : ℝ) ≤ numClasses t := by
      have := Finset.card_le_univ (Finset.univ.filter (Crossed S t))
      rw [← Nat.card_eq_fintype_card] at this
      exact_mod_cast this
    have hj1 : (1 : ℝ) ≤ numClasses (joinGates S t) := by exact_mod_cast numClasses_pos (joinGates S t)
    have hj2 : (numClasses (joinGates S t) : ℝ) ≤ numClasses t := by
      exact_mod_cast numClasses_anti (le_joinGates S t)
    refine (classVal_pairs_le_join h0 h1 S t).trans ((binPairs_le_of_crossed hg0 hg1 hm
      (by linarith only [hj2]) (by linarith only [hj1]) (by linarith only [hJ]) hT).trans (le_of_eq ?_))
    rw [hr, classPairs]
    ring
  refine (B.mean_mono hpt).trans ?_
  rw [B.mean_add, B.mean_const, B.mean_const_mul, B.mean_sum]
  have hsum := mul_le_mul_of_nonneg_left (le_mean_card_crossed hB t hm2) hr0
  have e : r * ((numClasses t : ℝ) * c) = c * ((1 - th) * (1 - (1 - th) / 4)) * classPairs t := by
    rw [hr, classPairs]
    ring
  rw [e] at hsum
  linarith only [hsum]

/-- `R` blocks that cross every cut, among independent blocks: the bound that counts pairs of classes. -/
theorem mean_concat_sameVal_le_pairs_of_crossesCuts (hn : 2 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hc : 0 ≤ c) (Bs : List (RandomSchedule n)) {R : ℕ}
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs) :
    (RandomSchedule.concat Bs).mean (fun S => sameVal th S ⊥) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 * (1 - c * ((1 - th) * (1 - (1 - th) / 4))) ^ R := by
  classical
  have hbot : classPairs (⊥ : Setoid (Fin n)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [classPairs, numClasses_bot, Fintype.card_fin]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith only [hn2]) (by linarith only [hn2])) zero_le_two
  refine ((RandomSchedule.concat Bs).mean_mono fun S =>
    sameVal_le_classVal_pairs (by omega) h0 h1 S ⊥).trans ?_
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · rw [pow_zero, mul_one, ← hbot]
    exact ((RandomSchedule.concat Bs).mean_mono fun S => classVal_pairs_le h0 h1 S ⊥).trans
      (RandomSchedule.mean_const _ _).le
  have hc1 : c ≤ 1 := by
    obtain ⟨B, _, hB⟩ := List.countP_pos_iff.1 (hRpos.trans_le hR)
    exact le_one_of_crossesCuts hn (of_decide_eq_true hB)
  have hg0 : 0 ≤ (1 - th) * (1 - (1 - th) / 4) := mul_nonneg (by linarith only [h1]) (by linarith only [h0])
  have hg1 : (1 - th) * (1 - (1 - th) / 4) ≤ 1 := by nlinarith only [h0, h1]
  have hx0 := mul_nonneg hc hg0
  have hx1 := (mul_le_mul hc1 hg1 hg0 zero_le_one).trans_eq (one_mul 1)
  have hρ0 : 0 ≤ 1 - c * ((1 - th) * (1 - (1 - th) / 4)) := by linarith only [hx1]
  have hρ1 : 1 - c * ((1 - th) * (1 - (1 - th) / 4)) ≤ 1 := by linarith only [hx0]
  have := mean_concat_classVal_le h0 h1 hρ0 classPairs (classVal_pairs_le h0 h1) (RandomSchedule.CrossesCuts c)
    (fun B hB t => mean_classVal_pairs_le_of_crossesCuts (by omega) h0 h1 hB t) Bs ⊥
  rw [hbot, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 hR) hn1)

/-- The bound that counts pairs of classes, for the reversed schedule. -/
theorem mean_concat_rev_sameVal_le_pairs_of_crossesCuts (hn : 2 ≤ n) {th c : ℝ} (h0 : 0 ≤ th) (h1 : th ≤ 1)
    (hc : 0 ≤ c) (Bs : List (RandomSchedule n)) {R : ℕ}
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs) :
    (RandomSchedule.concat Bs).rev.mean (fun S => sameVal th S ⊥) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 * (1 - c * ((1 - th) * (1 - (1 - th) / 4))) ^ R := by
  rw [RandomSchedule.mean_rev_concat]
  refine mean_concat_sameVal_le_pairs_of_crossesCuts hn h0 h1 hc _ ?_
  rwa [countBlocks_reverse_map_rev _ (RandomSchedule.crossesCuts_rev c)]

/-! ## The criterion -/

private theorem one_sub_theta (q : ℕ) :
    1 - 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 = (((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2 := by
  have h : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The rate with `1 - 2q/(q² + 1)` in place of `γ` is at least as good. -/
private theorem pairs_rate_le (hq : 2 ≤ q) (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) {Bs : List (RandomSchedule n)} {R : ℕ}
    (hR : R ≤ countBlocks (RandomSchedule.CrossesCuts c) Bs) :
    (1 - c * ((1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) * (1 - (1 - 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) / 4))) ^ R ≤
      (1 - c * ((((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2 * (1 - (((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2 / 4))) ^ R := by
  rcases Nat.eq_zero_or_pos R with rfl | hpos
  · simp
  obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hpos.trans_le hR)
  have hc1 := le_one_of_crossesCuts hn hB
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
  have hle := sameVal_rate_le q
  rw [← one_sub_theta]
  generalize 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = x at h0 h1 hle ⊢
  generalize 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 = y at hle ⊢
  have hf : (1 - y) * (1 - (1 - y) / 4) ≤ (1 - x) * (1 - (1 - x) / 4) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hle) (by linarith only [h0, hle] : 0 ≤ 2 + x + y)]
  have hf0 : 0 ≤ (1 - x) * (1 - (1 - x) / 4) := mul_nonneg (by linarith only [h1]) (by linarith only [h0])
  have hf1 : (1 - x) * (1 - (1 - x) / 4) ≤ 1 := by nlinarith only [sq_nonneg (1 - (1 - x) / 2)]
  have h2 := mul_le_mul_of_nonneg_left hf hc
  have h3 := (mul_le_mul hc1 hf1 hf0 zero_le_one).trans_eq (one_mul 1)
  exact pow_le_pow_left₀ (by linarith only [h3]) (by linarith only [h2]) R

/-- Proof of `ConnectivityPairs`. -/
theorem connectivityPairs : ConnectivityPairs := by
  intro n q _ hq hn Bs R c hc hR Q₁ Q₂ hQ α _ _ x
  obtain ⟨h0, h1⟩ := sameVal_rate_bounds hq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := mul_le_mul_of_nonneg_left (pairs_rate_le hq hn hc hR)
    (div_nonneg (mul_nonneg (by linarith only [hn2]) (by linarith only [hn2])) zero_le_two :
      0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2)
  have hf := (mean_concat_sameVal_le_pairs_of_crossesCuts hn h0 h1 hc Bs hR).trans hr
  have hb := (mean_concat_rev_sameVal_le_pairs_of_crossesCuts hn h0 h1 hc Bs hR).trans hr
  cases Q₂
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hb
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hf
  · exact (RandomSchedule.advantage_bwd_le hq hn _ Q₁ _ hQ (.inl rfl) x).trans hf
  · exact (RandomSchedule.advantage_fwd_le hq hn _ Q₁ _ hQ (.inr rfl) x).trans hb

end StrongDesign
