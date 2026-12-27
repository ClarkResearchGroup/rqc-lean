import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Forget

/-!
# Tracked sets grow

A site `y` is followed through a word as the set `track W ω {y}`. If a site lies in a small block at the end, it lies in
one of these sets, which is small as well, and the sets that belong to different blocks are disjoint at all times
(`exists_survives`, Step 1 of `r4_labels.md`). For labels with the product law the sets grow: with
`θ = (u/(1 - u))^{1/2}` the mean of `θ ^ size` falls by the factor `2 (u (1 - u))^{1/2} < 1` at every gate that leaves
the set (`one_gate`, Step 3). Since the start labels are almost forgotten, the same holds for them up to a factor
`(1 + ε) ^ 2` for each such gate (`growth`, Steps 2 and 3).

* `tracked_prob`: after `t` connected words, the probability that given sites lie in different small blocks is at most
  `K (b ^ t θ ^ C) ^ (- number of sites)`, where `b > 1`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## The constants -/

/-- `θ = (u/(1 - u))^{1/2}`. -/
def shrink (q : ℝ) : ℝ := Real.sqrt (moveRate q / (1 - moveRate q))

/-- `2 (1 - u) θ = 2 (u (1 - u))^{1/2}`. -/
def growRate (q : ℝ) : ℝ := 2 * (1 - moveRate q) * shrink q

theorem one_sub_moveRate_pos (hq : 1 < q) : 0 < 1 - moveRate q := by
  linarith [two_mul_moveRate_lt hq, moveRate_pos hq]

theorem shrink_pos (hq : 1 < q) : 0 < shrink q := Real.sqrt_pos.2 (div_pos (moveRate_pos hq) (one_sub_moveRate_pos hq))

theorem shrink_sq (hq : 1 < q) : (1 - moveRate q) * shrink q ^ 2 = moveRate q := by
  have h1 := one_sub_moveRate_pos hq
  have h2 : shrink q ^ 2 = moveRate q / (1 - moveRate q) :=
    Real.sq_sqrt (div_nonneg (moveRate_pos hq).le h1.le)
  rw [h2, mul_comm]
  exact div_mul_cancel₀ (moveRate q) h1.ne'

theorem shrink_lt_one (hq : 1 < q) : shrink q < 1 := by
  by_contra h
  have h1 : 1 ≤ shrink q := not_lt.1 h
  have h2 : 1 ≤ shrink q ^ 2 := one_le_pow₀ h1
  have h3 := mul_le_mul_of_nonneg_left h2 (one_sub_moveRate_pos hq).le
  linarith [shrink_sq hq, two_mul_moveRate_lt hq]

theorem growRate_pos (hq : 1 < q) : 0 < growRate q :=
  mul_pos (mul_pos two_pos (one_sub_moveRate_pos hq)) (shrink_pos hq)

theorem growRate_sq (hq : 1 < q) : growRate q ^ 2 = 4 * moveRate q * (1 - moveRate q) := by
  unfold growRate
  linear_combination 4 * (1 - moveRate q) * shrink_sq hq

theorem growRate_lt_one (hq : 1 < q) : growRate q < 1 := by
  by_contra h
  have h1 : 1 ≤ growRate q := not_lt.1 h
  have h2 : 1 ≤ growRate q ^ 2 := one_le_pow₀ h1
  have h3 : 0 < (1 - 2 * moveRate q) ^ 2 := pow_pos (by linarith [two_mul_moveRate_lt hq]) 2
  have h4 : (1 - 2 * moveRate q) ^ 2 = 1 - 4 * moveRate q * (1 - moveRate q) := by ring
  linarith [growRate_sq hq]

theorem two_moveRate_le (hq : 1 < q) : 2 * moveRate q ≤ growRate q ^ 2 := by
  have h1 : 0 ≤ moveRate q * (1 - 2 * moveRate q) :=
    mul_nonneg (moveRate_pos hq).le (by linarith [two_mul_moveRate_lt hq])
  have h2 : 4 * moveRate q * (1 - moveRate q) - 2 * moveRate q = 2 * (moveRate q * (1 - 2 * moveRate q)) := by ring
  linarith [growRate_sq hq]

/-! ## Indicators -/

open Classical in
/-- `1` if `p` holds and `0` otherwise. -/
def indic (p : Prop) : ℝ := if p then 1 else 0

theorem indic_of {p : Prop} (h : p) : indic p = 1 := by
  unfold indic
  exact ite_eq_left h

theorem indic_of_not {p : Prop} (h : ¬p) : indic p = 0 := by
  unfold indic
  exact ite_eq_right h

theorem indic_nonneg (p : Prop) : 0 ≤ indic p := by
  by_cases h : p
  · rw [indic_of h]
    exact zero_le_one
  · exact le_of_eq (indic_of_not h).symm

theorem indic_le_one (p : Prop) : indic p ≤ 1 := by
  by_cases h : p
  · exact le_of_eq (indic_of h)
  · rw [indic_of_not h]
    exact zero_le_one

/-- `1` if `s` lies in `S` and `0` otherwise. -/
def mark (S : Finset (Fin n)) (s : Fin n) : ℝ := if s ∈ S then 1 else 0

theorem mark_of_mem {S : Finset (Fin n)} {s : Fin n} (h : s ∈ S) : mark S s = 1 := ite_eq_left h

theorem mark_of_notMem {S : Finset (Fin n)} {s : Fin n} (h : s ∉ S) : mark S s = 0 := ite_eq_right h

theorem mark_nonneg (S : Finset (Fin n)) (s : Fin n) : 0 ≤ mark S s := by
  by_cases h : s ∈ S
  · rw [mark_of_mem h]
    exact zero_le_one
  · exact le_of_eq (mark_of_notMem h).symm

/-! ## Exchange of the two sites of a gate -/

/-- The exchange of the two sites of the gate. -/
def exch (e : Gate n) (s : Fin n) : Fin n := Equiv.swap e.fst e.snd s

theorem exch_exch (e : Gate n) (s : Fin n) : exch e (exch e s) = s := Equiv.swap_apply_self _ _ _

theorem exch_fst (e : Gate n) : exch e e.fst = e.snd := Equiv.swap_apply_left _ _

theorem exch_snd (e : Gate n) : exch e e.snd = e.fst := Equiv.swap_apply_right _ _

theorem exch_of_ne {e : Gate n} {s : Fin n} (h1 : s ≠ e.fst) (h2 : s ≠ e.snd) : exch e s = s :=
  Equiv.swap_apply_of_ne_of_ne h1 h2

/-- A site relative to a set that the gate splits: it is an end inside, an end outside, another site inside, or another
site outside. -/
theorem mark_cases {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) (s : Fin n) :
    (mark P s = 1 ∧ mark P (exch e s) = 0 ∧ mark (lo e P) s = 0 ∧ mark (hi e P) s = 1) ∨
    (mark P s = 0 ∧ mark P (exch e s) = 1 ∧ mark (lo e P) s = 0 ∧ mark (hi e P) s = 1) ∨
    (mark P s = 1 ∧ mark P (exch e s) = 1 ∧ mark (lo e P) s = 1 ∧ mark (hi e P) s = 1) ∨
    (mark P s = 0 ∧ mark P (exch e s) = 0 ∧ mark (lo e P) s = 0 ∧ mark (hi e P) s = 0) := by
  by_cases h1 : s = e.fst
  · have h3 := mark_of_notMem (fst_notMem_lo e P)
    have h4 := mark_of_mem (fst_mem_hi e P)
    rw [h1, exch_fst]
    rcases splits_cases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨mark_of_mem a, mark_of_notMem b, h3, h4⟩
    · exact Or.inr (Or.inl ⟨mark_of_notMem a, mark_of_mem b, h3, h4⟩)
  · by_cases h2 : s = e.snd
    · have h3 := mark_of_notMem (snd_notMem_lo e P)
      have h4 := mark_of_mem (snd_mem_hi e P)
      rw [h2, exch_snd]
      rcases splits_cases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inl ⟨mark_of_notMem b, mark_of_mem a, h3, h4⟩)
      · exact Or.inl ⟨mark_of_mem b, mark_of_notMem a, h3, h4⟩
    · rw [exch_of_ne h1 h2]
      by_cases hs : s ∈ P
      · have h3 := mark_of_mem hs
        have h4 : s ∈ hi e P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
        exact Or.inr (Or.inr (Or.inl ⟨h3, h3, mark_of_mem (mem_lo h1 h2 hs), mark_of_mem h4⟩))
      · have h3 := mark_of_notMem hs
        have h4 : s ∉ lo e P := fun h5 => hs (lo_subset e P h5)
        have h5 : s ∉ hi e P := fun h6 => (mem_hi_cases h6).elim h1 fun h7 => h7.elim h2 hs
        exact Or.inr (Or.inr (Or.inr ⟨h3, h3, mark_of_notMem h4, mark_of_notMem h5⟩))

theorem mark_exch {e : Gate n} {P : Finset (Fin n)} (h : ¬Splits e P) (s : Fin n) : mark P (exch e s) = mark P s := by
  have hiff : e.fst ∈ P ↔ e.snd ∈ P := not_not.1 h
  have h1 : exch e s ∈ P ↔ s ∈ P := by
    by_cases h2 : s = e.fst
    · rw [h2, exch_fst]
      exact hiff.symm
    · by_cases h3 : s = e.snd
      · rw [h3, exch_snd]
        exact hiff
      · rw [exch_of_ne h2 h3]
  by_cases hs : s ∈ P
  · rw [mark_of_mem hs, mark_of_mem (h1.2 hs)]
  · rw [mark_of_notMem hs, mark_of_notMem fun h4 => hs (h1.1 h4)]

/-! ## One gate, one or two sets -/

theorem trackStep_left {e : Gate n} {P : Finset (Fin n)} (h1 : e.fst ∈ P) (h2 : e.snd ∉ P) :
    trackStep e (some true) P = hi e P ∧ trackStep e (some false) P = lo e P := by
  have a1 : pullback P e.snd e.fst = hi e P := (pullback_hi h1).trans (Finset.insert_comm _ _ _)
  have a2 : pullback P e.fst e.snd = lo e P := pullback_lo h2
  exact ⟨a1, a2⟩

theorem trackStep_right {e : Gate n} {P : Finset (Fin n)} (h1 : e.fst ∉ P) (h2 : e.snd ∈ P) :
    trackStep e (some true) P = lo e P ∧ trackStep e (some false) P = hi e P := by
  have a1 : pullback P e.snd e.fst = lo e P := (pullback_lo h1).trans Finset.erase_right_comm
  have a2 : pullback P e.fst e.snd = hi e P := pullback_hi h2
  exact ⟨a1, a2⟩

theorem trackStep_none {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : trackStep e none P = hi e P := by
  have h1 : e.fst ∈ P ∨ e.snd ∈ P := (splits_cases h).imp (fun h2 => h2.1) fun h2 => h2.2
  exact ite_eq_left h1

/-- The weight `θ ^ |S|` of a set that contains the site `s`. -/
def wt (θ : ℝ) (S : Finset (Fin n)) (s : Fin n) : ℝ := θ ^ S.card * mark S s

theorem wt_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (S : Finset (Fin n)) (s : Fin n) : 0 ≤ wt θ S s :=
  mul_nonneg (pow_nonneg hθ _) (mark_nonneg S s)

/-- A gate that leaves one tracked set. -/
theorem one_set (hq : 1 < q) {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) (s : Fin n) :
    (1 - 2 * moveRate q) * wt (shrink q) (trackStep e none P) s +
        (moveRate q * wt (shrink q) (trackStep e (some true) P) s +
          moveRate q * wt (shrink q) (trackStep e (some false) P) s) =
      growRate q * ((wt (shrink q) P s + wt (shrink q) P (exch e s)) / 2) := by
  have hc1 := card_lo h
  have hc2 : (hi e P).card = (lo e P).card + 1 + 1 := by rw [card_hi h, hc1]
  have key : (1 - 2 * moveRate q) * wt (shrink q) (hi e P) s +
      (moveRate q * wt (shrink q) (hi e P) s + moveRate q * wt (shrink q) (lo e P) s) =
      growRate q * ((wt (shrink q) P s + wt (shrink q) P (exch e s)) / 2) := by
    unfold wt growRate
    rw [hc2, hc1]
    rcases mark_cases h s with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rw [a1, a2, a3, a4]
      ring
    · rw [a1, a2, a3, a4]
      ring
    · rw [a1, a2, a3, a4]
      linear_combination (-(shrink q ^ (lo e P).card)) * shrink_sq hq
    · rw [a1, a2, a3, a4]
      ring
  rw [trackStep_none h]
  rcases splits_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [(trackStep_left h1 h2).1, (trackStep_left h1 h2).2]
    exact key
  · rw [(trackStep_right h1 h2).1, (trackStep_right h1 h2).2, add_comm (moveRate q * wt (shrink q) (lo e P) s)]
    exact key

/-- A gate that joins two tracked sets, without a merge. -/
theorem two_sets (hq : 1 < q) {e : Gate n} {P R : Finset (Fin n)} (hP1 : e.fst ∈ P) (hP2 : e.snd ∉ P)
    (hR1 : e.fst ∉ R) (hR2 : e.snd ∈ R) (s s' : Fin n) :
    moveRate q * (wt (shrink q) (trackStep e (some true) P) s * wt (shrink q) (trackStep e (some true) R) s') +
        moveRate q * (wt (shrink q) (trackStep e (some false) P) s * wt (shrink q) (trackStep e (some false) R) s') ≤
      growRate q ^ 2 * ((wt (shrink q) P s * wt (shrink q) R s' +
        wt (shrink q) P (exch e s) * wt (shrink q) R (exch e s')) / 2) := by
  have hP : Splits e P := fun h => hP2 (h.1 hP1)
  have hR : Splits e R := fun h => hR1 (h.2 hR2)
  have hJ : mark (hi e P) s * mark (lo e R) s' + mark (lo e P) s * mark (hi e R) s' ≤
      mark P s * mark R s' + mark P (exch e s) * mark R (exch e s') := by
    rcases mark_cases hP s with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases mark_cases hR s' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
      rw [a1, a2, a3, a4, b1, b2, b3, b4] <;> norm_num
  have hJ0 : 0 ≤ mark P s * mark R s' + mark P (exch e s) * mark R (exch e s') :=
    add_nonneg (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)) (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _))
  obtain ⟨N, hN⟩ : ∃ N, N = shrink q ^ (lo e P).card * shrink q ^ (lo e R).card * shrink q ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    have h0 := (shrink_pos hq).le
    exact mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg h0 _)) (pow_nonneg h0 _)
  have hP3 := card_lo hP
  have hP4 : (hi e P).card = (lo e P).card + 1 + 1 := by rw [card_hi hP, hP3]
  have hR3 := card_lo hR
  have hR4 : (hi e R).card = (lo e R).card + 1 + 1 := by rw [card_hi hR, hR3]
  have e1 : moveRate q * (wt (shrink q) (hi e P) s * wt (shrink q) (lo e R) s') +
      moveRate q * (wt (shrink q) (lo e P) s * wt (shrink q) (hi e R) s') =
      N * (moveRate q * (mark (hi e P) s * mark (lo e R) s' + mark (lo e P) s * mark (hi e R) s')) := by
    unfold wt
    rw [hP4, hR4, hN]
    ring
  have e2 : growRate q ^ 2 * ((wt (shrink q) P s * wt (shrink q) R s' +
      wt (shrink q) P (exch e s) * wt (shrink q) R (exch e s')) / 2) =
      N * (growRate q ^ 2 / 2 * (mark P s * mark R s' + mark P (exch e s) * mark R (exch e s'))) := by
    unfold wt
    rw [hP3, hR3, hN]
    ring
  rw [(trackStep_left hP1 hP2).1, (trackStep_left hP1 hP2).2, (trackStep_right hR1 hR2).1,
    (trackStep_right hR1 hR2).2, e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ hN0
  exact mul_le_mul (by linarith [two_moveRate_le hq]) hJ
    (add_nonneg (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)) (mul_nonneg (mark_nonneg _ _) (mark_nonneg _ _)))
    (div_nonneg (sq_nonneg _) zero_le_two)

/-! ## Families of sets -/

instance (e : Gate n) (P : Finset (Fin n)) : Decidable (Splits e P) := by
  unfold Splits
  infer_instance

/-- The sets of the family are pairwise disjoint. -/
def FamDisjoint {ι : Type*} (D : ι → Finset (Fin n)) : Prop := ∀ l l', l ≠ l' → Disjoint (D l) (D l')

/-- The family after one gate. -/
def stepAll {ι : Type*} (e : Gate n) (o : Outcome) (D : ι → Finset (Fin n)) (l : ι) : Finset (Fin n) :=
  trackStep e o (D l)

/-- The number of gates of a word that split the tracked set. -/
def hits : (W : List (Gate n)) → Outs W → Finset (Fin n) → ℕ
  | [], _, _ => 0
  | e :: W, ω, D => (if Splits e D then 1 else 0) + hits W (Outs.tail ω) (trackStep e (Outs.head ω) D)

/-- The family is disjoint at all times, and at the end `D_l` contains `z_l`, has fewer than `C` sites and is not the
set of all sites. -/
def Survives {ι : Type*} (z : ι → Fin n) (C : ℕ) : (W : List (Gate n)) → Outs W → (ι → Finset (Fin n)) → Prop
  | [], _, D => FamDisjoint D ∧ ∀ l, z l ∈ D l ∧ (D l).card < C ∧ D l ≠ univ
  | e :: W, ω, D => FamDisjoint D ∧ Survives z C W (Outs.tail ω) (stepAll e (Outs.head ω) D)

theorem survives_disjoint {ι : Type*} {z : ι → Fin n} {C : ℕ} : ∀ {W : List (Gate n)} {ω : Outs W}
    {D : ι → Finset (Fin n)}, Survives z C W ω D → FamDisjoint D
  | [], _, _, h => And.left h
  | _ :: _, _, _, h => And.left h

/-- Two sets that lie in one block each and belong to different blocks at the end are disjoint. -/
theorem famDisjoint_of_end {ι : Type*} (W : List (Gate n)) (ω : Outs W) (l : Fin n → Fin n)
    {D : ι → Finset (Fin n)} {z : ι → Fin n} (h : ∀ a, OneBlock l (D a)) (hz : ∀ a, z a ∈ track W ω (D a))
    (hne : ∀ a a', a ≠ a' → endLabels W ω l (z a) ≠ endLabels W ω l (z a')) : FamDisjoint D := by
  intro a a' haa
  refine Finset.disjoint_left.2 fun s hs hs' => hne a a' haa ?_
  have h1 : OneBlock l (D a ∪ D a') := by
    have h2 : ∀ i ∈ D a ∪ D a', l i = l s := fun i hi =>
      (Finset.mem_union.1 hi).elim (fun h3 => h a i h3 s hs) fun h3 => h a' i h3 s hs'
    exact fun i hi j hj => (h2 i hi).trans (h2 j hj).symm
  exact oneBlock_track W ω l _ h1 _ (track_mono W ω _ _ Finset.subset_union_left (hz a)) _
    (track_mono W ω _ _ Finset.subset_union_right (hz a'))

section Families

variable {ι : Type*} [Fintype ι]

/-- The product of the weights `θ ^ |D_l|`, if `x_l` lies in `D_l` for every `l`. -/
def fam (θ : ℝ) (D : ι → Finset (Fin n)) (x : ι → Fin n) : ℝ := ∏ l, wt θ (D l) (x l)

/-- `fam` for a disjoint family, `0` for other families. -/
def gated (θ : ℝ) (D : ι → Finset (Fin n)) (x : ι → Fin n) : ℝ := indic (FamDisjoint D) * fam θ D x

/-- The number of sets of the family that the gate splits. -/
def hitCount (e : Gate n) (D : ι → Finset (Fin n)) : ℕ := ∑ l, if Splits e (D l) then 1 else 0

theorem fam_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (D : ι → Finset (Fin n)) (x : ι → Fin n) : 0 ≤ fam θ D x :=
  Finset.prod_nonneg fun l _ => wt_nonneg hθ (D l) (x l)

theorem gated_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (D : ι → Finset (Fin n)) (x : ι → Fin n) : 0 ≤ gated θ D x :=
  mul_nonneg (indic_nonneg _) (fam_nonneg hθ D x)

theorem gated_le {θ : ℝ} (hθ : 0 ≤ θ) (D : ι → Finset (Fin n)) (x : ι → Fin n) : gated θ D x ≤ fam θ D x := by
  have h := mul_le_mul_of_nonneg_right (indic_le_one (FamDisjoint D)) (fam_nonneg hθ D x)
  rw [one_mul] at h
  exact h

theorem gated_of {D : ι → Finset (Fin n)} (h : FamDisjoint D) (θ : ℝ) (x : ι → Fin n) : gated θ D x = fam θ D x := by
  unfold gated
  rw [indic_of h, one_mul]

theorem gated_of_not {D : ι → Finset (Fin n)} (h : ¬FamDisjoint D) (θ : ℝ) (x : ι → Fin n) : gated θ D x = 0 := by
  unfold gated
  rw [indic_of_not h, zero_mul]

theorem hitCount_one {e : Gate n} {D : ι → Finset (Fin n)} {a : ι} (ha : Splits e (D a))
    (h : ∀ l, l ≠ a → ¬Splits e (D l)) : hitCount e D = 1 := by
  unfold hitCount
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left ha
  · intro l _ hl
    exact ite_eq_right (h l hl)
  · intro h1
    exact absurd (Finset.mem_univ a) h1

omit [Fintype ι] in
/-- The product over the sets that the gate does not split is the same after the gate, and after an exchange. -/
theorem rest_eq {e : Gate n} {D : ι → Finset (Fin n)} {S : Finset ι} (h : ∀ l ∈ S, ¬Splits e (D l)) (θ : ℝ)
    (x : ι → Fin n) :
    (∀ o, ∏ l ∈ S, wt θ (stepAll e o D l) (x l) = ∏ l ∈ S, wt θ (D l) (x l)) ∧
      ∏ l ∈ S, wt θ (D l) (exch e (x l)) = ∏ l ∈ S, wt θ (D l) (x l) := by
  constructor
  · intro o
    refine Finset.prod_congr rfl fun l hl => ?_
    have h1 : stepAll e o D l = D l := trackStep_eq_self (not_not.1 (h l hl)) o
    rw [h1]
  · refine Finset.prod_congr rfl fun l hl => ?_
    unfold wt
    rw [mark_exch (h l hl)]

/-- The weight of a surviving family: a factor `b` for each hit and `θ` for each site at the end. -/
def score (b θ : ℝ) (z : ι → Fin n) (C : ℕ) (W : List (Gate n)) (ω : Outs W) (D : ι → Finset (Fin n)) : ℝ :=
  indic (Survives z C W ω D) * (b ^ (∑ l, hits W ω (D l)) * θ ^ (∑ l, (track W ω (D l)).card))

theorem score_nonneg {b θ : ℝ} (hb : 0 ≤ b) (hθ : 0 ≤ θ) (z : ι → Fin n) (C : ℕ) (W : List (Gate n)) (ω : Outs W)
    (D : ι → Finset (Fin n)) : 0 ≤ score b θ z C W ω D :=
  mul_nonneg (indic_nonneg _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg hθ _))

theorem score_cons (b θ : ℝ) (z : ι → Fin n) (C : ℕ) (e : Gate n) (W : List (Gate n)) (o : Outcome) (ω : Outs W)
    {D : ι → Finset (Fin n)} (hD : FamDisjoint D) :
    score b θ z C (e :: W) (Outs.cons e o ω) D = b ^ hitCount e D * score b θ z C W ω (stepAll e o D) := by
  have h1 : Survives z C (e :: W) (Outs.cons e o ω) D ↔ Survives z C W ω (stepAll e o D) := by
    show FamDisjoint D ∧ Survives z C W ω (stepAll e o D) ↔ Survives z C W ω (stepAll e o D)
    exact and_iff_right hD
  have h2 : ∑ l, hits (e :: W) (Outs.cons e o ω) (D l) = hitCount e D + ∑ l, hits W ω (stepAll e o D l) := by
    have h3 : ∀ l, hits (e :: W) (Outs.cons e o ω) (D l) =
        (if Splits e (D l) then 1 else 0) + hits W ω (stepAll e o D l) := fun l => rfl
    unfold hitCount
    rw [Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_add_distrib]
  have h4 : ∑ l, (track (e :: W) (Outs.cons e o ω) (D l)).card = ∑ l, (track W ω (stepAll e o D l)).card := rfl
  unfold score
  rw [h2, h4, pow_add]
  by_cases hs : Survives z C W ω (stepAll e o D)
  · rw [indic_of hs, indic_of (h1.2 hs)]
    ring
  · rw [indic_of_not hs, indic_of_not fun h5 => hs (h1.1 h5)]
    ring

theorem score_of_not {z : ι → Fin n} {C : ℕ} {W : List (Gate n)} {ω : Outs W} {D : ι → Finset (Fin n)}
    (h : ¬Survives z C W ω D) (b θ : ℝ) : score b θ z C W ω D = 0 := by
  unfold score
  rw [indic_of_not h, zero_mul]

variable [DecidableEq ι]

theorem fam_split (θ : ℝ) (a : ι) (D : ι → Finset (Fin n)) (x : ι → Fin n) :
    fam θ D x = wt θ (D a) (x a) * ∏ l ∈ univ.erase a, wt θ (D l) (x l) :=
  (Finset.mul_prod_erase univ (fun l => wt θ (D l) (x l)) (Finset.mem_univ a)).symm

theorem fam_split_two (θ : ℝ) {a b : ι} (h : b ≠ a) (D : ι → Finset (Fin n)) (x : ι → Fin n) :
    fam θ D x = wt θ (D a) (x a) * wt θ (D b) (x b) * ∏ l ∈ (univ.erase a).erase b, wt θ (D l) (x l) := by
  have h1 := Finset.mul_prod_erase (univ.erase a) (fun l => wt θ (D l) (x l))
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ b⟩)
  rw [fam_split θ a, ← h1, mul_assoc]

theorem hitCount_two {e : Gate n} {D : ι → Finset (Fin n)} {a b : ι} (hab : b ≠ a) (ha : Splits e (D a))
    (hb : Splits e (D b)) (h : ∀ l, l ≠ a → l ≠ b → ¬Splits e (D l)) : hitCount e D = 2 := by
  have h1 := Finset.add_sum_erase univ (fun l => if Splits e (D l) then (1 : ℕ) else 0) (Finset.mem_univ a)
  have h2 : ∑ l ∈ univ.erase a, (if Splits e (D l) then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single b]
    · exact ite_eq_left hb
    · intro l hl hlb
      exact ite_eq_right (h l (Finset.ne_of_mem_erase hl) hlb)
    · intro h3
      exact absurd (Finset.mem_erase.2 ⟨hab, Finset.mem_univ b⟩) h3
  have h3 : (if Splits e (D a) then (1 : ℕ) else 0) = 1 := ite_eq_left ha
  have h4 : (if Splits e (D a) then (1 : ℕ) else 0) + ∑ l ∈ univ.erase a, (if Splits e (D l) then (1 : ℕ) else 0) =
      hitCount e D := h1
  rw [h3, h2] at h4
  exact h4.symm

/-- One gate that joins two sets of a disjoint family. -/
theorem one_gate_two (hq : 1 < q) {e : Gate n} {D : ι → Finset (Fin n)} (hD : FamDisjoint D) {a b : ι} (hab : b ≠ a)
    (ha1 : e.fst ∈ D a) (ha2 : e.snd ∉ D a) (hb1 : e.fst ∉ D b) (hb2 : e.snd ∈ D b) (x : ι → Fin n) :
    ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x ≤
      growRate q ^ hitCount e D *
        ((fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2) := by
  have hθ := (shrink_pos hq).le
  have hP : Splits e (D a) := fun h => ha2 (h.1 ha1)
  have hR : Splits e (D b) := fun h => hb1 (h.2 hb2)
  have hrest : ∀ l, l ≠ a → l ≠ b → ¬Splits e (D l) := fun l h1 h2 h =>
    h (iff_of_false (Finset.disjoint_left.1 (hD a l h1.symm) ha1) (Finset.disjoint_left.1 (hD b l h2.symm) hb2))
  have hS : ∀ l ∈ (univ.erase a).erase b, ¬Splits e (D l) := fun l hl =>
    hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  obtain ⟨r1, r2⟩ := rest_eq hS (shrink q) x
  have hnone : ¬FamDisjoint (stepAll e none D) := by
    intro h
    have k1 : e.fst ∈ stepAll e none D a := by
      show e.fst ∈ trackStep e none (D a)
      rw [trackStep_none hP]
      exact fst_mem_hi e _
    have k2 : e.fst ∈ stepAll e none D b := by
      show e.fst ∈ trackStep e none (D b)
      rw [trackStep_none hR]
      exact fst_mem_hi e _
    exact Finset.disjoint_left.1 (h a b hab.symm) k1 k2
  have hu := (moveRate_pos hq).le
  have t1 := mul_le_mul_of_nonneg_left (gated_le hθ (stepAll e (some true) D) x) hu
  have t2 := mul_le_mul_of_nonneg_left (gated_le hθ (stepAll e (some false) D) x) hu
  rw [fam_split_two (shrink q) hab, r1] at t1 t2
  have key := mul_le_mul_of_nonneg_right (two_sets hq ha1 ha2 hb1 hb2 (x a) (x b))
    (Finset.prod_nonneg fun l (_ : l ∈ (univ.erase a).erase b) => wt_nonneg hθ (D l) (x l))
  rw [Fintype.sum_option, Fintype.sum_bool, gated_of_not hnone, mul_zero, zero_add, hitCount_two hab hP hR hrest,
    fam_split_two (shrink q) hab D x, fam_split_two (shrink q) hab D (fun l => exch e (x l)), r2]
  refine (add_le_add t1 t2).trans (le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)))
  · show moveRate q * (wt (shrink q) (trackStep e (some true) (D a)) (x a) *
          wt (shrink q) (trackStep e (some true) (D b)) (x b) *
          ∏ l ∈ (univ.erase a).erase b, wt (shrink q) (D l) (x l)) +
        moveRate q * (wt (shrink q) (trackStep e (some false) (D a)) (x a) *
          wt (shrink q) (trackStep e (some false) (D b)) (x b) *
          ∏ l ∈ (univ.erase a).erase b, wt (shrink q) (D l) (x l)) = _
    ring
  · ring

/-- **One gate that leaves a set of a disjoint family.** -/
theorem one_gate (hq : 1 < q) {e : Gate n} {D : ι → Finset (Fin n)} (hD : FamDisjoint D) {a : ι}
    (ha : Splits e (D a)) (x : ι → Fin n) :
    ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x ≤
      growRate q ^ hitCount e D *
        ((fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2) := by
  have hθ := (shrink_pos hq).le
  by_cases hex : ∃ b, b ≠ a ∧ Splits e (D b)
  · obtain ⟨b, hab, hb⟩ := hex
    rcases splits_cases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have b1 : e.fst ∉ D b := Finset.disjoint_left.1 (hD a b hab.symm) a1
      have b2 : e.snd ∈ D b := (splits_cases hb).elim (fun h => absurd h.1 b1) fun h => h.2
      exact one_gate_two hq hD hab a1 a2 b1 b2 x
    · have b2 : e.snd ∉ D b := Finset.disjoint_left.1 (hD a b hab.symm) a2
      have b1 : e.fst ∈ D b := (splits_cases hb).elim (fun h => h.1) fun h => absurd h.2 b2
      exact one_gate_two hq hD hab.symm b1 b2 a1 a2 x
  · have hrest : ∀ l, l ≠ a → ¬Splits e (D l) := fun l h1 h2 => hex ⟨l, h1, h2⟩
    have hS : ∀ l ∈ univ.erase a, ¬Splits e (D l) := fun l hl => hrest l (Finset.ne_of_mem_erase hl)
    obtain ⟨r1, r2⟩ := rest_eq hS (shrink q) x
    have hu := (moveRate_pos hq).le
    have hu2 : 0 ≤ 1 - 2 * moveRate q := by linarith [two_mul_moveRate_lt hq]
    have t0 := mul_le_mul_of_nonneg_left (gated_le hθ (stepAll e none D) x) hu2
    have t1 := mul_le_mul_of_nonneg_left (gated_le hθ (stepAll e (some true) D) x) hu
    have t2 := mul_le_mul_of_nonneg_left (gated_le hθ (stepAll e (some false) D) x) hu
    rw [fam_split (shrink q) a, r1] at t0 t1 t2
    have key := congrArg (fun r => r * ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l)) (one_set hq ha (x a))
    rw [Fintype.sum_option, Fintype.sum_bool, hitCount_one ha hrest, pow_one,
      fam_split (shrink q) a D x, fam_split (shrink q) a D (fun l => exch e (x l)), r2]
    refine (add_le_add t0 (add_le_add t1 t2)).trans (le_of_eq ?_)
    refine Eq.trans ?_ (key.trans ?_)
    · show (1 - 2 * moveRate q) * (wt (shrink q) (trackStep e none (D a)) (x a) *
            ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l)) +
          (moveRate q * (wt (shrink q) (trackStep e (some true) (D a)) (x a) *
              ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l)) +
            moveRate q * (wt (shrink q) (trackStep e (some false) (D a)) (x a) *
              ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l))) =
        ((1 - 2 * moveRate q) * wt (shrink q) (trackStep e none (D a)) (x a) +
          (moveRate q * wt (shrink q) (trackStep e (some true) (D a)) (x a) +
            moveRate q * wt (shrink q) (trackStep e (some false) (D a)) (x a))) *
          ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l)
      ring
    · show growRate q * ((wt (shrink q) (D a) (x a) + wt (shrink q) (D a) (exch e (x a))) / 2) *
            ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l) =
        growRate q * ((wt (shrink q) (D a) (x a) * ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l) +
          wt (shrink q) (D a) (exch e (x a)) * ∏ l ∈ univ.erase a, wt (shrink q) (D l) (x l)) / 2)
      ring

/-! ## The position law -/

/-- The probability that sites which start at `x`, and at each gate are exchanged with probability `1/2`, are at `z` at
the end of the word. -/
def law (z : ι → Fin n) : List (Gate n) → (ι → Fin n) → ℝ
  | [], x => if x = z then 1 else 0
  | e :: W, x => (law z W x + law z W (fun l => exch e (x l))) / 2

omit [DecidableEq ι] in
theorem law_nonneg (z : ι → Fin n) : ∀ (W : List (Gate n)) (x : ι → Fin n), 0 ≤ law z W x
  | [], x => by
    show (0 : ℝ) ≤ if x = z then 1 else 0
    by_cases h : x = z
    · rw [ite_eq_left h]
      exact zero_le_one
    · exact le_of_eq (ite_eq_right h).symm
  | e :: W, x => div_nonneg (add_nonneg (law_nonneg z W x) (law_nonneg z W _)) zero_le_two

theorem sum_law_mul (z : ι → Fin n) (e : Gate n) (W : List (Gate n)) (F : (ι → Fin n) → ℝ) :
    ∑ x, law z (e :: W) x * F x = ∑ x, law z W x * ((F x + F (fun l => exch e (x l))) / 2) := by
  have hinv : Function.Involutive (fun (x : ι → Fin n) (l : ι) => exch e (x l)) := fun x =>
    funext fun l => exch_exch e (x l)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (ι → Fin n), ∀ x, σ x = fun l => exch e (x l) :=
    ⟨Function.Involutive.toPerm _ hinv, fun _ => rfl⟩
  have h1 : ∑ x, law z W (fun l => exch e (x l)) * F x = ∑ x, law z W x * F (fun l => exch e (x l)) := by
    have h2 : ∑ x, law z W (fun l => exch e (σ x l)) * F (σ x) = ∑ x, law z W (fun l => exch e (x l)) * F x :=
      Equiv.sum_comp σ fun x => law z W (fun l => exch e (x l)) * F x
    rw [← h2]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : (fun l => exch e (σ x l)) = x := by
      rw [hσ x]
      exact hinv x
    rw [h3, hσ x]
  have h5 : ∀ x, law z (e :: W) x * F x =
      (1 / 2) * (law z W x * F x) + (1 / 2) * (law z W (fun l => exch e (x l)) * F x) := by
    intro x
    show (law z W x + law z W (fun l => exch e (x l))) / 2 * F x = _
    ring
  have h6 : ∀ x, law z W x * ((F x + F (fun l => exch e (x l))) / 2) =
      (1 / 2) * (law z W x * F x) + (1 / 2) * (law z W x * F (fun l => exch e (x l))) := by
    intro x
    ring
  rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_congr rfl fun x _ => h6 x, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1]

theorem sum_law (z : ι → Fin n) : ∀ W : List (Gate n), ∑ x, law z W x = 1
  | [] => by
    show ∑ x : ι → Fin n, (if x = z then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq' univ z fun _ => (1 : ℝ)]
    exact ite_eq_left (Finset.mem_univ z)
  | e :: W => by
    have h := sum_law_mul z e W fun _ => 1
    have h1 : ∀ x, law z (e :: W) x * 1 = law z (e :: W) x := fun x => mul_one _
    have h2 : ∀ x, law z W x * ((1 + 1) / 2) = law z W x := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x, sum_law z W] at h
    exact h

/-! ## Growth -/

theorem growth_nil {ε b θ K : ℝ} (hθ : 0 ≤ θ) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hK : 0 ≤ K) (h : Good q ε K Λ)
    (z : ι → Fin n) (C : ℕ) (ω : Outs ([] : List (Gate n))) (D : ι → Finset (Fin n)) :
    score b θ z C [] ω D * Λ (fun _ => 1) ≤ K * ∑ x, law z [] x * gated θ D x := by
  have hnn : ∀ x ∈ (univ : Finset (ι → Fin n)), 0 ≤ law z [] x * gated θ D x := fun x _ =>
    mul_nonneg (law_nonneg z [] x) (gated_nonneg hθ D x)
  by_cases hs : Survives z C [] ω D
  · have hs' : FamDisjoint D ∧ ∀ l, z l ∈ D l ∧ (D l).card < C ∧ D l ≠ univ := hs
    have hD : FamDisjoint D := hs'.1
    have hz : ∀ l, z l ∈ D l := fun l => (hs'.2 l).1
    have h1 : Λ (fun _ => 1) ≤ K := by
      have h2 := h.bound [] List.Pairwise.nil
      have h3 : partialState q ([] : List (SignedSet n)) = fun _ => 1 := funext fun x => partialState_nil q x
      rw [h3, List.length_nil, pow_zero, mul_one] at h2
      exact h2
    have h4 : ∑ l, hits [] ω (D l) = 0 := Finset.sum_eq_zero fun l _ => rfl
    have h5 : ∑ l, (track [] ω (D l)).card = ∑ l, (D l).card := rfl
    have h6 : score b θ z C [] ω D = θ ^ ∑ l, (D l).card := by
      unfold score
      rw [indic_of hs, h4, h5, pow_zero, one_mul, one_mul]
    have h7 : fam θ D z = θ ^ ∑ l, (D l).card := by
      have h8 : ∀ l, wt θ (D l) (z l) = θ ^ (D l).card := by
        intro l
        unfold wt
        rw [mark_of_mem (hz l), mul_one]
      unfold fam
      rw [Finset.prod_congr rfl fun l _ => h8 l, Finset.prod_pow_eq_pow_sum]
    have h9 : law z [] z = 1 := ite_eq_left rfl
    have h10 : law z [] z * gated θ D z ≤ ∑ x, law z [] x * gated θ D x :=
      Finset.single_le_sum (f := fun x => law z [] x * gated θ D x) hnn (Finset.mem_univ z)
    rw [h9, one_mul, gated_of hD, h7] at h10
    rw [h6]
    calc θ ^ (∑ l, (D l).card) * Λ (fun _ => 1) ≤ θ ^ (∑ l, (D l).card) * K :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hθ _)
      _ = K * θ ^ (∑ l, (D l).card) := mul_comm _ _
      _ ≤ K * ∑ x, law z [] x * gated θ D x := mul_le_mul_of_nonneg_left h10 hK
  · rw [score_of_not hs, zero_mul]
    exact mul_nonneg hK (Finset.sum_nonneg hnn)

/-- **Tracked sets grow.** The mean weight of the surviving families, for start labels that are almost forgotten. -/
theorem growth (hq : 1 < q) {ε b : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b) (hb1 : b * growRate q * (1 + ε) ^ 2 ≤ 1)
    (z : ι → Fin n) (C : ℕ) : ∀ (W : List (Gate n)) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K → Good q ε K Λ →
      ∀ D : ι → Finset (Fin n), ∑ ω, score b (shrink q) z C W ω D * Λ (chance q W ω) ≤
        K * ∑ x, law z W x * gated (shrink q) D x
  | [], Λ, K, hK, h, D => by
    refine le_trans (le_of_eq (sum_outs_nil fun ω => score b (shrink q) z C [] ω D * Λ (chance q [] ω))) ?_
    exact growth_nil (shrink_pos hq).le hK h z C _ D
  | e :: W, Λ, K, hK, h, D => by
    have hθ := (shrink_pos hq).le
    have hL := law_nonneg z W
    by_cases hD : FamDisjoint D
    · have h0 : ∑ ω, score b (shrink q) z C (e :: W) ω D * Λ (chance q (e :: W) ω) =
          ∑ o : Outcome, ∑ ω : Outs W, b ^ hitCount e D * score b (shrink q) z C W ω (stepAll e o D) *
            Λ (rateMul q e o (gateAvg q e (chance q W ω))) := by
        refine (sum_outs_cons e W fun ω => score b (shrink q) z C (e :: W) ω D * Λ (chance q (e :: W) ω)).trans ?_
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun ω _ => ?_
        rw [score_cons b (shrink q) z C e W o ω hD, chance_cons]
      have hg : ∀ x, gated (shrink q) D x = fam (shrink q) D x := fun x => gated_of hD _ x
      have hg' : ∀ x, law z (e :: W) x * gated (shrink q) D x = law z (e :: W) x * fam (shrink q) D x :=
        fun x => by rw [hg x]
      rw [h0, Finset.sum_congr rfl fun x _ => hg' x, sum_law_mul]
      by_cases hex : ∃ a, Splits e (D a)
      · obtain ⟨a, ha⟩ := hex
        have hh : 1 ≤ hitCount e D := by
          have h1 : (if Splits e (D a) then 1 else 0) ≤ hitCount e D :=
            Finset.single_le_sum (f := fun l => if Splits e (D l) then 1 else 0) (fun l _ => Nat.zero_le _)
              (Finset.mem_univ a)
          rw [ite_eq_left ha] at h1
          exact h1
        -- the bound for each outcome
        have h1 : ∀ o : Outcome, ∑ ω : Outs W, b ^ hitCount e D * score b (shrink q) z C W ω (stepAll e o D) *
            Λ (rateMul q e o (gateAvg q e (chance q W ω))) ≤ b ^ hitCount e D *
              (K * (freeRate q o * (1 + ε) ^ 2) * ∑ x, law z W x * gated (shrink q) (stepAll e o D) x) := by
          intro o
          have i := growth hq hε hb hb1 z C W (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) (K * (freeRate q o * (1 + ε) ^ 2))
            (mul_nonneg hK (mul_nonneg (freeRate_nonneg hq o) (sq_nonneg (1 + ε)))) (Good.hit hq h hK hε e o)
            (stepAll e o D)
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left i (pow_nonneg hb (hitCount e D)))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => mul_assoc _ _ _
        have h2 : ∑ x, law z W x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x =
            ∑ o : Outcome, freeRate q o * ∑ x, law z W x * gated (shrink q) (stepAll e o D) x := by
          have h3 : ∀ x, law z W x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x =
              ∑ o : Outcome, freeRate q o * (law z W x * gated (shrink q) (stepAll e o D) x) := by
            intro x
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun o _ => mul_left_comm _ _ _
          rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_comm]
          exact Finset.sum_congr rfl fun o _ => (Finset.mul_sum _ _ _).symm
        have h4 : ∑ o : Outcome, b ^ hitCount e D *
            (K * (freeRate q o * (1 + ε) ^ 2) * ∑ x, law z W x * gated (shrink q) (stepAll e o D) x) =
            b ^ hitCount e D * K * (1 + ε) ^ 2 *
              ∑ x, law z W x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x := by
          rw [h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          ring
        have h5 : ∑ x, law z W x * ∑ o : Outcome, freeRate q o * gated (shrink q) (stepAll e o D) x ≤
            growRate q ^ hitCount e D * ∑ x, law z W x *
              ((fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          refine (mul_le_mul_of_nonneg_left (one_gate hq hD ha x) (hL x)).trans (le_of_eq ?_)
          exact mul_left_comm _ _ _
        obtain ⟨S, hS⟩ : ∃ S, S = ∑ x, law z W x *
            ((fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2) := ⟨_, rfl⟩
        have hS0 : 0 ≤ S := by
          rw [hS]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (hL x)
            (div_nonneg (add_nonneg (fam_nonneg hθ D x) (fam_nonneg hθ D _)) zero_le_two)
        have hc : (b * growRate q) ^ hitCount e D * (1 + ε) ^ 2 ≤ 1 := by
          have k0 : 0 ≤ b * growRate q := mul_nonneg hb (growRate_pos hq).le
          have k1 : 1 ≤ (1 + ε) ^ 2 := one_le_pow₀ (by linarith)
          have k2 : b * growRate q ≤ 1 := (le_mul_of_one_le_right k0 k1).trans hb1
          have k3 : (b * growRate q) ^ hitCount e D ≤ b * growRate q :=
            calc (b * growRate q) ^ hitCount e D ≤ (b * growRate q) ^ 1 := pow_le_pow_of_le_one k0 k2 hh
              _ = b * growRate q := pow_one _
          exact (mul_le_mul_of_nonneg_right k3 (sq_nonneg (1 + ε))).trans hb1
        rw [← hS] at h5 ⊢
        refine (Finset.sum_le_sum fun o _ => h1 o).trans ?_
        rw [h4]
        have hf : 0 ≤ b ^ hitCount e D * K * (1 + ε) ^ 2 :=
          mul_nonneg (mul_nonneg (pow_nonneg hb _) hK) (sq_nonneg (1 + ε))
        refine (mul_le_mul_of_nonneg_left h5 hf).trans ?_
        calc b ^ hitCount e D * K * (1 + ε) ^ 2 * (growRate q ^ hitCount e D * S)
            = (b * growRate q) ^ hitCount e D * (1 + ε) ^ 2 * (K * S) := by
              rw [mul_pow]
              ring
          _ ≤ 1 * (K * S) := mul_le_mul_of_nonneg_right hc (mul_nonneg hK hS0)
          _ = K * S := one_mul _
      · -- the gate splits no set
        have hns : ∀ l, ¬Splits e (D l) := fun l hl => hex ⟨l, hl⟩
        have h1 : ∀ o, stepAll e o D = D := fun o => funext fun l => trackStep_eq_self (not_not.1 (hns l)) o
        have h2 : hitCount e D = 0 := Finset.sum_eq_zero fun l _ => ite_eq_right (hns l)
        have h3 : ∀ x, (fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2 = gated (shrink q) D x := by
          intro x
          have h4 : fam (shrink q) D (fun l => exch e (x l)) = fam (shrink q) D x :=
            (rest_eq (S := univ) (fun l _ => hns l) (shrink q) x).2
          rw [h4, hg x]
          ring
        have h3' : ∀ x, law z W x * ((fam (shrink q) D x + fam (shrink q) D (fun l => exch e (x l))) / 2) =
            law z W x * gated (shrink q) D x := fun x => by rw [h3 x]
        have i := growth hq hε hb hb1 z C W (Λ ∘ₗ gateAvg q e) K hK (Good.gate hq h hK hε e) D
        rw [Finset.sum_congr rfl fun x _ => h3' x]
        refine le_trans (le_of_eq ?_) i
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have h5 : ∑ o : Outcome, Λ (rateMul q e o (gateAvg q e (chance q W ω))) = Λ (gateAvg q e (chance q W ω)) := by
          have h := map_sum Λ (fun o : Outcome => rateMul q e o (gateAvg q e (chance q W ω))) univ
          exact h.symm.trans (congrArg Λ (sum_rateMul q e (gateAvg q e (chance q W ω))))
        have h6 : ∀ o : Outcome, b ^ hitCount e D * score b (shrink q) z C W ω (stepAll e o D) *
            Λ (rateMul q e o (gateAvg q e (chance q W ω))) =
            score b (shrink q) z C W ω D * Λ (rateMul q e o (gateAvg q e (chance q W ω))) := by
          intro o
          rw [h1 o, h2, pow_zero, one_mul]
        have h7 : ∑ o : Outcome, b ^ hitCount e D * score b (shrink q) z C W ω (stepAll e o D) *
            Λ (rateMul q e o (gateAvg q e (chance q W ω))) =
            score b (shrink q) z C W ω D * Λ (gateAvg q e (chance q W ω)) := by
          rw [Finset.sum_congr rfl fun o _ => h6 o, ← Finset.mul_sum, h5]
        exact h7
    · have h1 : ∑ ω, score b (shrink q) z C (e :: W) ω D * Λ (chance q (e :: W) ω) = 0 := by
        refine Finset.sum_eq_zero fun ω _ => ?_
        have hn : ¬Survives z C (e :: W) ω D := fun hs => hD (survives_disjoint hs)
        rw [score_of_not hn, zero_mul]
      rw [h1]
      exact mul_nonneg hK (Finset.sum_nonneg fun x _ => mul_nonneg (law_nonneg z _ x) (gated_nonneg hθ D x))

/-- The start: single sites. -/
theorem sum_law_start {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (z : ι → Fin n) (W : List (Gate n)) (y : ι → Fin n) :
    ∑ x, law z W x * gated θ (fun l => {y l}) x ≤ law z W y := by
  have h1 : ∀ x ∈ (univ : Finset (ι → Fin n)), x ≠ y → law z W x * gated θ (fun l => {y l}) x = 0 := by
    intro x _ hx
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ y l := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have h2 : fam θ (fun l => {y l}) x = 0 := by
      have h3 : x l ∉ ({y l} : Finset (Fin n)) := fun h4 => hl (Finset.mem_singleton.1 h4)
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      show θ ^ ({y l} : Finset (Fin n)).card * mark {y l} (x l) = 0
      rw [mark_of_notMem h3, mul_zero]
    unfold gated
    rw [h2, mul_zero, mul_zero]
  rw [Finset.sum_eq_single y h1 fun h => absurd (Finset.mem_univ y) h]
  have h3 : fam θ (fun l => {y l}) y ≤ 1 := by
    refine Finset.prod_le_one₀ (fun l _ => wt_nonneg hθ _ _) fun l _ => ?_
    show θ ^ ({y l} : Finset (Fin n)).card * mark {y l} (y l) ≤ 1
    rw [mark_of_mem (Finset.mem_singleton_self (y l)), Finset.card_singleton, pow_one, mul_one]
    exact hθ1
  calc law z W y * gated θ (fun l => {y l}) y ≤ law z W y * 1 :=
        mul_le_mul_of_nonneg_left ((gated_le hθ _ y).trans h3) (law_nonneg z W y)
    _ = law z W y := mul_one _

end Families

/-! ## Small blocks give surviving families -/

/-- The block of the site `i`. -/
def cell (l : Fin n → Fin n) (i : Fin n) : Finset (Fin n) := univ.filter fun j => l j = l i

theorem mem_cell {l : Fin n → Fin n} {i j : Fin n} : j ∈ cell l i ↔ l j = l i :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))

/-- The block of `i` has fewer than `C` sites and is not the set of all sites. -/
def SmallAt (C : ℕ) (l : Fin n → Fin n) (i : Fin n) : Prop := (cell l i).card < C ∧ cell l i ≠ univ

/-- The sites `z` lie in different small blocks. -/
def SmallApart {ι : Type*} (C : ℕ) (l : Fin n → Fin n) (z : ι → Fin n) : Prop :=
  (∀ a a', a ≠ a' → l (z a) ≠ l (z a')) ∧ ∀ a, SmallAt C l (z a)

theorem survives_of_end {ι : Type*} {z : ι → Fin n} {C : ℕ} : ∀ (W : List (Gate n)) (ω : Outs W) (l : Fin n → Fin n)
    (D : ι → Finset (Fin n)), (∀ a, OneBlock l (D a)) → (∀ a, z a ∈ track W ω (D a)) →
      SmallApart C (endLabels W ω l) z → Survives z C W ω D
  | [], ω, l, D, h, hz, hs => by
    refine ⟨famDisjoint_of_end [] ω l h hz hs.1, fun a => ?_⟩
    have hza : z a ∈ D a := hz a
    have h1 : D a ⊆ cell l (z a) := fun s hsD => mem_cell.2 (h a s hsD _ hza)
    have h2 : (cell l (z a)).card < C := (hs.2 a).1
    have h3 : cell l (z a) ≠ univ := (hs.2 a).2
    refine ⟨hza, lt_of_le_of_lt (Finset.card_le_card h1) h2, fun h4 => h3 ?_⟩
    refine Finset.eq_univ_iff_forall.2 fun s => h1 ?_
    rw [h4]
    exact Finset.mem_univ s
  | e :: W, ω, l, D, h, hz, hs =>
    ⟨famDisjoint_of_end (e :: W) ω l h hz hs.1,
      survives_of_end W (Outs.tail ω) (labStep e l (Outs.head ω)) (stepAll e (Outs.head ω) D)
        (fun a => oneBlock_step e (Outs.head ω) (h a)) hz hs⟩

/-- **Step 1.** Sites in different small blocks come from a surviving family that starts with single sites. -/
theorem exists_survives {ι : Type*} {z : ι → Fin n} {C : ℕ} (W : List (Gate n)) (ω : Outs W)
    (hs : SmallApart C (endLabels W ω id) z) : ∃ y : ι → Fin n, Survives z C W ω fun a => {y a} := by
  have h1 : ∀ a, ∃ y : Fin n, z a ∈ track W ω ({y} : Finset (Fin n)) := fun a =>
    track_cover W ω (fun y : Fin n => ({y} : Finset (Fin n))) (fun i => ⟨i, Finset.mem_singleton_self i⟩) (z a)
  choose y hy using h1
  refine ⟨y, survives_of_end W ω id (fun a => {y a}) (fun a i hi j hj => ?_) hy hs⟩
  exact congrArg id ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm)

/-! ## The number of hits -/

theorem survives_end {ι : Type*} {z : ι → Fin n} {C : ℕ} : ∀ (W : List (Gate n)) (ω : Outs W)
    (D : ι → Finset (Fin n)), Survives z C W ω D →
      ∀ a, z a ∈ track W ω (D a) ∧ (track W ω (D a)).card < C ∧ track W ω (D a) ≠ univ
  | [], _, _, h => And.right h
  | e :: W, ω, D, h => survives_end W (Outs.tail ω) (stepAll e (Outs.head ω) D) (And.right h)

theorem track_empty : ∀ (W : List (Gate n)) (ω : Outs W), track W ω ∅ = ∅
  | [], _ => rfl
  | e :: W, ω => by
    have h1 : trackStep e (Outs.head ω) ∅ = ∅ :=
      trackStep_eq_self (iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)) _
    show track W (Outs.tail ω) (trackStep e (Outs.head ω) ∅) = ∅
    rw [h1]
    exact track_empty W (Outs.tail ω)

theorem track_univ : ∀ (W : List (Gate n)) (ω : Outs W), track W ω univ = univ
  | [], _ => rfl
  | e :: W, ω => by
    have h1 : trackStep e (Outs.head ω) univ = univ :=
      trackStep_eq_self (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) _
    show track W (Outs.tail ω) (trackStep e (Outs.head ω) univ) = univ
    rw [h1]
    exact track_univ W (Outs.tail ω)

/-- The hits of a word `S ++ T`: at least those of `T`, and one more if a gate of `S` splits the set. -/
theorem hits_append {T : List (Gate n)} {m : ℕ}
    (H : ∀ (ω : Outs T) (D : Finset (Fin n)), track T ω D ≠ ∅ → track T ω D ≠ univ → m ≤ hits T ω D) :
    ∀ (S : List (Gate n)) (ω : Outs (S ++ T)) (D : Finset (Fin n)), track (S ++ T) ω D ≠ ∅ →
      track (S ++ T) ω D ≠ univ → m ≤ hits (S ++ T) ω D ∧ ((∃ e ∈ S, Splits e D) → m + 1 ≤ hits (S ++ T) ω D)
  | [], ω, D, h0, h1 => ⟨H ω D h0 h1, fun ⟨_, he, _⟩ => absurd he List.not_mem_nil⟩
  | e :: S, ω, D, h0, h1 => by
    have ih := hits_append H S (Outs.tail (e := e) (W := S ++ T) ω)
      (trackStep e (Outs.head (e := e) (W := S ++ T) ω) D) h0 h1
    have h2 : hits (e :: S ++ T) ω D = (if Splits e D then 1 else 0) +
        hits (S ++ T) (Outs.tail (e := e) (W := S ++ T) ω) (trackStep e (Outs.head (e := e) (W := S ++ T) ω) D) := rfl
    rw [h2]
    by_cases hs : Splits e D
    · rw [ite_eq_left hs]
      exact ⟨ih.1.trans (Nat.le_add_left _ _), fun _ => by
        rw [Nat.add_comm]
        exact Nat.add_le_add_left ih.1 1⟩
    · rw [ite_eq_right hs, Nat.zero_add]
      refine ⟨ih.1, ?_⟩
      rintro ⟨e', he', hs'⟩
      have h3 : trackStep e (Outs.head (e := e) (W := S ++ T) ω) D = D := trackStep_eq_self (not_not.1 hs) _
      rcases List.mem_cons.1 he' with h4 | h4
      · rw [h4] at hs'
        exact absurd hs' hs
      · refine ih.2 ⟨e', h4, ?_⟩
        rw [h3]
        exact hs'

/-- Every connected word hits a tracked set that is neither empty nor full at the end. -/
theorem length_le_hits : ∀ (Ws : List (List (Gate n))), (∀ W ∈ Ws, ConnectedWord W) →
    ∀ (ω : Outs Ws.flatten) (D : Finset (Fin n)), track Ws.flatten ω D ≠ ∅ → track Ws.flatten ω D ≠ univ →
      Ws.length ≤ hits Ws.flatten ω D
  | [], _, _, _, _, _ => Nat.zero_le _
  | W :: Ws, hW, ω, D, h0, h1 => by
    have hD0 : D ≠ ∅ := by
      intro h
      rw [h, track_empty] at h0
      exact h0 rfl
    have hD1 : D ≠ univ := by
      intro h
      rw [h, track_univ] at h1
      exact h1 rfl
    have ih := length_le_hits Ws fun W' hW' => hW W' (List.mem_cons.2 (Or.inr hW'))
    exact (hits_append (T := Ws.flatten) ih W ω D h0 h1).2
      (exists_splits (hW W (List.mem_cons.2 (Or.inl rfl))) hD0 hD1)

/-! ## The probability of small blocks -/

section Families

variable {ι : Type*} [Fintype ι]

/-- The weight of a surviving family after connected words. -/
theorem le_score {b θ : ℝ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {z : ι → Fin n} {C : ℕ}
    {Ws : List (List (Gate n))} (hW : ∀ W ∈ Ws, ConnectedWord W) {ω : Outs Ws.flatten} {D : ι → Finset (Fin n)}
    (h : Survives z C Ws.flatten ω D) :
    (b ^ Ws.length * θ ^ C) ^ Fintype.card ι ≤ score b θ z C Ws.flatten ω D := by
  have hend := survives_end Ws.flatten ω D h
  have h1 : Fintype.card ι * Ws.length ≤ ∑ l, hits Ws.flatten ω (D l) := by
    calc Fintype.card ι * Ws.length = ∑ _l : ι, Ws.length := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ l, hits Ws.flatten ω (D l) := Finset.sum_le_sum fun l _ =>
          length_le_hits Ws hW ω (D l) (Finset.nonempty_iff_ne_empty.1 ⟨z l, (hend l).1⟩) (hend l).2.2
  have h2 : ∑ l, (track Ws.flatten ω (D l)).card ≤ Fintype.card ι * C := by
    calc ∑ l, (track Ws.flatten ω (D l)).card ≤ ∑ _l : ι, C := Finset.sum_le_sum fun l _ => (hend l).2.1.le
      _ = Fintype.card ι * C := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h3 : (b ^ Ws.length * θ ^ C) ^ Fintype.card ι =
      b ^ (Fintype.card ι * Ws.length) * θ ^ (Fintype.card ι * C) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm Ws.length, Nat.mul_comm C]
  unfold score
  rw [indic_of h, one_mul, h3]
  exact mul_le_mul (pow_le_pow_right₀ hb h1) (pow_le_pow_of_le_one hθ hθ1 h2) (pow_nonneg hθ _)
    (pow_nonneg (zero_le_one.trans hb) _)

/-- **The probability that the sites `z` lie in different small blocks** after `t` connected words, for start labels
that are almost forgotten: at most `K (b ^ t θ ^ C) ^ (-m)` for `m` sites. -/
theorem tracked_prob (hq : 1 < q) {ε b K : ℝ} (hε : 0 ≤ ε) (hb : 1 ≤ b) (hb1 : b * growRate q * (1 + ε) ^ 2 ≤ 1)
    (hK : 0 ≤ K) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (h : Good q ε K Λ) (z : ι → Fin n) (C : ℕ)
    {Ws : List (List (Gate n))} (hW : ∀ W ∈ Ws, ConnectedWord W) :
    (b ^ Ws.length * shrink q ^ C) ^ Fintype.card ι *
      ∑ ω, indic (SmallApart C (endLabels Ws.flatten ω id) z) * Λ (chance q Ws.flatten ω) ≤ K := by
  classical
  have hθ := (shrink_pos hq).le
  have hθ1 := (shrink_lt_one hq).le
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hΛ : ∀ ω, 0 ≤ Λ (chance q Ws.flatten ω) := fun ω =>
    h.nonneg (chance q Ws.flatten ω) (chance_nonneg hq Ws.flatten ω)
  have hsc : ∀ (y : ι → Fin n) (ω : Outs Ws.flatten), 0 ≤ score b (shrink q) z C Ws.flatten ω fun a => {y a} :=
    fun y ω => score_nonneg hb0 hθ z C Ws.flatten ω _
  have h1 : ∀ ω, (b ^ Ws.length * shrink q ^ C) ^ Fintype.card ι *
      (indic (SmallApart C (endLabels Ws.flatten ω id) z) * Λ (chance q Ws.flatten ω)) ≤
      ∑ y : ι → Fin n, score b (shrink q) z C Ws.flatten ω (fun a => {y a}) * Λ (chance q Ws.flatten ω) := by
    intro ω
    have hnn : ∀ y ∈ (univ : Finset (ι → Fin n)),
        0 ≤ score b (shrink q) z C Ws.flatten ω (fun a => {y a}) * Λ (chance q Ws.flatten ω) :=
      fun y _ => mul_nonneg (hsc y ω) (hΛ ω)
    by_cases hs : SmallApart C (endLabels Ws.flatten ω id) z
    · obtain ⟨y, hy⟩ := exists_survives Ws.flatten ω hs
      rw [indic_of hs, one_mul]
      refine (mul_le_mul_of_nonneg_right (le_score hb hθ hθ1 hW hy) (hΛ ω)).trans ?_
      exact Finset.single_le_sum
        (f := fun y : ι → Fin n => score b (shrink q) z C Ws.flatten ω (fun a => {y a}) * Λ (chance q Ws.flatten ω))
        hnn (Finset.mem_univ y)
    · rw [indic_of_not hs, zero_mul, mul_zero]
      exact Finset.sum_nonneg hnn
  have h2 : ∀ y : ι → Fin n, ∑ ω, score b (shrink q) z C Ws.flatten ω (fun a => {y a}) * Λ (chance q Ws.flatten ω) ≤
      K * law z Ws.flatten y := fun y =>
    (growth hq hε hb0 hb1 z C Ws.flatten Λ K hK h fun a => {y a}).trans
      (mul_le_mul_of_nonneg_left (sum_law_start hθ hθ1 z Ws.flatten y) hK)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun y _ => h2 y).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_law, mul_one]

end Families

end BlockEquilibration.Collision

end
