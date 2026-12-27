import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Outcomes

/-!
# Labels forget the start

A partial block state is a product of factors `(1 + t χ_P)/(1 + t q^{-|P|})` over disjoint signed sets `P`, which need
not cover all sites. A positive functional `Λ` on functions of the labels is `Good q ε K` if its value on every partial
block state with `N` sets is at most `K (1 + ε) ^ N`.

* `gate_one`, `gate_two`: one gate maps a partial block state to a mixture of partial block states.
* `gate_cost`: the mean of a product of costs of the sets does not increase in one gate.
* `Good.gate`: `Good` is kept, with the same constants, if the functional is composed with a gate.
* `Good.hit`: if in addition the outcome of the gate is prescribed, the constant is multiplied by the free probability
  of the outcome and by `(1 + ε) ^ 2`.
* `good_words` (Lemma 1 of `r4_labels.md`): after `t` connected words, from every start, the value at the start labels
  is good with `K = 1 + r` and `ε = r (1 - r^{-2}/2) ^ t`, where `r = (q + 1)/(q - 1)`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

/-! ## Partial block states -/

/-- A set of sites with a sign. -/
abbrev SignedSet (n : ℕ) : Type := Bool × Finset (Fin n)

/-- `1 + t χ_P`. -/
def rawPiece (p : SignedSet n) (x : Config n) : ℝ := 1 + spin p.1 * charF p.2 x

/-- `1 + t q^{-|P|}`, the mean of `rawPiece`. -/
def pieceMass (q : ℝ) (p : SignedSet n) : ℝ := 1 + spin p.1 * q⁻¹ ^ p.2.card

/-- `(1 + t χ_P)/(1 + t q^{-|P|})`. -/
def piece (q : ℝ) (p : SignedSet n) (x : Config n) : ℝ := rawPiece p x / pieceMass q p

/-- The product of the pieces of a list of signed sets. -/
def partialState (q : ℝ) (L : List (SignedSet n)) (x : Config n) : ℝ := (L.map fun p => piece q p x).prod

/-- The sets of the list are pairwise disjoint. -/
def Apart (L : List (SignedSet n)) : Prop := L.Pairwise fun p p' => Disjoint p.2 p'.2

theorem rawPiece_nonneg (p : SignedSet n) (x : Config n) : 0 ≤ rawPiece p x := by
  unfold rawPiece
  rcases spin_cases p.1 with h | h <;> rcases charF_cases p.2 x with h' | h' <;> rw [h, h'] <;> norm_num

theorem pieceMass_pos (hq : 1 < q) {p : SignedSet n} (hp : 1 ≤ p.2.card) : 0 < pieceMass q p := one_add_pos hq p.1 hp

theorem pieceMass_of_card_zero {p : SignedSet n} (hp : p.2.card = 0) (q : ℝ) (x : Config n) :
    rawPiece p x = pieceMass q p := by
  have h : p.2 = ∅ := Finset.card_eq_zero.1 hp
  unfold rawPiece pieceMass
  rw [h, charF_empty, Finset.card_empty, pow_zero]

theorem pieceMass_nonneg (hq : 1 < q) (p : SignedSet n) : 0 ≤ pieceMass q p := by
  rcases Nat.eq_zero_or_pos p.2.card with h | h
  · unfold pieceMass
    rw [h, pow_zero, mul_one]
    rcases spin_cases p.1 with h' | h' <;> rw [h'] <;> norm_num
  · exact (pieceMass_pos hq h).le

theorem mass_mul_piece (hq : 1 < q) (p : SignedSet n) (x : Config n) : pieceMass q p * piece q p x = rawPiece p x := by
  by_cases h0 : pieceMass q p = 0
  · have hc : p.2.card = 0 := by
      by_contra hne
      exact (pieceMass_pos hq (Nat.one_le_iff_ne_zero.2 hne)).ne' h0
    rw [pieceMass_of_card_zero hc q x, h0, zero_mul]
  · unfold piece
    exact (mul_comm _ _).trans (div_mul_cancel₀ (rawPiece p x) h0)

theorem piece_nonneg (hq : 1 < q) (p : SignedSet n) (x : Config n) : 0 ≤ piece q p x :=
  div_nonneg (rawPiece_nonneg p x) (pieceMass_nonneg hq p)

theorem partialState_nil (q : ℝ) (x : Config n) : partialState q [] x = 1 := rfl

theorem partialState_cons (q : ℝ) (p : SignedSet n) (L : List (SignedSet n)) (x : Config n) :
    partialState q (p :: L) x = piece q p x * partialState q L x := by
  unfold partialState
  rw [List.map_cons, List.prod_cons]

theorem partialState_nonneg (hq : 1 < q) (L : List (SignedSet n)) (x : Config n) : 0 ≤ partialState q L x := by
  induction L with
  | nil =>
    rw [partialState_nil]
    exact zero_le_one
  | cons p L ih =>
    rw [partialState_cons]
    exact mul_nonneg (piece_nonneg hq p x) ih

theorem prod_map_perm (f : SignedSet n → ℝ) {L L' : List (SignedSet n)} (h : L.Perm L') :
    (L.map f).prod = (L'.map f).prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
  | swap a b l =>
    simp only [List.map_cons, List.prod_cons]
    ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem partialState_perm (q : ℝ) {L L' : List (SignedSet n)} (h : L.Perm L') : partialState q L = partialState q L' :=
  funext fun x => prod_map_perm (fun p => piece q p x) h

theorem apart_perm {L L' : List (SignedSet n)} (h : L.Perm L') (hL : Apart L) : Apart L' :=
  List.Perm.pairwise h hL fun h' => h'.symm

theorem exists_perm_cons {p : SignedSet n} {L : List (SignedSet n)} (hp : p ∈ L) : ∃ L', L.Perm (p :: L') := by
  obtain ⟨s, t, h⟩ := List.append_of_mem hp
  refine ⟨s ++ t, ?_⟩
  rw [h]
  exact List.perm_middle

theorem apart_cons {p : SignedSet n} {L : List (SignedSet n)} :
    Apart (p :: L) ↔ (∀ r ∈ L, Disjoint p.2 r.2) ∧ Apart L := List.pairwise_cons

/-! ## Sets and gates -/

/-- The gate has exactly one of its sites in `P`. -/
def Splits (e : Gate n) (P : Finset (Fin n)) : Prop := ¬(e.fst ∈ P ↔ e.snd ∈ P)

/-- `P` without the two sites of the gate. -/
def lo (e : Gate n) (P : Finset (Fin n)) : Finset (Fin n) := (P.erase e.fst).erase e.snd

/-- `P` with the two sites of the gate. -/
def hi (e : Gate n) (P : Finset (Fin n)) : Finset (Fin n) := insert e.fst (insert e.snd P)

theorem splits_cases {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) :
    (e.fst ∈ P ∧ e.snd ∉ P) ∨ (e.fst ∉ P ∧ e.snd ∈ P) := by
  by_cases h1 : e.fst ∈ P
  · by_cases h2 : e.snd ∈ P
    · exact absurd (iff_of_true h1 h2) h
    · exact Or.inl ⟨h1, h2⟩
  · by_cases h2 : e.snd ∈ P
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (iff_of_false h1 h2) h

theorem fst_notMem_lo (e : Gate n) (P : Finset (Fin n)) : e.fst ∉ lo e P := fun h =>
  (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl

theorem snd_notMem_lo (e : Gate n) (P : Finset (Fin n)) : e.snd ∉ lo e P := fun h => (Finset.mem_erase.1 h).1 rfl

theorem fst_mem_hi (e : Gate n) (P : Finset (Fin n)) : e.fst ∈ hi e P := Finset.mem_insert_self _ _

theorem snd_mem_hi (e : Gate n) (P : Finset (Fin n)) : e.snd ∈ hi e P :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem lo_subset (e : Gate n) (P : Finset (Fin n)) : lo e P ⊆ P := fun _ h =>
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)

theorem mem_lo {e : Gate n} {P : Finset (Fin n)} {s : Fin n} (h1 : s ≠ e.fst) (h2 : s ≠ e.snd) (h : s ∈ P) :
    s ∈ lo e P := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, h⟩⟩

theorem mem_hi_cases {e : Gate n} {P : Finset (Fin n)} {s : Fin n} (h : s ∈ hi e P) :
    s = e.fst ∨ s = e.snd ∨ s ∈ P := (Finset.mem_insert.1 h).imp id Finset.mem_insert.1

theorem not_splits_lo (e : Gate n) (P : Finset (Fin n)) : ¬Splits e (lo e P) := fun h =>
  h (iff_of_false (fst_notMem_lo e P) (snd_notMem_lo e P))

theorem not_splits_hi (e : Gate n) (P : Finset (Fin n)) : ¬Splits e (hi e P) := fun h =>
  h (iff_of_true (fst_mem_hi e P) (snd_mem_hi e P))

theorem lo_disjoint (e : Gate n) {P S : Finset (Fin n)} (h : Disjoint P S) : Disjoint (lo e P) S :=
  Finset.disjoint_of_subset_left (lo_subset e P) h

theorem hi_disjoint {e : Gate n} {P S : Finset (Fin n)} (h : Disjoint P S) (h1 : e.fst ∉ S) (h2 : e.snd ∉ S) :
    Disjoint (hi e P) S := by
  refine Finset.disjoint_left.2 fun s hs hS => ?_
  rcases mem_hi_cases hs with h3 | h3 | h3
  · exact h1 (h3 ▸ hS)
  · exact h2 (h3 ▸ hS)
  · exact Finset.disjoint_left.1 h h3 hS

theorem lo_disjoint_hi (e : Gate n) {P R : Finset (Fin n)} (h : Disjoint P R) : Disjoint (lo e P) (hi e R) :=
  (hi_disjoint (lo_disjoint e h).symm (fst_notMem_lo e P) (snd_notMem_lo e P)).symm

theorem ends_mem_union {e : Gate n} {P R : Finset (Fin n)} (hP : Splits e P) (hR : Splits e R) (h : Disjoint P R) :
    e.fst ∈ P ∪ R ∧ e.snd ∈ P ∪ R := by
  rcases splits_cases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases splits_cases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd h3 (Finset.disjoint_left.1 h h1)
    · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h4⟩
  · rcases splits_cases hR with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨Finset.mem_union_right _ h3, Finset.mem_union_left _ h2⟩
    · exact absurd h4 (Finset.disjoint_left.1 h h2)

theorem lo_union_hi {e : Gate n} {P R : Finset (Fin n)} (hP : Splits e P) (hR : Splits e R) (h : Disjoint P R) :
    lo e P ∪ hi e R = P ∪ R := by
  obtain ⟨h1, h2⟩ := ends_mem_union hP hR h
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.1 hs with h3 | h3
    · exact Finset.mem_union_left _ (lo_subset e P h3)
    · rcases mem_hi_cases h3 with h4 | h4 | h4
      · rw [h4]
        exact h1
      · rw [h4]
        exact h2
      · exact Finset.mem_union_right _ h4
  · intro hs
    by_cases h3 : s = e.fst
    · rw [h3]
      exact Finset.mem_union_right _ (fst_mem_hi e R)
    · by_cases h4 : s = e.snd
      · rw [h4]
        exact Finset.mem_union_right _ (snd_mem_hi e R)
      · rcases Finset.mem_union.1 hs with h5 | h5
        · exact Finset.mem_union_left _ (mem_lo h3 h4 h5)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h5))

theorem hi_union_lo {e : Gate n} {P R : Finset (Fin n)} (hP : Splits e P) (hR : Splits e R) (h : Disjoint P R) :
    hi e P ∪ lo e R = P ∪ R := by
  rw [Finset.union_comm, lo_union_hi hR hP h.symm, Finset.union_comm]

theorem card_lo {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : P.card = (lo e P).card + 1 := by
  rcases splits_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : lo e P = P.erase e.fst :=
      Finset.erase_eq_of_notMem fun h4 => h2 (Finset.mem_of_mem_erase h4)
    rw [h3]
    exact (Finset.card_erase_add_one h1).symm
  · have h3 : lo e P = P.erase e.snd := by
      unfold lo
      rw [Finset.erase_eq_of_notMem h1]
    rw [h3]
    exact (Finset.card_erase_add_one h2).symm

theorem card_hi {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : (hi e P).card = P.card + 1 := by
  rcases splits_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : hi e P = insert e.snd P := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)
    rw [h3]
    exact Finset.card_insert_of_notMem h2
  · have h3 : hi e P = insert e.fst P := by
      unfold hi
      rw [Finset.insert_eq_of_mem h2]
    rw [h3]
    exact Finset.card_insert_of_notMem h1

theorem one_le_card_of_splits {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : 1 ≤ P.card := by
  rw [card_lo h]
  exact Nat.le_add_left 1 _

/-! ## One gate on characters -/

theorem pullback_lo {P : Finset (Fin n)} {u v : Fin n} (hv : v ∉ P) :
    pullback P u v = (P.erase u).erase v := by
  ext s
  rw [mem_pullback_iff]
  by_cases hs : s = u
  · rw [hs, relabel_left]
    exact iff_of_false hv fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
  · rw [relabel_ne hs]
    constructor
    · intro h
      have h1 : s ≠ v := fun h2 => hv (h2 ▸ h)
      exact Finset.mem_erase.2 ⟨h1, Finset.mem_erase.2 ⟨hs, h⟩⟩
    · intro h
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)

theorem pullback_hi {P : Finset (Fin n)} {u v : Fin n} (hv : v ∈ P) :
    pullback P u v = insert u (insert v P) := by
  ext s
  rw [mem_pullback_iff]
  by_cases hs : s = u
  · rw [hs, relabel_left]
    exact iff_of_true hv (Finset.mem_insert_self _ _)
  · rw [relabel_ne hs]
    constructor
    · intro h
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    · intro h
      rcases Finset.mem_insert.1 h with h1 | h1
      · exact absurd h1 hs
      · rcases Finset.mem_insert.1 h1 with h2 | h2
        · rw [h2]
          exact hv
        · exact h2

theorem gateAvg_charF (hq : 1 < q) {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) (x : Config n) :
    gateAvg q e (charF P) x = moveRate q * (charF (lo e P) x + charF (hi e P) x) := by
  have h1 : gateAvg q e (charF P) x = (if Crosses P (e.fst, e.snd) then eta q else 1) *
      ((charF (pullback P e.fst e.snd) x + charF (pullback P e.snd e.fst) x) / 2) := gate_char hq e P x
  have h2 : Crosses P (e.fst, e.snd) := h
  rw [h1, ite_eq_left h2, eta_eq]
  rcases splits_cases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : pullback P e.fst e.snd = lo e P := pullback_lo h4
    have h6 : pullback P e.snd e.fst = hi e P := (pullback_hi h3).trans (Finset.insert_comm _ _ _)
    rw [h5, h6]
    ring
  · have h5 : pullback P e.fst e.snd = hi e P := pullback_hi h4
    have h6 : pullback P e.snd e.fst = lo e P := (pullback_lo h3).trans Finset.erase_right_comm
    rw [h5, h6]
    ring

theorem gateAvg_eq_self (hq : 1 < q) (e : Gate n) {f : Config n → ℝ} (hf : ∀ x, f (e.flip x) = f x) (x : Config n) :
    gateAvg q e f x = f x := by
  rw [gateAvg_apply, hf, ← add_mul, mul_comm, mul_div_assoc, div_self (gate_den_pos hq e x).ne', mul_one]

theorem gateAvg_mul_invariant (q : ℝ) (e : Gate n) (f : Config n → ℝ) {k : Config n → ℝ}
    (hk : ∀ x, k (e.flip x) = k x) (x : Config n) : gateAvg q e (fun y => f y * k y) x = gateAvg q e f x * k x := by
  have h1 : gateAvg q e (fun y => f y * k y) x = (piWeight q x * (f x * k x) +
      piWeight q (e.flip x) * (f (e.flip x) * k (e.flip x))) / (piWeight q x + piWeight q (e.flip x)) :=
    gateAvg_apply q e (fun y => f y * k y) x
  rw [h1, gateAvg_apply, hk]
  ring

private theorem gateAvg_lin (hq : 1 < q) (e : Gate n) (a b c d : ℝ) (f g k : Config n → ℝ) (x : Config n) :
    gateAvg q e (fun y => a + b * f y + c * g y + d * k y) x =
      a + b * gateAvg q e f x + c * gateAvg q e g x + d * gateAvg q e k x := by
  have hD := (gate_den_pos hq e x).ne'
  have h1 : gateAvg q e (fun y => a + b * f y + c * g y + d * k y) x =
      (piWeight q x * (a + b * f x + c * g x + d * k x) +
        piWeight q (e.flip x) * (a + b * f (e.flip x) + c * g (e.flip x) + d * k (e.flip x))) /
      (piWeight q x + piWeight q (e.flip x)) := gateAvg_apply q e _ x
  rw [h1, gateAvg_apply, gateAvg_apply, gateAvg_apply, div_eq_iff hD]
  have h2 : ∀ u : ℝ, u / (piWeight q x + piWeight q (e.flip x)) * (piWeight q x + piWeight q (e.flip x)) = u :=
    fun u => div_mul_cancel₀ u hD
  linear_combination (-b) * h2 (piWeight q x * f x + piWeight q (e.flip x) * f (e.flip x)) -
    c * h2 (piWeight q x * g x + piWeight q (e.flip x) * g (e.flip x)) -
    d * h2 (piWeight q x * k x + piWeight q (e.flip x) * k (e.flip x))

theorem charF_flip_of_not_splits {e : Gate n} {T : Finset (Fin n)} (h : ¬Splits e T) (x : Config n) :
    charF T (e.flip x) = charF T x := SLab.charF_flip_inv e T x (not_not.1 h)

/-- One gate on the factor of a set that it splits. -/
theorem gateAvg_raw (hq : 1 < q) {e : Gate n} (t : Bool) {P : Finset (Fin n)} (h : Splits e P) (x : Config n) :
    gateAvg q e (rawPiece (t, P)) x =
      moveRate q * rawPiece (t, lo e P) x + moveRate q * rawPiece (t, hi e P) x + (1 - 2 * moveRate q) := by
  have h1 := gateAvg_lin hq e 1 (spin t) 0 0 (charF P) (charF P) (charF P) x
  have h2 : (fun y => 1 + spin t * charF P y + 0 * charF P y + 0 * charF P y) = rawPiece (t, P) := by
    funext y
    show 1 + spin t * charF P y + 0 * charF P y + 0 * charF P y = 1 + spin t * charF P y
    ring
  rw [h2, gateAvg_charF hq h] at h1
  rw [h1]
  show 1 + spin t * (moveRate q * (charF (lo e P) x + charF (hi e P) x)) +
      0 * (moveRate q * (charF (lo e P) x + charF (hi e P) x)) +
      0 * (moveRate q * (charF (lo e P) x + charF (hi e P) x)) =
    moveRate q * (1 + spin t * charF (lo e P) x) + moveRate q * (1 + spin t * charF (hi e P) x) + (1 - 2 * moveRate q)
  ring

/-- One gate on the factors of two sets that it joins. -/
theorem gateAvg_raw_mul (hq : 1 < q) {e : Gate n} (t t' : Bool) {P R : Finset (Fin n)} (hP : Splits e P)
    (hR : Splits e R) (h : Disjoint P R) (x : Config n) :
    gateAvg q e (fun y => rawPiece (t, P) y * rawPiece (t', R) y) x =
      moveRate q * (rawPiece (t, lo e P) x * rawPiece (t', hi e R) x) +
        moveRate q * (rawPiece (t, hi e P) x * rawPiece (t', lo e R) x) +
        (1 - 2 * moveRate q) * rawPiece (t == t', P ∪ R) x := by
  have hU : ∀ y, charF (P ∪ R) y = charF P y * charF R y := fun y => Finset.prod_union h
  have h1 := gateAvg_lin hq e 1 (spin t) (spin t') (spin t * spin t') (charF P) (charF R) (charF (P ∪ R)) x
  have h2 : (fun y => 1 + spin t * charF P y + spin t' * charF R y + spin t * spin t' * charF (P ∪ R) y) =
      fun y => rawPiece (t, P) y * rawPiece (t', R) y := by
    funext y
    show 1 + spin t * charF P y + spin t' * charF R y + spin t * spin t' * charF (P ∪ R) y =
      (1 + spin t * charF P y) * (1 + spin t' * charF R y)
    rw [hU]
    ring
  have h3 : gateAvg q e (charF (P ∪ R)) x = charF (P ∪ R) x := by
    have h4 := ends_mem_union hP hR h
    exact gateAvg_eq_self hq e (fun y => charF_flip_of_not_splits (fun h5 => h5 (iff_of_true h4.1 h4.2)) y) x
  have h5 : charF (lo e P) x * charF (hi e R) x = charF (P ∪ R) x := by
    rw [← lo_union_hi hP hR h]
    exact (Finset.prod_union (lo_disjoint_hi e h)).symm
  have h6 : charF (hi e P) x * charF (lo e R) x = charF (P ∪ R) x := by
    rw [← hi_union_lo hP hR h]
    exact (Finset.prod_union (lo_disjoint_hi e h.symm).symm).symm
  rw [h2, gateAvg_charF hq hP, gateAvg_charF hq hR, h3] at h1
  rw [h1]
  show 1 + spin t * (moveRate q * (charF (lo e P) x + charF (hi e P) x)) +
      spin t' * (moveRate q * (charF (lo e R) x + charF (hi e R) x)) + spin t * spin t' * charF (P ∪ R) x =
    moveRate q * ((1 + spin t * charF (lo e P) x) * (1 + spin t' * charF (hi e R) x)) +
      moveRate q * ((1 + spin t * charF (hi e P) x) * (1 + spin t' * charF (lo e R) x)) +
      (1 - 2 * moveRate q) * (1 + spin (t == t') * charF (P ∪ R) x)
  rw [SLab.spin_beq]
  linear_combination (-(moveRate q * spin t * spin t')) * h5 - moveRate q * spin t * spin t' * h6

/-! ## The masses -/

theorem mass_split (hq : 1 < q) {e : Gate n} (t : Bool) {P : Finset (Fin n)} (h : Splits e P) :
    pieceMass q (t, P) =
      moveRate q * pieceMass q (t, lo e P) + moveRate q * pieceMass q (t, hi e P) + (1 - 2 * moveRate q) := by
  have hu := inv_eq_moveRate hq
  have h1 := card_lo h
  have h2 : (hi e P).card = (lo e P).card + 1 + 1 := by rw [card_hi h, h1]
  show 1 + spin t * q⁻¹ ^ P.card = moveRate q * (1 + spin t * q⁻¹ ^ (lo e P).card) +
    moveRate q * (1 + spin t * q⁻¹ ^ (hi e P).card) + (1 - 2 * moveRate q)
  rw [h2, h1]
  linear_combination (spin t * q⁻¹ ^ (lo e P).card) * hu

theorem mass_split_mul (hq : 1 < q) {e : Gate n} (t t' : Bool) {P R : Finset (Fin n)} (hP : Splits e P)
    (hR : Splits e R) (h : Disjoint P R) :
    pieceMass q (t, P) * pieceMass q (t', R) =
      moveRate q * (pieceMass q (t, lo e P) * pieceMass q (t', hi e R)) +
        moveRate q * (pieceMass q (t, hi e P) * pieceMass q (t', lo e R)) +
        (1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) := by
  have hu := inv_eq_moveRate hq
  have h1 := card_lo hP
  have h2 : (hi e P).card = (lo e P).card + 1 + 1 := by rw [card_hi hP, h1]
  have h3 := card_lo hR
  have h4 : (hi e R).card = (lo e R).card + 1 + 1 := by rw [card_hi hR, h3]
  have h5 : (P ∪ R).card = (lo e P).card + 1 + ((lo e R).card + 1) := by
    rw [Finset.card_union_of_disjoint h, ← h1, ← h3]
  show (1 + spin t * q⁻¹ ^ P.card) * (1 + spin t' * q⁻¹ ^ R.card) =
    moveRate q * ((1 + spin t * q⁻¹ ^ (lo e P).card) * (1 + spin t' * q⁻¹ ^ (hi e R).card)) +
      moveRate q * ((1 + spin t * q⁻¹ ^ (hi e P).card) * (1 + spin t' * q⁻¹ ^ (lo e R).card)) +
      (1 - 2 * moveRate q) * (1 + spin (t == t') * q⁻¹ ^ (P ∪ R).card)
  rw [SLab.spin_beq, h5, h2, h4, h1, h3]
  linear_combination (spin t * q⁻¹ ^ (lo e P).card + spin t' * q⁻¹ ^ (lo e R).card) * hu

theorem pPrime_pos (hq : 1 < q) : 0 < pPrime q := by
  unfold pPrime
  exact pow_pos (div_pos (by linarith) (by linarith)) 2

/-- A set that a gate leaves disappears with probability at least `r^{-2}`. -/
theorem pPrime_mul_mass_le (hq : 1 < q) {p : SignedSet n} (hp : 1 ≤ p.2.card) :
    pPrime q * pieceMass q p ≤ 1 - 2 * moveRate q := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 < q⁻¹ := inv_pos.2 hq0
  have h1 : q⁻¹ ^ p.2.card ≤ q⁻¹ :=
    calc q⁻¹ ^ p.2.card ≤ q⁻¹ ^ 1 := pow_le_pow_of_le_one h0.le (inv_le_one_of_one_le₀ hq.le) hp
      _ = q⁻¹ := pow_one _
  have h2 : 0 < q⁻¹ ^ p.2.card := pow_pos h0 _
  have h3 : pieceMass q p ≤ 1 + q⁻¹ := by
    unfold pieceMass
    rcases spin_cases p.1 with h | h
    · rw [h]
      linarith
    · rw [h]
      linarith
  have h4 : q + 1 ≠ 0 := by linarith
  have h5 : q ^ 2 + 1 ≠ 0 := by positivity
  have h6 : q ≠ 0 := hq0.ne'
  have e1 : pPrime q * (1 + q⁻¹) = (q - 1) ^ 2 / (q * (q + 1)) := by
    unfold pPrime
    field_simp <;> ring
  have e2 : 1 - 2 * moveRate q = (q - 1) ^ 2 / (q ^ 2 + 1) := by
    unfold moveRate
    field_simp <;> ring
  calc pPrime q * pieceMass q p ≤ pPrime q * (1 + q⁻¹) := mul_le_mul_of_nonneg_left h3 (pPrime_pos hq).le
    _ = (q - 1) ^ 2 / (q * (q + 1)) := e1
    _ ≤ (q - 1) ^ 2 / (q ^ 2 + 1) :=
        div_le_div_of_nonneg_left (sq_nonneg (q - 1)) (by positivity) (by nlinarith only [hq])
    _ = 1 - 2 * moveRate q := e2.symm

/-- Two sets that a gate joins merge with probability at least `r^{-2}`. -/
theorem pPrime_mul_mass_mul_le (hq : 1 < q) (t t' : Bool) {P R : Finset (Fin n)} (hP : 1 ≤ P.card) (hR : 1 ≤ R.card)
    (h : Disjoint P R) :
    pPrime q * (pieceMass q (t, P) * pieceMass q (t', R)) ≤ (1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) := by
  have h1 := merge_weight_ge hq hP hR t t'
  rw [eta_eq, ← Finset.card_union_of_disjoint h] at h1
  exact h1

/-! ## One gate on partial block states -/

theorem partialState_flip (q : ℝ) {e : Gate n} {L : List (SignedSet n)} (h : ∀ p ∈ L, ¬Splits e p.2) (x : Config n) :
    partialState q L (e.flip x) = partialState q L x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 : piece q p (e.flip x) = piece q p x := by
      unfold piece rawPiece
      rw [charF_flip_of_not_splits (h p (List.mem_cons.2 (Or.inl rfl)))]
    rw [partialState_cons, partialState_cons, h1, ih fun r hr => h r (List.mem_cons.2 (Or.inr hr))]

/-- A gate that splits none of the sets does not change the state. -/
theorem gate_zero (hq : 1 < q) {e : Gate n} {L : List (SignedSet n)} (h : ∀ p ∈ L, ¬Splits e p.2) :
    gateAvg q e (partialState q L) = partialState q L :=
  funext fun x => gateAvg_eq_self hq e (partialState_flip q h) x

/-- A gate that splits exactly one set: the set loses a site, gains a site, or disappears. -/
theorem gate_one (hq : 1 < q) {e : Gate n} (t : Bool) {P : Finset (Fin n)} {L : List (SignedSet n)} (hP : Splits e P)
    (hL : ∀ p ∈ L, ¬Splits e p.2) :
    gateAvg q e (partialState q ((t, P) :: L)) =
      (moveRate q * pieceMass q (t, lo e P) / pieceMass q (t, P)) • partialState q ((t, lo e P) :: L) +
        (moveRate q * pieceMass q (t, hi e P) / pieceMass q (t, P)) • partialState q ((t, hi e P) :: L) +
        ((1 - 2 * moveRate q) / pieceMass q (t, P)) • partialState q L := by
  funext x
  have h1 : partialState q ((t, P) :: L) =
      fun y => rawPiece (t, P) y * (partialState q L y / pieceMass q (t, P)) := by
    funext y
    show partialState q ((t, P) :: L) y = rawPiece (t, P) y * (partialState q L y / pieceMass q (t, P))
    rw [partialState_cons, piece]
    ring
  have h2 : ∀ y, partialState q L (e.flip y) / pieceMass q (t, P) = partialState q L y / pieceMass q (t, P) :=
    fun y => by rw [partialState_flip q hL]
  have h3 := gateAvg_mul_invariant q e (rawPiece (t, P)) (k := fun y => partialState q L y / pieceMass q (t, P)) h2 x
  have e1 := mass_mul_piece hq (t, lo e P) x
  have e2 := mass_mul_piece hq (t, hi e P) x
  rw [h1, h3, gateAvg_raw hq t hP, ← e1, ← e2]
  show (moveRate q * (pieceMass q (t, lo e P) * piece q (t, lo e P) x) +
      moveRate q * (pieceMass q (t, hi e P) * piece q (t, hi e P) x) + (1 - 2 * moveRate q)) *
      (partialState q L x / pieceMass q (t, P)) =
    moveRate q * pieceMass q (t, lo e P) / pieceMass q (t, P) * partialState q ((t, lo e P) :: L) x +
      moveRate q * pieceMass q (t, hi e P) / pieceMass q (t, P) * partialState q ((t, hi e P) :: L) x +
      (1 - 2 * moveRate q) / pieceMass q (t, P) * partialState q L x
  rw [partialState_cons, partialState_cons]
  ring

/-- A gate that joins two sets: a site changes from one to the other, or the sets merge. -/
theorem gate_two (hq : 1 < q) {e : Gate n} (t t' : Bool) {P R : Finset (Fin n)} {L : List (SignedSet n)}
    (hP : Splits e P) (hR : Splits e R) (h : Disjoint P R) (hL : ∀ p ∈ L, ¬Splits e p.2) :
    gateAvg q e (partialState q ((t, P) :: (t', R) :: L)) =
      (moveRate q * (pieceMass q (t, lo e P) * pieceMass q (t', hi e R)) /
          (pieceMass q (t, P) * pieceMass q (t', R))) • partialState q ((t, lo e P) :: (t', hi e R) :: L) +
        (moveRate q * (pieceMass q (t, hi e P) * pieceMass q (t', lo e R)) /
          (pieceMass q (t, P) * pieceMass q (t', R))) • partialState q ((t, hi e P) :: (t', lo e R) :: L) +
        ((1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) / (pieceMass q (t, P) * pieceMass q (t', R))) •
          partialState q ((t == t', P ∪ R) :: L) := by
  funext x
  have h1 : partialState q ((t, P) :: (t', R) :: L) =
      fun y => rawPiece (t, P) y * rawPiece (t', R) y *
        (partialState q L y / (pieceMass q (t, P) * pieceMass q (t', R))) := by
    funext y
    show partialState q ((t, P) :: (t', R) :: L) y = rawPiece (t, P) y * rawPiece (t', R) y *
      (partialState q L y / (pieceMass q (t, P) * pieceMass q (t', R)))
    rw [partialState_cons, partialState_cons, piece, piece, div_mul_eq_div_div]
    ring
  have h2 : ∀ y, partialState q L (e.flip y) / (pieceMass q (t, P) * pieceMass q (t', R)) =
      partialState q L y / (pieceMass q (t, P) * pieceMass q (t', R)) := fun y => by rw [partialState_flip q hL]
  have h3 := gateAvg_mul_invariant q e (fun y => rawPiece (t, P) y * rawPiece (t', R) y)
    (k := fun y => partialState q L y / (pieceMass q (t, P) * pieceMass q (t', R))) h2 x
  have e1 := mass_mul_piece hq (t, lo e P) x
  have e2 := mass_mul_piece hq (t, hi e P) x
  have e3 := mass_mul_piece hq (t', lo e R) x
  have e4 := mass_mul_piece hq (t', hi e R) x
  have e5 := mass_mul_piece hq (t == t', P ∪ R) x
  rw [h1, h3, gateAvg_raw_mul hq t t' hP hR h, ← e1, ← e2, ← e3, ← e4, ← e5]
  show (moveRate q * (pieceMass q (t, lo e P) * piece q (t, lo e P) x *
          (pieceMass q (t', hi e R) * piece q (t', hi e R) x)) +
        moveRate q * (pieceMass q (t, hi e P) * piece q (t, hi e P) x *
          (pieceMass q (t', lo e R) * piece q (t', lo e R) x)) +
        (1 - 2 * moveRate q) * (pieceMass q (t == t', P ∪ R) * piece q (t == t', P ∪ R) x)) *
      (partialState q L x / (pieceMass q (t, P) * pieceMass q (t', R))) =
    moveRate q * (pieceMass q (t, lo e P) * pieceMass q (t', hi e R)) / (pieceMass q (t, P) * pieceMass q (t', R)) *
        partialState q ((t, lo e P) :: (t', hi e R) :: L) x +
      moveRate q * (pieceMass q (t, hi e P) * pieceMass q (t', lo e R)) / (pieceMass q (t, P) * pieceMass q (t', R)) *
        partialState q ((t, hi e P) :: (t', lo e R) :: L) x +
      (1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) / (pieceMass q (t, P) * pieceMass q (t', R)) *
        partialState q ((t == t', P ∪ R) :: L) x
  rw [partialState_cons, partialState_cons, partialState_cons, partialState_cons, partialState_cons]
  generalize pieceMass q (t, P) * pieceMass q (t', R) = m
  ring

/-! ## Costs -/

private theorem num_one {a₁ a₂ a₃ m G g Y l₁ l₂ l₃ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃)
    (hs : a₁ + a₂ + a₃ = 1) (hm : m ≤ a₃) (hG : 0 ≤ G) (h4 : (1 - m) * G ≤ g) (hY : 0 ≤ Y) (k1 : l₁ ≤ Y * (1 + G))
    (k2 : l₂ ≤ Y * (1 + G)) (k3 : l₃ ≤ Y) : a₁ * l₁ + a₂ * l₂ + a₃ * l₃ ≤ Y * (1 + g) := by
  have j1 := mul_le_mul_of_nonneg_left k1 h1
  have j2 := mul_le_mul_of_nonneg_left k2 h2
  have j3 := mul_le_mul_of_nonneg_left k3 h3
  have j4 := mul_le_mul_of_nonneg_right hm hG
  have j5 : 1 + (1 - a₃) * G ≤ 1 + g := by linarith
  have j6 : a₁ * (Y * (1 + G)) + a₂ * (Y * (1 + G)) + a₃ * Y = Y * (1 + (1 - a₃) * G) := by
    linear_combination (Y * (1 + G)) * hs
  calc a₁ * l₁ + a₂ * l₂ + a₃ * l₃ ≤ a₁ * (Y * (1 + G)) + a₂ * (Y * (1 + G)) + a₃ * Y := by linarith
    _ = Y * (1 + (1 - a₃) * G) := j6
    _ ≤ Y * (1 + g) := mul_le_mul_of_nonneg_left j5 hY

private theorem num_two {a₁ a₂ a₃ m G g Y l₁ l₂ l₃ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃)
    (hs : a₁ + a₂ + a₃ = 1) (hm : m ≤ a₃) (hG : 0 ≤ G) (h5 : (1 + G) * (1 + (1 - m) * G) ≤ (1 + g) ^ 2) (hY : 0 ≤ Y)
    (k1 : l₁ ≤ Y * (1 + G) ^ 2) (k2 : l₂ ≤ Y * (1 + G) ^ 2) (k3 : l₃ ≤ Y * (1 + G)) :
    a₁ * l₁ + a₂ * l₂ + a₃ * l₃ ≤ Y * (1 + g) ^ 2 := by
  have j1 := mul_le_mul_of_nonneg_left k1 h1
  have j2 := mul_le_mul_of_nonneg_left k2 h2
  have j3 := mul_le_mul_of_nonneg_left k3 h3
  have j4 := mul_le_mul_of_nonneg_right hm hG
  have j5 : 1 + (1 - a₃) * G ≤ 1 + (1 - m) * G := by linarith
  have j6 : a₁ * (Y * (1 + G) ^ 2) + a₂ * (Y * (1 + G) ^ 2) + a₃ * (Y * (1 + G)) =
      Y * ((1 + G) * (1 + (1 - a₃) * G)) := by
    linear_combination (Y * (1 + G) ^ 2) * hs
  have j7 : (1 + G) * (1 + (1 - a₃) * G) ≤ (1 + g) ^ 2 :=
    (mul_le_mul_of_nonneg_left j5 (by linarith)).trans h5
  calc a₁ * l₁ + a₂ * l₂ + a₃ * l₃ ≤ a₁ * (Y * (1 + G) ^ 2) + a₂ * (Y * (1 + G) ^ 2) + a₃ * (Y * (1 + G)) := by linarith
    _ = Y * ((1 + G) * (1 + (1 - a₃) * G)) := j6
    _ ≤ Y * (1 + g) ^ 2 := mul_le_mul_of_nonneg_left j7 hY

private theorem prod_cost_le {a b : SignedSet n → ℝ} {L : List (SignedSet n)} (h : ∀ p ∈ L, 0 ≤ a p ∧ a p ≤ b p) :
    0 ≤ (L.map a).prod ∧ (L.map a).prod ≤ (L.map b).prod := by
  induction L with
  | nil => exact ⟨by simp, by simp⟩
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := h p (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨h3, h4⟩ := ih fun r hr => h r (List.mem_cons.2 (Or.inr hr))
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact ⟨mul_nonneg h1 h3, mul_le_mul h2 h4 h3 (h1.trans h2)⟩

private theorem prod_cons_cost (c : SignedSet n → ℝ) (p : SignedSet n) (L : List (SignedSet n)) :
    ((p :: L).map c).prod = c p * (L.map c).prod := by
  rw [List.map_cons, List.prod_cons]

/-- The cost inequality for a list whose first set is split by the gate. -/
private theorem gate_cost_cons (hq : 1 < q) (e : Gate n) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K G g : ℝ} (hK : 0 ≤ K)
    (hG : 0 ≤ G) (c c' : SignedSet n → ℝ) (h1 : ∀ p, 1 ≤ c' p) (h1' : ∀ p, c' p ≤ 1 + G)
    (h2 : ∀ p : SignedSet n, ¬Splits e p.2 → c' p ≤ c p) (h3 : ∀ p : SignedSet n, Splits e p.2 → c p = 1 + g)
    (h4 : (1 - pPrime q) * G ≤ g) (h5 : (1 + G) * (1 + (1 - pPrime q) * G) ≤ (1 + g) ^ 2)
    (H : ∀ L : List (SignedSet n), Apart L → (∀ p ∈ L, ¬Splits e p.2) → Λ (partialState q L) ≤ K * (L.map c').prod)
    {t : Bool} {P : Finset (Fin n)} {L : List (SignedSet n)} (hL : Apart ((t, P) :: L)) (hP : Splits e P) :
    Λ (gateAvg q e (partialState q ((t, P) :: L))) ≤ K * (((t, P) :: L).map c).prod := by
  have hu := moveRate_pos hq
  have hu2 := two_mul_moveRate_lt hq
  have hc0 : ∀ p, 0 ≤ c' p := fun p => zero_le_one.trans (h1 p)
  have hG1 : 0 ≤ 1 + G := by linarith
  obtain ⟨hPL, hL1⟩ := apart_cons.1 hL
  have hmP : 0 < pieceMass q (t, P) := pieceMass_pos hq (one_le_card_of_splits hP)
  by_cases hex : ∃ p ∈ L, Splits e p.2
  · -- the gate joins two sets
    obtain ⟨⟨t', R⟩, hmem, hR⟩ := hex
    obtain ⟨L2, hperm⟩ := exists_perm_cons hmem
    have hR' : Splits e R := hR
    have hdisj : Disjoint P R := hPL (t', R) hmem
    obtain ⟨hRL, hL2⟩ := apart_cons.1 (apart_perm hperm hL1)
    have hPL2 : ∀ r ∈ L2, Disjoint P r.2 := fun r hr => hPL r (hperm.symm.subset (List.mem_cons.2 (Or.inr hr)))
    have hends := ends_mem_union hP hR' hdisj
    have hUL : ∀ r ∈ L2, Disjoint (P ∪ R) r.2 := fun r hr => Finset.disjoint_union_left.2 ⟨hPL2 r hr, hRL r hr⟩
    have hf : ∀ r ∈ L2, e.fst ∉ r.2 := fun r hr => Finset.disjoint_left.1 (hUL r hr) hends.1
    have hs : ∀ r ∈ L2, e.snd ∉ r.2 := fun r hr => Finset.disjoint_left.1 (hUL r hr) hends.2
    have hns : ∀ r ∈ L2, ¬Splits e r.2 := fun r hr h => h (iff_of_false (hf r hr) (hs r hr))
    have hmR : 0 < pieceMass q (t', R) := pieceMass_pos hq (one_le_card_of_splits hR')
    have hmm : 0 < pieceMass q (t, P) * pieceMass q (t', R) := mul_pos hmP hmR
    obtain ⟨hX0, hX1⟩ := prod_cost_le (a := c') (b := c) (L := L2) fun p hp => ⟨hc0 p, h2 p (hns p hp)⟩
    -- the three states after the gate
    have a1 : Apart ((t, lo e P) :: (t', hi e R) :: L2) := by
      refine apart_cons.2 ⟨fun r hr => ?_, apart_cons.2 ⟨fun r hr => hi_disjoint (hRL r hr) (hf r hr) (hs r hr), hL2⟩⟩
      rcases List.mem_cons.1 hr with h | h
      · rw [h]
        exact lo_disjoint_hi e hdisj
      · exact lo_disjoint e (hPL2 r h)
    have a2 : Apart ((t, hi e P) :: (t', lo e R) :: L2) := by
      refine apart_cons.2 ⟨fun r hr => ?_, apart_cons.2 ⟨fun r hr => lo_disjoint e (hRL r hr), hL2⟩⟩
      rcases List.mem_cons.1 hr with h | h
      · rw [h]
        exact (lo_disjoint_hi e hdisj.symm).symm
      · exact hi_disjoint (hPL2 r h) (hf r h) (hs r h)
    have a3 : Apart ((t == t', P ∪ R) :: L2) := apart_cons.2 ⟨hUL, hL2⟩
    have b1 : ∀ p ∈ (t, lo e P) :: (t', hi e R) :: L2, ¬Splits e p.2 := by
      intro p hp
      rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact not_splits_lo e P
      · rcases List.mem_cons.1 h with h' | h'
        · rw [h']
          exact not_splits_hi e R
        · exact hns p h'
    have b2 : ∀ p ∈ (t, hi e P) :: (t', lo e R) :: L2, ¬Splits e p.2 := by
      intro p hp
      rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact not_splits_hi e P
      · rcases List.mem_cons.1 h with h' | h'
        · rw [h']
          exact not_splits_lo e R
        · exact hns p h'
    have b3 : ∀ p ∈ (t == t', P ∪ R) :: L2, ¬Splits e p.2 := by
      intro p hp
      rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact fun h' => h' (iff_of_true hends.1 hends.2)
      · exact hns p h
    -- their costs
    have hY : 0 ≤ K * (L2.map c').prod := mul_nonneg hK hX0
    have two : ∀ p r : SignedSet n, Apart (p :: r :: L2) → (∀ s ∈ p :: r :: L2, ¬Splits e s.2) →
        Λ (partialState q (p :: r :: L2)) ≤ K * (L2.map c').prod * (1 + G) ^ 2 := by
      intro p r hA hB
      have k1 := H _ hA hB
      rw [prod_cons_cost, prod_cons_cost] at k1
      have k2 : c' p * c' r ≤ (1 + G) * (1 + G) := mul_le_mul (h1' p) (h1' r) (hc0 r) hG1
      have k3 := mul_le_mul_of_nonneg_left k2 hY
      calc Λ (partialState q (p :: r :: L2)) ≤ K * (c' p * (c' r * (L2.map c').prod)) := k1
        _ = K * (L2.map c').prod * (c' p * c' r) := by ring
        _ ≤ K * (L2.map c').prod * ((1 + G) * (1 + G)) := k3
        _ = K * (L2.map c').prod * (1 + G) ^ 2 := by ring
    have l1 := two _ _ a1 b1
    have l2 := two _ _ a2 b2
    have l3 : Λ (partialState q ((t == t', P ∪ R) :: L2)) ≤ K * (L2.map c').prod * (1 + G) := by
      have k1 := H _ a3 b3
      rw [prod_cons_cost] at k1
      have k3 := mul_le_mul_of_nonneg_left (h1' (t == t', P ∪ R)) hY
      calc Λ (partialState q ((t == t', P ∪ R) :: L2)) ≤ K * (c' (t == t', P ∪ R) * (L2.map c').prod) := k1
        _ = K * (L2.map c').prod * c' (t == t', P ∪ R) := by ring
        _ ≤ K * (L2.map c').prod * (1 + G) := k3
    -- the weights
    have w1 : 0 ≤ moveRate q * (pieceMass q (t, lo e P) * pieceMass q (t', hi e R)) /
        (pieceMass q (t, P) * pieceMass q (t', R)) :=
      div_nonneg (mul_nonneg hu.le (mul_nonneg (pieceMass_nonneg hq _) (pieceMass_nonneg hq _))) hmm.le
    have w2 : 0 ≤ moveRate q * (pieceMass q (t, hi e P) * pieceMass q (t', lo e R)) /
        (pieceMass q (t, P) * pieceMass q (t', R)) :=
      div_nonneg (mul_nonneg hu.le (mul_nonneg (pieceMass_nonneg hq _) (pieceMass_nonneg hq _))) hmm.le
    have w3 : pPrime q ≤ (1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) /
        (pieceMass q (t, P) * pieceMass q (t', R)) :=
      (le_div_iff₀ hmm).2
        (pPrime_mul_mass_mul_le hq t t' (one_le_card_of_splits hP) (one_le_card_of_splits hR') hdisj)
    have w4 : moveRate q * (pieceMass q (t, lo e P) * pieceMass q (t', hi e R)) /
          (pieceMass q (t, P) * pieceMass q (t', R)) +
        moveRate q * (pieceMass q (t, hi e P) * pieceMass q (t', lo e R)) /
          (pieceMass q (t, P) * pieceMass q (t', R)) +
        (1 - 2 * moveRate q) * pieceMass q (t == t', P ∪ R) / (pieceMass q (t, P) * pieceMass q (t', R)) = 1 := by
      rw [← add_div, ← add_div, ← mass_split_mul hq t t' hP hR' hdisj, div_self hmm.ne']
    have key := num_two w1 w2 ((pPrime_pos hq).le.trans w3) w4 w3 hG h5 hY l1 l2 l3
    have hstate : partialState q ((t, P) :: L) = partialState q ((t, P) :: (t', R) :: L2) :=
      partialState_perm q (hperm.cons (t, P))
    have hcost : (((t, P) :: L).map c).prod = (1 + g) ^ 2 * (L2.map c).prod := by
      rw [prod_map_perm c (hperm.cons (t, P)), prod_cons_cost, prod_cons_cost, h3 (t, P) hP, h3 (t', R) hR]
      ring
    rw [hstate, gate_two hq t t' hP hR' hdisj hns, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcost]
    refine key.trans ?_
    calc K * (L2.map c').prod * (1 + g) ^ 2 ≤ K * (L2.map c).prod * (1 + g) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 hK) (sq_nonneg (1 + g))
      _ = K * ((1 + g) ^ 2 * (L2.map c).prod) := by ring
  · -- the gate splits one set only
    have hns : ∀ r ∈ L, ¬Splits e r.2 := fun r hr h => hex ⟨r, hr, h⟩
    have hends : ∀ r ∈ L, e.fst ∉ r.2 ∧ e.snd ∉ r.2 := by
      intro r hr
      have hd := Finset.disjoint_left.1 (hPL r hr)
      have hiff : e.fst ∈ r.2 ↔ e.snd ∈ r.2 := not_not.1 (hns r hr)
      rcases splits_cases hP with ⟨h, -⟩ | ⟨-, h⟩
      · exact ⟨hd h, fun h' => hd h (hiff.2 h')⟩
      · exact ⟨fun h' => hd h (hiff.1 h'), hd h⟩
    obtain ⟨hX0, hX1⟩ := prod_cost_le (a := c') (b := c) (L := L) fun p hp => ⟨hc0 p, h2 p (hns p hp)⟩
    have hY : 0 ≤ K * (L.map c').prod := mul_nonneg hK hX0
    have one : ∀ p : SignedSet n, (∀ r ∈ L, Disjoint p.2 r.2) → ¬Splits e p.2 →
        Λ (partialState q (p :: L)) ≤ K * (L.map c').prod * (1 + G) := by
      intro p hA hB
      have hB' : ∀ r ∈ p :: L, ¬Splits e r.2 := by
        intro r hr
        rcases List.mem_cons.1 hr with h | h
        · rw [h]
          exact hB
        · exact hns r h
      have k1 := H _ (apart_cons.2 ⟨hA, hL1⟩) hB'
      rw [prod_cons_cost] at k1
      have k3 := mul_le_mul_of_nonneg_left (h1' p) hY
      calc Λ (partialState q (p :: L)) ≤ K * (c' p * (L.map c').prod) := k1
        _ = K * (L.map c').prod * c' p := by ring
        _ ≤ K * (L.map c').prod * (1 + G) := k3
    have l1 := one (t, lo e P) (fun r hr => lo_disjoint e (hPL r hr)) (not_splits_lo e P)
    have l2 := one (t, hi e P) (fun r hr => hi_disjoint (hPL r hr) (hends r hr).1 (hends r hr).2) (not_splits_hi e P)
    have l3 := H L hL1 hns
    have w1 : 0 ≤ moveRate q * pieceMass q (t, lo e P) / pieceMass q (t, P) :=
      div_nonneg (mul_nonneg hu.le (pieceMass_nonneg hq _)) hmP.le
    have w2 : 0 ≤ moveRate q * pieceMass q (t, hi e P) / pieceMass q (t, P) :=
      div_nonneg (mul_nonneg hu.le (pieceMass_nonneg hq _)) hmP.le
    have w3 : pPrime q ≤ (1 - 2 * moveRate q) / pieceMass q (t, P) :=
      (le_div_iff₀ hmP).2 (pPrime_mul_mass_le hq (one_le_card_of_splits hP))
    have w4 : moveRate q * pieceMass q (t, lo e P) / pieceMass q (t, P) +
        moveRate q * pieceMass q (t, hi e P) / pieceMass q (t, P) + (1 - 2 * moveRate q) / pieceMass q (t, P) = 1 := by
      rw [← add_div, ← add_div, ← mass_split hq t hP, div_self hmP.ne']
    have key := num_one w1 w2 ((pPrime_pos hq).le.trans w3) w4 w3 hG h4 hY l1 l2 l3
    have hg : 0 ≤ 1 + g := by
      have h6 : 0 ≤ (1 - pPrime q) * G := mul_nonneg (by linarith [pPrime_le_one hq]) hG
      linarith
    rw [gate_one hq t hP hns, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      prod_cons_cost, h3 (t, P) hP]
    refine key.trans ?_
    calc K * (L.map c').prod * (1 + g) ≤ K * (L.map c).prod * (1 + g) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 hK) hg
      _ = K * ((1 + g) * (L.map c).prod) := by ring

/-- **One gate does not increase the mean cost.** The sets have the cost `c` before the gate and `c'` after it. A set
that the gate splits has the cost `1 + g` before, and at most `1 + G` after the gate, with `(1 - m) G ≤ g` and
`(1 + G)(1 + (1 - m) G) ≤ (1 + g)²` for the merging probability `m = r^{-2}`. The hypothesis `H` is needed only for
lists of sets that the gate does not split. -/
theorem gate_cost (hq : 1 < q) (e : Gate n) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K G g : ℝ} (hK : 0 ≤ K)
    (hG : 0 ≤ G) (c c' : SignedSet n → ℝ) (h1 : ∀ p, 1 ≤ c' p) (h1' : ∀ p, c' p ≤ 1 + G)
    (h2 : ∀ p : SignedSet n, ¬Splits e p.2 → c' p ≤ c p) (h3 : ∀ p : SignedSet n, Splits e p.2 → c p = 1 + g)
    (h4 : (1 - pPrime q) * G ≤ g) (h5 : (1 + G) * (1 + (1 - pPrime q) * G) ≤ (1 + g) ^ 2)
    (H : ∀ L : List (SignedSet n), Apart L → (∀ p ∈ L, ¬Splits e p.2) → Λ (partialState q L) ≤ K * (L.map c').prod)
    {L : List (SignedSet n)} (hL : Apart L) :
    Λ (gateAvg q e (partialState q L)) ≤ K * (L.map c).prod := by
  by_cases hex : ∃ p ∈ L, Splits e p.2
  · obtain ⟨⟨t, P⟩, hmem, hP⟩ := hex
    obtain ⟨L1, hperm⟩ := exists_perm_cons hmem
    rw [partialState_perm q hperm, prod_map_perm c hperm]
    exact gate_cost_cons hq e hK hG c c' h1 h1' h2 h3 h4 h5 H (apart_perm hperm hL) hP
  · have hns : ∀ r ∈ L, ¬Splits e r.2 := fun r hr h => hex ⟨r, hr, h⟩
    have hX := prod_cost_le (a := c') (b := c) (L := L) fun p hp => ⟨zero_le_one.trans (h1 p), h2 p (hns p hp)⟩
    rw [gate_zero hq hns]
    exact (H L hL hns).trans (mul_le_mul_of_nonneg_left hX.2 hK)

/-! ## Good functionals -/

/-- A positive functional whose value on a partial block state with `N` sets is at most `K (1 + ε) ^ N`. -/
structure Good (q ε K : ℝ) (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ f : Config n → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ f
  bound : ∀ L : List (SignedSet n), Apart L → Λ (partialState q L) ≤ K * (1 + ε) ^ L.length

private theorem prod_const_cost (a : ℝ) (L : List (SignedSet n)) : (L.map fun _ => a).prod = a ^ L.length := by
  induction L with
  | nil => simp
  | cons p L ih => rw [prod_cons_cost, ih, List.length_cons, pow_succ, mul_comm]

private theorem gate_cost_const (hq : 1 < q) (e : Gate n) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε)
    (H : ∀ L : List (SignedSet n), Apart L → (∀ p ∈ L, ¬Splits e p.2) → Λ (partialState q L) ≤ K * (1 + ε) ^ L.length)
    {L : List (SignedSet n)} (hL : Apart L) :
    Λ (gateAvg q e (partialState q L)) ≤ K * (1 + ε) ^ L.length := by
  have h0 : 0 ≤ pPrime q * ε := mul_nonneg (pPrime_pos hq).le hε
  have h4 : (1 - pPrime q) * ε ≤ ε := by linarith
  have h5 : (1 + ε) * (1 + (1 - pPrime q) * ε) ≤ (1 + ε) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h := gate_cost hq e (Λ := Λ) (K := K) (G := ε) (g := ε) hK hε (fun _ => 1 + ε) (fun _ => 1 + ε)
    (fun _ => show (1 : ℝ) ≤ 1 + ε by linarith) (fun _ => le_refl _) (fun _ _ => le_refl _) (fun _ _ => rfl) h4 h5
    (fun L' hL' hs => by
      rw [prod_const_cost]
      exact H L' hL' hs) hL
  rw [prod_const_cost] at h
  exact h

/-- A gate without a prescribed outcome costs nothing. -/
theorem Good.gate (hq : 1 < q) {ε K : ℝ} {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (h : Good q ε K Λ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (e : Gate n) : Good q ε K (Λ ∘ₗ gateAvg q e) where
  nonneg f hf := h.nonneg (gateAvg q e f) (gateAvg_nonneg hq e hf)
  bound _ hL := gate_cost_const hq e (Λ := Λ) hK hε (fun L' hL' _ => h.bound L' hL') hL

/-! ## A prescribed outcome -/

theorem charF_singleton (i : Fin n) (x : Config n) : charF {i} x = spin (x i) := by
  unfold charF
  exact Finset.prod_singleton _ _

theorem siteW_mul_piece (hq : 1 < q) (s : Bool) (i : Fin n) (x : Config n) :
    siteW q s * piece q (s, {i}) x = if x i = s then 1 else 0 := by
  have h := mass_mul_piece hq (s, ({i} : Finset (Fin n))) x
  have h1 : pieceMass q (s, ({i} : Finset (Fin n))) = 2 * siteW q s := by
    show 1 + spin s * q⁻¹ ^ ({i} : Finset (Fin n)).card = 2 * ((1 + spin s / q) / 2)
    rw [Finset.card_singleton, pow_one, div_eq_mul_inv (spin s) q]
    ring
  have h2 : rawPiece (s, ({i} : Finset (Fin n))) x = 1 + spin s * spin (x i) := by
    show 1 + spin s * charF {i} x = 1 + spin s * spin (x i)
    rw [charF_singleton]
  rw [h1, h2] at h
  have h3 : siteW q s * piece q (s, {i}) x = (1 + spin s * spin (x i)) / 2 := by linear_combination h / 2
  rw [h3]
  cases s <;> cases x i <;> norm_num [spin]

private theorem sum_ind (s t : Bool) (C : Bool → Bool → ℝ) :
    ∑ σ : Bool, ∑ τ : Bool, (if s = σ then (1 : ℝ) else 0) * (if t = τ then (1 : ℝ) else 0) * C σ τ = C s t := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases s <;> cases t <;> simp

/-- A state times the probability of an outcome, split according to the labels of the two sites. The lists `F true` and
`F false` describe the state for equal and for different labels. -/
private theorem hit_core (hq : 1 < q) {ε K : ℝ} {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hΛ : Good q ε K Λ) (e : Gate n)
    (o : Outcome) {L : List (SignedSet n)} (v : Bool → ℝ) (F : Bool → List (SignedSet n)) (hv : ∀ s, 0 ≤ v s)
    (hvs : (1 + q⁻¹ ^ 2) / 2 * v true + (1 - q⁻¹ ^ 2) / 2 * v false = 1) (hF : ∀ s, Apart (F s))
    (hends : ∀ s, ∀ p ∈ F s, e.fst ∉ p.2 ∧ e.snd ∉ p.2) (hlen : ∀ s, (F s).length = L.length)
    (hx : ∀ x : Config n, v (x e.fst == x e.snd) * partialState q (F (x e.fst == x e.snd)) x = partialState q L x) :
    Λ (rateMul q e o (partialState q L)) ≤ K * (freeRate q o * (1 + ε) ^ 2) * (1 + ε) ^ L.length := by
  have hexp : rateMul q e o (partialState q L) = ∑ σ : Bool, ∑ τ : Bool,
      (siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ)) •
        partialState q ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ)) := by
    funext x
    have h1 : ∀ σ τ : Bool, siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ) *
        partialState q ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ)) x =
        (if x e.fst = σ then (1 : ℝ) else 0) * (if x e.snd = τ then (1 : ℝ) else 0) *
          (rate q o σ τ * (v (σ == τ) * partialState q (F (σ == τ)) x)) := by
      intro σ τ
      rw [partialState_cons, partialState_cons, ← siteW_mul_piece hq σ e.fst x, ← siteW_mul_piece hq τ e.snd x]
      ring
    have h2 : (∑ σ : Bool, ∑ τ : Bool, (siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ)) •
        partialState q ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ))) x =
        ∑ σ : Bool, ∑ τ : Bool, (if x e.fst = σ then (1 : ℝ) else 0) * (if x e.snd = τ then (1 : ℝ) else 0) *
          (rate q o σ τ * (v (σ == τ) * partialState q (F (σ == τ)) x)) := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun τ _ => h1 σ τ
    have h3 := sum_ind (x e.fst) (x e.snd) fun σ τ => rate q o σ τ * (v (σ == τ) * partialState q (F (σ == τ)) x)
    have h4 : rate q o (x e.fst) (x e.snd) *
        (v (x e.fst == x e.snd) * partialState q (F (x e.fst == x e.snd)) x) = rateMul q e o (partialState q L) x := by
      rw [hx, rateMul_apply]
    exact (h2.trans (h3.trans h4)).symm
  have hw : ∀ σ τ : Bool, 0 ≤ siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ) := fun σ τ =>
    mul_nonneg (mul_nonneg (mul_nonneg (siteW_pos hq σ).le (siteW_pos hq τ).le) (outcome_rate_nonneg hq o σ τ)) (hv _)
  have hap : ∀ σ τ : Bool, Apart ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ)) := by
    intro σ τ
    refine apart_cons.2 ⟨fun r hr => ?_, apart_cons.2 ⟨fun r hr => ?_, hF _⟩⟩
    · rcases List.mem_cons.1 hr with h | h
      · rw [h]
        exact Finset.disjoint_singleton_left.2 fun h' => e.ne (Finset.mem_singleton.1 h')
      · exact Finset.disjoint_singleton_left.2 (hends _ r h).1
    · exact Finset.disjoint_singleton_left.2 (hends _ r hr).2
  have hb : ∀ σ τ : Bool, Λ (partialState q ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ))) ≤
      K * (1 + ε) ^ (L.length + 2) := by
    intro σ τ
    have h := hΛ.bound _ (hap σ τ)
    rw [List.length_cons, List.length_cons, hlen] at h
    exact h
  have hsum : ∑ σ : Bool, ∑ τ : Bool, siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ) = freeRate q o := by
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    show siteW q true * siteW q true * rate q o true true * v true +
        siteW q true * siteW q false * rate q o true false * v false +
        (siteW q false * siteW q true * rate q o false true * v false +
          siteW q false * siteW q false * rate q o false false * v true) = freeRate q o
    linear_combination v true * rate_even hq o + v false * rate_odd hq o + freeRate q o * hvs
  have hmap : Λ (rateMul q e o (partialState q L)) = ∑ σ : Bool, ∑ τ : Bool,
      siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ) *
        Λ (partialState q ((σ, {e.fst}) :: (τ, {e.snd}) :: F (σ == τ))) := by
    rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, smul_eq_mul]
  calc Λ (rateMul q e o (partialState q L))
      ≤ ∑ σ : Bool, ∑ τ : Bool, siteW q σ * siteW q τ * rate q o σ τ * v (σ == τ) * (K * (1 + ε) ^ (L.length + 2)) := by
        rw [hmap]
        exact Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hb σ τ) (hw σ τ)
    _ = freeRate q o * (K * (1 + ε) ^ (L.length + 2)) := by
        rw [← hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => (Finset.sum_mul _ _ _).symm
    _ = K * (freeRate q o * (1 + ε) ^ 2) * (1 + ε) ^ L.length := by
        rw [pow_add]
        ring

/-- A prescribed outcome of a gate that splits none of the sets. -/
private theorem hit_bound (hq : 1 < q) {ε K : ℝ} {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hΛ : Good q ε K Λ) (e : Gate n)
    (o : Outcome) {L : List (SignedSet n)} (hL : Apart L) (hs : ∀ p ∈ L, ¬Splits e p.2) :
    Λ (rateMul q e o (partialState q L)) ≤ K * (freeRate q o * (1 + ε) ^ 2) * (1 + ε) ^ L.length := by
  by_cases hex : ∃ p ∈ L, e.fst ∈ p.2
  · obtain ⟨⟨t, P⟩, hmem, hi1⟩ := hex
    have hi : e.fst ∈ P := hi1
    have hiff : e.fst ∈ P ↔ e.snd ∈ P := not_not.1 (hs (t, P) hmem)
    have hj : e.snd ∈ P := hiff.1 hi
    obtain ⟨L1, hperm⟩ := exists_perm_cons hmem
    obtain ⟨hPL, hL1⟩ := apart_cons.1 (apart_perm hperm hL)
    have hcard : P.card = (lo e P).card + 1 + 1 := by
      have k1 := Finset.card_erase_add_one hi
      have k2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨e.ne.symm, hj⟩)
      have k3 : (lo e P).card + 1 = (P.erase e.fst).card := k2
      rw [k3, k1]
    have hmP : 0 < pieceMass q (t, P) :=
      pieceMass_pos hq (show 1 ≤ P.card by rw [hcard]; exact Nat.le_add_left 1 _)
    rw [partialState_perm q hperm, hperm.length_eq]
    refine hit_core hq hΛ e o (L := (t, P) :: L1) (fun s => pieceMass q (t == s, lo e P) / pieceMass q (t, P))
      (fun s => (t == s, lo e P) :: L1) (fun s => div_nonneg (pieceMass_nonneg hq _) hmP.le) ?_ ?_ ?_ (fun _ => rfl) ?_
    · -- the weights add up to one
      have k1 : pieceMass q (t == true, lo e P) = 1 + spin t * q⁻¹ ^ (lo e P).card := by
        show 1 + spin (t == true) * q⁻¹ ^ (lo e P).card = 1 + spin t * q⁻¹ ^ (lo e P).card
        rw [SLab.spin_beq, show spin true = 1 from rfl, mul_one]
      have k2 : pieceMass q (t == false, lo e P) = 1 - spin t * q⁻¹ ^ (lo e P).card := by
        show 1 + spin (t == false) * q⁻¹ ^ (lo e P).card = 1 - spin t * q⁻¹ ^ (lo e P).card
        rw [SLab.spin_beq, show spin false = -1 from rfl]
        ring
      have k3 : pieceMass q (t, P) = 1 + spin t * q⁻¹ ^ (lo e P).card * q⁻¹ ^ 2 := by
        show 1 + spin t * q⁻¹ ^ P.card = 1 + spin t * q⁻¹ ^ (lo e P).card * q⁻¹ ^ 2
        rw [hcard]
        ring
      show (1 + q⁻¹ ^ 2) / 2 * (pieceMass q (t == true, lo e P) / pieceMass q (t, P)) +
        (1 - q⁻¹ ^ 2) / 2 * (pieceMass q (t == false, lo e P) / pieceMass q (t, P)) = 1
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hmP.ne', k1, k2, k3]
      ring
    · exact fun s => apart_cons.2 ⟨fun r hr => lo_disjoint e (hPL r hr), hL1⟩
    · intro s p hp
      rcases List.mem_cons.1 hp with h | h
      · rw [h]
        exact ⟨fst_notMem_lo e P, snd_notMem_lo e P⟩
      · exact ⟨Finset.disjoint_left.1 (hPL p h) hi, Finset.disjoint_left.1 (hPL p h) hj⟩
    · intro x
      have k1 := mass_mul_piece hq (t == (x e.fst == x e.snd), lo e P) x
      have k2 : rawPiece (t == (x e.fst == x e.snd), lo e P) x = rawPiece (t, P) x := by
        show 1 + spin (t == (x e.fst == x e.snd)) * charF (lo e P) x = 1 + spin t * charF P x
        rw [SLab.spin_beq, SLab.spin_beq, charF_split P x e.ne, ite_eq_left hi, ite_eq_left hj]
        unfold lo
        ring
      rw [k2] at k1
      show pieceMass q (t == (x e.fst == x e.snd), lo e P) / pieceMass q (t, P) *
        partialState q ((t == (x e.fst == x e.snd), lo e P) :: L1) x = partialState q ((t, P) :: L1) x
      rw [partialState_cons, partialState_cons]
      have k3 : piece q (t, P) x = pieceMass q (t == (x e.fst == x e.snd), lo e P) *
          piece q (t == (x e.fst == x e.snd), lo e P) x / pieceMass q (t, P) := by
        rw [k1, piece]
      rw [k3]
      ring
  · have hends : ∀ p ∈ L, e.fst ∉ p.2 ∧ e.snd ∉ p.2 := by
      intro p hp
      have h1 : e.fst ∉ p.2 := fun h => hex ⟨p, hp, h⟩
      have hiff : e.fst ∈ p.2 ↔ e.snd ∈ p.2 := not_not.1 (hs p hp)
      exact ⟨h1, fun h => h1 (hiff.2 h)⟩
    refine hit_core hq hΛ e o (fun _ => 1) (fun _ => L) (fun _ => zero_le_one) ?_ (fun _ => hL) (fun _ => hends)
      (fun _ => rfl) fun x => one_mul _
    show (1 + q⁻¹ ^ 2) / 2 * 1 + (1 - q⁻¹ ^ 2) / 2 * 1 = 1
    ring

/-- **Price of a prescribed outcome.** The constant is multiplied by the free probability of the outcome and by
`(1 + ε)²`. -/
theorem Good.hit (hq : 1 < q) {ε K : ℝ} {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (h : Good q ε K Λ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (e : Gate n) (o : Outcome) :
    Good q ε (K * (freeRate q o * (1 + ε) ^ 2)) (Λ ∘ₗ rateMul q e o ∘ₗ gateAvg q e) where
  nonneg f hf := h.nonneg (rateMul q e o (gateAvg q e f)) (rateMul_nonneg hq e o (gateAvg_nonneg hq e hf))
  bound _ hL := gate_cost_const hq e (Λ := Λ ∘ₗ rateMul q e o)
    (mul_nonneg hK (mul_nonneg (freeRate_nonneg hq o) (sq_nonneg (1 + ε)))) hε
    (fun _ hL' hs => hit_bound hq h e o hL' hs) hL

/-! ## Connected words -/

/-- Cost of a set at the end of a word: `1` for the empty set and the set of all sites, `1 + G` for the others. -/
def endCost (G : ℝ) (p : SignedSet n) : ℝ := if p.2 = ∅ ∨ p.2 = univ then 1 else 1 + G

open Classical in
/-- Cost of a set before the word `w`: `1 + g` if a gate of `w` splits it, `endCost G` otherwise. -/
def wordCost (w : List (Gate n)) (g G : ℝ) (p : SignedSet n) : ℝ :=
  if ∃ e ∈ w, Splits e p.2 then 1 + g else endCost G p

theorem endCost_bounds {G : ℝ} (hG : 0 ≤ G) (p : SignedSet n) : 1 ≤ endCost G p ∧ endCost G p ≤ 1 + G := by
  unfold endCost
  by_cases h : p.2 = ∅ ∨ p.2 = univ
  · rw [ite_eq_left h]
    exact ⟨le_refl _, by linarith⟩
  · rw [ite_eq_right h]
    exact ⟨by linarith, le_refl _⟩

theorem wordCost_of_splits {w : List (Gate n)} {p : SignedSet n} (h : ∃ e ∈ w, Splits e p.2) (g G : ℝ) :
    wordCost w g G p = 1 + g := by
  unfold wordCost
  exact ite_eq_left h

theorem wordCost_of_not_splits {w : List (Gate n)} {p : SignedSet n} (h : ¬∃ e ∈ w, Splits e p.2) (g G : ℝ) :
    wordCost w g G p = endCost G p := by
  unfold wordCost
  exact ite_eq_right h

theorem wordCost_bounds (w : List (Gate n)) {g G : ℝ} (hg : 0 ≤ g) (hgG : g ≤ G) (p : SignedSet n) :
    1 ≤ wordCost w g G p ∧ wordCost w g G p ≤ 1 + G := by
  by_cases h : ∃ e ∈ w, Splits e p.2
  · rw [wordCost_of_splits h]
    exact ⟨by linarith, by linarith⟩
  · rw [wordCost_of_not_splits h]
    exact endCost_bounds (hg.trans hgG) p

/-- The mean cost does not increase in a word. -/
theorem word_cost (hq : 1 < q) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K G g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (hgG : g ≤ G)
    (h4 : (1 - pPrime q) * G ≤ g) (h5 : (1 + G) * (1 + (1 - pPrime q) * G) ≤ (1 + g) ^ 2)
    (H : ∀ L : List (SignedSet n), Apart L → Λ (partialState q L) ≤ K * (L.map (endCost G)).prod)
    (w : List (Gate n)) :
    ∀ L : List (SignedSet n), Apart L → Λ (act q w (partialState q L)) ≤ K * (L.map (wordCost w g G)).prod := by
  induction w with
  | nil =>
    intro L hL
    have h : L.map (wordCost [] g G) = L.map (endCost G) := by
      refine List.map_congr_left fun p _ => wordCost_of_not_splits ?_ g G
      rintro ⟨e, he, -⟩
      exact absurd he List.not_mem_nil
    rw [h]
    exact H L hL
  | cons e w ih =>
    intro L hL
    rw [act_cons]
    refine gate_cost hq e (Λ := Λ ∘ₗ act q w) hK (hg.trans hgG) (wordCost (e :: w) g G) (wordCost w g G)
      (fun p => (wordCost_bounds w hg hgG p).1) (fun p => (wordCost_bounds w hg hgG p).2) ?_ ?_ h4 h5
      (fun L' hL' _ => ih L' hL') hL
    · intro p hp
      by_cases h : ∃ e' ∈ w, Splits e' p.2
      · have h' : ∃ e' ∈ e :: w, Splits e' p.2 := by
          obtain ⟨e', he', hs⟩ := h
          exact ⟨e', List.mem_cons.2 (Or.inr he'), hs⟩
        exact le_of_eq ((wordCost_of_splits h g G).trans (wordCost_of_splits h' g G).symm)
      · have h' : ¬∃ e' ∈ e :: w, Splits e' p.2 := by
          rintro ⟨e', he', hs⟩
          rcases List.mem_cons.1 he' with h1 | h1
          · rw [h1] at hs
            exact hp hs
          · exact h ⟨e', h1, hs⟩
        exact le_of_eq ((wordCost_of_not_splits h g G).trans (wordCost_of_not_splits h' g G).symm)
    · intro p hp
      exact wordCost_of_splits ⟨e, List.mem_cons.2 (Or.inl rfl), hp⟩ g G

/-- A connected word has a gate that splits a given set, unless the set is empty or contains all sites. -/
theorem exists_splits {W : List (Gate n)} (hW : ConnectedWord W) {P : Finset (Fin n)} (h0 : P ≠ ∅) (h1 : P ≠ univ) :
    ∃ e ∈ W, Splits e P := by
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h0
  obtain ⟨v, hv⟩ : ∃ v, v ∉ P := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.2 h)
  have hc : (gateGraph W).Connected := hW
  obtain ⟨p⟩ := hc.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (P : Set (Fin n)) (Finset.mem_coe.2 hu)
    (fun h => hv (Finset.mem_coe.1 h))
  have k1 : d.fst ∈ P := Finset.mem_coe.1 hd1
  have k2 : d.snd ∉ P := fun h => hd2 (Finset.mem_coe.2 h)
  have hadj : ∀ a b : Fin n, (gateGraph W).Adj a b → ∃ e ∈ W, s(a, b) = s(e.fst, e.snd) := by
    intro a b hab
    simp only [gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hab
    exact hab.1
  obtain ⟨e, he, hz⟩ := hadj _ _ d.adj
  refine ⟨e, he, fun hiff => ?_⟩
  rcases Sym2.eq_iff.1 hz with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2] at k1
    rw [h3] at k2
    exact k2 (hiff.1 k1)
  · rw [h2] at k1
    rw [h3] at k2
    exact k2 (hiff.2 k1)

theorem wordCost_connected {W : List (Gate n)} (hW : ConnectedWord W) (g G : ℝ) (p : SignedSet n) :
    wordCost W g G p = endCost g p := by
  by_cases h : p.2 = ∅ ∨ p.2 = univ
  · have h1 : ¬∃ e ∈ W, Splits e p.2 := by
      rintro ⟨e, -, hs⟩
      rcases h with h2 | h2
      · rw [h2] at hs
        exact hs (iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _))
      · rw [h2] at hs
        exact hs (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    rw [wordCost_of_not_splits h1]
    unfold endCost
    rw [ite_eq_left h, ite_eq_left h]
  · have h1 : ∃ e ∈ W, Splits e p.2 := exists_splits hW (fun h2 => h (Or.inl h2)) fun h2 => h (Or.inr h2)
    rw [wordCost_of_splits h1]
    unfold endCost
    rw [ite_eq_right h]

/-! ## The start -/

theorem signCost_pos (hq : 1 < q) : 0 < signCost q := div_pos (by linarith) (by linarith)

theorem one_add_signCost (hq : 1 < q) : 1 + signCost q = 2 * q / (q - 1) := by
  have h : q - 1 ≠ 0 := by linarith
  unfold signCost
  field_simp <;> ring

theorem piece_le (hq : 1 < q) {p : SignedSet n} (hp : p.2 ≠ ∅) (x : Config n) : piece q p x ≤ 1 + signCost q := by
  have hc : 1 ≤ p.2.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hp)
  have h := part_ratio_le hq hc p.1 (charF_cases p.2 x)
  rw [← one_add_signCost hq] at h
  exact (div_le_iff₀ (pieceMass_pos hq hc)).2 h

theorem piece_empty_le {p : SignedSet n} (hp : p.2 = ∅) (q : ℝ) (x : Config n) : piece q p x ≤ 1 := by
  have h : p.2.card = 0 := by rw [hp, Finset.card_empty]
  unfold piece
  rw [pieceMass_of_card_zero h q x]
  exact div_self_le_one _

private theorem partialState_empty_le (hq : 1 < q) {L : List (SignedSet n)} (h : ∀ p ∈ L, p.2 = ∅) (x : Config n) :
    partialState q L x ≤ 1 := by
  induction L with
  | nil => exact le_of_eq (partialState_nil q x)
  | cons p L ih =>
    rw [partialState_cons]
    have h1 := piece_empty_le (h p (List.mem_cons.2 (Or.inl rfl))) q x
    have h2 := ih fun r hr => h r (List.mem_cons.2 (Or.inr hr))
    calc piece q p x * partialState q L x ≤ 1 * 1 := mul_le_mul h1 h2 (partialState_nonneg hq L x) zero_le_one
      _ = 1 := one_mul 1

private theorem one_le_prod_endCost {G : ℝ} (hG : 0 ≤ G) (L : List (SignedSet n)) : 1 ≤ (L.map (endCost G)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [prod_cons_cost]
    have h := (endCost_bounds hG p).1
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ endCost G p * (L.map (endCost G)).prod := mul_le_mul h ih zero_le_one (zero_le_one.trans h)

/-- The value of a partial block state at a label. The set of all sites occurs at most once. -/
theorem partialState_le (hq : 1 < q) {L : List (SignedSet n)} (hL : Apart L) (x : Config n) :
    partialState q L x ≤ (1 + signCost q) * (L.map (endCost (signCost q))).prod := by
  have hr := (signCost_pos hq).le
  induction L with
  | nil =>
    show (1 : ℝ) ≤ (1 + signCost q) * 1
    linarith
  | cons p L ih =>
    obtain ⟨hp, hL'⟩ := apart_cons.1 hL
    have hX := one_le_prod_endCost hr L
    have hX0 : 0 ≤ (L.map (endCost (signCost q))).prod := zero_le_one.trans hX
    have h0 := partialState_nonneg hq L x
    rw [partialState_cons, prod_cons_cost]
    by_cases hu : p.2 = univ
    · -- all other sets are empty
      have he : ∀ r ∈ L, r.2 = ∅ := by
        intro r hr'
        have hd := hp r hr'
        rw [hu] at hd
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
        exact Finset.disjoint_left.1 hd (Finset.mem_univ i) hi
      have h1 := partialState_empty_le hq he x
      have h2 : piece q p x ≤ 1 + signCost q := by
        by_cases h3 : p.2 = ∅
        · exact (piece_empty_le h3 q x).trans (by linarith)
        · exact piece_le hq h3 x
      have h4 := (endCost_bounds hr p).1
      calc piece q p x * partialState q L x ≤ (1 + signCost q) * 1 := mul_le_mul h2 h1 h0 (by linarith)
        _ ≤ (1 + signCost q) * (endCost (signCost q) p * (L.map (endCost (signCost q))).prod) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ endCost (signCost q) p * (L.map (endCost (signCost q))).prod :=
                  mul_le_mul h4 hX zero_le_one (zero_le_one.trans h4)
    · have h1 : piece q p x ≤ endCost (signCost q) p := by
        unfold endCost
        by_cases h3 : p.2 = ∅
        · have h5 : p.2 = ∅ ∨ p.2 = univ := Or.inl h3
          rw [ite_eq_left h5]
          exact piece_empty_le h3 q x
        · have h5 : ¬(p.2 = ∅ ∨ p.2 = univ) := fun h4 => h4.elim h3 hu
          rw [ite_eq_right h5]
          exact piece_le hq h3 x
      have h2 := (endCost_bounds hr p).1
      calc piece q p x * partialState q L x
          ≤ endCost (signCost q) p * ((1 + signCost q) * (L.map (endCost (signCost q))).prod) :=
            mul_le_mul h1 (ih hL') h0 (zero_le_one.trans h2)
        _ = (1 + signCost q) * (endCost (signCost q) p * (L.map (endCost (signCost q))).prod) := by ring

/-! ## Lemma 1 -/

/-- The factor `1 - r^{-2}/2` by which one connected word lowers the dependence on the start labels. -/
def forgetRate (q : ℝ) : ℝ := 1 - pPrime q / 2

theorem forgetRate_bounds (hq : 1 < q) : 0 < forgetRate q ∧ forgetRate q < 1 := by
  have h1 := pPrime_pos hq
  have h2 := pPrime_le_one hq
  unfold forgetRate
  exact ⟨by linarith, by linarith⟩

theorem words_cost (hq : 1 < q) (a : Config n) : ∀ Ws : List (List (Gate n)), (∀ W ∈ Ws, ConnectedWord W) →
    ∀ L : List (SignedSet n), Apart L →
      act q Ws.flatten (partialState q L) a ≤
        (1 + signCost q) * (L.map (endCost (signCost q * forgetRate q ^ Ws.length))).prod
  | [], _, L, hL => by
    have h : signCost q * forgetRate q ^ ([] : List (List (Gate n))).length = signCost q := by
      rw [List.length_nil, pow_zero, mul_one]
    rw [h]
    exact partialState_le hq hL a
  | W :: Ws, hW, L, hL => by
    obtain ⟨hρ0, hρ1⟩ := forgetRate_bounds hq
    have hr := signCost_pos hq
    have hm0 := pPrime_pos hq
    obtain ⟨G, hGdef⟩ : ∃ G, G = signCost q * forgetRate q ^ Ws.length := ⟨_, rfl⟩
    have hG : 0 ≤ G := by
      rw [hGdef]
      exact mul_nonneg hr.le (pow_nonneg hρ0.le _)
    have hg : signCost q * forgetRate q ^ (W :: Ws).length = forgetRate q * G := by
      rw [hGdef, List.length_cons, pow_succ]
      ring
    have hmG : 0 ≤ pPrime q * G := mul_nonneg hm0.le hG
    have h4 : (1 - pPrime q) * G ≤ forgetRate q * G := by
      unfold forgetRate
      linarith
    have h5 : (1 + G) * (1 + (1 - pPrime q) * G) ≤ (1 + forgetRate q * G) ^ 2 := by
      unfold forgetRate
      nlinarith only [sq_nonneg (pPrime q * G)]
    have hgG : forgetRate q * G ≤ G := by
      unfold forgetRate
      linarith
    have hrec : ∀ L : List (SignedSet n), Apart L →
        ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q Ws.flatten) (partialState q L) ≤
          (1 + signCost q) * (L.map (endCost G)).prod := by
      intro L' hL'
      rw [hGdef]
      exact words_cost hq a Ws (fun W' hW' => hW W' (List.mem_cons.2 (Or.inr hW'))) L' hL'
    have h := word_cost hq (by linarith : 0 ≤ 1 + signCost q) (mul_nonneg hρ0.le hG) hgG h4 h5 hrec W L hL
    have hcost : L.map (wordCost W (forgetRate q * G) G) = L.map (endCost (forgetRate q * G)) :=
      List.map_congr_left fun p _ => wordCost_connected (hW W (List.mem_cons.2 (Or.inl rfl))) _ _ p
    rw [hcost] at h
    rw [hg, List.flatten_cons, act_append_list]
    exact h

/-- **Labels forget the start** (Lemma 1 of `r4_labels.md`). -/
theorem good_words (hq : 1 < q) (a : Config n) {Ws : List (List (Gate n))} (hW : ∀ W ∈ Ws, ConnectedWord W) :
    Good q (signCost q * forgetRate q ^ Ws.length) (1 + signCost q)
      ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ act q Ws.flatten) where
  nonneg _ hf := act_nonneg hq Ws.flatten hf a
  bound L hL := by
    have hε : 0 ≤ signCost q * forgetRate q ^ Ws.length :=
      mul_nonneg (signCost_pos hq).le (pow_nonneg (forgetRate_bounds hq).1.le _)
    have h1 := words_cost hq a Ws hW L hL
    have h2 := prod_cost_le (a := endCost (signCost q * forgetRate q ^ Ws.length))
      (b := fun _ => 1 + signCost q * forgetRate q ^ Ws.length) (L := L)
      fun p _ => ⟨zero_le_one.trans (endCost_bounds hε p).1, (endCost_bounds hε p).2⟩
    rw [prod_const_cost (1 + signCost q * forgetRate q ^ Ws.length) L] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2.2 (by linarith [signCost_pos hq]))

end BlockEquilibration.Collision

end
