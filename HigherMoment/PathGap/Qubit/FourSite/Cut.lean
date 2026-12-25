import PathGap.Qubit.PairCompare

/-!
# Pairs of labels and a cut of the chain

A cut at `c` divides the sites `0, …, n - 1` into the two blocks `k < c` and `k ≥ c`. This file describes the functions
of commuting pairs of labels that are invariant under the transvections supported on one of the two blocks: they depend
only on two digits, which describe the restrictions of the pair to the two blocks.

This is the argument of `PathGap/Qubit/PairCompare.lean` with a cut in place of a layer of the brickwork circuit.

## Main results

* `onCut n c`: the labels supported on one block of the cut at `c`;
* `dig c b ω`, `word c ω`: the digit of a pair on a block, and the two digits as one number below `36`;
* **`eq_of_word_eq`**: a function of pairs that is invariant under the transvections of the cut depends only on `word`;
* `onCut_of_dig`: if one digit is at most `2`, one of the two labels is supported on a block.

Used from other files: `transPair`, `IsPair` (`PairCompare.lean`, `PairRelations.lean`) and
`exists_blockGroup_map_tuple` (`RqcLean/Pauli/Witt.lean`).
-/

open Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit.FourSite

variable {n : ℕ}

/-- The block of the site `k` for the cut at `c`: `true` for `k < c`. -/
def side (c k : ℕ) : Bool := Nat.blt k c

/-- The labels supported on one block of the cut at `c`. -/
def onCut (n c : ℕ) : Set (PauliLabel n) := {p | ∃ b, ∀ k : Fin n, p k ≠ 0 → side c k = b}

/-- The restriction of a label to the block `b`. -/
def res (c : ℕ) (b : Bool) (p : PauliLabel n) : PauliLabel n := fun k => if side c k = b then p k else 0

lemma res_of_eq {c : ℕ} {b : Bool} {k : Fin n} (h : side c k = b) (p : PauliLabel n) : res c b p k = p k :=
  ite_eq_left h

lemma res_of_ne {c : ℕ} {b : Bool} {k : Fin n} (h : side c k ≠ b) (p : PauliLabel n) : res c b p k = 0 :=
  ite_eq_right h

/-- The restriction of a pair to the block `b`, up to the Clifford group of the block: `0` if both labels vanish there,
`1` if only the first one does, `2` if only the second one does, `3` if they agree, and otherwise `4` or `5` if the
restrictions commute or anticommute. -/
def dig (c : ℕ) (b : Bool) (ω : LabelPair n) : ℕ :=
  if res c b ω.1 = 0 then if res c b ω.2 = 0 then 0 else 1
  else if res c b ω.2 = 0 then 2 else if res c b ω.1 = res c b ω.2 then 3
  else if sympl (res c b ω.1) (res c b ω.2) = 0 then 4 else 5

lemma dig_def (c : ℕ) (b : Bool) (ω : LabelPair n) : dig c b ω =
    if res c b ω.1 = 0 then if res c b ω.2 = 0 then 0 else 1
    else if res c b ω.2 = 0 then 2 else if res c b ω.1 = res c b ω.2 then 3
    else if sympl (res c b ω.1) (res c b ω.2) = 0 then 4 else 5 := rfl

lemma dig_lt (c : ℕ) (b : Bool) (ω : LabelPair n) : dig c b ω < 6 := by
  rw [dig_def]; split_ifs <;> omega

/-- The digits of the two blocks as one number. -/
def word (c : ℕ) (ω : LabelPair n) : ℕ := 6 * dig c true ω + dig c false ω

lemma word_lt (c : ℕ) (ω : LabelPair n) : word c ω < 36 := by
  have := dig_lt c true ω
  have := dig_lt c false ω
  unfold word
  omega

private lemma digit_facts {a b c d : PauliLabel n}
    (h : (if a = 0 then if b = 0 then 0 else 1 else if b = 0 then 2 else if a = b then 3
        else if sympl a b = 0 then 4 else 5)
      = if c = 0 then if d = 0 then 0 else 1 else if d = 0 then 2 else if c = d then 3
        else if sympl c d = 0 then 4 else 5) :
    (a = 0 ↔ c = 0) ∧ (b = 0 ↔ d = 0) ∧ (a = b ↔ c = d) ∧ sympl a b = sympl c d := by
  rcases eq_or_ne a 0 with rfl | h1 <;> rcases eq_or_ne b 0 with rfl | h2 <;> rcases eq_or_ne c 0 with rfl | h3 <;>
    rcases eq_or_ne d 0 with rfl | h4
  case inr.inr.inr.inr =>
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
    refine ⟨by simp [h1, h3], by simp [h2, h4], ?_⟩
    rcases eq_or_ne a b with rfl | h5 <;> rcases eq_or_ne c d with rfl | h6
    · simp
    · rw [ite_eq_left rfl, ite_eq_right h6] at h
      split_ifs at h <;> omega
    · rw [ite_eq_left rfl, ite_eq_right h5] at h
      split_ifs at h <;> omega
    · rw [ite_eq_right h5, ite_eq_right h6] at h
      refine ⟨by simp [h5, h6], ?_⟩
      rcases zmod_two_cases (sympl a b) with h7 | h7 <;> rcases zmod_two_cases (sympl c d) with h8 | h8 <;>
        simp [h7, h8] at h ⊢
  all_goals
    simp only [*, ite_true, ite_false] at h
    first
      | (exfalso; split_ifs at h <;> omega)
      | (exfalso; omega)
      | simp [*, eq_comm (a := (0 : PauliLabel n))]

private lemma restrictTo_side (c : ℕ) (b : Bool) (p : PauliLabel n) :
    restrictTo ((fun k : Fin n => side c k) ⁻¹' {b}) p = res c b p := by
  funext k
  by_cases hk : side c k = b
  · rw [restrictTo_of_mem (A := (fun k : Fin n => side c k) ⁻¹' {b}) p hk, res_of_eq hk]
  · rw [restrictTo_of_notMem (A := (fun k : Fin n => side c k) ⁻¹' {b}) p hk, res_of_ne hk]

/-- Pairs with the same digits are related by transvections along labels supported on the blocks. -/
theorem exists_map_of_dig_eq (hn : 2 ≤ n) {c : ℕ} {ω η : LabelPair n} (h : ∀ b, dig c b ω = dig c b η) :
    ∃ g ∈ blockGroup (fun k : Fin n => side c k), Prod.map g g ω = η := by
  have hd := fun b => digit_facts ((dig_def c b ω).symm.trans ((h b).trans (dig_def c b η)))
  obtain ⟨g, hg, hgx⟩ := exists_blockGroup_map_tuple hn (fun k : Fin n => side c k)
    (x := ![ω.1, ω.2]) (y := ![η.1, η.2]) (fun b a => by
      obtain ⟨h1, h2, h3, -⟩ := hd b
      simp only [restrictTo_side, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases zmod_two_cases (a 0) with h0 | h0 <;> rcases zmod_two_cases (a 1) with h1' | h1' <;>
        simp only [h0, h1', zero_smul, one_smul, zero_add, add_zero, add_eq_zero_iff_eq]
      · exact h2
      · exact h1
      · exact h3) (fun b i j => by
      obtain ⟨-, -, -, h4⟩ := hd b
      simp only [restrictTo_side]
      fin_cases i <;> fin_cases j
      · simp
      · exact h4
      · exact (sympl_comm _ _).trans (h4.trans (sympl_comm _ _))
      · simp)
  exact ⟨g, hg, Prod.ext (hgx 0) (hgx 1)⟩

/-- Invariance of a function on pairs under the transvections of the blocks of the cut at `c`. -/
def CutInvariant {β : Type*} (c : ℕ) (χ : LabelPair n → β) : Prop :=
  ∀ r ∈ onCut n c, ∀ ω, IsPair ω → χ (transPair r ω) = χ ω

private lemma blockGroup_le_pathGroup (hn : 2 ≤ n) {κ : Type*} (β : Fin n → κ) : blockGroup β ≤ pathGroup n := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨v, -, rfl⟩
  exact transvectionPerm_mem_pathGroup hn v

private lemma CutInvariant.map (hn : 2 ≤ n) {β : Type*} {c : ℕ} {χ : LabelPair n → β} (hχ : CutInvariant c χ)
    {g : Equiv.Perm (PauliLabel n)} (hg : g ∈ blockGroup (fun k : Fin n => side c k)) :
    ∀ ω, IsPair ω → χ (Prod.map g g ω) = χ ω := by
  have hle := blockGroup_le_pathGroup hn (fun k : Fin n => side c k)
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨v, ⟨b, hv⟩, rfl⟩ := h
    refine hχ v ⟨b, fun k hk => ?_⟩
    by_contra hne
    exact hk (hv k hne)
  | one => intro ω _; rfl
  | mul g h _ hh ihg ihh =>
    intro ω hω
    rw [← ihh ω hω, ← ihg _ (hω.map (hle hh))]
    rfl
  | inv g hg ih =>
    intro ω hω
    rw [← ih _ (hω.map (inv_mem (hle hg)))]
    simp [Prod.map]

/-- **A function of pairs that is invariant under the transvections of the two blocks depends only on the digits.** -/
theorem eq_of_word_eq (hn : 2 ≤ n) {β : Type*} {c : ℕ} {χ : LabelPair n → β} (hχ : CutInvariant c χ)
    {ω η : LabelPair n} (hω : IsPair ω) (h : word c ω = word c η) : χ ω = χ η := by
  have h1 := dig_lt c false ω
  have h2 := dig_lt c false η
  obtain ⟨g, hg, hgx⟩ := exists_map_of_dig_eq hn (c := c) (ω := ω) (η := η) fun b => by
    unfold word at h
    cases b <;> omega
  rw [← hgx, hχ.map hn hg ω hω]

private lemma dig_transPair {c : ℕ} {r : PauliLabel n} (hr : r ∈ onCut n c) (b : Bool) (ω : LabelPair n) :
    dig c b (transPair r ω) = dig c b ω := by
  obtain ⟨b₀, hb₀⟩ := hr
  rw [dig_def, dig_def]
  by_cases hb : b = b₀
  · subst hb
    have hr0 : ∀ k : Fin n, side c k ≠ b → r k = 0 := fun k hk => by
      by_contra h; exact hk (hb₀ k h)
    have h1 : ∀ p : PauliLabel n, res c b (transvection r p) = transvection r (res c b p) := by
      intro p
      have hs : sympl (res c b p) r = sympl p r := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : side c k = b
        · rw [res_of_eq hk]
        · simp [hr0 k hk]
      funext k
      by_cases hk : side c k = b
      · simp only [res_of_eq hk, transvection, Pi.add_apply, hs]
      · simp [res_of_ne hk, transvection, hr0 k hk]
    have hi : Function.Injective (transvection r) := (transvectionPerm r).injective
    have h0 : ∀ p, transvection r p = 0 ↔ p = 0 := fun p => by
      rw [← hi.eq_iff (a := p), transvection_zero]
    simp only [transPair, h1, h0, hi.eq_iff, sympl_transvection]
  · have h1 : ∀ p : PauliLabel n, res c b (transvection r p) = res c b p := by
      intro p
      funext k
      by_cases hk : side c k = b
      · have : r k = 0 := by
          by_contra h; exact hb (hk.symm.trans (hb₀ k h))
        simp [res_of_eq hk, transvection, this]
      · rw [res_of_ne hk, res_of_ne hk]
    simp only [transPair, h1]

/-- The digits are invariant under the transvections of the blocks. -/
lemma word_transPair {c : ℕ} {r : PauliLabel n} (hr : r ∈ onCut n c) (ω : LabelPair n) :
    word c (transPair r ω) = word c ω := by
  simp only [word, dig_transPair hr]

private lemma onCut_of_res_eq_zero {c : ℕ} {b : Bool} {p : PauliLabel n} (h : res c b p = 0) : p ∈ onCut n c := by
  refine ⟨!b, fun k hk => ?_⟩
  by_contra hne
  have hs : side c k = b := by
    revert hne
    cases side c k <;> cases b <;> simp
  exact hk (by rw [← res_of_eq hs p, h]; rfl)

/-- If a digit of the pair is at most `2`, one of the labels vanishes on a block, so it is supported on the other one. -/
lemma onCut_of_dig {c : ℕ} {ω : LabelPair n} (h : dig c true ω ≤ 2 ∨ dig c false ω ≤ 2) :
    ω.1 ∈ onCut n c ∨ ω.2 ∈ onCut n c := by
  have key : ∀ b, dig c b ω ≤ 2 → ω.1 ∈ onCut n c ∨ ω.2 ∈ onCut n c := by
    intro b hb
    by_cases h1 : res c b ω.1 = 0
    · exact Or.inl (onCut_of_res_eq_zero h1)
    by_cases h2 : res c b ω.2 = 0
    · exact Or.inr (onCut_of_res_eq_zero h2)
    exfalso
    rw [dig_def, ite_eq_right h1, ite_eq_right h2] at hb
    split_ifs at hb <;> omega
  exact h.elim (key true) (key false)

end PathGap.Qubit.FourSite

end
