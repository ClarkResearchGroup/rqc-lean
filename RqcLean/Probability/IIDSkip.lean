import RqcLean.Probability.IIDWord

/-!
# Optional skipping by classes

Several independent i.i.d. sequences, one per class `i : ι` (letters in `β i`, law `σ i`), are read in the
order given by a fixed class pattern `c : Fin L → ι`: at time `t` the next unread letter of class `c t` is read
(the real-time word, `rtWord`). For each class `i` a block of `ℓ i` consecutive letters of its sequence is
selected, starting right after the letters of class `i` read before a stopping time `τ i` of the real-time word.
Then the blocks are independent and each is i.i.d. with the law of its class, whatever the stopping times.

Class words are `γ : ∀ i, Fin (N i) → β i` with `classCount c i + ℓ i ≤ N i`, so a block always fits.

* `clockAt c i T`: the number of class-`i` positions `s < T` of `c`; `clockAt_succ`, `classCount_succ`.
* `ReadAgree c T γ γ'`: `γ` and `γ'` agree at every letter read before time `T`; `IsStopRule c τ`: `τ γ` is
  determined by the letters read before time `τ γ`.
* `skipBlock c hN i T v`: the `ℓ i` letters of `v` starting at position `clockAt c i T`.
* `sum_prod_skipBlock_of_isStopRule` and `sum_prod_skipBlock` (the same with the stopping property stated for
  the real-time word `rtWord`): for stopping rules `τ i`,
  `∑ γ, (∏ i, ∏ t, σ i (γ i t)) * ∏ i, h i (skipBlock c hN i (τ i γ) (γ i)) = ∏ i, wordEx (σ i) (ℓ i) (h i)`.
* Tools: `shiftIn` (put a letter in front, drop the last one), `blockAt`, `wordEx_shiftIn`, `wordEx_blockAt`,
  `insLetter`, `sum_insLetter` (peel the first letter of one class).
-/

open Finset

noncomputable section

namespace Rqc

/-! ## Shifting a word and reading a block -/

section Shift

variable {α : Type*}

/-- The word `v` shifted right by one place with `x` in front; the last letter of `v` is dropped. -/
def shiftIn {n : ℕ} (x : α) (v : Fin n → α) : Fin n → α :=
  fun k => if (k : ℕ) = 0 then x else v ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

/-- The block of `ℓ` consecutive letters of `v` starting at position `m`. -/
def blockAt {n ℓ : ℕ} (v : Fin n → α) (m : ℕ) (h : m + ℓ ≤ n) : Fin ℓ → α :=
  fun r => v ⟨m + r, by have := r.2; omega⟩

theorem blockAt_congr {n ℓ : ℕ} (v : Fin n → α) {m m' : ℕ} {h : m + ℓ ≤ n} (hm : m = m')
    (h' : m' + ℓ ≤ n) : blockAt v m h = blockAt v m' h' := by
  subst hm
  rfl

theorem blockAt_shiftIn_succ {n ℓ : ℕ} (x : α) (v : Fin n → α) (m : ℕ) (h : m + 1 + ℓ ≤ n)
    (h' : m + ℓ ≤ n) : blockAt (shiftIn x v) (m + 1) h = blockAt v m h' := by
  funext r
  show (if m + 1 + (r : ℕ) = 0 then x else v ⟨m + 1 + (r : ℕ) - 1, _⟩) = v ⟨m + (r : ℕ), _⟩
  rw [ite_eq_right (by omega)]
  exact congrArg v (Fin.ext (by show m + 1 + (r : ℕ) - 1 = m + (r : ℕ); omega))

theorem blockAt_shiftIn_zero {n ℓ : ℕ} (x : α) (v : Fin n → α) (h : 0 + ℓ ≤ n) :
    blockAt (shiftIn x v) 0 h = shiftIn x (blockAt v 0 h) := by
  funext r
  show (if 0 + (r : ℕ) = 0 then x else v ⟨0 + (r : ℕ) - 1, _⟩) =
    if (r : ℕ) = 0 then x else v ⟨0 + ((r : ℕ) - 1), _⟩
  by_cases hr : (r : ℕ) = 0
  · rw [ite_eq_left (by omega), ite_eq_left hr]
  · rw [ite_eq_right (by omega), ite_eq_right hr]
    exact congrArg v (Fin.ext (by show 0 + (r : ℕ) - 1 = 0 + ((r : ℕ) - 1); omega))

variable [Fintype α] {π : α → ℝ}

/-- **Shift.** Putting an independent letter in front of an i.i.d. word (and dropping its last letter) gives an
i.i.d. word. -/
theorem wordEx_shiftIn (hπ1 : ∑ x, π x = 1) (n : ℕ) (F : (Fin n → α) → ℝ) :
    wordEx π n F = ∑ x, π x * wordEx π n (fun u => F (shiftIn x u)) := by
  rcases n with _ | m
  · have hs : ∀ (x : α) (u : Fin 0 → α), shiftIn x u = u := fun _ _ => Subsingleton.elim _ _
    simp only [hs]
    rw [← sum_mul, hπ1, one_mul]
  · rw [wordEx_succ]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [wordEx_append π m 1]
    congr 1
    funext ω
    have hs : ∀ ω' : Fin 1 → α, shiftIn x (Fin.append ω ω') = Fin.cons x ω := by
      intro ω'
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [shiftIn]
      · show (if (j : ℕ) + 1 = 0 then x else Fin.append ω ω' ⟨(j : ℕ) + 1 - 1, _⟩) =
          (Fin.cons x ω : Fin (m + 1) → α) j.succ
        rw [ite_eq_right (by omega), Fin.cons_succ]
        exact (congrArg (Fin.append ω ω') (Fin.ext (by show (j : ℕ) + 1 - 1 = j; omega))).trans
          (Fin.append_left ω ω' j)
    simp only [hs]
    exact (wordEx_const hπ1 1 _).symm

/-- A block of `ℓ` consecutive letters of an i.i.d. word is an i.i.d. word of length `ℓ`. -/
theorem wordEx_blockAt (hπ1 : ∑ x, π x = 1) {n ℓ : ℕ} (m : ℕ) (h : m + ℓ ≤ n) (g : (Fin ℓ → α) → ℝ) :
    wordEx π n (fun v => g (blockAt v m h)) = wordEx π ℓ g :=
  wordEx_comp_injective hπ1 (e := fun j : Fin ℓ => (⟨m + j, by have := j.2; omega⟩ : Fin n))
    (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)) g

end Shift

/-! ## Classes -/

section Classes

variable {ι : Type*} [DecidableEq ι] {β : ι → Type*} {N : ι → ℕ}

/-- Number of class-`i` positions `s < T` of the pattern `c` (the clock of class `i` at time `T`). -/
def clockAt {L : ℕ} (c : Fin L → ι) (i : ι) (T : ℕ) : ℕ := #{s : Fin L | (s : ℕ) < T ∧ c s = i}

theorem clockAt_zero {L : ℕ} (c : Fin L → ι) (i : ι) : clockAt c i 0 = 0 := by
  simp [clockAt]

theorem clockAt_of_zero (c : Fin 0 → ι) (i : ι) (T : ℕ) : clockAt c i T = 0 := by
  simp [clockAt]

theorem clockAt_succ {L : ℕ} (c : Fin (L + 1) → ι) (i : ι) (T : ℕ) :
    clockAt c i (T + 1) = (if c 0 = i then 1 else 0) + clockAt (Fin.tail c) i T := by
  unfold clockAt
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  congr 1
  · simp
  · exact sum_congr rfl fun s _ => if_congr (by simp [Fin.tail]) rfl rfl

theorem clockAt_le_classCount {L : ℕ} (c : Fin L → ι) (i : ι) (T : ℕ) : clockAt c i T ≤ classCount c i :=
  card_le_card fun s hs => by
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.2

theorem classCount_eq_clockAt {L : ℕ} (c : Fin L → ι) (i : ι) : classCount c i = clockAt c i L := by
  simp [classCount, clockAt]

theorem classCount_succ {L : ℕ} (c : Fin (L + 1) → ι) (i : ι) :
    classCount c i = (if c 0 = i then 1 else 0) + classCount (Fin.tail c) i := by
  rw [classCount_eq_clockAt, classCount_eq_clockAt, clockAt_succ]

theorem ilvCount_eq_clockAt {L : ℕ} (c : Fin L → ι) (i : ι) (t : Fin L) :
    ilvCount c i t = clockAt c i t := by
  simp only [ilvCount, clockAt, Fin.lt_def]

/-- `γ` and `γ'` agree at every letter read before time `T` (the letter of class `c t` read at time `t` is the
one at position `clockAt c (c t) t`). -/
def ReadAgree {L : ℕ} (c : Fin L → ι) (T : ℕ) (γ γ' : ∀ i, Fin (N i) → β i) : Prop :=
  ∀ (i : ι) (k : Fin (N i)), (∃ t : Fin L, (t : ℕ) < T ∧ c t = i ∧ clockAt c i t = k) → γ i k = γ' i k

/-- A stopping rule of the real-time word: `τ γ` is determined by the letters read before time `τ γ`. -/
def IsStopRule {L : ℕ} (c : Fin L → ι) (τ : (∀ i, Fin (N i) → β i) → ℕ) : Prop :=
  ∀ γ γ', ReadAgree c (τ γ) γ γ' → τ γ' = τ γ

/-- The real-time word: its `t`-th letter is the next unread letter of the class-`c t` word. -/
def rtWord {L : ℕ} (c : Fin L → ι) (hN : ∀ i, classCount c i ≤ N i) (γ : ∀ i, Fin (N i) → β i) :
    Fin L → Σ i, β i :=
  fun t => ⟨c t, γ (c t) ⟨ilvCount c (c t) t, (ilvCount_lt_classCount c rfl).trans_le (hN (c t))⟩⟩

/-- The block of class `i` selected at time `T`: the `ℓ i` letters of `v` following the `clockAt c i T` letters
of class `i` read before time `T`. -/
def skipBlock {L : ℕ} (c : Fin L → ι) {ℓ : ι → ℕ} (hN : ∀ i, classCount c i + ℓ i ≤ N i) (i : ι) (T : ℕ)
    (v : Fin (N i) → β i) : Fin (ℓ i) → β i :=
  blockAt v (clockAt c i T) ((Nat.add_le_add_right (clockAt_le_classCount c i T) _).trans (hN i))

/-- Put the letter `x` in front of the class-`i₀` word (dropping its last letter). -/
def insLetter (i₀ : ι) (x : β i₀) (δ : ∀ i, Fin (N i) → β i) : ∀ i, Fin (N i) → β i :=
  Function.update δ i₀ (shiftIn x (δ i₀))

theorem insLetter_self (i₀ : ι) (x : β i₀) (δ : ∀ i, Fin (N i) → β i) :
    insLetter i₀ x δ i₀ = shiftIn x (δ i₀) :=
  Function.update_self _ _ _

theorem insLetter_of_ne {i₀ i : ι} (hi : i ≠ i₀) (x : β i₀) (δ : ∀ i, Fin (N i) → β i) :
    insLetter i₀ x δ i = δ i :=
  Function.update_of_ne hi _ _

/-- **Peeling one letter of class `i₀`.** Under independent i.i.d. class words, the class-`i₀` word has the law
of an independent letter `x` followed by the class-`i₀` word with its last letter dropped. -/
theorem sum_insLetter [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    (i₀ : ι) (F : (∀ i, Fin (N i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, wordW (σ i) (γ i)) * F γ =
      ∑ x, σ i₀ x * ∑ δ : (∀ i, Fin (N i) → β i), (∏ i, wordW (σ i) (δ i)) * F (insLetter i₀ x δ) := by
  set E := (Equiv.piSplitAt i₀ (fun i => Fin (N i) → β i)).symm
  have hE0 : ∀ v ρ, E (v, ρ) i₀ = v := fun v ρ => by simp [E]
  have hE1 : ∀ v ρ (j : {j // j ≠ i₀}), E (v, ρ) j = ρ j := fun v ρ j => by simp [E, j.2]
  have hW : ∀ v ρ, ∏ i, wordW (σ i) (E (v, ρ) i) =
      wordW (σ i₀) v * ∏ j : {j // j ≠ i₀}, wordW (σ j) (ρ j) := by
    intro v ρ
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, hE0]
    simp only [hE1]
  have hI : ∀ x v ρ, insLetter i₀ x (E (v, ρ)) = E (shiftIn x v, ρ) := by
    intro x v ρ
    funext j
    by_cases hj : j = i₀
    · subst hj
      rw [insLetter_self, hE0, hE0]
    · rw [insLetter_of_ne hj]
      exact (hE1 v ρ ⟨j, hj⟩).trans (hE1 _ ρ ⟨j, hj⟩).symm
  have hsplit : ∀ G : (∀ i, Fin (N i) → β i) → ℝ, ∑ γ, (∏ i, wordW (σ i) (γ i)) * G γ =
      wordEx (σ i₀) (N i₀)
        (fun v => ∑ ρ, (∏ j : {j // j ≠ i₀}, wordW (σ j) (ρ j)) * G (E (v, ρ))) := by
    intro G
    rw [← E.sum_comp, Fintype.sum_prod_type]
    unfold wordEx
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    rw [hW]
    ring
  rw [hsplit, wordEx_shiftIn (hσ i₀)]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [hsplit]
  simp only [hI]

/-- **Optional skipping by classes**, with the stopping property stated through `ReadAgree`. -/
theorem sum_prod_skipBlock_of_isStopRule [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ)
    (hσ : ∀ i, ∑ x, σ i x = 1) (ℓ : ι → ℕ) (L : ℕ) (c : Fin L → ι) (hN : ∀ i, classCount c i + ℓ i ≤ N i)
    (τ : ι → (∀ i, Fin (N i) → β i) → ℕ) (hτ : ∀ i, IsStopRule c (τ i))
    (h : ∀ i, (Fin (ℓ i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, wordW (σ i) (γ i)) * ∏ i, h i (skipBlock c hN i (τ i γ) (γ i)) =
      ∏ i, wordEx (σ i) (ℓ i) (h i) := by
  classical
  induction L generalizing τ h with
  | zero =>
    have h0 : ∀ i, 0 + ℓ i ≤ N i := fun i => (Nat.add_le_add_right (Nat.zero_le _) _).trans (hN i)
    have hb : ∀ i (γ : ∀ i, Fin (N i) → β i), skipBlock c hN i (τ i γ) (γ i) = blockAt (γ i) 0 (h0 i) :=
      fun i γ => blockAt_congr _ (clockAt_of_zero c i _) _
    calc _ = ∑ γ : (∀ i, Fin (N i) → β i), ∏ i, (wordW (σ i) (γ i) * h i (blockAt (γ i) 0 (h0 i))) := by
          refine sum_congr rfl fun γ _ => ?_
          rw [prod_mul_distrib]
          simp only [hb]
      _ = ∏ i, ∑ v : Fin (N i) → β i, wordW (σ i) v * h i (blockAt v 0 (h0 i)) :=
          (Fintype.prod_sum fun i v => wordW (σ i) v * h i (blockAt v 0 (h0 i))).symm
      _ = _ := prod_congr rfl fun i _ => wordEx_blockAt (hσ i) 0 (h0 i) (h i)
  | succ L ih =>
    have hN' : ∀ i, classCount (Fin.tail c) i + ℓ i ≤ N i := fun i => by
      have := hN i
      rw [classCount_succ] at this
      omega
    -- a rule that can stop at time `0` stops at time `0` for every `γ`
    have hz : ∀ i γ γ', τ i γ = 0 → τ i γ' = 0 := fun i γ γ' h0 =>
      (hτ i γ γ' fun _ _ ⟨_, ht, _⟩ => absurd ht (by omega)).trans h0
    have step : ∀ x : β (c 0), ∑ δ : (∀ i, Fin (N i) → β i), (∏ i, wordW (σ i) (δ i)) *
        ∏ i, h i (skipBlock c hN i (τ i (insLetter (c 0) x δ)) (insLetter (c 0) x δ i)) =
        wordEx (σ (c 0)) (ℓ (c 0))
            (if ∃ γ, τ (c 0) γ = 0 then (fun b => h (c 0) (shiftIn x b)) else h (c 0)) *
          ∏ j : {j // j ≠ c 0}, wordEx (σ j) (ℓ j) (h j) := by
      intro x
      obtain ⟨τ', hτ'def⟩ : ∃ τ' : ι → (∀ i, Fin (N i) → β i) → ℕ, ∀ i δ,
          τ' i δ = if ∃ γ, τ i γ = 0 then 0 else τ i (insLetter (c 0) x δ) - 1 :=
        ⟨_, fun _ _ => rfl⟩
      obtain ⟨h', hh'⟩ : ∃ h' : ∀ i, (Fin (ℓ i) → β i) → ℝ, h' = Function.update h (c 0)
          (if ∃ γ, τ (c 0) γ = 0 then (fun b => h (c 0) (shiftIn x b)) else h (c 0)) := ⟨_, rfl⟩
      -- the shifted rules are stopping rules of the tail pattern
      have hτ' : ∀ i, IsStopRule (Fin.tail c) (τ' i) := by
        intro i δ δ' hag
        by_cases hzi : ∃ γ, τ i γ = 0
        · rw [hτ'def, hτ'def, ite_eq_left hzi, ite_eq_left hzi]
        · rw [hτ'def, hτ'def, ite_eq_right hzi, ite_eq_right hzi]
          rw [hτ'def, ite_eq_right hzi] at hag
          congr 1
          refine hτ i _ _ ?_
          intro j k hex
          obtain ⟨t, ht, hct, hk⟩ := hex
          revert ht hct hk
          refine Fin.cases (fun ht hct hk => ?_) (fun s ht hct hk => ?_) t
          · subst hct
            have hk0 : (k : ℕ) = 0 := by rw [← hk, Fin.val_zero, clockAt_zero]
            rw [insLetter_self, insLetter_self]
            unfold shiftIn
            rw [ite_eq_left hk0, ite_eq_left hk0]
          · rw [Fin.val_succ, clockAt_succ] at hk
            rw [Fin.val_succ] at ht
            have hs : (s : ℕ) < τ i (insLetter (c 0) x δ) - 1 := by omega
            by_cases hj : j = c 0
            · subst hj
              rw [ite_eq_left rfl] at hk
              rw [insLetter_self, insLetter_self]
              unfold shiftIn
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              exact hag (c 0) _ ⟨s, hs, hct, by show _ = (k : ℕ) - 1; omega⟩
            · rw [ite_eq_right (Ne.symm hj), zero_add] at hk
              rw [insLetter_of_ne hj, insLetter_of_ne hj]
              exact hag j k ⟨s, hs, hct, hk⟩
      -- the blocks of the original system are the blocks of the shifted one
      have hkey : ∀ δ i, h i (skipBlock c hN i (τ i (insLetter (c 0) x δ)) (insLetter (c 0) x δ i)) =
          h' i (skipBlock (Fin.tail c) hN' i (τ' i δ) (δ i)) := by
        intro δ i
        by_cases hzi : ∃ γ, τ i γ = 0
        · have hτ0 : τ i (insLetter (c 0) x δ) = 0 := by
            obtain ⟨γ, hγ⟩ := hzi
            exact hz i γ _ hγ
          have hτ'0 : τ' i δ = 0 := by rw [hτ'def, ite_eq_left hzi]
          have hb0 : 0 + ℓ i ≤ N i := (Nat.add_le_add_right (Nat.zero_le _) _).trans (hN i)
          have e2 : skipBlock (Fin.tail c) hN' i (τ' i δ) (δ i) = blockAt (δ i) 0 hb0 :=
            blockAt_congr _ (by rw [hτ'0, clockAt_zero]) _
          rw [e2]
          by_cases hi : i = c 0
          · subst hi
            have e1 : skipBlock c hN (c 0) (τ (c 0) (insLetter (c 0) x δ)) (insLetter (c 0) x δ (c 0)) =
                blockAt (shiftIn x (δ (c 0))) 0 hb0 := by
              rw [insLetter_self]
              exact blockAt_congr _ (by rw [hτ0, clockAt_zero]) _
            rw [e1, blockAt_shiftIn_zero, hh', Function.update_self, ite_eq_left hzi]
          · rw [hh', Function.update_of_ne hi, insLetter_of_ne hi]
            exact congrArg (h i) (blockAt_congr _ (by rw [hτ0, clockAt_zero]) _)
        · have hpos : τ i (insLetter (c 0) x δ) ≠ 0 := fun h0 => hzi ⟨_, h0⟩
          have hτ'v : τ' i δ = τ i (insLetter (c 0) x δ) - 1 := by rw [hτ'def, ite_eq_right hzi]
          have hcl : clockAt c i (τ i (insLetter (c 0) x δ)) =
              (if c 0 = i then 1 else 0) + clockAt (Fin.tail c) i (τ' i δ) := by
            obtain ⟨T, hT⟩ : ∃ T, τ i (insLetter (c 0) x δ) = T + 1 := ⟨τ i (insLetter (c 0) x δ) - 1, by omega⟩
            rw [hτ'v, hT, clockAt_succ, Nat.add_sub_cancel]
          by_cases hi : i = c 0
          · subst hi
            have hb : clockAt (Fin.tail c) (c 0) (τ' (c 0) δ) + 1 + ℓ (c 0) ≤ N (c 0) := by
              have h1 := clockAt_le_classCount (Fin.tail c) (c 0) (τ' (c 0) δ)
              have h2 := hN (c 0)
              rw [classCount_succ, ite_eq_left rfl] at h2
              omega
            rw [hh', Function.update_self, ite_eq_right hzi]
            unfold skipBlock
            rw [insLetter_self]
            refine congrArg (h (c 0)) ((blockAt_congr _ ?_ hb).trans (blockAt_shiftIn_succ x _ _ hb _))
            rw [hcl, ite_eq_left rfl]
            omega
          · rw [hh', Function.update_of_ne hi, insLetter_of_ne hi]
            exact congrArg (h i) (blockAt_congr _ (by rw [hcl, ite_eq_right (Ne.symm hi), zero_add]) _)
      calc _ = ∑ δ : (∀ i, Fin (N i) → β i), (∏ i, wordW (σ i) (δ i)) *
              ∏ i, h' i (skipBlock (Fin.tail c) hN' i (τ' i δ) (δ i)) :=
            sum_congr rfl fun δ _ => congrArg _ (prod_congr rfl fun i _ => hkey δ i)
        _ = ∏ i, wordEx (σ i) (ℓ i) (h' i) := ih (c := Fin.tail c) (hN := hN') (τ := τ') (hτ := hτ') (h := h')
        _ = _ := by
            rw [Fintype.prod_eq_mul_prod_subtype_ne _ (c 0), hh']
            congr 1
            · exact congrArg _ (Function.update_self _ _ _)
            · exact prod_congr rfl fun j _ => congrArg _ (Function.update_of_ne j.2 _ _)
    rw [sum_insLetter σ hσ (c 0)]
    simp only [step]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (c 0)]
    by_cases hz0 : ∃ γ, τ (c 0) γ = 0
    · simp only [hz0, ↓reduceIte]
      simp_rw [← mul_assoc]
      rw [← sum_mul, ← wordEx_shiftIn (hσ (c 0)) (ℓ (c 0)) (h (c 0))]
    · simp only [hz0, ↓reduceIte]
      rw [← sum_mul, hσ, one_mul]

/-- **Optional skipping by classes.** Independent i.i.d. class words `γ i` (law `σ i`) are read in the order
of the pattern `c` (the real-time word `rtWord`). For each class `i`, `τ i` is a stopping rule of the real-time
word, and the block of class `i` is the `ℓ i` letters of `γ i` following those read before time `τ i γ`. Then
the blocks are independent, the block of class `i` i.i.d. with law `σ i`. -/
theorem sum_prod_skipBlock [Fintype ι] [∀ i, Fintype (β i)] (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    {L : ℕ} (c : Fin L → ι) (ℓ : ι → ℕ) (hN : ∀ i, classCount c i + ℓ i ≤ N i)
    (τ : ι → (∀ i, Fin (N i) → β i) → ℕ)
    (hτ : ∀ i γ γ', (∀ t : Fin L, (t : ℕ) < τ i γ →
      rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ t =
        rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ' t) → τ i γ' = τ i γ)
    (h : ∀ i, (Fin (ℓ i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) * ∏ i, h i (skipBlock c hN i (τ i γ) (γ i)) =
      ∏ i, wordEx (σ i) (ℓ i) (h i) := by
  refine sum_prod_skipBlock_of_isStopRule σ hσ ℓ L c hN τ
    (fun i γ γ' hag => hτ i γ γ' fun t ht => ?_) h
  refine congrArg (Sigma.mk (c t)) (hag (c t) _ ⟨t, ht, rfl, ?_⟩)
  exact (ilvCount_eq_clockAt c (c t) t).symm

end Classes

end Rqc
