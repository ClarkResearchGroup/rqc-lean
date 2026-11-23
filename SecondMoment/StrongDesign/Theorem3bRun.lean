import StrongDesign.Theorem3a

/-!
# Conflict-indexed coins (Lemma I) and Lemma 3

Note `StrongDesign/note/depth_proofs.md`, Sections 2 and 4.

The conflict-indexed run `runC B (V, c) ξ` runs the gate list `B` from the set `V`; its state carries the number `c`
of coins used so far, and the `c`-th conflict uses the coin `ξ c`. Gates that are not conflicts use no coin.

## Main results (namespace `StrongDesign.Thm3b`)

* `ex_eq_sum_runC` (Lemma I): `ex q B V F = ∑ ω : Fin N → Bool, wt q ω * F (runC B (V, 0) (extC ω)).1` for every
  `N ≥ |B|`: the gate-indexed expectation equals the expectation over conflict-indexed coins.
* `card_runC` ((2.1)): `|V_t| = |V| + Sum(c, c_t)` with `Sum(a, b) = ∑_{a ≤ i < b} (±1)`.
* `matching_le_conflicts` (Lemma 3): `|Mt| ≤ 2 · #conflicts` for a set `Mt` of pairwise disjoint gates of `B` that are
  conflicts at the starting set.
* `runC_append`, `runC_of_absorbed`, `le_runC_snd`, `runC_inv` (an invariant preserved by every conflict is preserved by
  the run).
-/

open Finset StrongDesign.Coins

noncomputable section

namespace StrongDesign.Thm3b

variable {n : ℕ}

/-- Conflict-indexed run: the state is (current set, number of coins used); the `c`-th conflict uses `ξ c`. -/
def runC : List (Edge n) → Finset (Fin n) × ℕ → (ℕ → Bool) → Finset (Fin n) × ℕ
  | [], s, _ => s
  | e :: B, s, ξ => if IsConflict s.1 e then runC B (step s.1 e (ξ s.2), s.2 + 1) ξ else runC B s ξ

@[simp] theorem runC_nil (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) : runC [] s ξ = s := rfl

theorem runC_cons (e : Edge n) (B : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) :
    runC (e :: B) s ξ =
      if IsConflict s.1 e then runC B (step s.1 e (ξ s.2), s.2 + 1) ξ else runC B s ξ := rfl

theorem runC_append (B B' : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) :
    runC (B ++ B') s ξ = runC B' (runC B s ξ) ξ := by
  induction B generalizing s with
  | nil => rfl
  | cons e B ih =>
    rw [List.cons_append, runC_cons, runC_cons]
    split_ifs <;> exact ih _

/-- Shifting the coin counter: a run that starts with `c` coins used reads the coins `ξ (· + c)`. -/
theorem runC_shift (B : List (Edge n)) (V : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool) :
    runC B (V, c) ξ = ((runC B (V, 0) fun i => ξ (i + c)).1, (runC B (V, 0) fun i => ξ (i + c)).2 + c) := by
  induction B generalizing V c ξ with
  | nil => simp
  | cons e B ih =>
    rw [runC_cons, runC_cons]
    split_ifs with h
    · rw [ih, ih _ (0 + 1)]
      simp only [zero_add]
      have hξ : (fun i => ξ (i + (c + 1))) = fun i => ξ (i + 1 + c) := by
        funext i; congr 1; omega
      rw [hξ]
      exact Prod.ext rfl (by simp only; omega)
    · rw [ih V c ξ]

theorem le_runC_snd (B : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) : s.2 ≤ (runC B s ξ).2 := by
  induction B generalizing s with
  | nil => exact le_refl _
  | cons e B ih =>
    rw [runC_cons]
    split_ifs
    · exact le_trans (Nat.le_succ _) (ih (step s.1 e (ξ s.2), s.2 + 1))
    · exact ih _

theorem runC_of_absorbed (B : List (Edge n)) {s : Finset (Fin n) × ℕ} (hs : Absorbed s.1) (ξ : ℕ → Bool) :
    runC B s ξ = s := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    simp only [runC_cons, not_isConflict_of_absorbed hs e, ↓reduceIte, ih]

/-- An invariant that holds initially and is preserved by every conflict holds at the end of the run. -/
theorem runC_inv (P : Finset (Fin n) × ℕ → Prop) (ξ : ℕ → Bool)
    (hP : ∀ s e, P s → IsConflict s.1 e → P (step s.1 e (ξ s.2), s.2 + 1)) (B : List (Edge n))
    (s : Finset (Fin n) × ℕ) (hs : P s) : P (runC B s ξ) := by
  induction B generalizing s with
  | nil => exact hs
  | cons e B ih =>
    rw [runC_cons]
    split_ifs with h
    · exact ih _ (hP s e hs h)
    · exact ih _ hs

/-! ## Lemma I -/

theorem sum_wt_eq_one (q : ℕ) (N : ℕ) : ∑ ω : Fin N → Bool, wt q ω = 1 := by
  have h := sum_wt_cyl q (∅ : Finset (Fin N))
  have hc : cyl (∅ : Finset (Fin N)) = Finset.univ := by
    ext ω; simp [mem_cyl]
  rw [hc] at h
  simpa using h

/-- Lemma I: the expectation over gate-indexed coins equals the expectation over conflict-indexed coins. -/
theorem ex_eq_sum_runC (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (N : ℕ)
    (hN : B.length ≤ N) :
    ex q B V F = ∑ ω : Fin N → Bool, wt q ω * F (runC B (V, 0) (extC ω)).1 := by
  induction B generalizing V N with
  | nil =>
    simp only [ex_nil, runC_nil]
    rw [← Finset.sum_mul, sum_wt_eq_one, one_mul]
  | cons e B ih =>
    by_cases hc : IsConflict V e
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
      have hN' : B.length ≤ N' := by simp at hN; omega
      rw [ex_cons, ih _ N' hN', ih _ N' hN']
      have hrun : ∀ ω : Fin (N' + 1) → Bool, runC (e :: B) (V, 0) (extC ω) =
          runC B (step V e (extC ω 0), 1) (extC ω) := by
        intro ω; simp only [runC_cons, hc, ↓reduceIte]
      simp_rw [hrun, runC_shift B _ 1]
      rw [← (Fin.consEquiv (fun _ : Fin (N' + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool]
      have key : ∀ b : Bool, ∑ ω : Fin N' → Bool,
          wt q ((Fin.consEquiv (fun _ : Fin (N' + 1) => Bool)) (b, ω)) *
            F (runC B (step V e (extC ((Fin.consEquiv (fun _ : Fin (N' + 1) => Bool)) (b, ω)) 0), 0)
              fun i => extC ((Fin.consEquiv (fun _ : Fin (N' + 1) => Bool)) (b, ω)) (i + 1)).1 =
          (if b then coefP q else 1 - coefP q) *
            ∑ ω : Fin N' → Bool, wt q ω * F (runC B (step V e b, 0) (extC ω)).1 := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hc' : (Fin.consEquiv (fun _ : Fin (N' + 1) => Bool)) (b, ω) = Fin.cons b ω := rfl
        rw [hc', wt_cons, extC_cons, extC_cons_shift]
        ring
      rw [key, key]
      simp
    · have hN' : B.length ≤ N := by simp at hN; omega
      rw [ex_cons, step_of_not_conflict hc, step_of_not_conflict hc, ih _ N hN']
      have hrun : ∀ ω : Fin N → Bool, runC (e :: B) (V, 0) (extC ω) = runC B (V, 0) (extC ω) := by
        intro ω; simp only [runC_cons, hc, ↓reduceIte]
      simp_rw [hrun]
      ring

/-! ## Sizes along the run -/

/-- The step `x_m = ±1` of the conflict walk. -/
def xv (β : Bool) : ℤ := if β then 1 else -1

/-- `Sum(a, b) = x_a + ⋯ + x_{b-1}`. -/
def csum (ξ : ℕ → Bool) (a b : ℕ) : ℤ := ∑ i ∈ Ico a b, xv (ξ i)

theorem csum_self (ξ : ℕ → Bool) (a : ℕ) : csum ξ a a = 0 := by simp [csum]

theorem csum_add (ξ : ℕ → Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    csum ξ a b + csum ξ b c = csum ξ a c := by
  unfold csum; exact Finset.sum_Ico_consecutive _ hab hbc

theorem card_step_conflict {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) (β : Bool) :
    ((step V e β).card : ℤ) = V.card + xv β := by
  cases β
  · have := card_step_false h
    have hx : xv false = -1 := rfl
    rw [hx]; omega
  · have := card_step_true h
    have hx : xv true = 1 := rfl
    rw [hx]; omega

/-- (2.1): the size changes by the sum of the coins used. -/
theorem card_runC (B : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) :
    ((runC B s ξ).1.card : ℤ) = s.1.card + csum ξ s.2 (runC B s ξ).2 := by
  induction B generalizing s with
  | nil => simp [csum_self]
  | cons e B ih =>
    rw [runC_cons]
    split_ifs with h
    · rw [ih]
      have h1 := card_step_conflict h (ξ s.2)
      have h2 := le_runC_snd B (step s.1 e (ξ s.2), s.2 + 1) ξ
      have h3 : csum ξ s.2 (s.2 + 1) = xv (ξ s.2) := by simp [csum]
      have h4 := csum_add ξ (Nat.le_succ s.2) h2
      simp only at h2 h4 ⊢
      rw [h1, ← h4, h3]; ring
    · exact ih s

/-! ## Lemma 3 -/

theorem isConflict_step_iff {V : Finset (Fin n)} {e g : Edge n} (β : Bool)
    (hd : Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))) :
    IsConflict (step V e β) g ↔ IsConflict V g := by
  have hx : ∀ x ∈ ({g.1.1, g.1.2} : Finset (Fin n)), x ≠ e.1.1 ∧ x ≠ e.1.2 := by
    intro x hx
    constructor
    · rintro rfl; exact Finset.disjoint_left.1 hd hx (by simp)
    · rintro rfl; exact Finset.disjoint_left.1 hd hx (by simp)
  have h1 := mem_step_iff (V := V) (e := e) β (Or.inr (hx g.1.1 (by simp)))
  have h2 := mem_step_iff (V := V) (e := e) β (Or.inr (hx g.1.2 (by simp)))
  unfold IsConflict
  rw [h1, h2]

/-- In a family of pairwise disjoint gates, at most one gate contains a given site. -/
theorem card_filter_mem_le_one {M : Finset (Edge n)}
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) (x : Fin n) :
    (M.filter fun g => x ∈ ({g.1.1, g.1.2} : Finset (Fin n))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  exact Finset.disjoint_left.1 (hdisj a ha.1 b hb.1 hab) ha.2 hb.2

/-- Lemma 3: if the gates of `M` are pairwise disjoint, occur in `B` and are conflicts at `A`, then every run of `B`
from `A` has at least `|M|/2` conflicts. -/
theorem matching_le_conflicts (B : List (Edge n)) (A : Finset (Fin n)) (c : ℕ) (ξ : ℕ → Bool)
    (M : Finset (Edge n)) (hmem : ∀ e ∈ M, e ∈ B) (hconf : ∀ e ∈ M, IsConflict A e)
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) :
    M.card + 2 * c ≤ 2 * (runC B (A, c) ξ).2 := by
  induction B generalizing A c M with
  | nil =>
    have : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by simpa using hmem e he
    subst this; simp
  | cons e B ih =>
    rw [runC_cons]
    split_ifs with h
    · simp only
      set M' := M.filter fun g =>
        Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n)) with hM'
      have hne : ∀ g ∈ M', g ≠ e := by
        intro g hg hge
        rw [hM', Finset.mem_filter, hge] at hg
        exact Finset.disjoint_left.1 hg.2 (by simp : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n))) (by simp)
      have hih := ih (step A e (ξ c)) (c + 1) M'
        (fun g hg => by
          have := hmem g (Finset.mem_filter.1 hg).1
          rcases List.mem_cons.1 this with h' | h'
          · exact absurd h' (hne g hg)
          · exact h')
        (fun g hg => (isConflict_step_iff (ξ c) (Finset.mem_filter.1 hg).2).2
          (hconf g (Finset.mem_filter.1 hg).1))
        (fun g hg g' hg' hgg' => hdisj g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1 hgg')
      have hsplit : M'.card + (M.filter fun g =>
          ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))).card = M.card :=
        Finset.card_filter_add_card_filter_not _
      have hrest : (M.filter fun g =>
          ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))).card ≤ 2 := by
        have hsub : (M.filter fun g =>
            ¬ Disjoint ({g.1.1, g.1.2} : Finset (Fin n)) ({e.1.1, e.1.2} : Finset (Fin n))) ⊆
            (M.filter fun g => e.1.1 ∈ ({g.1.1, g.1.2} : Finset (Fin n))) ∪
              (M.filter fun g => e.1.2 ∈ ({g.1.1, g.1.2} : Finset (Fin n))) := by
          intro g hg
          rw [Finset.mem_filter] at hg
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rw [Finset.not_disjoint_iff] at hg
          obtain ⟨x, hx1, hx2⟩ := hg.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl
          · exact Or.inl ⟨hg.1, hx1⟩
          · exact Or.inr ⟨hg.1, hx1⟩
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ 1 + 1 := add_le_add (card_filter_mem_le_one hdisj _) (card_filter_mem_le_one hdisj _)
      omega
    · have he : e ∉ M := fun he => h (hconf e he)
      exact ih A c M (fun g hg => by
          rcases List.mem_cons.1 (hmem g hg) with h' | h'
          · exact absurd (h' ▸ hg) he
          · exact h')
        hconf hdisj

end StrongDesign.Thm3b
