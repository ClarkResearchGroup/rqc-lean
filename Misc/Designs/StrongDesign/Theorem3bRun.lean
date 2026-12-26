import Designs.TwoCopies.VoterReduction.Coins
import Misc.Designs.StrongDesign.Theorem3a
import Misc.Designs.StrongDesign.Coins

/-!
# Conflict-indexed coins (Lemma I)

Note `Designs/TwoCopies/note/depth_proofs.md`, Sections 2 and 4.

The conflict-indexed run `runC B (V, c) ξ` runs the gate list `B` from the set `V`; its state carries the number `c`
of coins used so far, and the `c`-th conflict uses the coin `ξ c`. Gates that are not conflicts use no coin.

## Main results (namespace `StrongDesign.Thm3b`)

* `ex_eq_sum_runC` (Lemma I): `ex q B V F = ∑ ω : Fin N → Bool, wt q ω * F (runC B (V, 0) (extC ω)).1` for every
  `N ≥ |B|`: the gate-indexed expectation equals the expectation over conflict-indexed coins.
* `card_runC` ((2.1)): `|V_t| = |V| + Sum(c, c_t)` with `Sum(a, b) = ∑_{a ≤ i < b} (±1)`.
* `runC_shift`: a run that starts with `c` coins used reads the coins `ξ (· + c)`.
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

theorem runC_append (B B' : List (Edge n)) (s : Finset (Fin n) × ℕ) (ξ : ℕ → Bool) :
    runC (B ++ B') s ξ = runC B' (runC B s ξ) ξ := by
  induction B generalizing s with
  | nil => rfl
  | cons e B ih =>
    rw [List.cons_append, runC_cons, runC_cons]
    split_ifs <;> exact ih _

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

end StrongDesign.Thm3b
