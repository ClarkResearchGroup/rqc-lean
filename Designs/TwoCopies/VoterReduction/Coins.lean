import Designs.Model.TwoQueries.WindowStatement

/-!
# Coin expectations for the biased voter model

Used by the core criteria and by Theorems W and V; note `Designs/TwoCopies/note/depth_proofs.md`, Section 1.

The voter model of `Designs/Model/TwoQueries/Statement.lean` is rewritten as an expectation over independent coins.

## Main definitions (namespace `StrongDesign.Coins`)

* `step V e β`: one gate on the set `V` with coin `β` (won: both endpoints join; lost: both leave; no conflict:
  unchanged).
* `ex q B V F`: expectation of `F` of the final set when the gate list `B` is run from `V`, defined recursively.
* `run B V ω`: the same process pathwise, with coins `ω : ℕ → Bool`; `pathAt B V ω t` is the set
  after `t` gates.

## Main results

* `ex_append` (composition), `ex_mono`, `ex_const`, `ex_add`, `ex_smul`, `ex_finset_sum`, `ex_nonneg`.
* `ex_eq_sum_kernel`: `ex q B V F = ∑ D, voterKernelL q B V D * F D`; `ex_ofFn_eq`; `alphaFrom_eq_ex`.
* `exists_conflict_of_isWindow`: a window has a conflict at every non-absorbed set.
* `StrongDesign.inactive D`: the number of sites outside `D`, set to `0` at `∅`. It is at least the indicator of the
  non-absorbed sets (`notAbs_le_inactive`) and at most `n - 1` times it (`inactive_le_notAbs`).
-/

open Finset

noncomputable section

namespace StrongDesign.Coins

variable {n : ℕ}

instance (V : Finset (Fin n)) (e : Edge n) : Decidable (IsConflict V e) := by
  unfold IsConflict; infer_instance

/-! ## One gate -/

/-- One gate with coin `β`: at a conflict both endpoints join (`β = true`) or leave (`β = false`). -/
def step (V : Finset (Fin n)) (e : Edge n) (β : Bool) : Finset (Fin n) :=
  if IsConflict V e then
    (if β then insert e.1.1 (insert e.1.2 V) else (V.erase e.1.1).erase e.1.2)
  else V

theorem step_of_not_conflict {V : Finset (Fin n)} {e : Edge n} (h : ¬ IsConflict V e) (β : Bool) :
    step V e β = V := by
  simp [step, h]

theorem step_true {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    step V e true = insert e.1.1 (insert e.1.2 V) := by
  simp [step, h]

theorem step_false {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    step V e false = (V.erase e.1.1).erase e.1.2 := by
  simp [step, h]

theorem not_isConflict_of_absorbed {V : Finset (Fin n)} (hV : Absorbed V) (e : Edge n) :
    ¬ IsConflict V e := by
  rcases hV with rfl | rfl <;> simp [IsConflict]

theorem step_of_absorbed {V : Finset (Fin n)} (hV : Absorbed V) (e : Edge n) (β : Bool) :
    step V e β = V :=
  step_of_not_conflict (not_isConflict_of_absorbed hV e) β

theorem absorbed_step {V : Finset (Fin n)} (hV : Absorbed V) (e : Edge n) (β : Bool) :
    Absorbed (step V e β) := by
  rw [step_of_absorbed hV]; exact hV

/-- A site outside the gate, or any site when the gate is not a conflict, keeps its membership. -/
theorem mem_step_iff {V : Finset (Fin n)} {e : Edge n} (β : Bool) {x : Fin n}
    (h : ¬ IsConflict V e ∨ (x ≠ e.1.1 ∧ x ≠ e.1.2)) : x ∈ step V e β ↔ x ∈ V := by
  by_cases hc : IsConflict V e
  · have hx : x ≠ e.1.1 ∧ x ≠ e.1.2 := h.resolve_left (not_not.2 hc)
    cases β
    · rw [step_false hc]; simp [Finset.mem_erase, hx.1, hx.2]
    · rw [step_true hc]; simp [hx.1, hx.2]
  · rw [step_of_not_conflict hc]

theorem coefP_nonneg (q : ℕ) : 0 ≤ coefP q := by
  unfold coefP; positivity

theorem coefP_le_one (q : ℕ) : coefP q ≤ 1 := by
  unfold coefP
  rw [div_le_one (by positivity)]; linarith

theorem one_sub_coefP_nonneg (q : ℕ) : 0 ≤ 1 - coefP q := sub_nonneg.2 (coefP_le_one q)

/-- The voter gate is the average over the coin of `step`. -/
theorem voterGate_eq (q : ℕ) (e : Edge n) (V D' : Finset (Fin n)) :
    voterGate q e V D' = coefP q * (if D' = step V e true then 1 else 0) +
      (1 - coefP q) * (if D' = step V e false then 1 else 0) := by
  by_cases hc : IsConflict V e
  · have hne : step V e true ≠ step V e false := by
      intro h
      have ha : e.1.1 ∈ step V e true := by rw [step_true hc]; simp
      rw [h, step_false hc] at ha
      simp at ha
    have hc' : (e.1.1 ∈ V ∧ e.1.2 ∉ V) ∨ (e.1.1 ∉ V ∧ e.1.2 ∈ V) := hc
    unfold voterGate
    rw [step_true hc, step_false hc]
    rw [step_true hc, step_false hc] at hne
    simp only [hc', ↓reduceIte]
    by_cases h1 : D' = insert e.1.1 (insert e.1.2 V)
    · simp [h1, hne]
    · by_cases h2 : D' = (V.erase e.1.1).erase e.1.2
      · simp [h2, Ne.symm hne]
      · simp [h1, h2]
  · have hc' : ¬ ((e.1.1 ∈ V ∧ e.1.2 ∉ V) ∨ (e.1.1 ∉ V ∧ e.1.2 ∈ V)) := hc
    unfold voterGate
    rw [step_of_not_conflict hc, step_of_not_conflict hc]
    simp only [hc', ↓reduceIte]
    by_cases h : D' = V
    · simp [h]
    · simp [h]

theorem voterGate_sum (q : ℕ) (e : Edge n) (V : Finset (Fin n)) (h : Finset (Fin n) → ℝ) :
    ∑ D', voterGate q e V D' * h D' =
      coefP q * h (step V e true) + (1 - coefP q) * h (step V e false) := by
  simp_rw [voterGate_eq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-! ## Expectation over coins of a gate list -/

/-- Expectation of `F (final set)` over independent coins, one per gate, starting at `V`. -/
def ex (q : ℕ) : List (Edge n) → Finset (Fin n) → (Finset (Fin n) → ℝ) → ℝ
  | [], V, F => F V
  | e :: B, V, F => coefP q * ex q B (step V e true) F + (1 - coefP q) * ex q B (step V e false) F

@[simp] theorem ex_nil (q : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ex q [] V F = F V := rfl

@[simp] theorem ex_cons (q : ℕ) (e : Edge n) (B : List (Edge n)) (V : Finset (Fin n))
    (F : Finset (Fin n) → ℝ) : ex q (e :: B) V F =
      coefP q * ex q B (step V e true) F + (1 - coefP q) * ex q B (step V e false) F := rfl

theorem ex_append (q : ℕ) (B B' : List (Edge n)) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ex q (B ++ B') V F = ex q B V (fun V' => ex q B' V' F) := by
  induction B generalizing V with
  | nil => rfl
  | cons e B ih => simp [ih]

theorem ex_congr (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F G : Finset (Fin n) → ℝ}
    (h : ∀ D, F D = G D) : ex q B V F = ex q B V G := by
  have : F = G := funext h
  rw [this]

theorem ex_mono (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F G : Finset (Fin n) → ℝ}
    (h : ∀ D, F D ≤ G D) : ex q B V F ≤ ex q B V G := by
  induction B generalizing V with
  | nil => exact h V
  | cons e B ih =>
    simp only [ex_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (ih _) (one_sub_coefP_nonneg q))

theorem ex_const (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (c : ℝ) :
    ex q B V (fun _ => c) = c := by
  induction B generalizing V with
  | nil => rfl
  | cons e B ih => simp only [ex_cons, ih]; ring

theorem ex_add (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (F G : Finset (Fin n) → ℝ) :
    ex q B V (fun D => F D + G D) = ex q B V F + ex q B V G := by
  induction B generalizing V with
  | nil => rfl
  | cons e B ih => simp only [ex_cons, ih]; ring

theorem ex_smul (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (c : ℝ) (F : Finset (Fin n) → ℝ) :
    ex q B V (fun D => c * F D) = c * ex q B V F := by
  induction B generalizing V with
  | nil => rfl
  | cons e B ih => simp only [ex_cons, ih]; ring

theorem ex_finset_sum (q : ℕ) {ι : Type*} (B : List (Edge n)) (V : Finset (Fin n)) (s : Finset ι)
    (F : ι → Finset (Fin n) → ℝ) : ex q B V (fun D => ∑ i ∈ s, F i D) = ∑ i ∈ s, ex q B V (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_const]
  | insert a s ha ih => simp only [sum_insert ha, ex_add, ih]

theorem ex_nonneg (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F : Finset (Fin n) → ℝ}
    (h : ∀ D, 0 ≤ F D) : 0 ≤ ex q B V F := by
  have := ex_mono q B V (F := fun _ => (0 : ℝ)) h
  rwa [ex_const] at this

theorem ex_le_of_le (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F : Finset (Fin n) → ℝ} {c : ℝ}
    (h : ∀ D, F D ≤ c) : ex q B V F ≤ c := by
  have := ex_mono q B V (G := fun _ => c) h
  rwa [ex_const] at this

theorem le_ex_of_le (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F : Finset (Fin n) → ℝ} {c : ℝ}
    (h : ∀ D, c ≤ F D) : c ≤ ex q B V F := by
  have := ex_mono q B V (F := fun _ => c) h
  rwa [ex_const] at this

/-- Absorbed sets are fixed by every gate list. -/
theorem ex_of_absorbed (q : ℕ) (B : List (Edge n)) {V : Finset (Fin n)} (hV : Absorbed V)
    (F : Finset (Fin n) → ℝ) : ex q B V F = F V := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    simp only [ex_cons, step_of_absorbed hV, ih]; ring

/-! ## Bridge to the voter kernel -/

/-- Kernel of a gate list (firing order). -/
def voterKernelL (q : ℕ) (B : List (Edge n)) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  (B.map (voterGate q)).prod

theorem voterKernel_eq_L {L : ℕ} (q : ℕ) (S : Fin L → Edge n) :
    voterKernel q S = voterKernelL q (List.ofFn S) := by
  unfold voterKernel voterKernelL
  rw [List.map_ofFn]; rfl

theorem ex_eq_sum_kernel (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ex q B V F = ∑ D, voterKernelL q B V D * F D := by
  induction B generalizing V with
  | nil =>
    simp [voterKernelL, Matrix.one_apply]
  | cons e B ih =>
    have hk : ∀ D D', voterKernelL q (e :: B) D D' =
        ∑ D'', voterGate q e D D'' * voterKernelL q B D'' D' := by
      intro D D'
      simp [voterKernelL, Matrix.mul_apply]
    simp_rw [hk, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ D'', ∑ D, voterGate q e V D'' * voterKernelL q B D'' D * F D =
        voterGate q e V D'' * ex q B D'' F := by
      intro D''
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun D _ => by ring
    simp_rw [this]
    rw [voterGate_sum]; rfl

theorem ex_ofFn_eq {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ex q (List.ofFn S) V F = ∑ D, voterKernel q S V D * F D := by
  rw [ex_eq_sum_kernel, voterKernel_eq_L]

theorem voterKernelL_row_sum (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) :
    ∑ D, voterKernelL q B V D = 1 := by
  have := ex_eq_sum_kernel q B V (fun _ => 1)
  rw [ex_const] at this
  simpa using this.symm

theorem voterKernel_row_sum {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) :
    ∑ D, voterKernel q S V D = 1 := by
  rw [voterKernel_eq_L]; exact voterKernelL_row_sum q _ V

/-- Indicator of the non-absorbed sets. -/
def notAbs (D : Finset (Fin n)) : ℝ := if Absorbed D then 0 else 1

theorem alphaFrom_eq_ex {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) :
    alphaFrom q S V = ex q (List.ofFn S) V notAbs := by
  rw [ex_ofFn_eq, alphaFrom, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold notAbs
  split_ifs <;> simp

theorem alphaAt_eq_alphaFrom {L : ℕ} (q : ℕ) (S : Fin L → Edge n) (y : Fin n) :
    alphaAt q S y = alphaFrom q S {y} := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : y ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ y
    simp at this
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : Finset (Fin n) => Absorbed D)
    (fun D => voterKernel q S {y} D)
  have h2 : (Finset.univ.filter fun D : Finset (Fin n) => Absorbed D) = {∅, Finset.univ} := by
    ext D; rw [Finset.mem_filter]; simp [Absorbed]
  rw [h2, Finset.sum_pair hne, voterKernel_row_sum] at h1
  unfold alphaAt alphaFrom
  linarith

/-! ## Pathwise form -/

/-- Final set of the run of `B` from `V` with coins `ω` (the `i`-th gate uses `ω i`). -/
def run : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → Finset (Fin n)
  | [], V, _ => V
  | e :: B, V, ω => run B (step V e (ω 0)) (fun i => ω (i + 1))

@[simp] theorem run_nil (V : Finset (Fin n)) (ω : ℕ → Bool) : run [] V ω = V := rfl

@[simp] theorem run_cons (e : Edge n) (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    run (e :: B) V ω = run B (step V e (ω 0)) (fun i => ω (i + 1)) := rfl

theorem run_append (B B' : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    run (B ++ B') V ω = run B' (run B V ω) (fun i => ω (B.length + i)) := by
  induction B generalizing V ω with
  | nil => simp
  | cons e B ih =>
    simp only [List.cons_append, run_cons, ih, List.length_cons]
    congr 1
    funext i
    congr 1
    omega

/-- The set after the first `t` gates. -/
def pathAt (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) (t : ℕ) : Finset (Fin n) :=
  run (B.take t) V ω

theorem pathAt_zero (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) : pathAt B V ω 0 = V := rfl

theorem pathAt_length (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    pathAt B V ω B.length = run B V ω := by
  simp [pathAt]

theorem pathAt_succ (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) {t : ℕ}
    (ht : t < B.length) :
    pathAt B V ω (t + 1) = step (pathAt B V ω t) (B[t]) (ω t) := by
  unfold pathAt
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, run_append]
  have hl : (B.take t).length = t := by simp [List.length_take]; omega
  simp [hl]

/-- A site changes membership between times `t` and `t + 1` only if the gate at `t` is a conflict at
the current set and contains the site. -/
theorem pathAt_mem_change (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) {t : ℕ}
    (ht : t < B.length) (x : Fin n) :
    (x ∈ pathAt B V ω (t + 1) ↔ x ∈ pathAt B V ω t) ∨
      (IsConflict (pathAt B V ω t) (B[t]) ∧ (x = (B[t]).1.1 ∨ x = (B[t]).1.2)) := by
  by_cases h : ¬ IsConflict (pathAt B V ω t) (B[t]) ∨ (x ≠ (B[t]).1.1 ∧ x ≠ (B[t]).1.2)
  · left; rw [pathAt_succ B V ω ht]; exact mem_step_iff _ h
  · right
    push Not at h
    refine ⟨h.1, ?_⟩
    by_cases h1 : x = (B[t]).1.1
    · exact Or.inl h1
    · exact Or.inr (h.2 h1)

/-! ## Windows -/

/-- (X): a window has a conflict at every non-absorbed set. -/
theorem exists_conflict_of_isWindow {B : List (Edge n)} (hB : IsWindow B) {V : Finset (Fin n)}
    (hV : ¬ Absorbed V) : ∃ e ∈ B, IsConflict V e := by
  have hne : V.Nonempty := by
    by_contra h
    exact hV (Or.inl (Finset.not_nonempty_iff_eq_empty.1 h))
  have hnu : ∃ y, y ∉ V := by
    by_contra h
    push Not at h
    exact hV (Or.inr (Finset.eq_univ_iff_forall.2 h))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hnu
  have hreach := ((SimpleGraph.reachable_iff_reflTransGen x y).1 (hB.preconnected x y))
  have key : ∀ z, Relation.ReflTransGen (gateGraph B).Adj x z → z ∈ V ∨ ∃ e ∈ B, IsConflict V e := by
    intro z hz
    induction hz with
    | refl => exact Or.inl hx
    | @tail b c _ hbc ih =>
      rcases ih with hb | hb
      · by_cases hc : c ∈ V
        · exact Or.inl hc
        · right
          have hadj := hbc
          unfold gateGraph at hadj
          rw [SimpleGraph.fromEdgeSet_adj] at hadj
          obtain ⟨⟨e, he, hbe⟩, -⟩ := hadj
          refine ⟨e, he, ?_⟩
          unfold edgeSym at hbe
          rcases Sym2.eq_iff.1 hbe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1 ▸ hb, h2 ▸ hc⟩
          · right; exact ⟨h2 ▸ hc, h1 ▸ hb⟩
      · exact Or.inr hb
  rcases key y hreach with h | h
  · exact absurd h hy
  · exact h

/-- Blocks `B_k` then fillers `W_k`: a list of pairs. -/
def flat (Z : List (List (Edge n) × List (Edge n))) : List (Edge n) :=
  (Z.map fun p => p.1 ++ p.2).flatten

end StrongDesign.Coins

namespace StrongDesign

variable {n : ℕ}

/-! ## The number of inactive sites -/

/-- Number of inactive sites, set to `0` once the chain has died. -/
def inactive (D : Finset (Fin n)) : ℝ := if D = ∅ then 0 else (n : ℝ) - D.card

theorem inactive_nonneg (D : Finset (Fin n)) : 0 ≤ inactive D := by
  unfold inactive
  split_ifs
  · exact le_rfl
  · have : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ D).trans (by simp)
    linarith

theorem inactive_le (D : Finset (Fin n)) : inactive D ≤ (n : ℝ) - D.card := by
  unfold inactive
  split_ifs with h
  · subst h; simp
  · exact le_rfl

theorem inactive_of_absorbed {D : Finset (Fin n)} (h : Absorbed D) : inactive D = 0 := by
  rcases h with rfl | rfl <;> simp [inactive]

theorem inactive_eq_card_compl {D : Finset (Fin n)} (h : ¬ Absorbed D) : inactive D = (Dᶜ.card : ℝ) := by
  have hD : D ≠ ∅ := fun h' => h (Or.inl h')
  have hc : D.card ≤ n := (card_le_univ D).trans (by simp)
  rw [inactive, ite_eq_right hD, card_compl, Fintype.card_fin, Nat.cast_sub hc]

theorem one_le_inactive {D : Finset (Fin n)} (h : ¬ Absorbed D) : 1 ≤ inactive D := by
  rw [inactive_eq_card_compl h]
  have hne : Dᶜ.Nonempty := nonempty_iff_ne_empty.2 fun h' => h (Or.inr (compl_eq_empty_iff _ |>.1 h'))
  exact_mod_cast hne.card_pos

theorem notAbs_le_inactive (D : Finset (Fin n)) : Coins.notAbs D ≤ inactive D := by
  by_cases hD : Absorbed D
  · simpa [Coins.notAbs, hD] using inactive_nonneg D
  · simpa [Coins.notAbs, hD] using one_le_inactive hD

/-- On a non-empty set at least one site is active. -/
theorem inactive_le_notAbs (D : Finset (Fin n)) : inactive D ≤ ((n : ℝ) - 1) * Coins.notAbs D := by
  by_cases hD : Absorbed D
  · simp [inactive_of_absorbed hD, Coins.notAbs, hD]
  · have h1 : (1 : ℝ) ≤ D.card := by
      exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 fun h' => hD (Or.inl h'))
    have h2 := inactive_le D
    simp only [Coins.notAbs, hD, ite_false, mul_one]
    linarith only [h1, h2]

end StrongDesign
