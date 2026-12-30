import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walks that visit all vertices of a connected graph

A connected graph with weights on its edges has a walk that visits all vertices and uses every edge at most twice. The
graph is given by a finite set `V` of vertices, a finite set `E` of edges and a relation `joins e A B`.

## Main results

* `Tour step a S m s`: a walk from `a` with `m` steps and total cost `s` that visits exactly the vertices in `S`.
* `Tour.insert_visit`: at a visited vertex `x`, two steps to a new vertex `y` and back can be inserted.
* **`exists_tour`**: in a connected graph there is a tour through all vertices with at most `2 |V| - 2` steps, and its
  cost is twice the cost of a set of at most `|V| - 1` edges.
* `Tour.exists_functions`: a tour as a sequence of vertices and a sequence of costs.

**Proof idea.** Grow the set of visited vertices one by one. If it is not yet `V`, some edge leads out of it. Its new
end is not visited yet, so the edge was not used before.
-/

open Finset

namespace StrongKDesign

variable {β ι : Type*} [DecidableEq β] {step : β → ℝ → β → Prop} {a : β} {S : Finset β} {m : ℕ} {s : ℝ}

/-- A walk from `a` with `m` steps and total cost `s` that visits exactly the vertices in `S`. -/
inductive Tour (step : β → ℝ → β → Prop) : β → Finset β → ℕ → ℝ → Prop
  | nil (a : β) : Tour step a {a} 0 0
  | cons {a b : β} {S : Finset β} {m : ℕ} {s c : ℝ} (h : step a c b) (T : Tour step b S m s) :
      Tour step a (insert a S) (m + 1) (c + s)

theorem Tour.congr {S' : Finset β} {m' : ℕ} {s' : ℝ} (T : Tour step a S m s) (hS : S = S') (hm : m = m')
    (hs : s = s') : Tour step a S' m' s' := by
  subst hS hm hs
  exact T

/-- At a visited vertex `x`, two steps to a vertex `y` and back can be inserted. -/
theorem Tour.insert_visit (T : Tour step a S m s) {x y : β} {c : ℝ} (hx : x ∈ S) (h1 : step x c y)
    (h2 : step y c x) : Tour step a (insert y S) (m + 2) (s + 2 * c) := by
  induction T with
  | nil a =>
    rw [mem_singleton.1 hx] at h1 h2
    refine (Tour.cons h1 (Tour.cons h2 (Tour.nil a))).congr ?_ rfl (by ring)
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  | @cons a b S m s d h T ih =>
    rcases eq_or_ne x a with hxa | hxa
    · rw [hxa] at h1 h2
      refine (Tour.cons h1 (Tour.cons h2 (Tour.cons h T))).congr ?_ rfl (by ring)
      ext z
      simp only [mem_insert]
      tauto
    · exact (Tour.cons h (ih ((mem_insert.1 hx).resolve_left hxa))).congr (insert_comm _ _ _) rfl (by ring)

/-- A tour as a sequence of vertices and a sequence of costs. -/
theorem Tour.exists_functions (T : Tour step a S m s) (hc : ∀ a c b, step a c b → 0 ≤ c) :
    ∃ (B : ℕ → β) (c : ℕ → ℝ), B 0 = a ∧ (∀ i ≤ m, B i ∈ S) ∧ (∀ x ∈ S, ∃ i ≤ m, B i = x) ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i ∈ range m, c i = s ∧ ∀ i < m, step (B i) (c i) (B (i + 1)) := by
  induction T with
  | nil a =>
    exact ⟨fun _ => a, fun _ => 0, rfl, fun _ _ => mem_singleton_self a,
      fun x hx => ⟨0, le_rfl, (mem_singleton.1 hx).symm⟩, fun _ => le_rfl, sum_range_zero _,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @cons a b S m s d h T ih =>
    obtain ⟨B, c, h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun i => Nat.casesOn i a B, fun i => Nat.casesOn i d c, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact mem_insert_self a S
      · exact mem_insert_of_mem (h1 i (Nat.le_of_succ_le_succ hi))
    · intro x hx
      rcases mem_insert.1 hx with hx | hx
      · exact ⟨0, Nat.zero_le _, hx.symm⟩
      · obtain ⟨i, hi, hx⟩ := h2 x hx
        exact ⟨i + 1, Nat.succ_le_succ hi, hx⟩
    · rintro (_ | i)
      · exact hc _ _ _ h
      · exact h3 i
    · rw [sum_range_succ', add_comm]
      exact congrArg (d + ·) h4
    · rintro (_ | i) hi
      · change step a d (B 0)
        rw [h0]
        exact h
      · exact h5 i (Nat.lt_of_succ_lt_succ hi)

omit [DecidableEq β] in
/-- A path that starts inside a set and ends outside has a step that leaves the set. -/
theorem exists_step_out {r : β → β → Prop} {p : β → Prop} {a b : β} (h : Relation.ReflTransGen r a b) (ha : p a)
    (hb : ¬p b) : ∃ x y, r x y ∧ p x ∧ ¬p y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ h2 ih =>
    by_cases hp : p b
    · exact ⟨b, c, h2, hp, hb⟩
    · exact ih hp

/-- **A tour through a connected graph.** For every `k ≤ |V|` there is a tour through `k` vertices with at most
`2 k - 2` steps, whose cost is twice the cost of a set `U` of at most `k - 1` edges. For `k = |V|` it visits all
vertices. -/
theorem exists_tour [DecidableEq ι] {V : Finset β} {E : Finset ι} {joins : ι → β → β → Prop} {cost : ι → ℝ}
    (hsymm : ∀ e A B, joins e A B → joins e B A)
    (huniq : ∀ e A B A' B', joins e A B → joins e A' B' → B' = A ∨ B' = B)
    (hconn : ∀ A ∈ V, ∀ B ∈ V, Relation.ReflTransGen (fun A B => B ∈ V ∧ ∃ e ∈ E, joins e A B) A B)
    (hV : V.Nonempty) {k : ℕ} (hk : 1 ≤ k) : k ≤ V.card →
      ∃ (S : Finset β) (a : β) (m : ℕ) (s : ℝ) (U : Finset ι), S ⊆ V ∧ S.card = k ∧ U ⊆ E ∧
        Tour (fun A c B => ∃ e ∈ E, joins e A B ∧ c = cost e) a S m s ∧ (∀ e ∈ U, ∀ A B, joins e A B → B ∈ S) ∧
          m + 2 ≤ 2 * k ∧ U.card + 1 ≤ k ∧ s = 2 * ∑ e ∈ U, cost e := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨a, ha⟩ := hV
    exact ⟨{a}, a, 0, 0, ∅, singleton_subset_iff.2 ha, card_singleton a, empty_subset _, Tour.nil a,
      fun e he => absurd he (notMem_empty e), le_rfl, le_rfl, by rw [sum_empty, mul_zero]⟩
  | succ k hk ih =>
    intro hkV
    obtain ⟨S, a, m, s, U, hSV, hS, hUE, T, hU, hm, hUk, hs⟩ := ih (Nat.le_of_succ_le hkV)
    obtain ⟨A₀, hA₀⟩ : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨B₀, hB₀, hB₀S⟩ := exists_mem_notMem_of_card_lt_card (show S.card < V.card by omega)
    obtain ⟨A, B, ⟨hBV, e, he, hAB⟩, hA, hB⟩ := exists_step_out (p := (· ∈ S)) (hconn A₀ (hSV hA₀) B₀ hB₀) hA₀ hB₀S
    have heU : e ∉ U := fun h => hB (hU e h A B hAB)
    refine ⟨insert B S, a, m + 2, s + 2 * cost e, insert e U, insert_subset hBV hSV, ?_, insert_subset he hUE,
      T.insert_visit hA ⟨e, he, hAB, rfl⟩ ⟨e, he, hsymm e A B hAB, rfl⟩, ?_, by omega, ?_, ?_⟩
    · rw [card_insert_of_notMem hB, hS]
    · intro e' he' A' B' h
      rcases mem_insert.1 he' with rfl | he'
      · rcases huniq _ A B A' B' hAB h with h1 | h1
        · rw [h1]
          exact mem_insert_of_mem hA
        · rw [h1]
          exact mem_insert_self B S
      · exact mem_insert_of_mem (hU e' he' A' B' h)
    · rw [card_insert_of_notMem heU]
      omega
    · rw [sum_insert heU, hs]
      ring

/-- A sum over the elements of a list without repetitions is at most the sum over the list. -/
theorem sum_toFinset_le [DecidableEq ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (l : List ι) :
    ∑ i ∈ l.toFinset, f i ≤ (l.map f).sum := by
  induction l with
  | nil => rw [List.toFinset_nil, sum_empty, List.map_nil, List.sum_nil]
  | cons i l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : i ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      linarith only [ih, hf i]
    · rw [sum_insert h]
      linarith only [ih]

/-- If the sum over each of at most `m` lists is at most `c`, then so is the sum over all lists, divided by `m`. -/
theorem sum_flatten_le {f : ι → ℝ} {c : ℝ} {m : ℕ} {ls : List (List ι)} (hc : 0 ≤ c) (hm : ls.length ≤ m)
    (h : ∀ l ∈ ls, (l.map f).sum ≤ c) : (ls.flatten.map f).sum ≤ m * c := by
  have h1 : (ls.flatten.map f).sum ≤ ls.length * c := by
    clear hm
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.flatten_cons, List.map_append, List.sum_append, List.length_cons]
      have h2 := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
      have h3 := h l List.mem_cons_self
      push_cast
      linarith only [h2, h3]
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hc)

end StrongKDesign
