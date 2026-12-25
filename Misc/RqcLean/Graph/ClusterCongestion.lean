import Misc.RqcLean.Graph.ClusterWalk
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congestion of routes out of small clusters

Let `Gc` be a finite simple graph on `Fin N` and `s : Fin N → Bool` a pattern (`true` = free). A paired vertex `c`
(`s c = false`) is a *good source* if its cluster `clusterOf Gc {c} (pairedSet s)` among the paired vertices has
fewer than `S` members. A *route* of `(s, c)` (`IsRoute`) is a simple path `π = [v₁, …, v_ρ]` from `c` through
paired vertices whose last vertex is adjacent to a free vertex `w` (the exit). Its *route sum* (`routeSum`) adds the
weights `(2κ)^L · Y(s', v)` along two phases: phase 1 frees the last `L` path vertices and charges the vertex before
them, phase 2 frees the first `i` path vertices and charges `v_{i+1}`.

The main result (Proposition S) bounds the total of a source quantity `j s c` over all good sources by the sum of
`Y s u` over adjacent pairs `(u, w)` with `u` paired and `w` free, provided that every route bounds `j s c` through
its route sum and that small clusters expand (`ClusterExpGe`). The proof averages the route inequality uniformly
over the exit pairs of the cluster, with one simple path to each exit, and counts the preimages of each charged
pair: at level `L` of phase 1 they are fixed by a walk of length `L` and a source in the cluster (weight
`≤ Δ^L |K| / |exits K| ≤ Δ^L / h_c`), at level `i` of phase 2 by a walk of length `i - 1` (weight `≤ Δ^(i-1)`).
No flow theorem is used.

## Main definitions

* `exitPairs Gc K`: the ordered pairs `(u, w)` with `u ∈ K`, `w ∉ K`, `Gc.Adj u w`;
* `ClusterExpGe Gc S hc`: every nonempty set of fewer than `S` vertices has at least `hc |K|` exit pairs;
* `routeSum κ Y s π`, `IsRoute Gc s c π w`;
* `chainLists Gc ℓ w`: the lists of `ℓ + 1` vertices from `w` with consecutive members adjacent.

## Main results

* `card_chainLists_le`: at most `Δ ^ ℓ` such lists in a graph of maximum degree `Δ`;
* `clusterOf_singleton_eq`: two paired vertices in one cluster have the same cluster;
* `isRoute_clusterPath`: every exit pair of the cluster of a paired vertex is reached by a route;
* `sum_good_le_congestion` (**Proposition S**): with `8 Δc κ ≤ 1`,
  `∑_{good (s, c)} j s c ≤ A (4/3) (1/hc + 2κ) ∑_{(u, w) adjacent} ∑_{s : s w, ¬ s u} Y s u`.
-/

namespace Rqc

open Finset SimpleGraph

/-! ### Clusters: generic lemmas -/

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V] (Gc : SimpleGraph V)

/-- A cluster is closed under adjacent vertices of `B`. -/
theorem mem_clusterOf_of_adj {A B : Finset V} {a b : V} (ha : a ∈ clusterOf Gc A B) (hab : Gc.Adj a b)
    (hb : b ∈ B) : b ∈ clusterOf Gc A B := by
  obtain ⟨a0, ha0, p, hp⟩ := (mem_clusterOf Gc).1 ha
  refine (mem_clusterOf Gc).2 ⟨a0, ha0, p.concat hab, fun z hz => ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact hp z hz
  · exact Finset.mem_union_right _ hb

/-- The vertices of a chain of adjacent vertices of `B` that starts in a cluster lie in the cluster. -/
theorem mem_clusterOf_of_isChain {A B : Finset V} :
    ∀ (l : List V) (a : V), a ∈ clusterOf Gc A B → (a :: l).IsChain Gc.Adj → (∀ z ∈ l, z ∈ B) →
      ∀ z ∈ a :: l, z ∈ clusterOf Gc A B
  | [], a, ha, _, _, z, hz => by
    rw [List.mem_singleton] at hz
    rw [hz]
    exact ha
  | b :: l, a, ha, hch, hB, z, hz => by
    rw [List.isChain_cons_cons] at hch
    have hb : b ∈ clusterOf Gc A B := mem_clusterOf_of_adj Gc ha hch.1 (hB b (by simp))
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact mem_clusterOf_of_isChain l b hb hch.2 (fun y hy => hB y (List.mem_cons_of_mem _ hy)) z hz

/-- Membership in the cluster of one vertex, through walks. -/
theorem mem_clusterOf_singleton {a x : V} {B : Finset V} :
    x ∈ clusterOf Gc {a} B ↔ ∃ p : Gc.Walk a x, ∀ z ∈ p.support, z ∈ insert a B := by
  rw [mem_clusterOf]
  constructor
  · rintro ⟨a', ha', p, hp⟩
    rw [Finset.mem_singleton] at ha'
    subst ha'
    exact ⟨p, fun z hz => by
      have := hp z hz
      rw [Finset.mem_union, Finset.mem_singleton] at this
      rw [Finset.mem_insert]
      exact this⟩
  · rintro ⟨p, hp⟩
    refine ⟨a, Finset.mem_singleton_self a, p, fun z hz => ?_⟩
    have := hp z hz
    rw [Finset.mem_insert] at this
    rw [Finset.mem_union, Finset.mem_singleton]
    exact this

theorem mem_clusterOf_singleton_of_mem {a x : V} {B : Finset V} (ha : a ∈ B) :
    x ∈ clusterOf Gc {a} B ↔ ∃ p : Gc.Walk a x, ∀ z ∈ p.support, z ∈ B := by
  rw [mem_clusterOf_singleton, Finset.insert_eq_of_mem ha]

/-- Two vertices of `B` in one cluster have the same cluster. -/
theorem clusterOf_singleton_eq {B : Finset V} {c c' : V} (hc : c ∈ B) (hc' : c' ∈ B)
    (h : c' ∈ clusterOf Gc {c} B) : clusterOf Gc {c'} B = clusterOf Gc {c} B := by
  obtain ⟨p, hp⟩ := (mem_clusterOf_singleton_of_mem Gc hc).1 h
  ext x
  rw [mem_clusterOf_singleton_of_mem Gc hc', mem_clusterOf_singleton_of_mem Gc hc]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨p.append q, fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    exact hz.elim (hp z) (hq z)
  · rintro ⟨q, hq⟩
    refine ⟨p.reverse.append q, fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    exact hz.elim (hp z) (hq z)

end Generic

/-! ### Averages and fibres -/

/-- A uniform average over a nonempty set of upper bounds is an upper bound. -/
theorem le_sum_one_div_card_mul {α : Type*} {E : Finset α} {a : ℝ} {f : α → ℝ} (hE : (0 : ℝ) < E.card)
    (h : ∀ e ∈ E, a ≤ f e) : a ≤ ∑ e ∈ E, 1 / (E.card : ℝ) * f e := by
  calc a = ∑ _e ∈ E, 1 / (E.card : ℝ) * a := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hE.ne', one_mul]
    _ ≤ ∑ e ∈ E, 1 / (E.card : ℝ) * f e :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (h e he) (by positivity)

/-- A sum of a constant weight over a set that injects into `Q`. -/
theorem sum_le_card_mul_of_injOn {ι α : Type*} {Fb : Finset ι} {Q : Finset α} {f : ι → α} {wt : ι → ℝ}
    {a : ℝ} (hmap : ∀ x ∈ Fb, f x ∈ Q) (hinj : Set.InjOn f Fb) (hwt : ∀ x ∈ Fb, wt x = a) (ha : 0 ≤ a) :
    ∑ x ∈ Fb, wt x ≤ Q.card * a := by
  rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card_of_injOn f hmap hinj) ha

/-- **Fibre counting.** If every `x ∈ X` is sent to a key `g x ∈ T` and a label `o x ∈ Ω (g x)`, each key has at
most `B` labels and the weights of each (key, label) fibre add up to at most `β`, then the weighted sum of `F ∘ g`
is at most `B β ∑_T F`. -/
theorem sum_mul_le_of_fibres {ι κ' μ : Type*} [DecidableEq κ'] [DecidableEq μ] {X : Finset ι} {T : Finset κ'}
    {Ω : κ' → Finset μ} {g : ι → κ'} {o : ι → μ} {wt : ι → ℝ} {F : κ' → ℝ} {B β : ℝ}
    (hF : ∀ y ∈ T, 0 ≤ F y) (hβ : 0 ≤ β) (hg : ∀ x ∈ X, g x ∈ T) (ho : ∀ x ∈ X, o x ∈ Ω (g x))
    (hΩ : ∀ y ∈ T, ((Ω y).card : ℝ) ≤ B)
    (hfib : ∀ y ∈ T, ∀ ω ∈ Ω y, ∑ x ∈ X with g x = y ∧ o x = ω, wt x ≤ β) :
    ∑ x ∈ X, wt x * F (g x) ≤ B * β * ∑ y ∈ T, F y := by
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun x => wt x * F (g x)), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have h1 : ∑ x ∈ X with g x = y, wt x * F (g x) = (∑ x ∈ X with g x = y, wt x) * F y := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
  have hmaps : ∀ x ∈ X.filter (fun x => g x = y), o x ∈ Ω y := fun x hx => by
    obtain ⟨hxX, hxy⟩ := Finset.mem_filter.1 hx
    rw [← hxy]
    exact ho x hxX
  have h2 : ∑ x ∈ X with g x = y, wt x ≤ B * β := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps wt]
    calc ∑ ω ∈ Ω y, ∑ x ∈ X.filter (fun x => g x = y) with o x = ω, wt x ≤ ∑ _ω ∈ Ω y, β :=
          Finset.sum_le_sum fun ω hω => by rw [Finset.filter_filter]; exact hfib y hy ω hω
      _ = (Ω y).card * β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * β := mul_le_mul_of_nonneg_right (hΩ y hy) hβ
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (hF y hy)

/-! ### Lists along a path -/

section Lists

variable {V : Type*}

theorem list_head?_eq_some_headD {l : List V} (h : l ≠ []) (d : V) : l.head? = some (l.headD d) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

theorem list_getElem?_eq_some_getD {l : List V} {i : ℕ} (h : i < l.length) (d : V) :
    l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem list_getD_mem {l : List V} {i : ℕ} (h : i < l.length) (d : V) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem list_getLast?_drop_of_lt {l : List V} {n : ℕ} (h : n < l.length) :
    (l.drop n).getLast? = l.getLast? := by
  rw [List.getLast?_drop]
  split
  · exfalso
    omega
  · rfl

/-- The suffix of a list from position `ρ - 1 - L`: its first member and the last `L` members. -/
theorem list_drop_length_sub_one_sub {l : List V} {L : ℕ} (h : L < l.length) (d : V) :
    l.drop (l.length - 1 - L) = l.getD (l.length - 1 - L) d :: l.drop (l.length - L) := by
  rw [List.drop_eq_getElem_cons (show l.length - 1 - L < l.length by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show l.length - 1 - L < l.length by omega), Option.getD_some]
  congr 2
  omega

/-- The prefix of `j + 2` members: the first `j + 1` members and the next one. -/
theorem list_take_add_two {l : List V} {j : ℕ} (h : j + 1 < l.length) (d : V) :
    l.take (j + 2) = l.take (j + 1) ++ [l.getD (j + 1) d] := by
  rw [List.take_add_one, list_getElem?_eq_some_getD h d]
  rfl

variable [DecidableEq V]

/-- Phase 1 of a route at level `L`: the charged vertex `u'`, the witness (head of `ω`), the freed vertices `D`
(the last `L` path vertices) and the walk `ω` (the freed vertices and the exit `w`). -/
theorem routePhase1_facts {R : V → V → Prop} {s : V → Bool} {π : List V} {u w : V} (hch : π.IsChain R)
    (hnd : π.Nodup) (hs : ∀ x ∈ π, s x = false) (hlast : π.getLast? = some u) (huw : R u w)
    (hw : s w = true) {L : ℕ} (hL : L < π.length) (d : V) {D : List V} (hD : D = π.drop (π.length - L))
    {u' : V} (hu' : u' = π.getD (π.length - 1 - L) d) {ω : List V} (hω : ω = D ++ [w]) :
    R u' (ω.headD d) ∧ freeSet s D.toFinset (ω.headD d) = true ∧ freeSet s D.toFinset u' = false ∧
      ω.length = L + 1 ∧ ω.head? = some (ω.headD d) ∧ ω.IsChain R ∧ u' ∈ π := by
  have hdrop : π.drop (π.length - 1 - L) = u' :: D := by
    rw [hu', hD]
    exact list_drop_length_sub_one_sub hL d
  have hne : ω ≠ [] := by
    rw [hω]
    simp
  have hhead : ω.head? = some (ω.headD d) := list_head?_eq_some_headD hne d
  have hchain : (u' :: ω).IsChain R := by
    have e : u' :: ω = π.drop (π.length - 1 - L) ++ [w] := by
      rw [hdrop, hω, List.cons_append]
    rw [e]
    refine (hch.drop _).append (List.isChain_singleton w) ?_
    intro x hx y hy
    rw [list_getLast?_drop_of_lt (show π.length - 1 - L < π.length by omega), hlast, Option.mem_def,
      Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact huw
  rw [List.isChain_cons] at hchain
  have hu'π : u' ∈ π := by
    rw [hu']
    exact list_getD_mem (show π.length - 1 - L < π.length by omega) d
  have hnd' : (u' :: D).Nodup := by
    rw [← hdrop]
    exact hnd.sublist (List.drop_sublist _ _)
  refine ⟨hchain.1 _ hhead, ?_, ?_, ?_, hhead, hchain.2, hu'π⟩
  · have hmem : ω.headD d ∈ D ++ [w] := by
      rw [← hω]
      exact List.mem_of_mem_head? hhead
    rw [List.mem_append, List.mem_singleton] at hmem
    rw [freeSet_apply]
    rcases hmem with hmem | hmem
    · rw [Bool.or_eq_true]
      exact Or.inr (decide_eq_true (List.mem_toFinset.2 hmem))
    · rw [hmem, hw, Bool.true_or]
  · rw [freeSet_apply, hs u' hu'π]
    have : u' ∉ D := (List.nodup_cons.1 hnd').1
    simpa using this
  · rw [hω, hD, List.length_append, List.length_drop, List.length_singleton]
    omega

/-- Phase 1: the pattern `s`, the last path vertex `u` and the exit `w` are recovered from the key and the walk. -/
theorem routePhase1_inj {s₁ s₂ : V → Bool} {π₁ π₂ : List V} {u₁ u₂ w₁ w₂ : V}
    (hs₁ : ∀ x ∈ π₁, s₁ x = false) (hs₂ : ∀ x ∈ π₂, s₂ x = false) (hl₁ : π₁.getLast? = some u₁)
    (hl₂ : π₂.getLast? = some u₂) {L : ℕ} (hL₁ : L < π₁.length) (hL₂ : L < π₂.length) (d₁ d₂ : V)
    (hu' : π₁.getD (π₁.length - 1 - L) d₁ = π₂.getD (π₂.length - 1 - L) d₂)
    (hfree : freeSet s₁ (π₁.drop (π₁.length - L)).toFinset = freeSet s₂ (π₂.drop (π₂.length - L)).toFinset)
    (hω : π₁.drop (π₁.length - L) ++ [w₁] = π₂.drop (π₂.length - L) ++ [w₂]) :
    s₁ = s₂ ∧ u₁ = u₂ ∧ w₁ = w₂ := by
  obtain ⟨hD, hw⟩ := List.append_inj' hω rfl
  have hw' : w₁ = w₂ := by simpa using hw
  refine ⟨?_, ?_, hw'⟩
  · funext z
    by_cases hz : z ∈ π₁.drop (π₁.length - L)
    · have hz₂ : z ∈ π₂.drop (π₂.length - L) := by
        rw [← hD]
        exact hz
      rw [hs₁ z (List.mem_of_mem_drop hz), hs₂ z (List.mem_of_mem_drop hz₂)]
    · have h := congrFun hfree z
      rw [freeSet_apply, freeSet_apply, ← hD] at h
      simpa [List.mem_toFinset, hz] using h
  · have e₁ : π₁.getLast? = (π₁.getD (π₁.length - 1 - L) d₁ :: π₁.drop (π₁.length - L)).getLast? := by
      rw [← list_drop_length_sub_one_sub hL₁ d₁,
        list_getLast?_drop_of_lt (show π₁.length - 1 - L < π₁.length by omega)]
    have e₂ : π₂.getLast? = (π₂.getD (π₂.length - 1 - L) d₂ :: π₂.drop (π₂.length - L)).getLast? := by
      rw [← list_drop_length_sub_one_sub hL₂ d₂,
        list_getLast?_drop_of_lt (show π₂.length - 1 - L < π₂.length by omega)]
    rw [hl₁, hu', hD] at e₁
    rw [hl₂] at e₂
    exact Option.some.inj (e₁.trans e₂.symm)

/-- Phase 2 of a route at level `j + 1`: the charged vertex `u'`, the witness (head of `ω`), the freed vertices `D`
(the first `j + 1` path vertices) and the walk `ω` (`D` reversed, back to the source). -/
theorem routePhase2_facts {R : V → V → Prop} (hsymm : ∀ a b, R a b → R b a) {s : V → Bool} {π : List V}
    (hch : π.IsChain R) (hnd : π.Nodup) (hs : ∀ x ∈ π, s x = false) {j : ℕ} (hj : j + 1 < π.length)
    (d : V) {D : List V} (hD : D = π.take (j + 1)) {u' : V} (hu' : u' = π.getD (j + 1) d) {ω : List V}
    (hω : ω = D.reverse) :
    R u' (ω.headD d) ∧ freeSet s D.toFinset (ω.headD d) = true ∧ freeSet s D.toFinset u' = false ∧
      ω.length = j + 1 ∧ ω.head? = some (ω.headD d) ∧ ω.IsChain R := by
  have htake : π.take (j + 2) = D ++ [u'] := by
    rw [hD, hu']
    exact list_take_add_two hj d
  have hlenω : ω.length = j + 1 := by
    rw [hω, hD, List.length_reverse, List.length_take]
    omega
  have hne : ω ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhead : ω.head? = some (ω.headD d) := list_head?_eq_some_headD hne d
  have hchD : (D ++ [u']).IsChain R := by
    rw [← htake]
    exact hch.take _
  have hu'π : u' ∈ π := by
    rw [hu']
    exact list_getD_mem hj d
  refine ⟨?_, ?_, ?_, hlenω, hhead, ?_⟩
  · apply hsymm
    refine (List.isChain_append.1 hchD).2.2 _ ?_ u' (by simp)
    rw [← List.head?_reverse, ← hω]
    exact hhead
  · have hmem : ω.headD d ∈ D := by
      rw [← List.mem_reverse, ← hω]
      exact List.mem_of_mem_head? hhead
    rw [freeSet_apply, Bool.or_eq_true]
    exact Or.inr (decide_eq_true (List.mem_toFinset.2 hmem))
  · rw [freeSet_apply, hs u' hu'π]
    have hnd' : (D ++ [u']).Nodup := by
      rw [← htake]
      exact hnd.sublist (List.take_sublist _ _)
    have : u' ∉ D := (List.nodup_cons.1 (List.nodup_append_comm.1 hnd')).1
    simpa using this
  · rw [hω, List.isChain_reverse]
    exact hchD.left_of_append.imp fun ⦃a b⦄ h => hsymm a b h

/-- Phase 2: the pattern `s` and the source `c` are recovered from the key and the walk. -/
theorem routePhase2_inj {s₁ s₂ : V → Bool} {π₁ π₂ : List V} {c₁ c₂ : V}
    (hs₁ : ∀ x ∈ π₁, s₁ x = false) (hs₂ : ∀ x ∈ π₂, s₂ x = false) (hh₁ : π₁.head? = some c₁)
    (hh₂ : π₂.head? = some c₂) (j : ℕ)
    (hfree : freeSet s₁ (π₁.take (j + 1)).toFinset = freeSet s₂ (π₂.take (j + 1)).toFinset)
    (hω : (π₁.take (j + 1)).reverse = (π₂.take (j + 1)).reverse) :
    s₁ = s₂ ∧ c₁ = c₂ := by
  rw [List.reverse_inj] at hω
  refine ⟨?_, ?_⟩
  · funext z
    by_cases hz : z ∈ π₁.take (j + 1)
    · have hz₂ : z ∈ π₂.take (j + 1) := by
        rw [← hω]
        exact hz
      rw [hs₁ z (List.mem_of_mem_take hz), hs₂ z (List.mem_of_mem_take hz₂)]
    · have h := congrFun hfree z
      rw [freeSet_apply, freeSet_apply, ← hω] at h
      simpa [List.mem_toFinset, hz] using h
  · have e₁ : (π₁.take (j + 1)).head? = some c₁ := by
      rw [List.head?_take]
      simpa using hh₁
    have e₂ : (π₂.take (j + 1)).head? = some c₂ := by
      rw [List.head?_take]
      simpa using hh₂
    rw [hω, e₂] at e₁
    exact (Option.some.inj e₁).symm

end Lists

/-! ### Routes and route sums -/

variable {N : ℕ} (Gc : SimpleGraph (Fin N))

/-- A route of the source `(s, c)`: a simple path from `c` through paired vertices ending next to a free exit. -/
def IsRoute (s : Fin N → Bool) (c : Fin N) (π : List (Fin N)) (w : Fin N) : Prop :=
  π.head? = some c ∧ π.IsChain Gc.Adj ∧ π.Nodup ∧ (∀ x ∈ π, s x = false) ∧
    (∃ u, π.getLast? = some u ∧ Gc.Adj u w) ∧ s w = true

/-- The route sum of a path `π = [v₁, …, v_ρ]` (`v₁` the source, `v_ρ` next to the exit) with weights `(2κ)^L`.
Phase 1 (level `L < ρ`) frees the last `L` path vertices and charges `v_{ρ-L}`; phase 2 (level `1 ≤ i < ρ`) frees
the first `i` path vertices and charges `v_{i+1}`. The charged vertex is read as `π[k]?` (always in range here),
so that no default vertex of `Fin N` is needed. -/
noncomputable def routeSum (κ : ℝ) (Y : (Fin N → Bool) → Fin N → ℝ) (s : Fin N → Bool) (π : List (Fin N)) :
    ℝ :=
  (∑ L ∈ Finset.range π.length,
      (2 * κ) ^ L * (π[π.length - 1 - L]?).elim 0 (Y (freeSet s (π.drop (π.length - L)).toFinset))) +
    ∑ i ∈ Finset.Ico 1 π.length, (2 * κ) ^ i * (π[i]?).elim 0 (Y (freeSet s (π.take i).toFinset))

/-- The route sum with both phases written over `range M` for a bound `π.length ≤ M`; `d` is any vertex. -/
theorem routeSum_eq (κ : ℝ) (Y : (Fin N → Bool) → Fin N → ℝ) (s : Fin N → Bool) (π : List (Fin N)) (d : Fin N)
    {M : ℕ} (hM : π.length ≤ M) :
    routeSum κ Y s π =
      ∑ L ∈ range M, (2 * κ) ^ L * (if L < π.length then
          Y (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) d) else 0) +
      ∑ j ∈ range M, (2 * κ) ^ (j + 1) * (if j + 1 < π.length then
          Y (freeSet s (π.take (j + 1)).toFinset) (π.getD (j + 1) d) else 0) := by
  unfold routeSum
  congr 1
  · simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have e : (range M).filter (fun L => L < π.length) = range π.length := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [Finset.mem_range] at hL
    rw [list_getElem?_eq_some_getD (show π.length - 1 - L < π.length by omega) d, Option.elim_some]
  · rw [Finset.sum_Ico_eq_sum_range]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have e : (range M).filter (fun j => j + 1 < π.length) = range (π.length - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [add_comm 1 j, list_getElem?_eq_some_getD (show j + 1 < π.length by omega) d, Option.elim_some]

/-! ### Chosen paths to the exits -/

/-- A chosen simple path from `c` to `u` inside the cluster of `c` among the paired vertices of `s` (`[]` if `u` is
not in that cluster). -/
noncomputable def clusterPath (s : Fin N → Bool) (c u : Fin N) : List (Fin N) :=
  if h : u ∈ clusterOf Gc {c} (pairedSet s) then Classical.choose (exists_path_in_cluster Gc h) else []

theorem clusterPath_spec {s : Fin N → Bool} {c u : Fin N} (h : u ∈ clusterOf Gc {c} (pairedSet s)) :
    (clusterPath Gc s c u).head? = some c ∧ (clusterPath Gc s c u).getLast? = some u ∧
      (clusterPath Gc s c u).IsChain Gc.Adj ∧ (clusterPath Gc s c u).Nodup ∧
      ∀ x ∈ clusterPath Gc s c u, x ∈ insert c (pairedSet s) := by
  have e : clusterPath Gc s c u = Classical.choose (exists_path_in_cluster Gc h) := by
    simp only [clusterPath, h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec (exists_path_in_cluster Gc h)

/-- The vertices of the chosen path are paired and lie in the cluster. -/
theorem clusterPath_mem {s : Fin N → Bool} {c u : Fin N} (hc : s c = false)
    (h : u ∈ clusterOf Gc {c} (pairedSet s)) :
    ∀ z ∈ clusterPath Gc s c u, s z = false ∧ z ∈ clusterOf Gc {c} (pairedSet s) := by
  obtain ⟨h1, -, h3, -, h5⟩ := clusterPath_spec Gc h
  have hpair : ∀ z ∈ clusterPath Gc s c u, s z = false := fun z hz => by
    have := h5 z hz
    rw [Finset.insert_eq_of_mem (mem_pairedSet.2 hc), mem_pairedSet] at this
    exact this
  generalize clusterPath Gc s c u = π at h1 h3 hpair ⊢
  rcases π with _ | ⟨a, rest⟩
  · simp at h1
  · rw [List.head?_cons, Option.some.injEq] at h1
    rw [h1] at h3 hpair ⊢
    intro z hz
    refine ⟨hpair z hz, ?_⟩
    exact mem_clusterOf_of_isChain Gc rest c (subset_clusterOf Gc _ _ (Finset.mem_singleton_self c)) h3
      (fun y hy => mem_pairedSet.2 (hpair y (List.mem_cons_of_mem _ hy))) z hz

/-! ### Exit pairs and chains of adjacent vertices -/

variable [DecidableRel Gc.Adj]

/-- The exit pairs of a vertex set `K`: ordered pairs `(u, w)` with `u ∈ K`, `w ∉ K`, `Gc.Adj u w`. -/
def exitPairs (K : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e => e.1 ∈ K ∧ e.2 ∉ K ∧ Gc.Adj e.1 e.2

/-- Expansion of small cell sets: every nonempty set of fewer than `S` vertices has at least `hc |K|` exit pairs. -/
def ClusterExpGe (S : ℕ) (hc : ℝ) : Prop :=
  ∀ K : Finset (Fin N), K.Nonempty → K.card < S → hc * K.card ≤ (exitPairs Gc K).card

/-- Every exit pair `(u, w)` of the cluster of a paired vertex `c` gives a route to the free vertex `w`. -/
theorem isRoute_clusterPath {s : Fin N → Bool} {c : Fin N} {e : Fin N × Fin N} (hc : s c = false)
    (he : e ∈ exitPairs Gc (clusterOf Gc {c} (pairedSet s))) :
    IsRoute Gc s c (clusterPath Gc s c e.1) e.2 := by
  simp only [exitPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨hu, hw, hadj⟩ := he
  obtain ⟨h1, h2, h3, h4, -⟩ := clusterPath_spec Gc hu
  refine ⟨h1, h3, h4, fun x hx => (clusterPath_mem Gc hc hu x hx).1, ⟨e.1, h2, hadj⟩, ?_⟩
  by_contra hfree
  rw [Bool.not_eq_true] at hfree
  exact hw (mem_clusterOf_of_adj Gc hu hadj (mem_pairedSet.2 hfree))

/-- The lists `[x₀, …, x_ℓ]` with `x₀ = w` and consecutive members adjacent. -/
def chainLists : ℕ → Fin N → Finset (List (Fin N))
  | 0, w => {[w]}
  | ℓ + 1, w => (Gc.neighborFinset w).biUnion fun x => (chainLists ℓ x).image (List.cons w)

/-- At most `Δ ^ ℓ` chains of `ℓ + 1` vertices start at a vertex of a graph of maximum degree `Δ`. -/
theorem card_chainLists_le {Δ : ℕ} (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ) :
    ∀ (ℓ : ℕ) (w : Fin N), (chainLists Gc ℓ w).card ≤ Δ ^ ℓ
  | 0, w => by simp [chainLists]
  | ℓ + 1, w => by
    simp only [chainLists]
    calc _ ≤ ∑ x ∈ Gc.neighborFinset w, ((chainLists Gc ℓ x).image (List.cons w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Gc.neighborFinset w, Δ ^ ℓ :=
          Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (card_chainLists_le hdeg ℓ x)
      _ = (Gc.neighborFinset w).card * Δ ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * Δ ^ ℓ := Nat.mul_le_mul (hdeg w) le_rfl
      _ = Δ ^ (ℓ + 1) := (pow_succ' Δ ℓ).symm

theorem mem_chainLists :
    ∀ (ℓ : ℕ) (w : Fin N) (l : List (Fin N)), l.length = ℓ + 1 → l.head? = some w →
      l.IsChain Gc.Adj → l ∈ chainLists Gc ℓ w
  | 0, w, l, hl, hh, _ => by
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp at hl
    · rw [List.head?_cons, Option.some.injEq] at hh
      rw [hh]
      simp [chainLists]
    · simp only [List.length_cons] at hl
      omega
  | ℓ + 1, w, l, hl, hh, hc => by
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp at hl
    · simp only [List.length_cons, List.length_nil] at hl
      omega
    · rw [List.head?_cons, Option.some.injEq] at hh
      rw [hh] at hc ⊢
      rw [List.isChain_cons_cons] at hc
      simp only [chainLists, Finset.mem_biUnion, Finset.mem_image, mem_neighborFinset]
      refine ⟨b, hc.1, b :: l', mem_chainLists ℓ b (b :: l') ?_ rfl hc.2, rfl⟩
      simp only [List.length_cons] at hl ⊢
      omega

/-! ### Good triples, keys and walks -/

/-- The good triples `(s, c, e)`: `c` a good source of `s` (paired, cluster smaller than `S`) and `e` an exit pair
of its cluster. -/
noncomputable def goodTriples (S : ℕ) : Finset ((Fin N → Bool) × Fin N × (Fin N × Fin N)) :=
  Finset.univ.filter fun x =>
    x.2.1 ∈ (pairedSet x.1).filter (fun c => (clusterOf Gc {c} (pairedSet x.1)).card < S) ∧
      x.2.2 ∈ exitPairs Gc (clusterOf Gc {x.2.1} (pairedSet x.1))

/-- The sum over good sources and their exits, as one sum over good triples. -/
theorem sum_goodTriples (S : ℕ) (f : (Fin N → Bool) × Fin N × (Fin N × Fin N) → ℝ) :
    ∑ s, ∑ c ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S),
        ∑ e ∈ exitPairs Gc (clusterOf Gc {c} (pairedSet s)), f (s, c, e) =
      ∑ x ∈ goodTriples Gc S, f x := by
  rw [Finset.sum_finset_product (goodTriples Gc S) Finset.univ (fun s =>
    Finset.univ.filter fun ce : Fin N × (Fin N × Fin N) =>
      ce.1 ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S) ∧
        ce.2 ∈ exitPairs Gc (clusterOf Gc {ce.1} (pairedSet s))) (fun p => by simp [goodTriples])]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (Finset.sum_finset_product (Finset.univ.filter fun ce : Fin N × (Fin N × Fin N) =>
      ce.1 ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S) ∧
        ce.2 ∈ exitPairs Gc (clusterOf Gc {ce.1} (pairedSet s)))
    ((pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S))
    (fun c => exitPairs Gc (clusterOf Gc {c} (pairedSet s))) (fun p => by simp)
    (f := fun p => f (s, p))).symm

theorem mem_goodTriples {S : ℕ} {x : (Fin N → Bool) × Fin N × (Fin N × Fin N)} :
    x ∈ goodTriples Gc S ↔ x.1 x.2.1 = false ∧ (clusterOf Gc {x.2.1} (pairedSet x.1)).card < S ∧
      x.2.2 ∈ exitPairs Gc (clusterOf Gc {x.2.1} (pairedSet x.1)) := by
  simp [goodTriples, and_assoc]

/-- The chosen path of a good triple, from the source to the inner end of the exit pair. -/
noncomputable def triplePath (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : List (Fin N) :=
  clusterPath Gc x.1 x.2.1 x.2.2.1

/-- The weight `1 / |exits K|` of a good triple. -/
noncomputable def tripleWt (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : ℝ :=
  1 / ((exitPairs Gc (clusterOf Gc {x.2.1} (pairedSet x.1))).card : ℝ)

/-- The charged pairs: `(u, w)` adjacent with `u` paired and `w` free in `s`. -/
noncomputable def chargedPairs : Finset ((Fin N × Fin N) × (Fin N → Bool)) :=
  ((Finset.univ.filter fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2) ×ˢ Finset.univ).filter
    fun y => y.2 y.1.2 = true ∧ y.2 y.1.1 = false

theorem sum_chargedPairs (Y : (Fin N → Bool) → Fin N → ℝ) :
    ∑ y ∈ chargedPairs Gc, Y y.2 y.1.1 =
      ∑ uw ∈ Finset.univ.filter (fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2),
        ∑ s ∈ Finset.univ.filter (fun s => s uw.2 = true ∧ s uw.1 = false), Y s uw.1 := by
  simp only [chargedPairs, Finset.sum_filter, Finset.sum_product]

/-- Facts on a good triple: the source is paired, its cluster is good, the route and its path. -/
theorem goodTriple_facts {S : ℕ} {x : (Fin N → Bool) × Fin N × (Fin N × Fin N)} (hx : x ∈ goodTriples Gc S) :
    x.1 x.2.1 = false ∧ (clusterOf Gc {x.2.1} (pairedSet x.1)).card < S ∧
      x.2.2 ∈ exitPairs Gc (clusterOf Gc {x.2.1} (pairedSet x.1)) ∧
      IsRoute Gc x.1 x.2.1 (triplePath Gc x) x.2.2.2 ∧ (triplePath Gc x).getLast? = some x.2.2.1 ∧
      ∀ z ∈ triplePath Gc x, z ∈ clusterOf Gc {x.2.1} (pairedSet x.1) := by
  obtain ⟨hc, hS, he⟩ := (mem_goodTriples Gc).1 hx
  have hu : x.2.2.1 ∈ clusterOf Gc {x.2.1} (pairedSet x.1) := by
    simp only [exitPairs, Finset.mem_filter] at he
    exact he.2.1
  exact ⟨hc, hS, he, isRoute_clusterPath Gc hc he, (clusterPath_spec Gc hu).2.1,
    fun z hz => (clusterPath_mem Gc hc hu z hz).2⟩

/-- The exit count of a good cluster is positive and at least `hc` times its size. -/
theorem exits_pos {S : ℕ} {hc : ℝ} (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) {s : Fin N → Bool}
    {c : Fin N} (hS : (clusterOf Gc {c} (pairedSet s)).card < S) :
    hc * (clusterOf Gc {c} (pairedSet s)).card ≤ (exitPairs Gc (clusterOf Gc {c} (pairedSet s))).card ∧
      (0 : ℝ) < (exitPairs Gc (clusterOf Gc {c} (pairedSet s))).card := by
  have hne : (clusterOf Gc {c} (pairedSet s)).Nonempty :=
    ⟨c, subset_clusterOf Gc _ _ (Finset.mem_singleton_self c)⟩
  have h := hexp _ hne hS
  refine ⟨h, lt_of_lt_of_le (mul_pos hhc ?_) h⟩
  exact_mod_cast hne.card_pos

/-- Phase 1 key at level `L`: the charged pair and the pattern with the last `L` path vertices freed. -/
noncomputable def routeKey1 (L : ℕ) (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) :
    (Fin N × Fin N) × (Fin N → Bool) :=
  ((((triplePath Gc x).getD ((triplePath Gc x).length - 1 - L) x.2.1),
      ((triplePath Gc x).drop ((triplePath Gc x).length - L) ++ [x.2.2.2]).headD x.2.1),
    freeSet x.1 ((triplePath Gc x).drop ((triplePath Gc x).length - L)).toFinset)

/-- Phase 1 walk at level `L`: the last `L` path vertices and the exit. -/
noncomputable def routeWalk1 (L : ℕ) (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : List (Fin N) :=
  (triplePath Gc x).drop ((triplePath Gc x).length - L) ++ [x.2.2.2]

/-- Phase 2 key at level `j + 1`: the charged pair and the pattern with the first `j + 1` path vertices freed. -/
noncomputable def routeKey2 (j : ℕ) (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) :
    (Fin N × Fin N) × (Fin N → Bool) :=
  (((triplePath Gc x).getD (j + 1) x.2.1, ((triplePath Gc x).take (j + 1)).reverse.headD x.2.1),
    freeSet x.1 ((triplePath Gc x).take (j + 1)).toFinset)

/-- Phase 2 walk at level `j + 1`: the first `j + 1` path vertices, reversed. -/
noncomputable def routeWalk2 (j : ℕ) (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : List (Fin N) :=
  ((triplePath Gc x).take (j + 1)).reverse

/-- The phase 1 term of level `L` of a good triple (zero beyond the path length). -/
noncomputable def routeTerm1 (Y : (Fin N → Bool) → Fin N → ℝ) (L : ℕ)
    (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : ℝ :=
  if L < (triplePath Gc x).length then Y (routeKey1 Gc L x).2 (routeKey1 Gc L x).1.1 else 0

/-- The phase 2 term of level `j + 1` of a good triple (zero beyond the path length). -/
noncomputable def routeTerm2 (Y : (Fin N → Bool) → Fin N → ℝ) (j : ℕ)
    (x : (Fin N → Bool) × Fin N × (Fin N × Fin N)) : ℝ :=
  if j + 1 < (triplePath Gc x).length then Y (routeKey2 Gc j x).2 (routeKey2 Gc j x).1.1 else 0

/-! ### Fibre bounds -/

/-- A phase 1 fibre (fixed level `L`, key `y` and walk `ω`) has total weight at most `1 / hc`: the triples share the
pattern, the exit pair and the cluster `K` of the charged vertex, and their sources are distinct members of `K`. -/
theorem routePhase1_fibre {S : ℕ} {hc : ℝ} (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) (L : ℕ)
    (y : (Fin N × Fin N) × (Fin N → Bool)) (ω : List (Fin N))
    (Fb : Finset ((Fin N → Bool) × Fin N × (Fin N × Fin N)))
    (hFb : ∀ x ∈ Fb, x ∈ goodTriples Gc S ∧ L < (triplePath Gc x).length ∧ routeKey1 Gc L x = y ∧
      routeWalk1 Gc L x = ω) :
    ∑ x ∈ Fb, tripleWt Gc x ≤ 1 / hc := by
  rcases Fb.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0, Finset.sum_empty]
    positivity
  have hsame : ∀ x ∈ Fb, x.1 = x0.1 ∧ x.2.2 = x0.2.2 := by
    intro x hx
    obtain ⟨hxX, hxL, hxk, hxw⟩ := hFb x hx
    obtain ⟨hX0, hL0, hk0, hw0⟩ := hFb x0 hx0
    obtain ⟨-, -, -, hr, hl, -⟩ := goodTriple_facts Gc hxX
    obtain ⟨-, -, -, hr0, hl0, -⟩ := goodTriple_facts Gc hX0
    obtain ⟨-, -, -, hs, -, -⟩ := hr
    obtain ⟨-, -, -, hs0, -, -⟩ := hr0
    have hk := hxk.trans hk0.symm
    have hw := hxw.trans hw0.symm
    simp only [routeKey1, Prod.mk.injEq] at hk
    simp only [routeWalk1] at hw
    obtain ⟨h1, h2, h3⟩ := routePhase1_inj hs hs0 hl hl0 hxL hL0 x.2.1 x0.2.1 hk.1.1 hk.2 hw
    exact ⟨h1, Prod.ext h2 h3⟩
  have hclu : ∀ x ∈ Fb,
      clusterOf Gc {x.2.1} (pairedSet x.1) = clusterOf Gc {y.1.1} (pairedSet x0.1) := by
    intro x hx
    obtain ⟨hxX, hxL, hxk, -⟩ := hFb x hx
    obtain ⟨hc, -, -, -, -, hin⟩ := goodTriple_facts Gc hxX
    have hu'π : (routeKey1 Gc L x).1.1 ∈ triplePath Gc x :=
      list_getD_mem (show (triplePath Gc x).length - 1 - L < (triplePath Gc x).length by omega) x.2.1
    rw [hxk] at hu'π
    have hu' : y.1.1 ∈ clusterOf Gc {x.2.1} (pairedSet x.1) := hin _ hu'π
    have hu'p : y.1.1 ∈ pairedSet x.1 := by
      have := clusterOf_subset Gc _ _ hu'
      rw [Finset.mem_union, Finset.mem_singleton] at this
      rcases this with h | h
      · rw [h]
        exact mem_pairedSet.2 hc
      · exact h
    rw [← (hsame x hx).1]
    exact (clusterOf_singleton_eq Gc (mem_pairedSet.2 hc) hu'p hu').symm
  obtain ⟨-, hS0, -⟩ := (mem_goodTriples Gc).1 (hFb x0 hx0).1
  rw [hclu x0 hx0] at hS0
  obtain ⟨hexp0, hpos0⟩ := exits_pos Gc hexp hhc hS0
  calc ∑ x ∈ Fb, tripleWt Gc x ≤ (clusterOf Gc {y.1.1} (pairedSet x0.1)).card *
        (1 / ((exitPairs Gc (clusterOf Gc {y.1.1} (pairedSet x0.1))).card : ℝ)) := by
        refine sum_le_card_mul_of_injOn (f := fun x => x.2.1) ?_ ?_ ?_ (by positivity)
        · intro x hx
          rw [← hclu x hx]
          exact subset_clusterOf Gc _ _ (Finset.mem_singleton_self _)
        · intro x hx x' hx' hxx'
          obtain ⟨h1, h2⟩ := hsame x hx
          obtain ⟨h1', h2'⟩ := hsame x' hx'
          exact Prod.ext (h1.trans h1'.symm) (Prod.ext hxx' (h2.trans h2'.symm))
        · intro x hx
          simp only [tripleWt]
          rw [hclu x hx]
    _ ≤ 1 / hc := by
        rw [mul_one_div, div_le_div_iff₀ hpos0 hhc]
        linarith [hexp0]

/-- A phase 2 fibre (fixed level `j + 1`, key `y` and walk `ω`) has total weight at most `1`: the triples share the
pattern and the source, and their exit pairs are distinct exit pairs of the common cluster. -/
theorem routePhase2_fibre {S : ℕ} {hc : ℝ} (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) (j : ℕ)
    (y : (Fin N × Fin N) × (Fin N → Bool)) (ω : List (Fin N))
    (Fb : Finset ((Fin N → Bool) × Fin N × (Fin N × Fin N)))
    (hFb : ∀ x ∈ Fb, x ∈ goodTriples Gc S ∧ routeKey2 Gc j x = y ∧ routeWalk2 Gc j x = ω) :
    ∑ x ∈ Fb, tripleWt Gc x ≤ 1 := by
  rcases Fb.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0, Finset.sum_empty]
    exact zero_le_one
  have hsame : ∀ x ∈ Fb, x.1 = x0.1 ∧ x.2.1 = x0.2.1 := by
    intro x hx
    obtain ⟨hxX, hxk, hxw⟩ := hFb x hx
    obtain ⟨hX0, hk0, hw0⟩ := hFb x0 hx0
    obtain ⟨-, -, -, hr, -, -⟩ := goodTriple_facts Gc hxX
    obtain ⟨-, -, -, hr0, -, -⟩ := goodTriple_facts Gc hX0
    obtain ⟨hh, -, -, hs, -, -⟩ := hr
    obtain ⟨hh0, -, -, hs0, -, -⟩ := hr0
    have hk := hxk.trans hk0.symm
    have hw := hxw.trans hw0.symm
    simp only [routeKey2, Prod.mk.injEq] at hk
    simp only [routeWalk2] at hw
    exact routePhase2_inj hs hs0 hh hh0 j hk.2 hw
  obtain ⟨-, hS0, -⟩ := (mem_goodTriples Gc).1 (hFb x0 hx0).1
  obtain ⟨-, hpos0⟩ := exits_pos Gc hexp hhc hS0
  calc ∑ x ∈ Fb, tripleWt Gc x ≤ (exitPairs Gc (clusterOf Gc {x0.2.1} (pairedSet x0.1))).card *
        (1 / ((exitPairs Gc (clusterOf Gc {x0.2.1} (pairedSet x0.1))).card : ℝ)) := by
        refine sum_le_card_mul_of_injOn (f := fun x => x.2.2) ?_ ?_ ?_ (by positivity)
        · intro x hx
          obtain ⟨-, -, he⟩ := (mem_goodTriples Gc).1 (hFb x hx).1
          obtain ⟨h1, h2⟩ := hsame x hx
          rw [h1, h2] at he
          exact he
        · intro x hx x' hx' hxx'
          obtain ⟨h1, h2⟩ := hsame x hx
          obtain ⟨h1', h2'⟩ := hsame x' hx'
          exact Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm) hxx')
        · intro x hx
          obtain ⟨h1, h2⟩ := hsame x hx
          simp only [tripleWt]
          rw [h1, h2]
    _ = 1 := mul_one_div_cancel hpos0.ne'

/-- Phase 1 at level `L`: total weight at most `Δ ^ L / hc` per charged pair. -/
theorem routePhase1_le {S Δc : ℕ} {hc : ℝ} (hdeg : ∀ u, (Gc.neighborFinset u).card ≤ Δc)
    (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) (Y : (Fin N → Bool) → Fin N → ℝ) (hY : ∀ s u, 0 ≤ Y s u)
    (L : ℕ) :
    ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm1 Gc Y L x ≤
      (Δc : ℝ) ^ L * (1 / hc) * ∑ y ∈ chargedPairs Gc, Y y.2 y.1.1 := by
  have e : ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm1 Gc Y L x =
      ∑ x ∈ (goodTriples Gc S).filter (fun x => L < (triplePath Gc x).length),
        tripleWt Gc x * Y (routeKey1 Gc L x).2 (routeKey1 Gc L x).1.1 := by
    simp only [routeTerm1, mul_ite, mul_zero]
    rw [Finset.sum_filter]
  rw [e]
  have hfacts : ∀ x ∈ (goodTriples Gc S).filter (fun x => L < (triplePath Gc x).length),
      routeKey1 Gc L x ∈ chargedPairs Gc ∧ routeWalk1 Gc L x ∈ chainLists Gc L (routeKey1 Gc L x).1.2 := by
    intro x hx
    obtain ⟨hxX, hL⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, -, -, hr, -, -⟩ := goodTriple_facts Gc hxX
    obtain ⟨-, hch, hnd, hs, ⟨u, hlast, huw⟩, hw⟩ := hr
    obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ :=
      routePhase1_facts hch hnd hs hlast huw hw hL x.2.1 rfl rfl rfl
    refine ⟨?_, mem_chainLists Gc L _ _ f4 f5 f6⟩
    simp only [chargedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    exact ⟨f1, f2, f3⟩
  refine sum_mul_le_of_fibres (X := (goodTriples Gc S).filter (fun x => L < (triplePath Gc x).length))
    (T := chargedPairs Gc) (Ω := fun y => chainLists Gc L y.1.2) (g := routeKey1 Gc L)
    (o := routeWalk1 Gc L) (wt := tripleWt Gc) (F := fun y => Y y.2 y.1.1)
    (fun y _ => hY _ _) (by positivity) (fun x hx => (hfacts x hx).1) (fun x hx => (hfacts x hx).2)
    (fun y _ => by exact_mod_cast card_chainLists_le Gc hdeg L y.1.2) ?_
  intro y _ ω _
  refine routePhase1_fibre Gc hexp hhc L y ω _ fun x hx => ?_
  simp only [Finset.mem_filter] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩

/-- Phase 2 at level `j + 1`: total weight at most `Δ ^ j` per charged pair. -/
theorem routePhase2_le {S Δc : ℕ} {hc : ℝ} (hdeg : ∀ u, (Gc.neighborFinset u).card ≤ Δc)
    (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) (Y : (Fin N → Bool) → Fin N → ℝ) (hY : ∀ s u, 0 ≤ Y s u)
    (j : ℕ) :
    ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm2 Gc Y j x ≤
      (Δc : ℝ) ^ j * 1 * ∑ y ∈ chargedPairs Gc, Y y.2 y.1.1 := by
  have e : ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm2 Gc Y j x =
      ∑ x ∈ (goodTriples Gc S).filter (fun x => j + 1 < (triplePath Gc x).length),
        tripleWt Gc x * Y (routeKey2 Gc j x).2 (routeKey2 Gc j x).1.1 := by
    simp only [routeTerm2, mul_ite, mul_zero]
    rw [Finset.sum_filter]
  rw [e]
  have hfacts : ∀ x ∈ (goodTriples Gc S).filter (fun x => j + 1 < (triplePath Gc x).length),
      routeKey2 Gc j x ∈ chargedPairs Gc ∧ routeWalk2 Gc j x ∈ chainLists Gc j (routeKey2 Gc j x).1.2 := by
    intro x hx
    obtain ⟨hxX, hj⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, -, -, hr, -, -⟩ := goodTriple_facts Gc hxX
    obtain ⟨-, hch, hnd, hs, -, -⟩ := hr
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := routePhase2_facts (fun _ _ h => h.symm) hch hnd hs hj x.2.1 rfl rfl rfl
    refine ⟨?_, mem_chainLists Gc j _ _ f4 f5 f6⟩
    simp only [chargedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    exact ⟨f1, f2, f3⟩
  refine sum_mul_le_of_fibres (X := (goodTriples Gc S).filter (fun x => j + 1 < (triplePath Gc x).length))
    (T := chargedPairs Gc) (Ω := fun y => chainLists Gc j y.1.2) (g := routeKey2 Gc j)
    (o := routeWalk2 Gc j) (wt := tripleWt Gc) (F := fun y => Y y.2 y.1.1)
    (fun y _ => hY _ _) zero_le_one (fun x hx => (hfacts x hx).1) (fun x hx => (hfacts x hx).2)
    (fun y _ => by exact_mod_cast card_chainLists_le Gc hdeg j y.1.2) ?_
  intro y _ ω _
  refine routePhase2_fibre Gc hexp hhc j y ω _ fun x hx => ?_
  simp only [Finset.mem_filter] at hx
  exact ⟨hx.1.1, hx.2.1, hx.2.2⟩

/-! ### Proposition S -/

/-- The averaged route sums of the good triples, level by level. -/
theorem sum_tripleWt_routeSum (S : ℕ) (κ : ℝ) (Y : (Fin N → Bool) → Fin N → ℝ) :
    ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeSum κ Y x.1 (triplePath Gc x) =
      ∑ L ∈ range N, (2 * κ) ^ L * ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm1 Gc Y L x +
        ∑ i ∈ range N, (2 * κ) ^ (i + 1) * ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeTerm2 Gc Y i x := by
  have hlen : ∀ x ∈ goodTriples Gc S, (triplePath Gc x).length ≤ N := fun x hx => by
    obtain ⟨-, -, -, hr, -, -⟩ := goodTriple_facts Gc hx
    obtain ⟨-, -, hnd, -, -, -⟩ := hr
    simpa using hnd.length_le_card
  have e : ∀ x ∈ goodTriples Gc S, tripleWt Gc x * routeSum κ Y x.1 (triplePath Gc x) =
      ∑ L ∈ range N, (2 * κ) ^ L * (tripleWt Gc x * routeTerm1 Gc Y L x) +
        ∑ i ∈ range N, (2 * κ) ^ (i + 1) * (tripleWt Gc x * routeTerm2 Gc Y i x) := by
    intro x hx
    rw [routeSum_eq κ Y x.1 (triplePath Gc x) x.2.1 (hlen x hx), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun L _ => ?_
      simp only [routeTerm1, routeKey1]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [routeTerm2, routeKey2]
      ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  congr 1 <;> exact Finset.sum_comm

/-- **Congestion (Proposition S).** If every route of a good source `(s, c)` bounds `j s c` by `A` times its route
sum, small clusters expand (`ClusterExpGe`) and `8 Δc κ ≤ 1`, then the total of `j` over the good sources is at most
`A (4/3) (1/hc + 2κ)` times the sum of `Y s u` over adjacent pairs `(u, w)` with `u` paired and `w` free. -/
theorem sum_good_le_congestion {Δc S : ℕ} {hc κ A : ℝ} (hdeg : ∀ u, (Gc.neighborFinset u).card ≤ Δc)
    (hexp : ClusterExpGe Gc S hc) (hhc : 0 < hc) (hκ : 0 ≤ κ) (hκd : 8 * (Δc : ℝ) * κ ≤ 1) (hA : 0 ≤ A)
    (j Y : (Fin N → Bool) → Fin N → ℝ) (hj : ∀ s c, 0 ≤ j s c) (hY : ∀ s u, 0 ≤ Y s u)
    (hroute : ∀ s c π w, IsRoute Gc s c π w → j s c ≤ A * routeSum κ Y s π) :
    ∑ s, ∑ c ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S), j s c ≤
      A * (4 / 3) * (1 / hc + 2 * κ) *
        ∑ uw ∈ Finset.univ.filter (fun uw : Fin N × Fin N => Gc.Adj uw.1 uw.2),
          ∑ s ∈ Finset.univ.filter (fun s => s uw.2 = true ∧ s uw.1 = false), Y s uw.1 := by
  have _hj := hj
  rw [← sum_chargedPairs Gc Y]
  set Tot := ∑ y ∈ chargedPairs Gc, Y y.2 y.1.1 with hTot
  have hTot0 : 0 ≤ Tot := Finset.sum_nonneg fun y _ => hY _ _
  -- Step 1: average the route inequality uniformly over the exit pairs of the cluster.
  have step1 : ∑ s, ∑ c ∈ (pairedSet s).filter (fun c => (clusterOf Gc {c} (pairedSet s)).card < S), j s c ≤
      ∑ x ∈ goodTriples Gc S, tripleWt Gc x * (A * routeSum κ Y x.1 (triplePath Gc x)) := by
    rw [← sum_goodTriples Gc S]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c hc => ?_
    rw [Finset.mem_filter, mem_pairedSet] at hc
    exact le_sum_one_div_card_mul (exits_pos Gc hexp hhc hc.2).2 fun e he =>
      hroute s c _ _ (isRoute_clusterPath Gc hc.1 he)
  -- Step 2: the fibre bounds level by level, and the geometric series.
  have hr0 : 0 ≤ 2 * κ * (Δc : ℝ) := by positivity
  have hr1 : 2 * κ * (Δc : ℝ) ≤ 1 / 4 := by linarith
  have hG : ∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L ≤ 4 / 3 := by
    rw [Finset.range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  have step2 : ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeSum κ Y x.1 (triplePath Gc x) ≤
      (1 / hc + 2 * κ) * (∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L) * Tot := by
    rw [sum_tripleWt_routeSum]
    have e1 : ∑ L ∈ range N, (2 * κ) ^ L * ((Δc : ℝ) ^ L * (1 / hc) * Tot) =
        1 / hc * Tot * ∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [mul_pow]
      ring
    have e2 : ∑ i ∈ range N, (2 * κ) ^ (i + 1) * ((Δc : ℝ) ^ i * 1 * Tot) =
        2 * κ * Tot * ∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_pow]
      ring
    calc _ ≤ ∑ L ∈ range N, (2 * κ) ^ L * ((Δc : ℝ) ^ L * (1 / hc) * Tot) +
          ∑ i ∈ range N, (2 * κ) ^ (i + 1) * ((Δc : ℝ) ^ i * 1 * Tot) :=
          add_le_add
            (Finset.sum_le_sum fun L _ =>
              mul_le_mul_of_nonneg_left (routePhase1_le Gc hdeg hexp hhc Y hY L) (by positivity))
            (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (routePhase2_le Gc hdeg hexp hhc Y hY i) (by positivity))
      _ = (1 / hc + 2 * κ) * (∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L) * Tot := by
          rw [e1, e2]
          ring
  have hsum : ∑ x ∈ goodTriples Gc S, tripleWt Gc x * (A * routeSum κ Y x.1 (triplePath Gc x)) =
      A * ∑ x ∈ goodTriples Gc S, tripleWt Gc x * routeSum κ Y x.1 (triplePath Gc x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hpos : 0 ≤ 1 / hc + 2 * κ := by positivity
  calc _ ≤ _ := step1
    _ = _ := hsum
    _ ≤ A * ((1 / hc + 2 * κ) * (∑ L ∈ range N, (2 * κ * (Δc : ℝ)) ^ L) * Tot) :=
        mul_le_mul_of_nonneg_left step2 hA
    _ ≤ A * ((1 / hc + 2 * κ) * (4 / 3) * Tot) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hpos) hTot0) hA
    _ = A * (4 / 3) * (1 / hc + 2 * κ) * Tot := by ring

end Rqc
