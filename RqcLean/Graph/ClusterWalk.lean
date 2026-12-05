import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Clusters of a finite graph and walks inside them

For a finite simple graph `Gc` and vertex sets `A`, `B`, the cluster `clusterOf Gc A B` is the set of vertices
reachable from a vertex of `A` by a walk whose support lies in `A ∪ B` (`ReachIn`). This file collects the
walk combinatorics used for clusters of free and paired sites: simple paths inside a cluster, closed walks covering
a prescribed number of vertices of a connected set, the count of walks of a given length in a graph of bounded
degree, and the existence of a large connected part next to a set of at most two vertices.

## Main definitions

* `ReachIn Gc A B u`, `clusterOf Gc A B`: reachability from `A` through `A ∪ B`, and the reachable set;
* `freeSet s Z`, `pairedSet s`: a pattern `s : V → Bool` (`true` = free) with the sites of `Z` made free, and the
  set of paired (`false`) sites.

## Main results

* `subset_clusterOf`, `clusterOf_subset`, `clusterOf_mono`, `mem_clusterOf_of_mem_support`;
* `exists_path_in_cluster`: a vertex of `clusterOf Gc {a} B` is the end of a simple path from `a` inside
  `insert a B` (as a list of vertices);
* `exists_closedWalk_card`: a set `T ∋ w`, connected through walks inside `T`, with `m ≤ |T|`, contains the support
  of a closed walk from `w` of length `2 (m - 1)` whose support has exactly `m` elements;
* `card_walks_le`: at most `Δ ^ ℓ` walks of length `ℓ` start at a vertex of a graph of maximum degree `Δ`;
* `exists_big_part`: if the cluster of a set `A` of at most two vertices has at least `4 Δ s' + 4` members, then
  some neighbour `w ∈ B \ A` of `A` reaches at least `s'` vertices inside `B \ A`.
-/

namespace Rqc

open Finset SimpleGraph

/-! ### Patterns -/

section Patterns

variable {V : Type*}

/-- The pattern `s` (`s u = true` is "free") with the sites of `Z` made free. -/
def freeSet [DecidableEq V] (s : V → Bool) (Z : Finset V) : V → Bool := fun u => s u || decide (u ∈ Z)

/-- The paired (`false`) sites of a pattern. -/
def pairedSet [Fintype V] (s : V → Bool) : Finset V := Finset.univ.filter fun u => s u = false

theorem freeSet_apply [DecidableEq V] (s : V → Bool) (Z : Finset V) (u : V) :
    freeSet s Z u = (s u || decide (u ∈ Z)) := rfl

@[simp] theorem mem_pairedSet [Fintype V] {s : V → Bool} {u : V} : u ∈ pairedSet s ↔ s u = false := by
  simp [pairedSet]

end Patterns

variable {V : Type*} [Fintype V] [DecidableEq V] (Gc : SimpleGraph V)

/-! ### Clusters -/

/-- `u` is reachable from a member of `A` by a walk with support in `A ∪ B`. -/
def ReachIn (A B : Finset V) (u : V) : Prop :=
  ∃ a ∈ A, ∃ w : Gc.Walk a u, ∀ x ∈ w.support, x ∈ A ∪ B

/-- The set of vertices reachable from `A` through `A ∪ B`. -/
noncomputable def clusterOf (A B : Finset V) : Finset V := by
  classical exact Finset.univ.filter (ReachIn Gc A B)

theorem mem_clusterOf {A B : Finset V} {u : V} : u ∈ clusterOf Gc A B ↔ ReachIn Gc A B u := by
  simp [clusterOf]

theorem subset_clusterOf (A B : Finset V) : A ⊆ clusterOf Gc A B := fun a ha =>
  (mem_clusterOf Gc).2 ⟨a, ha, Walk.nil, by simp [ha]⟩

theorem clusterOf_subset (A B : Finset V) : clusterOf Gc A B ⊆ A ∪ B := fun u hu => by
  obtain ⟨a, _, p, hp⟩ := (mem_clusterOf Gc).1 hu
  exact hp u p.end_mem_support

theorem clusterOf_mono {A B B' : Finset V} (h : B ⊆ B') : clusterOf Gc A B ⊆ clusterOf Gc A B' :=
  fun u hu => by
    obtain ⟨a, ha, p, hp⟩ := (mem_clusterOf Gc).1 hu
    exact (mem_clusterOf Gc).2
      ⟨a, ha, p, fun x hx => (Finset.union_subset_union (Finset.Subset.refl A) h) (hp x hx)⟩

/-- Every vertex on a walk from `A` inside `A ∪ B` lies in the cluster. -/
theorem mem_clusterOf_of_mem_support {A B : Finset V} {a u x : V} (ha : a ∈ A) (p : Gc.Walk a u)
    (hp : ∀ z ∈ p.support, z ∈ A ∪ B) (hx : x ∈ p.support) : x ∈ clusterOf Gc A B :=
  (mem_clusterOf Gc).2
    ⟨a, ha, p.takeUntil x hx, fun z hz => hp z (p.support_takeUntil_subset_support hx hz)⟩

/-- **Paths in a cluster.** A vertex of the cluster of `{a}` is the end of a simple path from `a` (given as its
list of vertices) inside `insert a B`. -/
theorem exists_path_in_cluster {a u : V} {B : Finset V} (hu : u ∈ clusterOf Gc {a} B) :
    ∃ π : List V, π.head? = some a ∧ π.getLast? = some u ∧ π.IsChain Gc.Adj ∧ π.Nodup ∧
      ∀ x ∈ π, x ∈ insert a B := by
  obtain ⟨a', ha', p, hp⟩ := (mem_clusterOf Gc).1 hu
  rw [Finset.mem_singleton] at ha'
  subst ha'
  refine ⟨p.bypass.support, ?_, ?_, p.bypass.isChain_adj_support, p.bypass_isPath.support_nodup, ?_⟩
  · rw [← p.bypass.cons_tail_support, List.head?_cons]
  · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil]
    simp
  · intro x hx
    have hx' := hp x (p.support_bypass_subset_support hx)
    rw [Finset.mem_union, Finset.mem_singleton] at hx'
    rw [Finset.mem_insert]
    exact hx'

/-! ### Closed walks covering a connected set -/

omit [Fintype V] [DecidableEq V] in
/-- A walk from inside `S` to outside `S` crosses the boundary of `S` along an edge. -/
theorem exists_adj_exit {S : Finset V} {x v : V} (p : Gc.Walk x v) (hx : x ∈ S) (hv : v ∉ S) :
    ∃ x' ∈ S, ∃ y' ∉ S, Gc.Adj x' y' ∧ y' ∈ p.support := by
  induction p with
  | nil => exact absurd hx hv
  | @cons a b c h p ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x', hx', y', hy', hadj, hmem⟩ := ih hb hv
      exact ⟨x', hx', y', hy', hadj, by simp [hmem]⟩
    · exact ⟨a, hx, b, hb, h, by simp⟩

omit [Fintype V] in
/-- **Covering closed walks.** A set `T ∋ w`, connected through walks inside `T`, with `|T| ≥ m ≥ 1`, contains
the support of a closed walk from `w` of length `2 (m - 1)` whose support has exactly `m` elements. -/
theorem exists_closedWalk_card {w : V} {T : Finset V} (hw : w ∈ T)
    (hT : ∀ u ∈ T, ∃ ω : Gc.Walk w u, ∀ x ∈ ω.support, x ∈ T) {m : ℕ} (hm : 1 ≤ m) (hmT : m ≤ T.card) :
    ∃ ω : Gc.Walk w w, ω.length = 2 * (m - 1) ∧ ω.support.toFinset.card = m ∧ ∀ x ∈ ω.support, x ∈ T := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨Walk.nil, by simp, by simp, by simpa using hw⟩
    obtain ⟨ω, hlen, hcard, hsub⟩ := ih (by omega) (by omega)
    obtain ⟨v, hvT, hvS⟩ : ∃ v ∈ T, v ∉ ω.support.toFinset := by
      by_contra hcon
      push Not at hcon
      have hTS : T ⊆ ω.support.toFinset := fun z hz => hcon z hz
      have := Finset.card_le_card hTS
      omega
    obtain ⟨ρ, hρ⟩ := hT v hvT
    obtain ⟨x, hxS, y, hyS, hxy, hyρ⟩ :=
      exists_adj_exit Gc ρ (List.mem_toFinset.2 ω.start_mem_support) hvS
    have hx : x ∈ ω.support := List.mem_toFinset.1 hxS
    obtain ⟨p, q, rfl⟩ : ∃ (p : Gc.Walk w x) (q : Gc.Walk x w), ω = p.append q :=
      ⟨_, _, (ω.take_spec hx).symm⟩
    have hsupp : ∀ z, z ∈ (p.append (Walk.cons hxy (Walk.cons hxy.symm q))).support ↔
        z = y ∨ z ∈ (p.append q).support := by
      intro z
      simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rw [h]; exact q.start_mem_support))
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨p.append (Walk.cons hxy (Walk.cons hxy.symm q)), ?_, ?_, ?_⟩
    · simp only [Walk.length_append, Walk.length_cons] at hlen ⊢
      omega
    · have hfin : (p.append (Walk.cons hxy (Walk.cons hxy.symm q))).support.toFinset =
          insert y (p.append q).support.toFinset := by
        ext z
        rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset]
        exact hsupp z
      rw [hfin, Finset.card_insert_of_notMem hyS, hcard]
    · intro z hz
      rcases (hsupp z).1 hz with hzy | h
      · rw [hzy]
        exact hρ y hyρ
      · exact hsub z h

/-! ### Counting walks -/

/-- At most `Δ ^ ℓ` walks of length `ℓ` start at `w`, summed over the end vertex. -/
theorem sum_card_finsetWalkLength_le [DecidableRel Gc.Adj] {Δ : ℕ} (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ) (ℓ : ℕ) :
    ∀ w : V, ∑ u, (Gc.finsetWalkLength ℓ w u).card ≤ Δ ^ ℓ := by
  induction ℓ with
  | zero =>
    intro w
    rw [Finset.sum_eq_single w, pow_zero]
    · have e : ∀ r ∈ Gc.finsetWalkLength 0 w w, r = Walk.nil := fun r hr =>
        Walk.eq_nil_iff_nil.2 (Walk.length_eq_zero_iff.1 (mem_finsetWalkLength_iff.1 hr))
      exact Finset.card_le_one.2 fun p hp p' hp' => (e p hp).trans (e p' hp').symm
    · intro u _ hu
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun r hr =>
        hu (Walk.eq_of_length_eq_zero (mem_finsetWalkLength_iff.1 hr)).symm
    · intro h
      exact absurd (Finset.mem_univ w) h
  | succ ℓ ih =>
    intro w
    have key : ∀ u, (Gc.finsetWalkLength (ℓ + 1) w u).card ≤
        ∑ x : Gc.neighborSet w, (Gc.finsetWalkLength ℓ x u).card := by
      intro u
      simp only [SimpleGraph.finsetWalkLength]
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun x _ => (Finset.card_map _).le
    calc ∑ u, (Gc.finsetWalkLength (ℓ + 1) w u).card
        ≤ ∑ u, ∑ x : Gc.neighborSet w, (Gc.finsetWalkLength ℓ x u).card :=
          Finset.sum_le_sum fun u _ => key u
      _ = ∑ x : Gc.neighborSet w, ∑ u, (Gc.finsetWalkLength ℓ x u).card := Finset.sum_comm
      _ ≤ ∑ _x : Gc.neighborSet w, Δ ^ ℓ := Finset.sum_le_sum fun x _ => ih x
      _ = Gc.degree w * Δ ^ ℓ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, SimpleGraph.card_neighborSet_eq_degree]
      _ ≤ Δ * Δ ^ ℓ :=
          Nat.mul_le_mul (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg w) le_rfl
      _ = Δ ^ (ℓ + 1) := (pow_succ' Δ ℓ).symm

/-- At most `Δ ^ ℓ` walks of length `ℓ` from a vertex in a graph of maximum degree `Δ` (all end vertices
together, as a `Finset.sigma`). -/
theorem card_walks_le [DecidableRel Gc.Adj] {Δ : ℕ} (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ) (w : V) (ℓ : ℕ) :
    (Finset.univ.sigma fun u => Gc.finsetWalkLength ℓ w u).card ≤ Δ ^ ℓ := by
  rw [Finset.card_sigma]
  exact sum_card_finsetWalkLength_le Gc hdeg ℓ w

/-! ### A large connected part next to a small set -/

omit [Fintype V] in
/-- The part of a walk after its last visit of `A`: a walk from `A` to `u ∉ A` inside `A ∪ B` leaves `A` for the
last time along an edge `a w` and then stays in `B \ A`. -/
theorem exists_last_exit {A B : Finset V} : ∀ {x u : V} (p : Gc.Walk x u), u ∉ A →
    (∀ z ∈ p.support, z ∈ A ∪ B) → (∃ z ∈ p.support, z ∈ A) →
    ∃ a ∈ A, ∃ w, Gc.Adj a w ∧ ∃ q : Gc.Walk w u, ∀ z ∈ q.support, z ∈ B \ A := by
  intro x u p
  induction p with
  | nil =>
    intro hu _ hA'
    obtain ⟨z, hz, hzA⟩ := hA'
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz] at hzA
    exact absurd hzA hu
  | @cons a b c h p ih =>
    intro hu hsub hA'
    by_cases hp : ∃ z ∈ p.support, z ∈ A
    · exact ih hu (fun z hz => hsub z (by simp [hz])) hp
    · push Not at hp
      have haA : a ∈ A := by
        obtain ⟨z, hz, hzA⟩ := hA'
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with hza | hz
        · rw [hza] at hzA
          exact hzA
        · exact absurd hzA (hp z hz)
      refine ⟨a, haA, b, h, p, fun z hz => ?_⟩
      have hz' := hsub z (by simp [hz])
      rw [Finset.mem_union] at hz'
      exact Finset.mem_sdiff.2 ⟨hz'.resolve_left (hp z hz), hp z hz⟩

/-- **A large part next to a small set.** If the cluster of a set `A` of at most two vertices has at least
`4 Δ s' + 4` members, then some neighbour `w ∈ B \ A` of `A` reaches at least `s'` vertices through walks inside
`B \ A`: the set `T` of these vertices is connected through walks inside `T`. -/
theorem exists_big_part [DecidableRel Gc.Adj] {Δ s' : ℕ} (hdeg : ∀ v, (Gc.neighborFinset v).card ≤ Δ) {A B : Finset V}
    (hA : A.card ≤ 2) (hbig : 4 * Δ * s' + 4 ≤ (clusterOf Gc A B).card) :
    ∃ w ∉ A, (∃ a ∈ A, Gc.Adj a w) ∧ w ∈ B ∧ ∃ T : Finset V, w ∈ T ∧ T ⊆ B \ A ∧ s' ≤ T.card ∧
      ∀ u ∈ T, ∃ ω : Gc.Walk w u, ∀ x ∈ ω.support, x ∈ T := by
  obtain ⟨W, hW⟩ : ∃ W : Finset V,
      W = (A.biUnion fun a => Gc.neighborFinset a).filter (fun w => w ∈ B \ A) := ⟨_, rfl⟩
  have hWcard : W.card ≤ 2 * Δ := by
    rw [hW]
    calc ((A.biUnion fun a => Gc.neighborFinset a).filter (fun w => w ∈ B \ A)).card
        ≤ (A.biUnion fun a => Gc.neighborFinset a).card := Finset.card_filter_le _ _
      _ ≤ ∑ a ∈ A, (Gc.neighborFinset a).card := Finset.card_biUnion_le
      _ ≤ A.card * Δ := by
          simpa using
            Finset.sum_le_card_nsmul A (fun a => (Gc.neighborFinset a).card) Δ (fun a _ => hdeg a)
      _ ≤ 2 * Δ := Nat.mul_le_mul hA le_rfl
  have hcov : clusterOf Gc A B \ A ⊆ W.biUnion (fun w => clusterOf Gc {w} (B \ A)) := by
    intro u hu
    obtain ⟨huC, huA⟩ := Finset.mem_sdiff.1 hu
    obtain ⟨a, ha, p, hp⟩ := (mem_clusterOf Gc).1 huC
    obtain ⟨a', ha', w, hadj, q, hq⟩ := exists_last_exit Gc p huA hp ⟨a, p.start_mem_support, ha⟩
    have hwBA : w ∈ B \ A := hq w q.start_mem_support
    refine Finset.mem_biUnion.2 ⟨w, ?_, ?_⟩
    · rw [hW, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨⟨a', ha', by simpa using hadj⟩, hwBA⟩
    · exact (mem_clusterOf Gc).2
        ⟨w, Finset.mem_singleton_self w, q, fun z hz => Finset.mem_union_right _ (hq z hz)⟩
  by_contra hcon
  have hsmall : ∀ w ∈ W, (clusterOf Gc {w} (B \ A)).card < s' := by
    intro w hw
    by_contra hge
    push Not at hge
    rw [hW, Finset.mem_filter, Finset.mem_biUnion] at hw
    obtain ⟨⟨a, ha, haw⟩, hwBA⟩ := hw
    apply hcon
    refine ⟨w, (Finset.mem_sdiff.1 hwBA).2, ⟨a, ha, by simpa using haw⟩, (Finset.mem_sdiff.1 hwBA).1,
      clusterOf Gc {w} (B \ A), subset_clusterOf Gc _ _ (Finset.mem_singleton_self w), ?_, hge, ?_⟩
    · intro x hx
      have hx' := clusterOf_subset Gc _ _ hx
      rw [Finset.mem_union, Finset.mem_singleton] at hx'
      rcases hx' with hxw | hx'
      · rw [hxw]
        exact hwBA
      · exact hx'
    · intro u hu
      obtain ⟨a', ha', p, hp⟩ := (mem_clusterOf Gc).1 hu
      rw [Finset.mem_singleton] at ha'
      subst ha'
      exact ⟨p, fun x hx => mem_clusterOf_of_mem_support Gc (Finset.mem_singleton_self _) p hp hx⟩
  have h1 : (clusterOf Gc A B \ A).card ≤ W.card * s' := by
    calc (clusterOf Gc A B \ A).card
        ≤ (W.biUnion fun w => clusterOf Gc {w} (B \ A)).card := Finset.card_le_card hcov
      _ ≤ ∑ w ∈ W, (clusterOf Gc {w} (B \ A)).card := Finset.card_biUnion_le
      _ ≤ W.card * s' := by
          simpa using Finset.sum_le_card_nsmul W (fun w => (clusterOf Gc {w} (B \ A)).card) s'
            (fun w hw => (hsmall w hw).le)
  have h2 : (clusterOf Gc A B).card ≤ (clusterOf Gc A B \ A).card + A.card :=
    Finset.card_le_card_sdiff_add_card
  have h3 : W.card * s' ≤ 2 * (Δ * s') := (Nat.mul_le_mul hWcard le_rfl).trans_eq (mul_assoc 2 Δ s')
  rw [mul_assoc] at hbig
  omega

end Rqc
