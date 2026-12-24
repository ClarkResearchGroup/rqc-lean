import RqcLean.Graph.TreeListing
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Overlapping connected blocks of a bounded-degree graph, coloured with few colours

For a connected graph `G` on `n ≥ 2ℓ` sites with maximum degree at most `Δ` there are `m = n / ℓ - 1` blocks
`A_0, …, A_{m-1}` which cover the sites, have between `ℓ` and `12 ℓ` sites, are each connected by a set `Γ_i` of edges of
`G`, have pairwise disjoint sets `C_i ⊆ A_i ∩ A_{i+1}` of at least `ℓ` sites, and can be coloured with `4 Δ + 2` colours so
that two blocks of the same colour are disjoint.

The blocks are unions of the tree paths of the listing of a spanning tree (`Rqc.treeDown`): block `i` uses the jumps
between the positions `i ℓ, …, (i + 2) ℓ - 1` of the listing (the last one up to the end). Every block is a subtree,
so it has a highest site; an earlier block in the order of the depth of the highest site which meets a block contains
its highest site, and every site lies in at most `4 Δ + 2` blocks.

## Main results

* `exists_greedy_rank`: greedy colouring when every vertex has at most `d` neighbours of smaller or equal rank;
* `exists_listing_tree`: the listing of a spanning tree with jumps along tree edges, each used at most twice;
* **`exists_blockCover`**: the blocks;
* `exists_edgeColouring`: an edge colouring with `2 Δ + 1` colours.
-/

open Finset

namespace StrongKDesign

namespace Chosen

open Rqc

/-! ## Greedy colouring along a rank -/

/-- If every element has at most `d` neighbours of smaller or equal rank, then `d + 1` colours suffice. -/
theorem exists_greedy_rank {J : Type*} [DecidableEq J] (R : J → J → Prop) [DecidableRel R]
    (hR : ∀ i j, R i j → R j i) (rk : J → ℕ) (d : ℕ) :
    ∀ S : Finset J, (∀ i ∈ S, (S.filter fun j => j ≠ i ∧ R i j ∧ rk j ≤ rk i).card ≤ d) →
      ∃ c : J → Fin (d + 1), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → c i ≠ c j := by
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image rk hne
    obtain ⟨c, hc⟩ := ih (S.erase a) (erase_ssubset ha) fun i hi =>
      (card_le_card (filter_subset_filter _ (erase_subset a S))).trans (h i (mem_of_mem_erase hi))
    set N := S.filter fun j => j ≠ a ∧ R a j ∧ rk j ≤ rk a with hN
    have hlt : (N.image c).card < (univ : Finset (Fin (d + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (h a ha))
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have key : ∀ j ∈ S, j ≠ a → R a j → x ≠ c j := fun j hj hja hr e =>
      hx (mem_image.2 ⟨j, mem_filter.2 ⟨hj, hja, hr, hmax j hj⟩, e.symm⟩)
    refine ⟨Function.update c a x, fun i hi j hj hij hr => ?_⟩
    by_cases hia : i = a
    · subst hia
      rw [Function.update_self, Function.update_of_ne hij.symm]
      exact key j hj hij.symm hr
    by_cases hja : j = a
    · subst hja
      rw [Function.update_self, Function.update_of_ne hia]
      exact (key i hi hia (hR _ _ hr)).symm
    rw [Function.update_of_ne hia, Function.update_of_ne hja]
    exact hc i (mem_erase.2 ⟨hia, hi⟩) j (mem_erase.2 ⟨hja, hj⟩) hij hr

/-! ## Edge colouring -/

/-- The edges of a graph of maximum degree at most `Δ` can be coloured with `2 Δ + 1` colours so that two different
edges with a common site have different colours. -/
theorem exists_edgeColouring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ c : Sym2 V → Fin (2 * Δ + 1), ∀ z ∈ G.edgeSet, ∀ z' ∈ G.edgeSet, z ≠ z' → (∃ v, v ∈ z ∧ v ∈ z') →
      c z ≠ c z' := by
  classical
  obtain ⟨c, hc⟩ := exists_greedy_rank (fun z z' : Sym2 V => ∃ v, v ∈ z ∧ v ∈ z')
    (fun _ _ ⟨v, h, h'⟩ => ⟨v, h', h⟩) (fun _ => 0) (2 * Δ) G.edgeFinset fun z hz => by
      induction z using Sym2.ind with
      | _ a b =>
        have hsub : (G.edgeFinset.filter fun z' => z' ≠ s(a, b) ∧ (∃ v, v ∈ s(a, b) ∧ v ∈ z') ∧ 0 ≤ 0) ⊆
            G.incidenceFinset a ∪ G.incidenceFinset b := by
          intro z' hz'
          obtain ⟨hz'G, -, ⟨v, hv, hv'⟩, -⟩ := by simpa only [mem_filter] using hz'
          rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset]
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact Or.inl ⟨by simpa using hz'G, hv'⟩
          · exact Or.inr ⟨by simpa using hz'G, hv'⟩
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        rw [SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.card_incidenceFinset_eq_degree, two_mul]
        exact Nat.add_le_add (hΔ a) (hΔ b)
  exact ⟨c, fun z hz z' hz' h hv => hc z (by simpa using hz) z' (by simpa using hz') h hv⟩

/-! ## The listing of a spanning tree -/

section Listing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Rqc.exists_listing_cube` with the spanning tree kept: the jumps go along tree edges. -/
theorem exists_listing_tree {G : SimpleGraph V} (hG : G.Connected) :
    ∃ (r : V) (par : V → V) (dep : V → ℕ) (L : List V) (π : ℕ → List V), RootedTree r par dep ∧
      (∀ x, x ≠ r → G.Adj x (par x)) ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧
      (∀ j (hj : j + 1 < L.length), (π j).head? = some (L[j]'(by omega)) ∧ (π j).getLast? = some L[j + 1] ∧
        (π j).Nodup ∧ 2 ≤ (π j).length ∧ (π j).length ≤ 4 ∧ (π j).IsChain (TreeAdj r par)) ∧
      ∀ z : Sym2 V, ∑ j ∈ range (L.length - 1), (listEdges (π j)).count z ≤ 2 := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨par, dep, ht, hadj⟩ := exists_rootedTree hG r
  set F := (univ : Finset V).sup dep
  have hF : TreeFuel dep F r := fun y => (le_sup (mem_univ y)).trans (Nat.le_add_left _ _)
  set L := treeDown r par F r
  have hmem : ∀ y, y ∈ L := fun y => (ht.mem_treeDown F r hF y).2 (ht.isDesc_root y)
  have hJ : ∀ j (hj : j + 1 < L.length), TreeJump r par (L[j]'(by omega)) L[j + 1] :=
    List.isChain_iff_getElem.1 (ht.isChain_treeDown F r hF)
  let π : ℕ → List V := fun j => if hj : j + 1 < L.length then (hJ j hj).choose else []
  have hπ : ∀ j (hj : j + 1 < L.length), (π j).head? = some (L[j]'(by omega)) ∧
      (π j).getLast? = some L[j + 1] ∧ (π j).Nodup ∧ 2 ≤ (π j).length ∧ (π j).length ≤ 4 ∧
        (π j).IsChain (TreeAdj r par) := by
    intro j hj
    simp only [π, hj, dite_true]
    exact (hJ j hj).choose_spec
  refine ⟨r, par, dep, L, π, ht, hadj, ht.nodup_treeDown F r hF, hmem, hπ, fun z => ?_⟩
  by_cases hz : ∃ w, w ≠ r ∧ z = s(w, par w)
  · obtain ⟨w, hw, rfl⟩ := hz
    have hcross := card_filter_cross_le_two (P := IsDesc par w) (ht.isBlock_treeDown F r hF w)
    refine le_trans ?_ hcross
    rw [card_filter]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have hj' : j + 1 < L.length := by omega
    obtain ⟨h1, h2, h3, -, -, h6⟩ := hπ j hj'
    have hle := count_listEdges_le_one h3 s(w, par w)
    have hodd := odd_count_listEdges_iff (P := IsDesc par w) (fun a b h => ht.treeAdj_cross hw h) h6 h1 h2
    split_ifs with hc'
    · exact hle
    · have hc : ¬¬(IsDesc par w L[j] ↔ IsDesc par w L[j + 1]) := fun h => hc' ⟨hj', h⟩
      have : ¬Odd ((listEdges (π j)).count s(w, par w)) := fun h => hc (hodd.1 h)
      rw [Nat.odd_iff] at this
      omega
  · refine le_of_eq_of_le (sum_eq_zero fun j hj => ?_) (Nat.zero_le _)
    rw [mem_range] at hj
    have hj' : j + 1 < L.length := by omega
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨a, b, hab, rfl⟩ := exists_rel_of_mem_listEdges (hπ j hj').2.2.2.2.2 hm
    refine hz ?_
    rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, Sym2.eq_swap⟩

end Listing

/-! ## Subtrees and their highest sites -/

section Top

variable {V : Type*} {r : V} {par : V → V} {dep : V → ℕ}

theorem dep_iterate_le (ht : RootedTree r par dep) (y : V) : ∀ i, dep (par^[i] y) ≤ dep y ∧
    (par^[i] y ≠ y → dep (par^[i] y) < dep y) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : par^[i] y = r
    · rw [h, ht.par_root, ← h]
      exact ih
    · have := ht.dep_par _ h
      exact ⟨by omega, fun _ => by omega⟩

/-- `t ∈ U`, and `U` is closed under the parent map except at `t`. -/
def TreeTop (r : V) (par : V → V) (U : Finset V) (t : V) : Prop :=
  t ∈ U ∧ ∀ v ∈ U, v ≠ t → v ≠ r ∧ par v ∈ U

/-- A set connected by tree edges inside it has a highest site. -/
theorem exists_treeTop (ht : RootedTree r par dep) (hfin : ∀ x, ∃ i, par^[i] x = r) {U : Finset V}
    (hne : U.Nonempty)
    (hconn : ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (fun a b => TreeAdj r par a b ∧ b ∈ U) x y) :
    ∃ t, TreeTop r par U t := by
  obtain ⟨t, htU, hmin⟩ := U.exists_min_image dep hne
  refine ⟨t, htU, fun v hv hvt => ?_⟩
  have hvr : v ≠ r := by
    rintro rfl
    obtain ⟨i, hi⟩ := hfin t
    have := (dep_iterate_le ht t i).2
    rw [hi] at this
    exact absurd (this (Ne.symm hvt.symm)) (not_lt.2 (hmin _ hv))
  refine ⟨hvr, ?_⟩
  have htv : ¬ IsDesc par v t := by
    rintro ⟨i, hi⟩
    have := (dep_iterate_le ht t i).2
    rw [hi] at this
    exact absurd (this hvt) (not_lt.2 (hmin _ hv))
  have hpv : ¬ IsDesc par v (par v) := by
    rintro ⟨i, hi⟩
    have h1 := (dep_iterate_le ht (par v) i).1
    rw [hi] at h1
    have := ht.dep_par v hvr
    omega
  have key : ∀ x, Relation.ReflTransGen (fun a b => TreeAdj r par a b ∧ b ∈ U) x t → IsDesc par v x → par v ∈ U := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => absurd h htv
    | @head a b hab _ ih =>
      intro ha
      by_cases hb : IsDesc par v b
      · exact ih hb
      · have hc := ht.treeAdj_cross hvr hab.1
        have : s(a, b) = s(v, par v) := by
          by_contra hne'
          exact hb ((hc.2 hne').1 ha)
        rcases Sym2.eq_iff.1 this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.2
        · exact absurd ha hpv
  exact key v (hconn v hv t htU) (isDesc_refl v)

theorem TreeTop.exists_iterate (ht : RootedTree r par dep) {U : Finset V} {t : V} (h : TreeTop r par U t) :
    ∀ v ∈ U, ∃ i, par^[i] v = t ∧ ∀ j ≤ i, par^[j] v ∈ U := by
  intro v
  induction hd : dep v using Nat.strong_induction_on generalizing v with
  | _ d ih =>
    intro hv
    by_cases hvt : v = t
    · exact ⟨0, hvt, fun j hj => by rw [Nat.le_zero.1 hj]; exact hv⟩
    obtain ⟨hvr, hpv⟩ := h.2 v hv hvt
    have := ht.dep_par v hvr
    obtain ⟨i, hi, hU⟩ := ih (dep (par v)) (by omega) (par v) rfl hpv
    refine ⟨i + 1, by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
    cases j with
    | zero => exact hv
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hU j (by omega)

/-- If two subtrees meet, the one whose highest site is higher contains the highest site of the other. -/
theorem TreeTop.mem_of_inter (ht : RootedTree r par dep) {U U' : Finset V} {t t' v : V} (h : TreeTop r par U t)
    (h' : TreeTop r par U' t') (hv : v ∈ U) (hv' : v ∈ U') (hd : dep t' ≤ dep t) : t ∈ U' := by
  obtain ⟨i, hi, -⟩ := h.exists_iterate ht v hv
  obtain ⟨i', hi', hU'⟩ := h'.exists_iterate ht v hv'
  rcases le_or_gt i i' with hle | hlt
  · exact hi ▸ hU' i hle
  have e : par^[i - i'] t' = t := by
    rw [← hi', ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hi]
  have h2 := (dep_iterate_le ht t' (i - i')).2
  rw [e] at h2
  by_cases htt : t = t'
  · exact htt ▸ h'.1
  · exact absurd (h2 htt) (not_lt.2 hd)

end Top

/-! ## The blocks -/

/-- Overlapping blocks `A_i` of the sites, each connected by the edges `Γ_i`, with the shared sets `C_i ⊆ A_i ∩ A_{i+1}`
and a colouring in which blocks of the same colour are disjoint. -/
structure BlockCover {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ Δ M : ℕ) where
  /-- the blocks, in the spatial order -/
  A : Fin (M + 1) → Finset (Fin n)
  /-- the edges connecting a block -/
  Γ : Fin (M + 1) → Finset (Sym2 (Fin n))
  /-- the shared sets -/
  C : Fin M → Finset (Fin n)
  /-- the colouring -/
  col : Fin (M + 1) → Fin (4 * Δ + 2)
  cover : ∀ x, ∃ i, x ∈ A i
  card_lo : ∀ i, 2 * ℓ ≤ (A i).card
  card_hi : ∀ i, (A i).card ≤ 12 * ℓ
  sub_left : ∀ i, C i ⊆ A i.castSucc
  sub_right : ∀ i, C i ⊆ A i.succ
  card_shared : ∀ i, ℓ ≤ (C i).card
  disjoint : ∀ i i', i ≠ i' → Disjoint (C i) (C i')
  edge : ∀ i, ∀ z ∈ Γ i, z ∈ G.edgeSet ∧ ∀ x ∈ z, x ∈ A i
  conn : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable x y
  col_disjoint : ∀ i j, i ≠ j → col i = col j → Disjoint (A i) (A j)

/-- The end (exclusive) of the positions of block `i` of `m` blocks of tile size `ℓ` among `n` positions. -/
def blockEnd (n ℓ m i : ℕ) : ℕ := if i + 1 = m then n else (i + 2) * ℓ

/-- A position (or jump) lies in at most the two blocks `k - 1`, `k`. -/
theorem block_index {n ℓ m i j : ℕ} (hℓ : 1 ≤ ℓ) (hi : i < m) (h1 : i * ℓ ≤ j) (h2 : j < blockEnd n ℓ m i) :
    i = min (j / ℓ) (m - 1) ∨ i = min (j / ℓ) (m - 1) - 1 := by
  have hik : i ≤ j / ℓ := (Nat.le_div_iff_mul_le (by omega)).2 h1
  unfold blockEnd at h2
  split_ifs at h2 with h
  · omega
  · have : j / ℓ < i + 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
    omega

theorem card_blocks_of_pos {n ℓ m j : ℕ} (hℓ : 1 ≤ ℓ) (s : Finset (Fin m))
    (h : ∀ i ∈ s, i.1 * ℓ ≤ j ∧ j < blockEnd n ℓ m i.1) : s.card ≤ 2 := by
  set k := min (j / ℓ) (m - 1) with hk
  have : (s.image fun i : Fin m => i.1) ⊆ {k, k - 1} := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    rw [mem_insert, mem_singleton]
    exact block_index hℓ i.2 (h i hi).1 (h i hi).2
  have h2 := (card_le_card this).trans card_le_two
  rwa [card_image_of_injective _ Fin.val_injective] at h2

/-- **The blocks**: a connected graph on `n ≥ 2 ℓ` sites of maximum degree at most `Δ` has `n / ℓ - 1` blocks. -/
theorem exists_blockCover {n ℓ Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hℓ : 1 ≤ ℓ) (hn : 2 * ℓ ≤ n) :
    ∃ M, M + 2 = n / ℓ ∧ Nonempty (BlockCover G ℓ Δ M) := by
  classical
  have hdiv : 2 ≤ n / ℓ := (Nat.le_div_iff_mul_le (by omega)).2 hn
  obtain ⟨M, hM⟩ : ∃ M, M + 2 = n / ℓ := ⟨n / ℓ - 2, by omega⟩
  refine ⟨M, hM, ?_⟩
  obtain ⟨r, par, dep, L, π, ht, hadj, hnd, hmem, hπ, hcong⟩ := exists_listing_tree hG
  have hlen : L.length = n := by
    have h : L.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.2 (hmem x)
    rw [← List.toFinset_card_of_nodup hnd, h, card_univ, Fintype.card_fin]
  have hMn : (M + 2) * ℓ ≤ n := by rw [hM]; exact Nat.div_mul_le_self n ℓ
  have hnM : n < (M + 3) * ℓ := by
    rw [show M + 3 = n / ℓ + 1 by omega, add_one_mul]
    exact Nat.lt_div_mul_add (by omega)
  -- the positions of block `i`
  set e : ℕ → ℕ := fun i => blockEnd n ℓ (M + 1) i with he
  have hsize : ∀ i : Fin (M + 1), i.1 * ℓ + 2 * ℓ ≤ e i.1 ∧ e i.1 ≤ i.1 * ℓ + 3 * ℓ ∧ e i.1 ≤ n := by
    intro i
    have hi := i.2
    simp only [he, blockEnd]
    split_ifs with h
    · have hiM : i.1 = M := by omega
      rw [hiM]
      rw [add_mul] at hMn hnM
      omega
    · have h1 : (i.1 + 2) * ℓ ≤ (M + 2) * ℓ := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul] at h1 ⊢
      rw [add_mul] at h1 hMn
      omega
  set J : Fin (M + 1) → Finset ℕ := fun i => Finset.Ico (i.1 * ℓ) (e i.1 - 1) with hJ
  have hJn : ∀ i, ∀ j ∈ J i, j + 1 < L.length := by
    intro i j hj
    rw [hJ, mem_Ico] at hj
    have := (hsize i).2.2
    omega
  set A : Fin (M + 1) → Finset (Fin n) := fun i => (J i).biUnion fun j => (π j).toFinset with hA
  set Γ : Fin (M + 1) → Finset (Sym2 (Fin n)) := fun i => (J i).biUnion fun j => (listEdges (π j)).toFinset with hΓ
  have hmemA : ∀ i x, x ∈ A i ↔ ∃ j ∈ J i, x ∈ π j := by
    intro i x
    simp only [hA, mem_biUnion, List.mem_toFinset]
  -- the listed sites of a block
  have hpos : ∀ (i : Fin (M + 1)) (p : ℕ) (hp : p < L.length), i.1 * ℓ ≤ p → p < e i.1 → L[p] ∈ A i := by
    intro i p hp h1 h2
    rw [hmemA]
    have hs := (hsize i).1
    by_cases h : p < e i.1 - 1
    · have hj : p ∈ J i := by rw [hJ, mem_Ico]; exact ⟨h1, h⟩
      exact ⟨p, hj, List.mem_of_head? (hπ p (hJn i p hj)).1⟩
    · have hj : p - 1 ∈ J i := by
        rw [hJ, mem_Ico]
        omega
      refine ⟨p - 1, hj, List.mem_of_getLast? ?_⟩
      have h3 := (hπ (p - 1) (hJn i _ hj)).2.1
      have h4 : p - 1 + 1 = p := by omega
      simp only [h4] at h3
      exact h3
  set win : ℕ → ℕ → Finset (Fin n) := fun a c => (Finset.univ.filter fun t : Fin c => a + t.1 < L.length).biUnion
    fun t => if h : a + t.1 < L.length then {L[a + t.1]} else ∅ with hwin
  have hwinmem : ∀ a c x, x ∈ win a c ↔ ∃ p, ∃ hp : p < L.length, a ≤ p ∧ p < a + c ∧ L[p] = x := by
    intro a c x
    simp only [hwin, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht', hx⟩
      rw [dite_eq_left ht', mem_singleton] at hx
      exact ⟨a + t.1, ht', by omega, by have := t.2; omega, hx.symm⟩
    · rintro ⟨p, hp, h1, h2, rfl⟩
      have h3 : a + (p - a) = p := by omega
      refine ⟨⟨p - a, by omega⟩, by simpa [h3] using hp, ?_⟩
      simp [h3, hp]
  have hwincard : ∀ a c, a + c ≤ L.length → (win a c).card = c := by
    intro a c h
    have e1 : win a c = (univ : Finset (Fin c)).image fun t => L[a + t.1]'(by have := t.2; omega) := by
      ext x
      rw [hwinmem, mem_image]
      constructor
      · rintro ⟨p, hp, h1, h2, rfl⟩
        have h3 : a + (p - a) = p := by omega
        exact ⟨⟨p - a, by omega⟩, mem_univ _, by simp [h3]⟩
      · rintro ⟨t, -, rfl⟩
        exact ⟨a + t.1, by have := t.2; omega, by omega, by have := t.2; omega, rfl⟩
    rw [e1, card_image_of_injective, card_univ, Fintype.card_fin]
    intro s t hst
    have := (hnd.getElem_inj_iff).1 hst
    exact Fin.ext (by omega)
  have hwinA : ∀ (i : Fin (M + 1)) a c, i.1 * ℓ ≤ a → a + c ≤ e i.1 → win a c ⊆ A i := by
    intro i a c h1 h2 x hx
    obtain ⟨p, hp, h3, h4, rfl⟩ := (hwinmem _ _ _).1 hx
    exact hpos i p hp (by omega) (by omega)
  have hΓmem : ∀ i j, j ∈ J i → ∀ z ∈ listEdges (π j), z ∈ Γ i := by
    intro i j hj z hz
    rw [hΓ, mem_biUnion]
    exact ⟨j, hj, List.mem_toFinset.2 hz⟩
  have hedge : ∀ i, ∀ z ∈ Γ i, z ∈ G.edgeSet ∧ ∀ x ∈ z, x ∈ A i := by
    intro i z hz
    rw [hΓ, mem_biUnion] at hz
    obtain ⟨j, hj, hz⟩ := hz
    rw [List.mem_toFinset] at hz
    refine ⟨?_, fun x hx => (hmemA i x).2 ⟨j, hj, mem_of_mem_listEdges hz x hx⟩⟩
    obtain ⟨a, b, hab, rfl⟩ := exists_rel_of_mem_listEdges (hπ j (hJn i j hj)).2.2.2.2.2 hz
    rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact hadj a ha
    · exact (hadj b hb).symm
  -- connectivity
  have hchain : ∀ (i : Fin (M + 1)) (l : List (Fin n)), l.IsChain (TreeAdj r par) →
      (∀ z ∈ listEdges l, z ∈ Γ i) → ∀ a, l.head? = some a → ∀ x ∈ l,
        (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable a x := by
    intro i l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro hc hz a ha x hx
      obtain rfl : c = a := by simpa using ha
      cases l with
      | nil =>
        obtain rfl : x = c := by simpa using hx
        exact SimpleGraph.Reachable.refl _
      | cons d l =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact SimpleGraph.Reachable.refl _
        rw [List.isChain_cons_cons] at hc
        have hmemΓ : s(c, d) ∈ Γ i := hz _ (by simp)
        have hcd : c ≠ d := ((hedge i _ hmemΓ).1 : G.Adj c d).ne
        have h1 : (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Adj c d := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨hmemΓ, hcd⟩
        exact h1.reachable.trans (ih hc.2 (fun z h => hz z (by rw [listEdges_cons_cons]; exact List.mem_cons_of_mem _ h))
          d rfl x hx)
  have hconn : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable x y := by
    intro i
    have h0n : i.1 * ℓ < L.length := by
      have := (hsize i).1
      have := (hsize i).2.2
      omega
    set x₀ := L[i.1 * ℓ] with hx₀
    have hjump : ∀ j (hj : j ∈ J i), ∀ x ∈ π j,
        (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable (L[j]'(by have := hJn i j hj; omega)) x := by
      intro j hj x hx
      have h := hπ j (hJn i j hj)
      exact hchain i (π j) h.2.2.2.2.2 (hΓmem i j hj) _ h.1 x hx
    have hstart : ∀ t j (hj : j ∈ J i), j = i.1 * ℓ + t →
        (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable x₀
          (L[j]'(by have := hJn i j hj; omega)) := by
      intro t
      induction t with
      | zero =>
        intro j hj h
        rw [Nat.add_zero] at h
        subst h
        exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro j hj h
        have hj' : i.1 * ℓ + t ∈ J i := by
          simp only [hJ, mem_Ico] at hj ⊢
          omega
        refine (ih _ hj' rfl).trans ?_
        have h2 := hπ _ (hJn i _ hj')
        have h3 : i.1 * ℓ + t + 1 = j := by omega
        have h4 := h2.2.1
        simp only [h3] at h4
        exact hjump _ hj' _ (List.mem_of_getLast? h4)
    have hall : ∀ x ∈ A i, (SimpleGraph.fromEdgeSet (Γ i : Set (Sym2 (Fin n)))).Reachable x₀ x := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := (hmemA i x).1 hx
      have hj0 : i.1 * ℓ ≤ j := by
        simp only [hJ, mem_Ico] at hj
        exact hj.1
      exact (hstart (j - i.1 * ℓ) j hj (by omega)).trans (hjump j hj x hx)
    exact fun x hx y hy => (hall x hx).symm.trans (hall y hy)
  -- highest sites
  have hfin : ∀ x, ∃ i, par^[i] x = r := by
    intro x
    induction hd : dep x using Nat.strong_induction_on generalizing x with
    | _ d ih =>
      by_cases hx : x = r
      · exact ⟨0, hx⟩
      have := ht.dep_par x hx
      obtain ⟨i, hi⟩ := ih (dep (par x)) (by omega) (par x) rfl
      exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩
  have hcardlo : ∀ i, 2 * ℓ ≤ (A i).card := by
    intro i
    have h1 := (hsize i).1
    have h2 := (hsize i).2.2
    have h := card_le_card (hwinA i (i.1 * ℓ) (2 * ℓ) le_rfl h1)
    rwa [hwincard _ _ (by omega)] at h
  have htop : ∀ i, ∃ t, TreeTop r par (A i) t := by
    intro i
    refine exists_treeTop ht hfin (card_pos.1 (by have := hcardlo i; omega)) fun x hx y hy => ?_
    have h := (SimpleGraph.reachable_iff_reflTransGen x y).1 (hconn i x hx y hy)
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
    rw [SimpleGraph.fromEdgeSet_adj, mem_coe] at hab
    refine ⟨?_, (hedge i _ hab.1).2 b (Sym2.mem_mk_right a b)⟩
    have hz := hab.1
    rw [hΓ, mem_biUnion] at hz
    obtain ⟨j, hj, hz⟩ := hz
    obtain ⟨c, d, hcd, he⟩ := exists_rel_of_mem_listEdges (hπ j (hJn i j hj)).2.2.2.2.2 (List.mem_toFinset.1 hz)
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hcd, hcd.symm]
  choose top htop using htop
  -- every site lies in at most `4 Δ + 2` blocks
  have hmult : ∀ x, (univ.filter fun i => x ∈ A i).card ≤ 4 * Δ + 2 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.1 (hmem x)
    set S₀ := univ.filter fun i : Fin (M + 1) => i.1 * ℓ ≤ p ∧ p < e i.1 with hS₀
    set S : Fin n → Finset (Fin (M + 1)) := fun w =>
      univ.filter fun i => ∃ j ∈ J i, s(x, w) ∈ listEdges (π j) with hS
    have hsub : (univ.filter fun i => x ∈ A i) ⊆ S₀ ∪ (G.neighborFinset x).biUnion S := by
      intro i hi
      rw [mem_filter] at hi
      obtain ⟨j, hj, hx⟩ := (hmemA i x).1 hi.2
      rw [mem_union, mem_biUnion]
      have hjn := hJn i j hj
      have hj' : i.1 * ℓ ≤ j ∧ j < e i.1 - 1 := by simpa only [hJ, mem_Ico] using hj
      have h2 := (hπ j hjn).2.2.2.1
      -- `x` is on an edge of the jump
      have hz : ∃ z ∈ listEdges (π j), x ∈ z := by
        obtain ⟨a, ha, hax⟩ := List.mem_iff_getElem.1 hx
        by_cases h : a + 1 < (π j).length
        · refine ⟨s((π j)[a], (π j)[a + 1]), ?_, by rw [← hax]; exact Sym2.mem_mk_left _ _⟩
          have h' : a < (listEdges (π j)).length := by rw [length_listEdges]; omega
          rw [← getElem_listEdges (π j) a h']
          exact List.getElem_mem _
        · have h' : a - 1 < (listEdges (π j)).length := by rw [length_listEdges]; omega
          refine ⟨_, List.getElem_mem h', ?_⟩
          rw [getElem_listEdges (π j) (a - 1) h', Sym2.mem_iff]
          have h1 : a - 1 + 1 = a := by omega
          simp only [h1]
          exact Or.inr hax.symm
      obtain ⟨z, hz, hxz⟩ := hz
      right
      obtain ⟨w, rfl⟩ := hxz
      refine ⟨w, ?_, by simpa only [hS, mem_filter, mem_univ, true_and] using ⟨j, hj, hz⟩⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (hedge i _ (hΓmem i j hj _ hz)).1
    have h0 : S₀.card ≤ 2 := card_blocks_of_pos (n := n) (j := p) hℓ S₀ fun i hi => by
      simpa only [hS₀, mem_filter, mem_univ, true_and] using hi
    have h1 : ∀ w, (S w).card ≤ 4 := by
      intro w
      set T := (range (L.length - 1)).filter fun j => s(x, w) ∈ listEdges (π j) with hT
      have hT2 : T.card ≤ 2 := by
        refine le_trans ?_ (hcong s(x, w))
        rw [hT, card_filter]
        refine sum_le_sum fun j _ => ?_
        split_ifs with h
        · exact List.count_pos_iff.2 h
        · exact Nat.zero_le _
      have hsub2 : S w ⊆ T.biUnion fun j => univ.filter fun i => j ∈ J i := by
        intro i hi
        simp only [hS, mem_filter, mem_univ, true_and] at hi
        obtain ⟨j, hj, hz⟩ := hi
        rw [mem_biUnion]
        refine ⟨j, ?_, mem_filter.2 ⟨mem_univ _, hj⟩⟩
        rw [hT, mem_filter, mem_range]
        exact ⟨by have := hJn i j hj; omega, hz⟩
      refine (card_le_card hsub2).trans (card_biUnion_le.trans ?_)
      refine le_trans (sum_le_card_nsmul T _ 2 fun j _ => ?_) (by rw [smul_eq_mul]; omega)
      refine card_blocks_of_pos (n := n) (j := j) hℓ _ fun i hi => ?_
      have h := (mem_filter.1 hi).2
      simp only [hJ, mem_Ico] at h
      exact ⟨h.1, by have := h.2; simp only [he] at this; omega⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h2 : ((G.neighborFinset x).biUnion S).card ≤ 4 * Δ := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 fun w _ => h1 w).trans ?_)
      rw [smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
      exact Nat.mul_le_mul_left _ (hΔ x)
    omega
  obtain ⟨col, hcol⟩ := exists_greedy_rank (fun i j => ¬ Disjoint (A i) (A j))
    (fun i j h h' => h h'.symm) (fun i => dep (top i)) (4 * Δ + 1) univ fun i _ => by
      have hsub : (univ.filter fun j => j ≠ i ∧ ¬ Disjoint (A i) (A j) ∧ dep (top j) ≤ dep (top i)) ⊆
          (univ.filter fun j => top i ∈ A j).erase i := by
        intro j hj
        obtain ⟨-, hji, hd, hle⟩ := by simpa only [mem_filter] using hj
        obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 hd
        exact mem_erase.2 ⟨hji, mem_filter.2 ⟨mem_univ _, (htop i).mem_of_inter ht (htop j) hv hv' hle⟩⟩
      refine (card_le_card hsub).trans ?_
      have hmemi : i ∈ univ.filter fun j => top i ∈ A j := by
        rw [mem_filter]
        exact ⟨mem_univ _, (htop i).1⟩
      rw [card_erase_of_mem hmemi]
      have := hmult (top i)
      omega
  refine ⟨{ A := A, Γ := Γ, C := fun i => win ((i.1 + 1) * ℓ) ℓ, col := col, cover := ?_, card_lo := hcardlo,
            card_hi := ?_, sub_left := ?_, sub_right := ?_, card_shared := ?_, disjoint := ?_, edge := hedge,
            conn := hconn, col_disjoint := ?_ }⟩
  · intro x
    obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.1 (hmem x)
    have hk : min (p / ℓ) M < M + 1 := by omega
    refine ⟨⟨min (p / ℓ) M, hk⟩, hpx ▸ hpos _ p hp ?_ ?_⟩
    · exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self p ℓ)
    · simp only [he, blockEnd]
      split_ifs with h
      · omega
      · have h1 : p < p / ℓ * ℓ + ℓ := Nat.lt_div_mul_add (by omega)
        rw [min_eq_left (by omega : p / ℓ ≤ M), add_mul]
        omega
  · intro i
    refine le_trans card_biUnion_le ?_
    refine (sum_le_card_nsmul _ _ 4 fun j hj => ?_).trans ?_
    · exact (List.toFinset_card_le _).trans (hπ j (hJn i j hj)).2.2.2.2.1
    · have h1 := (hsize i).2.1
      rw [smul_eq_mul, hJ, Nat.card_Ico]
      omega
  · intro i
    have h1 := (hsize i.castSucc).1
    refine hwinA _ _ _ ?_ ?_
    · exact Nat.mul_le_mul_right _ (by simp)
    · rw [Fin.val_castSucc] at h1 ⊢
      rw [add_mul, one_mul]
      omega
  · intro i
    have h1 := (hsize i.succ).1
    rw [Fin.val_succ] at h1
    refine hwinA _ _ _ ?_ ?_
    · rw [Fin.val_succ]
    · rw [Fin.val_succ]
      omega
  · intro i
    have h1 := (hsize i.castSucc).1
    have h2 := (hsize i.castSucc).2.2
    rw [Fin.val_castSucc] at h1 h2
    have h3 : i.1 * ℓ + 2 * ℓ ≤ L.length := by omega
    rw [hwincard _ _ (by rw [add_mul, one_mul]; omega)]
  · intro i i' hii
    refine disjoint_left.2 fun x hx hx' => hii ?_
    obtain ⟨p, hp, h1, h2, hpx⟩ := (hwinmem _ _ _).1 hx
    obtain ⟨p', hp', h1', h2', hpx'⟩ := (hwinmem _ _ _).1 hx'
    have hpp : p = p' := (hnd.getElem_inj_iff).1 (hpx.trans hpx'.symm)
    subst hpp
    have key : ∀ a : ℕ, (a + 1) * ℓ ≤ p → p < (a + 1) * ℓ + ℓ → p / ℓ = a + 1 := fun a u v =>
      Nat.div_eq_of_lt_le u (by rw [add_mul (a + 1), one_mul]; exact v)
    have := (key _ h1 h2).symm.trans (key _ h1' h2')
    exact Fin.ext (by omega)
  · intro i j hij hc
    by_contra h
    exact hcol i (mem_univ _) j (mem_univ _) hij h hc

end Chosen

end StrongKDesign
