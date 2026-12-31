import Designs.Graphs.EdgeWeight
import Misc.Designs.Sharpenings.HubGraph.Defs

/-!
# Hub graphs

**`hubWeight : HubWeight`**. The hub has `h ≈ (L/K) n` sites. The other sites are split into `K` cliques of almost equal size, and
`h/K` sites of each clique, its doors, are joined to all sites of the hub. For large `K` almost all edges are inside the cliques.

* `massIn_reW`, `restrictW_reW`, `rateTo_reW`: the uniform law on the edges, restricted to a set of sites, in terms of the
  number `pairsIn` of adjacent pairs and the number `nbrs` of neighbours.
* `card_hub`, `card_door`, `card_other`, `pairsIn_le`, `nbrs_hub`, `nbrs_out_ge`: the counts for the hub graph.
* `SizeParams`: the inequalities between the sizes. `robust_hubGraph`: the hub graph for given sizes.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-- The clique of a site outside the hub `{x | x < h}`: the remainder of `x - h` modulo `K`. -/
def cliqueOf (h K : ℕ) (x : Fin n) : ℕ := (x.val - h) % K

/-- The site `x` outside the hub is a door: one of the first `d` sites of its clique. -/
def IsDoor (h d K : ℕ) (x : Fin n) : Prop := h ≤ x.val ∧ (x.val - h) / K < d

/-- The hub graph with `h` hub sites, `K` cliques and `d` doors in each clique. -/
def hubGraph (n h d K : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val < h ∧ y.val < h) ∨ (x.val < h ∧ IsDoor h d K y) ∨ (y.val < h ∧ IsDoor h d K x) ∨
    (h ≤ x.val ∧ h ≤ y.val ∧ cliqueOf h K x = cliqueOf h K y))
  symm := ⟨fun x y => by
    rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h2 | h2 | h2 | h2
    · exact Or.inl ⟨h2.2, h2.1⟩
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨h2.2.1, h2.1, h2.2.2.symm⟩))⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The blocks: the hub (block 0), the doors of the clique `i` (block `1 + 2 i`) and its other sites (block `2 + 2 i`). -/
def hubBlk (h d K : ℕ) (hK : 0 < K) (x : Fin n) : Fin (1 + 2 * K) :=
  if x.val < h then ⟨0, by omega⟩
  else ⟨1 + 2 * cliqueOf h K x + (if (x.val - h) / K < d then 0 else 1), by
    have h1 : (x.val - h) % K < K := Nat.mod_lt _ hK
    unfold cliqueOf
    split_ifs <;> omega⟩

private theorem hub_adj_iff {h d K : ℕ} {x y : Fin n} : (hubGraph n h d K).Adj x y ↔
    x ≠ y ∧ ((x.val < h ∧ y.val < h) ∨ (x.val < h ∧ IsDoor h d K y) ∨ (y.val < h ∧ IsDoor h d K x) ∨
      (h ≤ x.val ∧ h ≤ y.val ∧ cliqueOf h K x = cliqueOf h K y)) := Iff.rfl

theorem isHubGraph_hubGraph {h d K : ℕ} (hh : 0 < h) (hd : 0 < d) (hK : 2 ≤ K) (hn : h + K * (d + 1) ≤ n) :
    IsHubGraph (hubGraph n h d K) (univ.filter fun x => x.val < h) := by
  have hKd : h + K * d + K ≤ n := by
    have e : K * (d + 1) = K * d + K := by ring
    rw [e] at hn
    omega
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val < h := ⟨⟨0, by omega⟩, hh⟩
  have hub : ∀ x : Fin n, x.val < h → (hubGraph n h d K).Reachable z x := by
    intro x hx
    by_cases e : z = x
    · subst e
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hub_adj_iff.2 ⟨e, Or.inl ⟨hz, hx⟩⟩)
  have door : ∀ x : Fin n, IsDoor h d K x → (hubGraph n h d K).Reachable z x := by
    intro x hx
    refine SimpleGraph.Adj.reachable (hub_adj_iff.2 ⟨fun e => ?_, Or.inr (Or.inl ⟨hz, hx⟩)⟩)
    have h1 := hx.1
    rw [← e] at h1
    omega
  have notHub : ∀ x : Fin n, x ∉ (univ.filter fun x : Fin n => x.val < h) → ¬ x.val < h :=
    fun x hx h1 => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨z, fun x => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hx : x.val < h
    · exact hub x hx
    by_cases hx' : IsDoor h d K x
    · exact door x hx'
    -- the first site of the clique of `x` is a door
    obtain ⟨c, hc⟩ : ∃ c, c = (x.val - h) % K := ⟨_, rfl⟩
    have hcK : c < K := by
      rw [hc]
      exact Nat.mod_lt _ (by omega)
    have hlt : h + c < n := by omega
    have hy : IsDoor h d K (⟨h + c, hlt⟩ : Fin n) := by
      refine ⟨Nat.le_add_right h c, ?_⟩
      change (h + c - h) / K < d
      rw [Nat.add_sub_cancel_left, Nat.div_eq_of_lt hcK]
      exact hd
    refine (door _ hy).trans (SimpleGraph.Adj.reachable (hub_adj_iff.2 ⟨fun e => hx' ?_, ?_⟩))
    · rw [← e]
      exact hy
    · refine Or.inr (Or.inr (Or.inr ⟨Nat.le_add_right h c, not_lt.1 hx, ?_⟩))
      change (h + c - h) % K = (x.val - h) % K
      rw [Nat.add_sub_cancel_left, hc, Nat.mod_mod]
  · intro x hx y hy hxy
    exact hub_adj_iff.2 ⟨hxy, Or.inl ⟨(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2⟩⟩
  · intro x y w hx hy hw hxy hyw hne
    have hx' := notHub x hx
    have hy' := notHub y hy
    have hw' := notHub w hw
    have k : ∀ a b : Fin n, ¬ a.val < h → ¬ b.val < h → (hubGraph n h d K).Adj a b →
        cliqueOf h K a = cliqueOf h K b := by
      intro a b ha hb hab
      rcases (hub_adj_iff.1 hab).2 with h1 | h1 | h1 | h1
      · exact absurd h1.1 ha
      · exact absurd h1.1 ha
      · exact absurd h1.1 hb
      · exact h1.2.2
    exact hub_adj_iff.2 ⟨hne, Or.inr (Or.inr (Or.inr ⟨not_lt.1 hx', not_lt.1 hw',
      (k x y hx' hy' hxy).trans (k y w hy' hw' hyw)⟩))⟩
  · have h1 : h < n := by omega
    have h2 : h + 1 < n := by omega
    refine ⟨⟨h, h1⟩, ⟨h + 1, h2⟩, fun h3 => ?_, fun h3 => ?_, fun h3 => ?_, fun h3 => ?_⟩
    · have h4 : h < h := (Finset.mem_filter.1 h3).2
      omega
    · have h4 : h + 1 < h := (Finset.mem_filter.1 h3).2
      omega
    · have h4 : h = h + 1 := congrArg Fin.val h3
      omega
    · rcases (hub_adj_iff.1 h3).2 with h4 | h4 | h4 | h4
      · have h5 : h < h := h4.1
        omega
      · have h5 : h < h := h4.1
        omega
      · have h5 : h + 1 < h := h4.1
        omega
      · have h5 : (h - h) % K = (h + 1 - h) % K := h4.2.2
        rw [Nat.sub_self, Nat.zero_mod, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : 1 < K)] at h5
        omega

/-! ## The uniform law on the edges, restricted to a set of sites -/

private theorem sum_ite_mem_univ (A : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ j, (if j ∈ A then f j else 0) = ∑ j ∈ A, f j := by
  have h1 : ∑ j ∈ A, (if j ∈ A then f j else 0) = ∑ j, (if j ∈ A then f j else 0) :=
    Finset.sum_subset (Finset.subset_univ A) fun j _ hj => ite_eq_right hj
  rw [← h1]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left hj

/-- The sum over the edges between `x` and `A`. -/
private theorem sum_ends (W : Fin N → Fin N → ℝ) (h0 : ∀ i, W i i = 0) (hs : ∀ i j, W i j = W j i) (x : Fin N)
    (A : Finset (Fin N)) :
    ∑ e : Edge N, (if (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) then W e.1.1 e.1.2 else 0) =
      2 * ∑ j ∈ A, W x j := by
  have h1 : ∑ e : Edge N, (if (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) then W e.1.1 e.1.2 else 0) =
      ∑ i, ∑ j, (if (i = x ∧ j ∈ A) ∨ (j = x ∧ i ∈ A) then W i j else 0) :=
    StrongDesign.sum_edge (fun i j : Fin N => if (i = x ∧ j ∈ A) ∨ (j = x ∧ i ∈ A) then W i j else 0)
      fun i => by simp [h0]
  have h2 : ∀ i j, (if (i = x ∧ j ∈ A) ∨ (j = x ∧ i ∈ A) then W i j else 0) =
      (if i = x then (if j ∈ A then W i j else 0) else 0) + (if j = x then (if i ∈ A then W i j else 0) else 0) := by
    intro i j
    by_cases hi : i = x
    · by_cases hj : j = x
      · have h3 : W i j = 0 := by
          rw [hi, hj]
          exact h0 x
        rw [h3]
        simp
      · simp [hi, hj]
    · by_cases hj : j = x
      · simp [hi, hj]
      · simp [hi, hj]
  have b1 : ∑ i, ∑ j, (if i = x then (if j ∈ A then W i j else 0) else 0) = ∑ j ∈ A, W x j := by
    refine Eq.trans (Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => ite_eq_right hi) ?_
    refine Eq.trans ?_ (sum_ite_mem_univ A fun j => W x j)
    exact Finset.sum_congr rfl fun j _ => ite_eq_left rfl
  have b2 : ∑ i, ∑ j, (if j = x then (if i ∈ A then W i j else 0) else 0) = ∑ j ∈ A, W x j := by
    refine Eq.trans ?_ (sum_ite_mem_univ A fun j => W x j)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans (Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun j _ hj => ite_eq_right hj) ?_
    refine Eq.trans (ite_eq_left (rfl : x = x)) ?_
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact hs i x
    · simp only [hi, ↓reduceIte]
  have h3 : ∑ i, ∑ j, (if (i = x ∧ j ∈ A) ∨ (j = x ∧ i ∈ A) then W i j else 0) =
      ∑ i, ∑ j, ((if i = x then (if j ∈ A then W i j else 0) else 0) +
        (if j = x then (if i ∈ A then W i j else 0) else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j
  have h4 : ∑ i, ∑ j, ((if i = x then (if j ∈ A then W i j else 0) else 0) +
      (if j = x then (if i ∈ A then W i j else 0) else 0)) =
      ∑ i, ∑ j, (if i = x then (if j ∈ A then W i j else 0) else 0) +
        ∑ i, ∑ j, (if j = x then (if i ∈ A then W i j else 0) else 0) := by
    simp only [Finset.sum_add_distrib]
  rw [h1, h3, h4, b1, b2]
  ring

private theorem siteRate_eq_rateTo (w : Edge N → ℝ) (x : Fin N) : siteRate w x = rateTo w x univ := by
  unfold siteRate rateTo
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : Ends x e ↔ (e.1.1 = x ∧ e.1.2 ∈ (univ : Finset (Fin N))) ∨ (e.1.2 = x ∧ e.1.1 ∈ (univ : Finset (Fin N))) :=
    ⟨fun h => h.elim (fun h => Or.inl ⟨h, Finset.mem_univ _⟩) fun h => Or.inr ⟨h, Finset.mem_univ _⟩,
      fun h => h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1⟩
  exact if_congr h rfl rfl

section Restricted

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin N ↪ Fin n)

/-- The number of the ordered pairs of adjacent sites among the sites `s`. -/
private def pairsIn : ℝ := ∑ i, ∑ j, if G.Adj (s i) (s j) then 1 else 0

/-- The number of the neighbours of the site `x` in `A`. -/
private def nbrs (x : Fin N) (A : Finset (Fin N)) : ℝ := ∑ j ∈ A, if G.Adj (s x) (s j) then 1 else 0

private theorem massIn_reW : massIn (reW G) s = pairsIn G s * (1 / (2 * (reE G : ℝ))) := by
  have h : massIn (reW G) s = ∑ i, ∑ j, (if G.Adj (s i) (s j) then 1 / (2 * (reE G : ℝ)) else 0) :=
    StrongDesign.sum_edge (fun i j : Fin N => if G.Adj (s i) (s j) then 1 / (2 * (reE G : ℝ)) else 0)
      fun i => ite_eq_right G.irrefl
  rw [h]
  unfold pairsIn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : G.Adj (s i) (s j)
  · rw [ite_eq_left hij, ite_eq_left hij, one_mul]
  · rw [ite_eq_right hij, ite_eq_right hij, zero_mul]

private theorem restrictW_reW (hE : 0 < reE G) (e : Edge N) :
    restrictW (reW G) s e = if G.Adj (s e.1.1) (s e.1.2) then 1 / pairsIn G s else 0 := by
  have hE' : (0 : ℝ) < 2 * (reE G : ℝ) := mul_pos two_pos (Nat.cast_pos.2 hE)
  change (if G.Adj (s e.1.1) (s e.1.2) then 1 / (2 * (reE G : ℝ)) else 0) / massIn (reW G) s = _
  rw [massIn_reW]
  by_cases h : G.Adj (s e.1.1) (s e.1.2)
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := mul_div_mul_right (1 : ℝ) (pairsIn G s) (one_div_pos.2 hE').ne'
    rw [one_mul] at h1
    exact h1
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

private theorem rateTo_reW (hE : 0 < reE G) (x : Fin N) (A : Finset (Fin N)) :
    rateTo (restrictW (reW G) s) x A = 2 / pairsIn G s * nbrs G s x A := by
  have hs : ∀ i j : Fin N, (if G.Adj (s i) (s j) then 1 / pairsIn G s else 0) =
      if G.Adj (s j) (s i) then 1 / pairsIn G s else 0 := by
    intro i j
    by_cases h : G.Adj (s i) (s j)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  have h1 := sum_ends (fun i j : Fin N => if G.Adj (s i) (s j) then 1 / pairsIn G s else 0)
    (fun i => ite_eq_right G.irrefl) hs x A
  have h2 : rateTo (restrictW (reW G) s) x A =
      ∑ e : Edge N, (if (e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A) then
        (if G.Adj (s e.1.1) (s e.1.2) then 1 / pairsIn G s else 0) else 0) := by
    unfold rateTo
    exact Finset.sum_congr rfl fun e _ => by rw [restrictW_reW G s hE]
  refine h2.trans (h1.trans ?_)
  unfold nbrs
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj (s x) (s j)
  · simp only [h, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte, mul_zero]

private theorem nbrs_mono (x : Fin N) {A B : Finset (Fin N)} (h : A ⊆ B) : nbrs G s x A ≤ nbrs G s x B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ => by split_ifs <;> norm_num

private theorem nbrs_eq_card (x : Fin N) (A : Finset (Fin N)) :
    nbrs G s x A = ((A.filter fun j => G.Adj (s x) (s j)).card : ℝ) := by
  unfold nbrs
  rw [Finset.sum_boole]

private theorem pairsIn_eq_sum_nbrs : pairsIn G s = ∑ i, nbrs G s i univ := rfl

end Restricted

private theorem sum_comp_le (s : Fin N ↪ Fin n) {g : Fin n → ℝ} (h0 : ∀ x, 0 ≤ g x) : ∑ i, g (s i) ≤ ∑ x, g x := by
  rw [← Finset.sum_map univ s g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h0 x

/-! ## Counting sites -/

private theorem card_le_of_val {B : Finset (Fin n)} (f : Fin n → ℕ) {r : ℕ} (h1 : ∀ x ∈ B, f x < r)
    (h2 : ∀ x ∈ B, ∀ y ∈ B, f x = f y → x = y) : B.card ≤ r := by
  have h3 : B.card ≤ (range r).card := by
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (h1 x (Finset.mem_coe.1 hx)))
    · exact h2 x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hxy
  rwa [Finset.card_range] at h3

private theorem le_card_of_fun {B : Finset (Fin n)} {r : ℕ} (g : ℕ → ℕ)
    (h1 : ∀ j, j < r → ∃ hj : g j < n, (⟨g j, hj⟩ : Fin n) ∈ B) (h2 : ∀ j j', g j = g j' → j = j') : r ≤ B.card := by
  have h3 : (range r).image g ⊆ B.image Fin.val := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hlt, hB⟩ := h1 j (Finset.mem_range.1 hj)
    exact Finset.mem_image.2 ⟨⟨g j, hlt⟩, hB, rfl⟩
  have hg : Set.InjOn g ((range r : Finset ℕ) : Set ℕ) := fun j _ j' _ h => h2 j j' h
  have h4 : ((range r).image g).card = r := by
    rw [Finset.card_image_of_injOn hg, Finset.card_range]
  have h5 := (Finset.card_le_card h3).trans Finset.card_image_le
  omega

private theorem mem_cell {blk : Fin N → Fin m} {b : Fin m} {x : Fin N} : x ∈ cell blk b ↔ blk x = b := by
  simp [cell]

private theorem val_of_mem_cell {blk : Fin N → Fin m} {v : ℕ} {hv : v < m} {x : Fin N} (h : x ∈ cell blk ⟨v, hv⟩) :
    (blk x).val = v := by
  have h1 : (blk x).val = (⟨v, hv⟩ : Fin m).val := by rw [mem_cell.1 h]
  exact h1

private theorem sum_card_cell (blk : Fin N → Fin m) : ∑ b, (cell blk b).card = N := by
  have h1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (f := blk) (t := univ)
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact h1.symm

/-- The sites of a block that are among the sites `s`. -/
private theorem card_cell_restrict (blk : Fin n → Fin m) (s : Fin N ↪ Fin n) {δ : ℝ} {b : Fin m}
    (h : ((cell blk b \ univ.map s).card : ℝ) ≤ δ * (cell blk b).card) :
    (1 - δ) * ((cell blk b).card : ℝ) ≤ ((cell (fun i => blk (s i)) b).card : ℝ) := by
  have h1 : (cell (fun i => blk (s i)) b).map s = cell blk b ∩ univ.map s := by
    ext x
    rw [Finset.mem_map, Finset.mem_inter, Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨mem_cell.2 ((mem_cell (blk := fun i => blk (s i))).1 hj), j, Finset.mem_univ j, rfl⟩
    · rintro ⟨hx, j, -, rfl⟩
      exact ⟨j, mem_cell.2 (mem_cell.1 hx), rfl⟩
  have h2 := Finset.card_inter_add_card_sdiff (cell blk b) (univ.map s)
  rw [← h1, Finset.card_map] at h2
  have h3 : ((cell (fun i => blk (s i)) b).card : ℝ) + ((cell blk b \ univ.map s).card : ℝ) = (cell blk b).card := by
    exact_mod_cast h2
  linarith only [h, h3]

/-! ## The blocks of the hub graph -/

section Blocks

variable {h d K : ℕ} (hK : 0 < K)

private theorem hubBlk_hub {x : Fin n} (hx : x.val < h) : (hubBlk h d K hK x).val = 0 := by
  have e : hubBlk h d K hK x = ⟨0, by omega⟩ := ite_eq_left hx
  exact congrArg Fin.val e

private theorem hubBlk_out {x : Fin n} (hx : ¬ x.val < h) :
    (hubBlk h d K hK x).val = 1 + 2 * ((x.val - h) % K) + (if (x.val - h) / K < d then 0 else 1) := by
  have h1 : 1 + 2 * ((x.val - h) % K) + (if (x.val - h) / K < d then 0 else 1) < 1 + 2 * K := by
    have h2 : (x.val - h) % K < K := Nat.mod_lt _ hK
    split_ifs <;> omega
  have e : hubBlk h d K hK x = ⟨1 + 2 * ((x.val - h) % K) + (if (x.val - h) / K < d then 0 else 1), h1⟩ :=
    ite_eq_right hx
  exact congrArg Fin.val e

/-- A site in one of the two blocks of the clique `i`. -/
private theorem out_of_blk {x : Fin n} {i : ℕ}
    (e : (hubBlk h d K hK x).val = 1 + 2 * i ∨ (hubBlk h d K hK x).val = 1 + 2 * i + 1) :
    ¬ x.val < h ∧ cliqueOf h K x = i := by
  by_cases hx : x.val < h
  · rw [hubBlk_hub hK hx] at e
    exfalso
    omega
  · refine ⟨hx, ?_⟩
    change (x.val - h) % K = i
    rw [hubBlk_out hK hx] at e
    generalize (x.val - h) % K = A at e ⊢
    split_ifs at e <;> omega

/-- A site in the block of the doors of the clique `i`. -/
private theorem door_of_blk {x : Fin n} {i : ℕ} (e : (hubBlk h d K hK x).val = 1 + 2 * i) : IsDoor h d K x := by
  have h1 := out_of_blk hK (Or.inl e)
  refine ⟨not_lt.1 h1.1, ?_⟩
  rw [hubBlk_out hK h1.1] at e
  by_contra h2
  rw [ite_eq_right h2] at e
  omega

/-- The block of a site determines everything about it that matters for the graph. -/
private theorem blk_data {x x' : Fin n} (e : hubBlk h d K hK x = hubBlk h d K hK x') :
    (x.val < h → x'.val < h) ∧ (h ≤ x.val → h ≤ x'.val) ∧
      (h ≤ x.val → cliqueOf h K x = cliqueOf h K x') ∧ (IsDoor h d K x → IsDoor h d K x') := by
  have e' := congrArg Fin.val e
  by_cases hx : x.val < h
  · have hx' : x'.val < h := by
      by_contra h1
      rw [hubBlk_hub hK hx, hubBlk_out hK h1] at e'
      omega
    exact ⟨fun _ => hx', fun h1 => absurd hx (not_lt.2 h1), fun h1 => absurd hx (not_lt.2 h1),
      fun h1 => absurd hx (not_lt.2 h1.1)⟩
  · have hx' : ¬ x'.val < h := by
      intro h1
      rw [hubBlk_hub hK h1, hubBlk_out hK hx] at e'
      omega
    rw [hubBlk_out hK hx, hubBlk_out hK hx'] at e'
    have h2 : (x.val - h) % K = (x'.val - h) % K ∧ ((x.val - h) / K < d → (x'.val - h) / K < d) := by
      generalize (x.val - h) % K = A at e' ⊢
      generalize (x'.val - h) % K = B at e' ⊢
      by_cases h3 : (x.val - h) / K < d
      · by_cases h4 : (x'.val - h) / K < d
        · rw [ite_eq_left h3, ite_eq_left h4] at e'
          exact ⟨by omega, fun _ => h4⟩
        · rw [ite_eq_left h3, ite_eq_right h4] at e'
          exfalso
          omega
      · by_cases h4 : (x'.val - h) / K < d
        · rw [ite_eq_right h3, ite_eq_left h4] at e'
          exfalso
          omega
        · rw [ite_eq_right h3, ite_eq_right h4] at e'
          exact ⟨by omega, fun h5 => absurd h5 h3⟩
    exact ⟨fun h1 => absurd h1 hx, fun _ => not_lt.1 hx', fun _ => h2.1, fun h1 => ⟨not_lt.1 hx', h2.2 h1.2⟩⟩

private theorem adj_of_blk {x y x' y' : Fin n} (e1 : hubBlk h d K hK x = hubBlk h d K hK x')
    (e2 : hubBlk h d K hK y = hubBlk h d K hK y') (hne : x' ≠ y') (hxy : (hubGraph n h d K).Adj x y) :
    (hubGraph n h d K).Adj x' y' := by
  obtain ⟨a1, a2, a3, a4⟩ := blk_data hK e1
  obtain ⟨b1, b2, b3, b4⟩ := blk_data hK e2
  refine hub_adj_iff.2 ⟨hne, ?_⟩
  rcases (hub_adj_iff.1 hxy).2 with h1 | h1 | h1 | h1
  · exact Or.inl ⟨a1 h1.1, b1 h1.2⟩
  · exact Or.inr (Or.inl ⟨a1 h1.1, b4 h1.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b1 h1.1, a4 h1.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a2 h1.1, b2 h1.2.1, (a3 h1.1).symm.trans (h1.2.2.trans (b3 h1.2.1))⟩))

private theorem site_div_mod {c i : ℕ} (hi : i < K) :
    (h + (K * c + i) - h) / K = c ∧ (h + (K * c + i) - h) % K = i := by
  have hK' : 0 < K := by omega
  have e : h + (K * c + i) - h = i + K * c := by omega
  rw [e]
  constructor
  · rw [Nat.add_mul_div_left _ _ hK', Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- The hub has `h` sites. -/
private theorem card_hub (hn : h ≤ n) (h0 : 0 < 1 + 2 * K) :
    h ≤ (cell (hubBlk (n := n) h d K hK) ⟨0, h0⟩).card := by
  refine le_card_of_fun (fun j => j) (fun j hj => ⟨lt_of_lt_of_le hj hn, mem_cell.2 (Fin.ext ?_)⟩) fun _ _ e => e
  exact hubBlk_hub hK (x := ⟨j, lt_of_lt_of_le hj hn⟩) hj

/-- Every clique has `d` doors. -/
private theorem card_door (hn : h + K * d ≤ n) {i : ℕ} (hi : i < K) (h0 : 1 + 2 * i < 1 + 2 * K) :
    d ≤ (cell (hubBlk (n := n) h d K hK) ⟨1 + 2 * i, h0⟩).card := by
  refine le_card_of_fun (fun j => h + (K * j + i)) (fun j hj => ?_) fun j j' e => ?_
  · have h1 : K * (j + 1) ≤ K * d := Nat.mul_le_mul_left K hj
    have h2 : K * (j + 1) = K * j + K := by ring
    have hlt : h + (K * j + i) < n := by omega
    refine ⟨hlt, mem_cell.2 (Fin.ext ?_)⟩
    obtain ⟨e1, e2⟩ := site_div_mod (h := h) (c := j) hi
    refine (hubBlk_out hK (x := ⟨h + (K * j + i), hlt⟩) (not_lt.2 (Nat.le_add_right _ _))).trans ?_
    change 1 + 2 * ((h + (K * j + i) - h) % K) + (if (h + (K * j + i) - h) / K < d then 0 else 1) = 1 + 2 * i
    rw [e1, e2, ite_eq_left hj, add_zero]
  · have e' : h + (K * j + i) = h + (K * j' + i) := e
    exact Nat.eq_of_mul_eq_mul_left hK (by omega)

/-- The other sites of a clique. -/
private theorem card_other {i : ℕ} (hi : i < K) (h0 : 1 + 2 * i + 1 < 1 + 2 * K) :
    (n - h) / K - d ≤ (cell (hubBlk (n := n) h d K hK) ⟨1 + 2 * i + 1, h0⟩).card := by
  refine le_card_of_fun (fun j => h + (K * (d + j) + i)) (fun j hj => ?_) fun j j' e => ?_
  · have h1 : K * (d + j + 1) ≤ K * ((n - h) / K) := Nat.mul_le_mul_left K (by omega)
    have h2 : K * (d + j + 1) = K * (d + j) + K := by ring
    have h3 : (n - h) / K * K ≤ n - h := Nat.div_mul_le_self _ _
    have h4 : K * ((n - h) / K) = (n - h) / K * K := Nat.mul_comm _ _
    have hlt : h + (K * (d + j) + i) < n := by omega
    refine ⟨hlt, mem_cell.2 (Fin.ext ?_)⟩
    obtain ⟨e1, e2⟩ := site_div_mod (h := h) (c := d + j) hi
    refine (hubBlk_out hK (x := ⟨h + (K * (d + j) + i), hlt⟩) (not_lt.2 (Nat.le_add_right _ _))).trans ?_
    change 1 + 2 * ((h + (K * (d + j) + i) - h) % K) + (if (h + (K * (d + j) + i) - h) / K < d then 0 else 1) =
      1 + 2 * i + 1
    rw [e1, e2, ite_eq_right (by omega : ¬ d + j < d)]
  · have e' : h + (K * (d + j) + i) = h + (K * (d + j') + i) := e
    have h1 : d + j = d + j' := Nat.eq_of_mul_eq_mul_left hK (by omega)
    omega

end Blocks

/-! ## Upper bounds for the number of neighbours -/

section Upper

variable {h d K : ℕ}

private def hubSet (n h : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < h

private def doorSet (n h d K : ℕ) : Finset (Fin n) := univ.filter fun x => h ≤ x.val ∧ (x.val - h) / K < d

private def cliqueSet (h K : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => h ≤ y.val ∧ (y.val - h) % K = (x.val - h) % K

private theorem mem_hubSet {x : Fin n} : x ∈ hubSet n h ↔ x.val < h := by simp [hubSet]

private theorem mem_doorSet {x : Fin n} : x ∈ doorSet n h d K ↔ IsDoor h d K x := by simp [doorSet, IsDoor]

private theorem mem_cliqueSet {x y : Fin n} :
    y ∈ cliqueSet h K x ↔ h ≤ y.val ∧ (y.val - h) % K = (x.val - h) % K := by simp [cliqueSet]

private theorem card_hubSet_le : (hubSet n h).card ≤ h :=
  card_le_of_val Fin.val (fun _ hx => mem_hubSet.1 hx) fun _ _ _ _ e => Fin.ext e

private theorem card_doorSet_le (hK : 0 < K) : (doorSet n h d K).card ≤ K * d := by
  refine card_le_of_val (fun x => x.val - h) (fun x hx => ?_) fun x hx y hy e => Fin.ext ?_
  · have h1 := (Nat.div_lt_iff_lt_mul hK).1 (mem_doorSet.1 hx).2
    rw [Nat.mul_comm d K] at h1
    exact h1
  · have h1 := (mem_doorSet.1 hx).1
    have h2 := (mem_doorSet.1 hy).1
    have h3 : x.val - h = y.val - h := e
    omega

private theorem card_cliqueSet_le (x : Fin n) : (cliqueSet h K x).card ≤ (n - h) / K + 1 := by
  refine card_le_of_val (fun y => (y.val - h) / K) (fun y _ => ?_) fun y hy z hz e => Fin.ext ?_
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right y.isLt.le h))
  · obtain ⟨h1, h2⟩ := mem_cliqueSet.1 hy
    obtain ⟨h3, h4⟩ := mem_cliqueSet.1 hz
    have e' : (y.val - h) / K = (z.val - h) / K := e
    have h5 := Nat.div_add_mod (y.val - h) K
    have h6 := Nat.div_add_mod (z.val - h) K
    rw [e', h2] at h5
    rw [h4] at h6
    have h7 : y.val - h = z.val - h := h5.symm.trans h6
    omega

variable [DecidableRel (hubGraph n h d K).Adj]

/-- The number of the neighbours of a site. -/
private theorem sum_adj_le (hK : 0 < K) (hd : K * d ≤ h) (x : Fin n) :
    ∑ y, (if (hubGraph n h d K).Adj x y then (1 : ℝ) else 0) ≤
      (if x ∈ hubSet n h then 2 * (h : ℝ) else 0) + (if x ∈ doorSet n h d K then (h : ℝ) else 0) +
        (((n - h) / K : ℕ) + 1 : ℝ) := by
  have c1 : ((hubSet n h).card : ℝ) ≤ h := by exact_mod_cast card_hubSet_le (n := n) (h := h)
  have c2 : ((doorSet n h d K).card : ℝ) ≤ h := by exact_mod_cast (card_doorSet_le (n := n) (h := h) hK).trans hd
  have c3 : ((cliqueSet h K x).card : ℝ) ≤ ((n - h) / K : ℕ) + 1 := by exact_mod_cast card_cliqueSet_le (h := h) (K := K) x
  have c4 : (0 : ℝ) ≤ ((n - h) / K : ℕ) := Nat.cast_nonneg _
  have c5 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  rw [Finset.sum_boole]
  by_cases hx : x.val < h
  · have h1 : (univ.filter fun y => (hubGraph n h d K).Adj x y) ⊆ hubSet n h ∪ doorSet n h d K := by
      intro y hy
      rcases (hub_adj_iff.1 (Finset.mem_filter.1 hy).2).2 with h2 | h2 | h2 | h2
      · exact Finset.mem_union_left _ (mem_hubSet.2 h2.2)
      · exact Finset.mem_union_right _ (mem_doorSet.2 h2.2)
      · exact Finset.mem_union_left _ (mem_hubSet.2 h2.1)
      · exact absurd hx (not_lt.2 h2.1)
    have h2 : ((univ.filter fun y => (hubGraph n h d K).Adj x y).card : ℝ) ≤
        (hubSet n h).card + (doorSet n h d K).card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (if x ∈ hubSet n h then 2 * (h : ℝ) else 0) = 2 * h := ite_eq_left (mem_hubSet.2 hx)
    have h4 : (0 : ℝ) ≤ if x ∈ doorSet n h d K then (h : ℝ) else 0 := by
      split_ifs
      · exact c5
      · exact le_rfl
    rw [h3]
    linarith only [h2, h4, c1, c2, c4]
  · have h3 : (if x ∈ hubSet n h then 2 * (h : ℝ) else 0) = 0 := ite_eq_right fun h' => hx (mem_hubSet.1 h')
    rw [h3]
    by_cases hx' : x ∈ doorSet n h d K
    · have h1 : (univ.filter fun y => (hubGraph n h d K).Adj x y) ⊆ hubSet n h ∪ cliqueSet h K x := by
        intro y hy
        rcases (hub_adj_iff.1 (Finset.mem_filter.1 hy).2).2 with h2 | h2 | h2 | h2
        · exact absurd h2.1 hx
        · exact absurd h2.1 hx
        · exact Finset.mem_union_left _ (mem_hubSet.2 h2.1)
        · exact Finset.mem_union_right _ (mem_cliqueSet.2 ⟨h2.2.1, h2.2.2.symm⟩)
      have h2 : ((univ.filter fun y => (hubGraph n h d K).Adj x y).card : ℝ) ≤
          (hubSet n h).card + (cliqueSet h K x).card := by
        exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      rw [ite_eq_left hx']
      linarith only [h2, c1, c3]
    · have h1 : (univ.filter fun y => (hubGraph n h d K).Adj x y) ⊆ cliqueSet h K x := by
        intro y hy
        rcases (hub_adj_iff.1 (Finset.mem_filter.1 hy).2).2 with h2 | h2 | h2 | h2
        · exact absurd h2.1 hx
        · exact absurd h2.1 hx
        · exact absurd (mem_doorSet.2 h2.2) hx'
        · exact mem_cliqueSet.2 ⟨h2.2.1, h2.2.2.symm⟩
      have h2 : ((univ.filter fun y => (hubGraph n h d K).Adj x y).card : ℝ) ≤ (cliqueSet h K x).card := by
        exact_mod_cast Finset.card_le_card h1
      rw [ite_eq_right hx']
      linarith only [h2, c3]

/-- The number of the adjacent pairs. -/
private theorem pairsIn_le (hK : 0 < K) (hd : K * d ≤ h) (s : Fin N ↪ Fin n) :
    pairsIn (hubGraph n h d K) s ≤ 3 * (h : ℝ) ^ 2 + n * (((n - h) / K : ℕ) + 1 : ℝ) := by
  have h0 : ∀ x y : Fin n, (0 : ℝ) ≤ if (hubGraph n h d K).Adj x y then 1 else 0 := fun x y => by
    split_ifs <;> norm_num
  have h1 : pairsIn (hubGraph n h d K) s ≤ ∑ i, ∑ y, if (hubGraph n h d K).Adj (s i) y then 1 else 0 :=
    Finset.sum_le_sum fun i _ => sum_comp_le s (g := fun y => if (hubGraph n h d K).Adj (s i) y then 1 else 0)
      fun y => h0 (s i) y
  have h2 : ∑ i, ∑ y, (if (hubGraph n h d K).Adj (s i) y then (1 : ℝ) else 0) ≤
      ∑ x, ∑ y, if (hubGraph n h d K).Adj x y then 1 else 0 :=
    sum_comp_le s (g := fun x => ∑ y, if (hubGraph n h d K).Adj x y then 1 else 0)
      fun x => Finset.sum_nonneg fun y _ => h0 x y
  have h3 := Finset.sum_le_sum fun (x : Fin n) (_ : x ∈ univ) => sum_adj_le (d := d) hK hd x
  have h4 : ∑ x : Fin n, ((if x ∈ hubSet n h then 2 * (h : ℝ) else 0) + (if x ∈ doorSet n h d K then (h : ℝ) else 0) +
      (((n - h) / K : ℕ) + 1 : ℝ)) = (hubSet n h).card * (2 * (h : ℝ)) + (doorSet n h d K).card * (h : ℝ) +
        n * (((n - h) / K : ℕ) + 1 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_mem_univ (hubSet n h) fun _ => 2 * (h : ℝ),
      sum_ite_mem_univ (doorSet n h d K) fun _ => (h : ℝ), Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have c1 : ((hubSet n h).card : ℝ) ≤ h := by exact_mod_cast card_hubSet_le (n := n) (h := h)
  have c2 : ((doorSet n h d K).card : ℝ) ≤ h := by exact_mod_cast (card_doorSet_le (n := n) (h := h) hK).trans hd
  have c5 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have c6 := mul_le_mul_of_nonneg_right c1 (by linarith only [c5] : (0 : ℝ) ≤ 2 * h)
  have c7 := mul_le_mul_of_nonneg_right c2 c5
  have h5 := h1.trans (h2.trans (h3.trans_eq h4))
  linarith only [h5, c6, c7]

/-- The neighbours of a hub site in the hub. -/
private theorem nbrs_hub (s : Fin N ↪ Fin n) {A : Finset (Fin N)} (hA : ∀ j, j ∈ A ↔ (s j).val < h) {x : Fin N}
    (hx : x ∈ A) : nbrs (hubGraph n h d K) s x A = A.card - 1 := by
  rw [nbrs_eq_card]
  have h1 : (A.filter fun j => (hubGraph n h d K).Adj (s x) (s j)) = A.erase x := by
    ext j
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hj, hxj⟩
      refine ⟨fun e => (hub_adj_iff.1 hxj).1 ?_, hj⟩
      rw [e]
    · rintro ⟨hne, hj⟩
      exact ⟨hj, hub_adj_iff.2 ⟨fun e => hne (s.injective e).symm, Or.inl ⟨(hA x).1 hx, (hA j).1 hj⟩⟩⟩
  rw [h1]
  have h2 : (((A.erase x).card : ℝ)) + 1 = A.card := by exact_mod_cast Finset.card_erase_add_one hx
  linarith only [h2]

/-- All neighbours of a hub site. -/
private theorem nbrs_hub_le (hK : 0 < K) (hd : K * d ≤ h) (s : Fin N ↪ Fin n) {A : Finset (Fin N)}
    (hA : ∀ j, j ∈ A ↔ (s j).val < h) {x : Fin N} (hx : x ∈ A) :
    nbrs (hubGraph n h d K) s x univ ≤ nbrs (hubGraph n h d K) s x A + h := by
  have h1 : ∀ j, (if (hubGraph n h d K).Adj (s x) (s j) then (1 : ℝ) else 0) ≤
      (if j ∈ A then (if (hubGraph n h d K).Adj (s x) (s j) then (1 : ℝ) else 0) else 0) +
        (if s j ∈ doorSet n h d K then 1 else 0) := by
    intro j
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj]
      refine le_add_of_nonneg_right ?_
      split_ifs <;> norm_num
    · rw [ite_eq_right hj, zero_add]
      by_cases hxj : (hubGraph n h d K).Adj (s x) (s j)
      · have h2 : s j ∈ doorSet n h d K := by
          have hx' := (hA x).1 hx
          rcases (hub_adj_iff.1 hxj).2 with h3 | h3 | h3 | h3
          · exact absurd ((hA j).2 h3.2) hj
          · exact mem_doorSet.2 h3.2
          · exact absurd ((hA j).2 h3.1) hj
          · exact absurd hx' (not_lt.2 h3.1)
        exact le_of_eq (by rw [ite_eq_left hxj, ite_eq_left h2])
      · rw [ite_eq_right hxj]
        split_ifs <;> norm_num
  have h2 : nbrs (hubGraph n h d K) s x univ ≤
      ∑ j, ((if j ∈ A then (if (hubGraph n h d K).Adj (s x) (s j) then (1 : ℝ) else 0) else 0) +
        (if s j ∈ doorSet n h d K then 1 else 0)) := Finset.sum_le_sum fun j _ => h1 j
  have h3 : ∑ j, (if j ∈ A then (if (hubGraph n h d K).Adj (s x) (s j) then (1 : ℝ) else 0) else 0) =
      nbrs (hubGraph n h d K) s x A :=
    sum_ite_mem_univ A fun j => if (hubGraph n h d K).Adj (s x) (s j) then (1 : ℝ) else 0
  have h4 : ∑ j, (if s j ∈ doorSet n h d K then (1 : ℝ) else 0) ≤ ∑ y, if y ∈ doorSet n h d K then 1 else 0 :=
    sum_comp_le s (g := fun y => if y ∈ doorSet n h d K then 1 else 0) fun y => by split_ifs <;> norm_num
  have h5 : ∑ y, (if y ∈ doorSet n h d K then (1 : ℝ) else 0) = (doorSet n h d K).card := by
    rw [sum_ite_mem_univ (doorSet n h d K) fun _ => (1 : ℝ), Finset.sum_const, nsmul_eq_mul, mul_one]
  have c2 : ((doorSet n h d K).card : ℝ) ≤ h := by exact_mod_cast (card_doorSet_le (n := n) (h := h) hK).trans hd
  rw [Finset.sum_add_distrib, h3] at h2
  linarith only [h2, h4, h5, c2]

/-- The neighbours of a site outside the hub: the other sites of its clique. -/
private theorem nbrs_out_ge (s : Fin N ↪ Fin n) {A B : Finset (Fin N)} {x : Fin N} (hx : ¬ (s x).val < h)
    (hA : ∀ j ∈ A, ¬ (s j).val < h ∧ cliqueOf h K (s j) = cliqueOf h K (s x))
    (hB : ∀ j ∈ B, ¬ (s j).val < h ∧ cliqueOf h K (s j) = cliqueOf h K (s x)) (hAB : Disjoint A B) :
    (A.card : ℝ) + B.card - 1 ≤ nbrs (hubGraph n h d K) s x univ := by
  rw [nbrs_eq_card]
  have h1 : A ∪ B ⊆ insert x (univ.filter fun j => (hubGraph n h d K).Adj (s x) (s j)) := by
    intro j hj
    by_cases e : j = x
    · rw [e]
      exact Finset.mem_insert_self _ _
    · have h2 : ¬ (s j).val < h ∧ cliqueOf h K (s j) = cliqueOf h K (s x) := by
        rcases Finset.mem_union.1 hj with h3 | h3
        · exact hA j h3
        · exact hB j h3
      refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hub_adj_iff.2 ⟨fun e' => ?_, ?_⟩⟩)
      · exact e (s.injective e').symm
      · exact Or.inr (Or.inr (Or.inr ⟨not_lt.1 hx, not_lt.1 h2.1, h2.2.symm⟩))
  have h2 := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
  rw [Finset.card_union_of_disjoint hAB] at h2
  have h3 : (A.card : ℝ) + B.card ≤ ((univ.filter fun j => (hubGraph n h d K).Adj (s x) (s j)).card : ℝ) + 1 := by
    exact_mod_cast h2
  linarith only [h3]

/-- The number of the adjacent pairs is at least that in the hub. -/
private theorem le_pairsIn (s : Fin N ↪ Fin n) {A : Finset (Fin N)} (hA : ∀ j, j ∈ A ↔ (s j).val < h) :
    (A.card : ℝ) * (A.card - 1) ≤ pairsIn (hubGraph n h d K) s := by
  rw [pairsIn_eq_sum_nbrs]
  have h1 : ∑ x ∈ A, ((A.card : ℝ) - 1) ≤ ∑ x ∈ A, nbrs (hubGraph n h d K) s x univ :=
    Finset.sum_le_sum fun x hx => (nbrs_hub (d := d) (K := K) s hA hx).symm.le.trans
      (nbrs_mono (hubGraph n h d K) s x (Finset.subset_univ A))
  have h2 : ∑ x ∈ A, nbrs (hubGraph n h d K) s x univ ≤ ∑ x, nbrs (hubGraph n h d K) s x univ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => by
      rw [nbrs_eq_card]
      exact Nat.cast_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  exact h1.trans h2

end Upper

/-! ## The sizes

`n = K u`, the hub has `K d ≈ ℓ u` sites, and the smallest clique has `R` or `R + 1` sites. -/

/-- The inequalities between the sizes. -/
structure SizeParams (K ℓ u d R e : ℝ) : Prop where
  K_ge : 432 ≤ K
  l_ge : 3 ≤ ℓ
  e_pos : 0 < e
  e_le : e ≤ 1
  l_sq : 48 * ℓ ^ 2 ≤ e * K
  u_pos : 0 < u
  u_ge : 64 * K ≤ e * u
  d_nonneg : 0 ≤ d
  R_nonneg : 0 ≤ R
  hub_le : K * d ≤ ℓ * u
  hub_ge : ℓ * u ≤ K * d + K
  clique_le : R + d ≤ u
  clique_ge : u ≤ R + d + 1

section Arithmetic

variable {K ℓ u d R e : ℝ}

theorem SizeParams.K_pos (p : SizeParams K ℓ u d R e) : 0 < K := by linarith only [p.K_ge]

theorem SizeParams.eu_ge (p : SizeParams K ℓ u d R e) : 64 ≤ e * u := by linarith only [p.K_ge, p.u_ge]

theorem SizeParams.eu_le (p : SizeParams K ℓ u d R e) : e * u ≤ u := mul_le_of_le_one_left p.u_pos.le p.e_le

theorem SizeParams.lu_ge (p : SizeParams K ℓ u d R e) : 3 * u ≤ ℓ * u := mul_le_mul_of_nonneg_right p.l_ge p.u_pos.le

theorem SizeParams.d_le (p : SizeParams K ℓ u d R e) : 48 * d ≤ e * u := by
  have h1 : ℓ ≤ ℓ ^ 2 := by nlinarith only [p.l_ge]
  have h2 : 48 * ℓ * u ≤ e * K * u :=
    mul_le_mul_of_nonneg_right (by linarith only [h1, p.l_sq]) p.u_pos.le
  refine le_of_mul_le_mul_left ?_ p.K_pos
  linarith only [h2, p.hub_le]

theorem SizeParams.u_le_hub (p : SizeParams K ℓ u d R e) : u ≤ K * d := by
  linarith only [p.hub_ge, p.lu_ge, p.u_ge, p.eu_le, p.u_pos]

theorem SizeParams.upper (p : SizeParams K ℓ u d R e) {P : ℝ} (hP : P ≤ 3 * (K * d) ^ 2 + K * u * (R + 1)) :
    P ≤ (1 + e / 8) * (K * u ^ 2) := by
  have a0 : 0 ≤ K * u := mul_nonneg p.K_pos.le p.u_pos.le
  have a1 : (K * d) ^ 2 ≤ (ℓ * u) ^ 2 := pow_le_pow_left₀ (mul_nonneg p.K_pos.le p.d_nonneg) p.hub_le 2
  have a2 : 48 * ℓ ^ 2 * u ^ 2 ≤ e * K * u ^ 2 := mul_le_mul_of_nonneg_right p.l_sq (sq_nonneg u)
  have a3 : 64 * (K * u) ≤ e * u * (K * u) := mul_le_mul_of_nonneg_right p.eu_ge a0
  have a4 : K * u * (R + 1) ≤ K * u * (u + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [p.clique_le, p.d_nonneg]) a0
  have a5 : 0 ≤ e * (K * u ^ 2) := mul_nonneg p.e_pos.le (mul_nonneg p.K_pos.le (sq_nonneg u))
  linarith only [hP, a1, a2, a3, a4, a5]

theorem SizeParams.outside (p : SizeParams K ℓ u d R e) {P S D ε₀ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 16 * δ ≤ e) (hε : e ≤ ε₀)
    (hP0 : 0 ≤ P) (hP : P ≤ (1 + e / 8) * (K * u ^ 2)) (hS : (1 - δ) * (K * u) ≤ S) (hD : (1 - δ) * R - 1 ≤ D) :
    (1 - ε₀) * P ≤ S * D := by
  have a0 : 0 ≤ K * u := mul_nonneg p.K_pos.le p.u_pos.le
  have he1 : 0 ≤ 1 - e := by linarith only [p.e_le]
  have b0 : δ * R ≤ δ * u := mul_le_mul_of_nonneg_left (by linarith only [p.clique_le, p.d_nonneg]) hδ0
  have b0' : 16 * δ * u ≤ e * u := mul_le_mul_of_nonneg_right hδ p.u_pos.le
  have b1 : (1 - e / 8) * u ≤ D := by
    linarith only [hD, b0, b0', p.clique_ge, p.d_le, p.eu_ge]
  have b2 : (1 - e / 16) * (K * u) ≤ S := by
    have b3 : 16 * δ * (K * u) ≤ e * (K * u) := mul_le_mul_of_nonneg_right hδ a0
    linarith only [hS, b3]
  have b3 : 0 ≤ (1 - e / 8) * u := mul_nonneg (by linarith only [p.e_le]) p.u_pos.le
  have b4 : 0 ≤ (1 - e / 16) * (K * u) := mul_nonneg (by linarith only [p.e_le]) a0
  have b5 : (1 - e / 16) * (K * u) * ((1 - e / 8) * u) ≤ S * D := mul_le_mul b2 b1 b3 (b4.trans b2)
  have b6 : (1 - ε₀) * P ≤ (1 - e) * P := mul_le_mul_of_nonneg_right (by linarith only [hε]) hP0
  have b7 := mul_le_mul_of_nonneg_left hP he1
  have c0 : 0 ≤ K * u ^ 2 := mul_nonneg p.K_pos.le (sq_nonneg u)
  have c1 : 0 ≤ e * (K * u ^ 2) := mul_nonneg p.e_pos.le c0
  have c2 : 0 ≤ e ^ 2 * (K * u ^ 2) := mul_nonneg (sq_nonneg e) c0
  have b8 : (1 - e) * ((1 + e / 8) * (K * u ^ 2)) ≤ (1 - e / 16) * (K * u) * ((1 - e / 8) * u) := by
    have e1 : (1 - e / 16) * (K * u) * ((1 - e / 8) * u) - (1 - e) * ((1 + e / 8) * (K * u ^ 2)) =
        11 / 16 * (e * (K * u ^ 2)) + 17 / 128 * (e ^ 2 * (K * u ^ 2)) := by ring
    linarith only [e1, c1, c2]
  exact b6.trans (b7.trans (b8.trans b5))

theorem SizeParams.hub_card (p : SizeParams K ℓ u d R e) {δ a : ℝ} (hδ : 16 * δ ≤ e) (ha : (1 - δ) * (K * d) ≤ a) :
    3 / 4 * (ℓ * u) ≤ a - 1 := by
  have h1 : 16 * δ * (K * d) ≤ 1 * (K * d) :=
    mul_le_mul_of_nonneg_right (hδ.trans p.e_le) (mul_nonneg p.K_pos.le p.d_nonneg)
  linarith only [ha, h1, p.hub_ge, p.lu_ge, p.u_ge, p.eu_le, p.K_ge]

theorem SizeParams.hub_rate (p : SizeParams K ℓ u d R e) {M P S a δ : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ ℓ) (hδ : 16 * δ ≤ e)
    (hP : P ≤ (1 + e / 8) * (K * u ^ 2)) (hS : (1 - δ) * (K * u) ≤ S) (ha : 3 / 4 * (ℓ * u) ≤ a - 1) :
    M / 2 * P ≤ S * (a - 1) := by
  have a0 : 0 ≤ K * u := mul_nonneg p.K_pos.le p.u_pos.le
  have c0 : 0 ≤ K * u ^ 2 := mul_nonneg p.K_pos.le (sq_nonneg u)
  have l0 : 0 ≤ ℓ := by linarith only [p.l_ge]
  have b1 : e * (K * u ^ 2) ≤ 1 * (K * u ^ 2) := mul_le_mul_of_nonneg_right p.e_le c0
  have b2 : P ≤ 9 / 8 * (K * u ^ 2) := by linarith only [hP, b1]
  have b3 : 16 * δ * (K * u) ≤ 1 * (K * u) := mul_le_mul_of_nonneg_right (hδ.trans p.e_le) a0
  have b4 : 3 / 4 * (K * u) ≤ S := by linarith only [hS, b3, a0]
  have b5 : 3 / 4 * (K * u) * (3 / 4 * (ℓ * u)) ≤ S * (a - 1) :=
    mul_le_mul b4 ha (mul_nonneg (by norm_num) (mul_nonneg l0 p.u_pos.le)) ((mul_nonneg (by norm_num) a0).trans b4)
  have b6 : M / 2 * P ≤ M / 2 * (9 / 8 * (K * u ^ 2)) := mul_le_mul_of_nonneg_left b2 (by linarith only [hM0])
  have b7 : M * (K * u ^ 2) ≤ ℓ * (K * u ^ 2) := mul_le_mul_of_nonneg_right hM c0
  linarith only [b5, b6, b7]

theorem SizeParams.lower (p : SizeParams K ℓ u d R e) {P a : ℝ} (ha : 3 / 4 * (ℓ * u) ≤ a - 1) (hP : a * (a - 1) ≤ P) :
    u ^ 2 ≤ P := by
  have h1 : u ≤ a - 1 := by linarith only [ha, p.lu_ge, p.u_pos]
  have h2 : u * u ≤ a * (a - 1) := mul_le_mul (by linarith only [h1]) h1 p.u_pos.le (by linarith only [h1, p.u_pos])
  linarith only [h2, hP]

/-- A rate from a count: `S` sites, `P` adjacent pairs, `D` neighbours. -/
private theorem rate_of_count {c S P D : ℝ} (hS : 0 < S) (hP : 0 < P) (h : c * P ≤ S * D) : c * (2 / S) ≤ 2 / P * D := by
  have e1 : c * (2 / S) = c * 2 / S := by ring
  have e2 : 2 / P * D = 2 * D / P := by ring
  rw [e1, e2, div_le_div_iff₀ hS hP]
  linarith only [h]

end Arithmetic

/-! ## The hub graph for given sizes -/

section Robust

variable {K ℓ d : ℕ} {u e : ℝ}

/-- Every block has at least `u/K` sites. -/
private theorem card_cell_ge (hK : 0 < K) (hn : 2 * (K * d) ≤ n)
    (p : SizeParams K ℓ u d (((n - K * d) / K : ℕ) : ℝ) e) (b : Fin (1 + 2 * K)) :
    u ≤ K * ((cell (hubBlk (n := n) (K * d) d K hK) b).card : ℝ) := by
  have hK1 : (2 : ℝ) ≤ K := by linarith only [p.K_ge]
  have hK0 : (0 : ℝ) ≤ K := by linarith only [hK1]
  have half : ∀ X : ℝ, u / 2 ≤ X → u ≤ K * X := by
    intro X hX
    have h1 : 2 * (u / 2) ≤ (K : ℝ) * (u / 2) := mul_le_mul_of_nonneg_right hK1 (by linarith only [p.u_pos])
    have h2 := mul_le_mul_of_nonneg_left hX hK0
    linarith only [h1, h2]
  obtain ⟨v, hv⟩ := b
  have hcase : v = 0 ∨ (∃ i, i < K ∧ v = 1 + 2 * i) ∨ ∃ i, i < K ∧ v = 1 + 2 * i + 1 := by
    by_cases h1 : v = 0
    · exact Or.inl h1
    · by_cases h2 : (v - 1) % 2 = 0
      · exact Or.inr (Or.inl ⟨(v - 1) / 2, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨(v - 1) / 2, by omega, by omega⟩)
  rcases hcase with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have h1 : ((K * d : ℕ) : ℝ) ≤ ((cell (hubBlk (n := n) (K * d) d K hK) ⟨0, hv⟩).card : ℝ) :=
      Nat.cast_le.2 (card_hub hK (by omega) hv)
    rw [Nat.cast_mul] at h1
    exact half _ (by linarith only [h1, p.u_le_hub, p.u_pos])
  · have h1 : (d : ℝ) ≤ ((cell (hubBlk (n := n) (K * d) d K hK) ⟨1 + 2 * i, hv⟩).card : ℝ) :=
      Nat.cast_le.2 (card_door hK (by omega) hi hv)
    exact p.u_le_hub.trans (mul_le_mul_of_nonneg_left h1 hK0)
  · have h1 : (((n - K * d) / K - d : ℕ) : ℝ) ≤
        ((cell (hubBlk (n := n) (K * d) d K hK) ⟨1 + 2 * i + 1, hv⟩).card : ℝ) :=
      Nat.cast_le.2 (card_other hK hi hv)
    have h2 : (((n - K * d) / K : ℕ) : ℝ) ≤ (((n - K * d) / K - d : ℕ) : ℝ) + d := by
      exact_mod_cast (by omega : (n - K * d) / K ≤ (n - K * d) / K - d + d)
    exact half _ (by linarith only [h1, h2, p.clique_ge, p.d_le, p.eu_le, p.eu_ge])

variable [DecidableRel (hubGraph n (K * d) d K).Adj]

/-- The law of the edges of the hub graph, restricted to most sites of every block. -/
private theorem goodWeight_restrict (hK : 0 < K) (hn : 2 * (K * d) ≤ n) (hu : (n : ℝ) = K * u)
    (p : SizeParams K ℓ u d (((n - K * d) / K : ℕ) : ℝ) e) (hE : 0 < reE (hubGraph n (K * d) d K)) {ε₀ L M δ : ℝ}
    (hδ0 : 0 < δ) (hδ : 16 * δ ≤ e) (hε : e ≤ ε₀) (hM2 : 2 ≤ M) (hML : L ≤ M) (hMl : M ≤ ℓ) (s : Fin N ↪ Fin n)
    (hs : ∀ b, ((cell (hubBlk (K * d) d K hK) b \ univ.map s).card : ℝ) ≤
      δ * (cell (hubBlk (n := n) (K * d) d K hK) b).card) :
    0 < massIn (reW (hubGraph n (K * d) d K)) s ∧
      GoodWeight (1 / (2 * (K : ℝ) ^ 2)) ((K : ℝ) ^ 2) ε₀ L (fun i => hubBlk (K * d) d K hK (s i))
        (restrictW (reW (hubGraph n (K * d) d K)) s) := by
  set B : Fin N → Fin (1 + 2 * K) := fun i => hubBlk (K * d) d K hK (s i)
  have hK0 := p.K_pos
  have hδ1 : δ ≤ 1 / 16 := by linarith only [hδ, p.e_le]
  have hw := restrictW_reW (hubGraph n (K * d) d K) s hE
  -- the sizes of the blocks
  have hcell : ∀ b, (1 - δ) * ((cell (hubBlk (n := n) (K * d) d K hK) b).card : ℝ) ≤ ((cell B b).card : ℝ) :=
    fun b => card_cell_restrict (hubBlk (K * d) d K hK) s (hs b)
  have hpos : ∀ b, 0 < (cell B b).card := by
    intro b
    have h1 := card_cell_ge hK hn p b
    have h2 : (0 : ℝ) < (cell (hubBlk (n := n) (K * d) d K hK) b).card := by
      by_contra h4
      have h5 := mul_nonpos_of_nonneg_of_nonpos hK0.le (not_lt.1 h4)
      linarith only [h1, h5, p.u_pos]
    have h3 : (0 : ℝ) < (cell B b).card := (mul_pos (by linarith only [hδ1]) h2).trans_le (hcell b)
    exact_mod_cast h3
  have hNn : (N : ℝ) ≤ n := by
    have h1 := Fintype.card_le_of_embedding s
    rw [Fintype.card_fin, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hN : (1 - δ) * (K * u) ≤ N := by
    have h1 : (∑ b, ((cell B b).card : ℝ)) = N := by exact_mod_cast sum_card_cell B
    have h2 : (∑ b, ((cell (hubBlk (n := n) (K * d) d K hK) b).card : ℝ)) = n := by
      exact_mod_cast sum_card_cell (hubBlk (n := n) (K * d) d K hK)
    rw [← hu, ← h1, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hcell b
  have hKu : 0 < (K : ℝ) * u := mul_pos hK0 p.u_pos
  have hN0 : (0 : ℝ) < N := (mul_pos (by linarith only [hδ1]) hKu).trans_le hN
  have hN34 : 3 / 4 * ((K : ℝ) * u) ≤ N :=
    (mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hKu.le).trans hN
  -- the hub
  have h00 : 0 < 1 + 2 * K := by omega
  have hA : ∀ j, j ∈ cell B ⟨0, h00⟩ ↔ (s j).val < K * d := by
    intro j
    rw [mem_cell]
    constructor
    · intro h1
      by_contra h2
      have h3 : (hubBlk (K * d) d K hK (s j)).val = 0 := val_of_mem_cell (mem_cell.2 h1)
      rw [hubBlk_out hK h2] at h3
      omega
    · intro h1
      exact Fin.ext (hubBlk_hub hK h1)
  have ha1 : (1 - δ) * ((K : ℝ) * d) ≤ ((cell B ⟨0, h00⟩).card : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hδ1])) (hcell ⟨0, h00⟩)
    have h1 : ((K * d : ℕ) : ℝ) ≤ ((cell (hubBlk (n := n) (K * d) d K hK) ⟨0, h00⟩).card : ℝ) :=
      Nat.cast_le.2 (card_hub hK (by omega) h00)
    rw [Nat.cast_mul] at h1
    exact h1
  have ha := p.hub_card hδ ha1
  -- the number of adjacent pairs
  have hP : pairsIn (hubGraph n (K * d) d K) s ≤ (1 + e / 8) * (K * u ^ 2) := by
    refine p.upper ?_
    have h1 := pairsIn_le (h := K * d) (d := d) hK le_rfl s
    rw [Nat.cast_mul, hu] at h1
    exact h1
  have hPu : u ^ 2 ≤ pairsIn (hubGraph n (K * d) d K) s := p.lower ha (le_pairsIn (d := d) (K := K) s hA)
  have hP0 : 0 < pairsIn (hubGraph n (K * d) d K) s := (pow_pos p.u_pos 2).trans_le hPu
  have hP2 : pairsIn (hubGraph n (K * d) d K) s ≤ 2 * (K * u ^ 2) := by
    refine hP.trans (mul_le_mul_of_nonneg_right (by linarith only [p.e_le]) ?_)
    exact mul_nonneg hK0.le (sq_nonneg u)
  have hm : 0 < massIn (reW (hubGraph n (K * d) d K)) s := by
    rw [massIn_reW]
    exact mul_pos hP0 (one_div_pos.2 (mul_pos two_pos (Nat.cast_pos.2 hE)))
  have hsite : ∀ x, siteRate (restrictW (reW (hubGraph n (K * d) d K)) s) x =
      2 / pairsIn (hubGraph n (K * d) d K) s * nbrs (hubGraph n (K * d) d K) s x univ := fun x =>
    (siteRate_eq_rateTo _ x).trans (rateTo_reW (hubGraph n (K * d) d K) s hE x univ)
  have hM : M / 2 * pairsIn (hubGraph n (K * d) d K) s ≤ N * (((cell B ⟨0, h00⟩).card : ℝ) - 1) :=
    p.hub_rate (by linarith only [hM2]) hMl hδ hP hN ha
  have hrate := rate_of_count hN0 hP0 hM
  have h2P : 0 ≤ 2 / pairsIn (hubGraph n (K * d) d K) s := div_nonneg zero_le_two hP0.le
  refine ⟨hm, ?_⟩
  refine
    { nonneg := fun e => ?_
      sum_one := ?_
      blocks := fun e e' h1 h2 => ?_
      symm := fun e e' h1 h2 => ?_
      card_ge := fun b => ?_
      le := fun e => ?_
      ge := fun e => ?_
      rate_ge := fun x => ?_
      conn := fun A hA1 hA2 => ?_
      hub := ⟨⟨0, h00⟩, fun x hx => ?_⟩ }
  · rw [hw]
    split_ifs
    · exact (one_div_pos.2 hP0).le
    · exact le_rfl
  · unfold restrictW
    rw [← Finset.sum_div]
    exact div_self hm.ne'
  · rw [hw, hw]
    have hne : ∀ e : Edge N, s e.1.1 ≠ s e.1.2 := fun e h3 => e.2 (s.injective h3)
    by_cases h3 : (hubGraph n (K * d) d K).Adj (s e.1.1) (s e.1.2)
    · rw [ite_eq_left h3, ite_eq_left (adj_of_blk hK h1 h2 (hne e') h3)]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (adj_of_blk hK h1.symm h2.symm (hne e) h4)]
  · rw [hw, hw, h1, h2]
    by_cases h3 : (hubGraph n (K * d) d K).Adj (s e.1.1) (s e.1.2)
    · rw [ite_eq_left h3, ite_eq_left h3.symm]
    · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 h4.symm]
  · -- the size of a block
    have h1 := card_cell_ge hK hn p b
    have h2 := hcell b
    have h3 : (0 : ℝ) ≤ (cell (hubBlk (n := n) (K * d) d K hK) b).card := Nat.cast_nonneg _
    have h4 : 1 / 2 * ((cell (hubBlk (n := n) (K * d) d K hK) b).card : ℝ) ≤ (cell B b).card :=
      (mul_le_mul_of_nonneg_right (by linarith only [hδ1]) h3).trans h2
    have h5 : (N : ℝ) ≤ K * (K * (cell (hubBlk (n := n) (K * d) d K hK) b).card) :=
      hNn.trans (hu.le.trans (mul_le_mul_of_nonneg_left h1 hK0.le))
    have h6 : (0 : ℝ) < 2 * (K : ℝ) ^ 2 := mul_pos two_pos (pow_pos hK0 2)
    have h7 : (N : ℝ) ≤ 1 / 2 * ((cell (hubBlk (n := n) (K * d) d K hK) b).card : ℝ) * (2 * (K : ℝ) ^ 2) := by
      linarith only [h5]
    rw [div_mul_eq_mul_div, one_mul]
    exact ((div_le_iff₀ h6).2 h7).trans h4
  · -- every edge has probability at most `K²/N²`
    have h1 : (N : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * pairsIn (hubGraph n (K * d) d K) s := by
      have h2 : (N : ℝ) ^ 2 ≤ ((K : ℝ) * u) ^ 2 := pow_le_pow_left₀ hN0.le (hNn.trans hu.le) 2
      have h3 := mul_le_mul_of_nonneg_left hPu (sq_nonneg (K : ℝ))
      linarith only [h2, h3]
    rw [hw]
    split_ifs
    · rw [div_le_div_iff₀ hP0 (pow_pos hN0 2), one_mul]
      exact h1
    · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · -- every edge has probability zero or at least `1/(2 K² N²)`
    rw [hw]
    by_cases h3 : (hubGraph n (K * d) d K).Adj (s e.1.1) (s e.1.2)
    · right
      rw [ite_eq_left h3, div_le_div_iff₀ (pow_pos hN0 2) hP0, one_mul]
      have h4 : (3 / 4 * ((K : ℝ) * u)) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hKu]) hN34 2
      have h5 : 1 / (2 * (K : ℝ) ^ 2) ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have h6 : (2 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_two (by linarith only [p.K_ge]) 2
        linarith only [h6]
      have h6 := mul_le_mul_of_nonneg_right h5 hP0.le
      have h7 : (K : ℝ) * (K * u ^ 2) ≥ 1 * (K * u ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [p.K_ge]) (mul_nonneg hK0.le (sq_nonneg u))
      have h8 : 0 ≤ (K : ℝ) * u ^ 2 := mul_nonneg hK0.le (sq_nonneg u)
      linarith only [h4, h6, h7, h8, hP2]
    · exact Or.inl (ite_eq_right h3)
  · -- the rate of a site
    rw [hsite]
    by_cases hx : (s x).val < K * d
    · have hx' := (hA x).2 hx
      have h1 := nbrs_mono (hubGraph n (K * d) d K) s x (Finset.subset_univ (cell B ⟨0, h00⟩))
      rw [nbrs_hub (d := d) (K := K) s hA hx'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h2P
      have h3 : (1 - ε₀) * (2 / (N : ℝ)) ≤ M / 2 * (2 / N) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε, p.e_pos, hM2]) (div_nonneg zero_le_two hN0.le)
      exact h3.trans (hrate.trans h2)
    · refine rate_of_count hN0 hP0 (p.outside hδ0.le hδ hε hP0.le hP hN ?_)
      have hi : cliqueOf (K * d) K (s x) < K := Nat.mod_lt _ hK
      have k1 : 1 + 2 * cliqueOf (K * d) K (s x) < 1 + 2 * K := by omega
      have k2 : 1 + 2 * cliqueOf (K * d) K (s x) + 1 < 1 + 2 * K := by omega
      have h1 := nbrs_out_ge (h := K * d) (d := d) (K := K) s (A := cell B ⟨1 + 2 * cliqueOf (K * d) K (s x), k1⟩)
        (B := cell B ⟨1 + 2 * cliqueOf (K * d) K (s x) + 1, k2⟩) hx
        (fun j hj => out_of_blk (h := K * d) (d := d) hK (x := s j) (Or.inl (val_of_mem_cell (blk := B) hj)))
        (fun j hj => out_of_blk (h := K * d) (d := d) hK (x := s j) (Or.inr (val_of_mem_cell (blk := B) hj)))
        (Finset.disjoint_left.2 fun j hj1 hj2 => by
          have h3 := (val_of_mem_cell hj1).symm.trans (val_of_mem_cell hj2)
          omega)
      have h2 : (d : ℝ) ≤ ((cell (hubBlk (n := n) (K * d) d K hK) ⟨1 + 2 * cliqueOf (K * d) K (s x), k1⟩).card : ℝ) :=
        Nat.cast_le.2 (card_door hK (by omega) hi k1)
      have h3 : (((n - K * d) / K - d : ℕ) : ℝ) ≤
          ((cell (hubBlk (n := n) (K * d) d K hK) ⟨1 + 2 * cliqueOf (K * d) K (s x) + 1, k2⟩).card : ℝ) :=
        Nat.cast_le.2 (card_other hK hi k2)
      have h4 : (((n - K * d) / K : ℕ) : ℝ) ≤ (((n - K * d) / K - d : ℕ) : ℝ) + d := by
        exact_mod_cast (by omega : (n - K * d) / K ≤ (n - K * d) / K - d + d)
      have h5 := hcell ⟨1 + 2 * cliqueOf (K * d) K (s x), k1⟩
      have h6 := hcell ⟨1 + 2 * cliqueOf (K * d) K (s x) + 1, k2⟩
      have h7 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add h3 h2)) (by linarith only [hδ1] : 0 ≤ 1 - δ)
      linarith only [h1, h5, h6, h7]
  · -- the graph of the blocks is connected
    by_contra hcon
    have h1 : ∀ i j : Fin N, (hubGraph n (K * d) d K).Adj (s i) (s j) → B i ∈ A → B j ∈ A := by
      intro i j hij hi
      by_contra hj
      have hne : (i, j).1 ≠ (i, j).2 := fun h2 => (hub_adj_iff.1 hij).1 (congrArg (fun k => s k) h2)
      refine hcon ⟨⟨(i, j), hne⟩, hi, hj, ?_⟩
      have h2 := (hw ⟨(i, j), hne⟩).trans (ite_eq_left hij)
      rw [h2]
      exact (one_div_pos.2 hP0).ne'
    have h2 : ∀ i j : Fin N, (hubGraph n (K * d) d K).Adj (s i) (s j) → (B i ∈ A ↔ B j ∈ A) := fun i j hij =>
      ⟨h1 i j hij, h1 j i hij.symm⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (hpos ⟨0, h00⟩)
    have hi₀' := (hA i₀).1 hi₀
    have hdoor : ∀ i : Fin N, IsDoor (K * d) d K (s i) → (B i₀ ∈ A ↔ B i ∈ A) := fun i hi =>
      h2 i₀ i (hub_adj_iff.2 ⟨fun h3 => not_lt.2 hi.1 (h3 ▸ hi₀'), Or.inr (Or.inl ⟨hi₀', hi⟩)⟩)
    have key : ∀ i : Fin N, B i₀ ∈ A ↔ B i ∈ A := by
      intro i
      by_cases h3 : (s i).val < K * d
      · have h4 : B i = B i₀ := (mem_cell.1 ((hA i).2 h3)).trans (mem_cell.1 hi₀).symm
        rw [h4]
      by_cases h4 : IsDoor (K * d) d K (s i)
      · exact hdoor i h4
      have hi : cliqueOf (K * d) K (s i) < K := Nat.mod_lt _ hK
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (hpos ⟨1 + 2 * cliqueOf (K * d) K (s i), by omega⟩)
      have hj1 : (hubBlk (K * d) d K hK (s j)).val = 1 + 2 * cliqueOf (K * d) K (s i) :=
        val_of_mem_cell (blk := B) hj
      have hj2 := door_of_blk hK hj1
      have hj3 := out_of_blk hK (Or.inl hj1)
      refine (hdoor j hj2).trans (h2 j i (hub_adj_iff.2 ⟨fun h5 => h4 (h5 ▸ hj2), ?_⟩))
      exact Or.inr (Or.inr (Or.inr ⟨not_lt.1 hj3.1, not_lt.1 h3, hj3.2⟩))
    obtain ⟨b, hb⟩ := hA1
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (hpos b)
    have h3 : B i₀ ∈ A := (key i).2 (by rw [mem_cell.1 hi]; exact hb)
    refine hA2 (Finset.eq_univ_iff_forall.2 fun b' => ?_)
    obtain ⟨i', hi'⟩ := Finset.card_pos.1 (hpos b')
    have h4 := (key i').1 h3
    rw [mem_cell.1 hi'] at h4
    exact h4
  · -- the hub
    have hx' : x ∈ cell B ⟨0, h00⟩ := mem_cell.2 hx
    have h1 : rateTo (restrictW (reW (hubGraph n (K * d) d K)) s) x (cell B ⟨0, h00⟩) =
        2 / pairsIn (hubGraph n (K * d) d K) s * (((cell B ⟨0, h00⟩).card : ℝ) - 1) := by
      rw [rateTo_reW (hubGraph n (K * d) d K) s hE, nbrs_hub (d := d) (K := K) s hA hx']
    constructor
    · rw [h1]
      refine le_trans ?_ hrate
      have h2 : M / 2 * (2 / (N : ℝ)) = M / N := by ring
      rw [h2]
      exact div_le_div_of_nonneg_right hML hN0.le
    · rw [h1, hsite]
      have h2 := nbrs_hub_le (h := K * d) (d := d) hK le_rfl s hA hx'
      rw [nbrs_hub (d := d) (K := K) s hA hx', Nat.cast_mul] at h2
      have h3 : nbrs (hubGraph n (K * d) d K) s x univ ≤ 3 * (((cell B ⟨0, h00⟩).card : ℝ) - 1) := by
        have h4 : 0 ≤ (ℓ : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) p.u_pos.le
        linarith only [h2, ha, p.hub_le, h4]
      have h4 := mul_le_mul_of_nonneg_left h3 h2P
      linarith only [h4]

/-- **The hub graph** for given sizes. -/
private theorem robust_hubGraph (hK : 0 < K) (hn : 2 * (K * d) + K ≤ n) (hd : 0 < d) (hu : (n : ℝ) = K * u)
    (p : SizeParams K ℓ u d (((n - K * d) / K : ℕ) : ℝ) e) {κ ε₀ L M δ : ℝ} (hκ : (ℓ : ℝ) ≤ κ * K)
    (hδ0 : 0 < δ) (hδ : 16 * δ ≤ e) (hε : e ≤ ε₀) (hM2 : 2 ≤ M) (hML : L ≤ M) (hMl : M ≤ ℓ) :
    IsRobust κ ε₀ L (1 + 2 * K) (1 / (2 * (K : ℝ) ^ 2)) ((K : ℝ) ^ 2) δ (hubGraph n (K * d) d K)
      (univ.filter fun x => x.val < K * d) (hubBlk (K * d) d K hK) := by
  have hK0 := p.K_pos
  have hK2 : 2 ≤ K := by
    have h1 : (2 : ℝ) ≤ K := by linarith only [p.K_ge]
    exact_mod_cast h1
  have hG : IsHubGraph (hubGraph n (K * d) d K) (univ.filter fun x => x.val < K * d) := by
    refine isHubGraph_hubGraph (Nat.mul_pos hK hd) hd hK2 ?_
    have h1 : K * (d + 1) = K * d + K := by ring
    rw [h1]
    omega
  have hE : 0 < reE (hubGraph n (K * d) d K) := reE_pos (by omega) hG.connected
  refine ⟨hG, ?_, fun b => ?_, fun N s hs => goodWeight_restrict hK (by omega) hu p hE hδ0 hδ hε hM2 hML hMl s hs⟩
  · have h1 : ((univ.filter fun x : Fin n => x.val < K * d).card : ℝ) ≤ ((K * d : ℕ) : ℝ) :=
      Nat.cast_le.2 (card_hubSet_le (n := n) (h := K * d))
    rw [Nat.cast_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hκ p.u_pos.le
    rw [hu]
    linarith only [h1, h2, p.hub_le]
  · have h1 := card_cell_ge hK (by omega) p b
    have h3 := mul_le_mul_of_nonneg_left h1 hK0.le
    have h4 : (0 : ℝ) ≤ (K : ℝ) * (K * (cell (hubBlk (n := n) (K * d) d K hK) b).card) :=
      mul_nonneg hK0.le (mul_nonneg hK0.le (Nat.cast_nonneg _))
    have h6 : (0 : ℝ) < 2 * (K : ℝ) ^ 2 := mul_pos two_pos (pow_pos hK0 2)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h6, hu]
    linarith only [h3, h4]

end Robust

open Classical in
/-- **Hub graphs exist.** -/
theorem hubWeight : HubWeight := by
  intro κ ε₀ L hκ hε₀ hL
  obtain ⟨e, he0, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε₀ :=
    ⟨min 1 ε₀, lt_min one_pos hε₀, min_le_left _ _, min_le_right _ _⟩
  -- the strength of the hub
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge (max L 2 + 1)
  have hM2 : 2 ≤ max L 2 := le_max_right _ _
  have hℓ3 : (3 : ℝ) ≤ ℓ := by linarith only [hℓ, hM2]
  -- the number of cliques
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (48 * (ℓ : ℝ) ^ 2 / e)
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge ((ℓ : ℝ) / κ)
  obtain ⟨K, hKdef⟩ : ∃ K, K = K₁ + K₂ := ⟨_, rfl⟩
  have hKR : (K : ℝ) = K₁ + K₂ := by rw [hKdef, Nat.cast_add]
  have hK1 : 48 * (ℓ : ℝ) ^ 2 ≤ e * K := by
    have h1 : 48 * (ℓ : ℝ) ^ 2 / e ≤ K := by
      rw [hKR]
      linarith only [hK₁, (Nat.cast_nonneg K₂ : (0 : ℝ) ≤ K₂)]
    have h2 := (div_le_iff₀ he0).1 h1
    linarith only [h2]
  have hK2 : (ℓ : ℝ) ≤ κ * K := by
    have h1 : (ℓ : ℝ) / κ ≤ K := by
      rw [hKR]
      linarith only [hK₂, (Nat.cast_nonneg K₁ : (0 : ℝ) ≤ K₁)]
    have h2 := (div_le_iff₀ hκ).1 h1
    linarith only [h2]
  have hK432 : (432 : ℝ) ≤ K := by
    have h1 : (3 : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hℓ3 2
    have h2 : e * (K : ℝ) ≤ 1 * K := mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg K)
    linarith only [h1, h2, hK1]
  have hK0 : (0 : ℝ) < K := by linarith only [hK432]
  have hKpos : 0 < K := by exact_mod_cast hK0
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (64 * (K : ℝ) ^ 2 / e)
  refine ⟨1 + 2 * K, 1 / (2 * (K : ℝ) ^ 2), (K : ℝ) ^ 2, e / 16, one_div_pos.2 (mul_pos two_pos (pow_pos hK0 2)),
    by linarith only [he0], by linarith only [he1], n₀, fun n hn => ?_⟩
  -- the sizes
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = n / K := ⟨_, rfl⟩
  have hnu : (n : ℝ) = K * u := by
    rw [hu, mul_comm (K : ℝ), div_mul_cancel₀ _ hK0.ne']
  have hu1 : 64 * (K : ℝ) ≤ e * u := by
    have h1 : 64 * (K : ℝ) ^ 2 / e ≤ n := hn₀.trans (by exact_mod_cast hn)
    have h2 := (div_le_iff₀ he0).1 h1
    rw [hnu] at h2
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h2]
  have hu0 : 0 < u := by
    by_contra h1
    have h2 : e * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he0.le (not_lt.1 h1)
    linarith only [h2, hu1, hK0]
  obtain ⟨d, hd⟩ : ∃ d, d = ℓ * n / K ^ 2 := ⟨_, rfl⟩
  have hKsq : 0 < K ^ 2 := pow_pos hKpos 2
  have hd1 : (K : ℝ) * d ≤ ℓ * u := by
    have h1 : d * K ^ 2 ≤ ℓ * n := by
      rw [hd]
      exact Nat.div_mul_le_self _ _
    have h2 : (d : ℝ) * (K : ℝ) ^ 2 ≤ ℓ * n := by exact_mod_cast h1
    rw [hnu] at h2
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h2]
  have hd2 : (ℓ : ℝ) * u ≤ K * d + K := by
    have h1 : ℓ * n < (d + 1) * K ^ 2 := by
      refine (Nat.div_lt_iff_lt_mul hKsq).1 ?_
      rw [← hd]
      exact Nat.lt_succ_self d
    have h2 : (ℓ : ℝ) * n ≤ (d + 1) * (K : ℝ) ^ 2 := by exact_mod_cast h1.le
    rw [hnu] at h2
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h2]
  have heu : e * u ≤ u := mul_le_of_le_one_left hu0.le he1
  have h48 : 48 * (d : ℝ) ≤ u := by
    have h1 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith only [hℓ3]
    have h2 : 48 * (ℓ : ℝ) * u ≤ e * K * u := mul_le_mul_of_nonneg_right (by linarith only [h1, hK1]) hu0.le
    have h3 := mul_le_mul_of_nonneg_left heu hK0.le
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h2, h3, hd1]
  have hdpos : 0 < d := by
    have h1 : 3 * u ≤ ℓ * u := mul_le_mul_of_nonneg_right hℓ3 hu0.le
    have h2 : (0 : ℝ) < K * d := by linarith only [h1, hd2, hu1, heu, hu0]
    have h3 : (0 : ℝ) < d := by
      by_contra h4
      have h5 : (K : ℝ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK0.le (not_lt.1 h4)
      linarith only [h2, h5]
    exact_mod_cast h3
  have hn1 : 2 * (K * d) + K ≤ n := by
    have h1 : (K : ℝ) * (2 * d + 1) ≤ K * u :=
      mul_le_mul_of_nonneg_left (by linarith only [h48, hu1, heu, hK432, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hK0.le
    have h2 : (2 * ((K : ℝ) * d) + K) ≤ n := by
      rw [hnu]
      linarith only [h1]
    exact_mod_cast h2
  have hsub : ((n - K * d : ℕ) : ℝ) = K * u - K * d := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, hnu]
  have hR1 : (((n - K * d) / K : ℕ) : ℝ) + d ≤ u := by
    have h1 : (((n - K * d) / K : ℕ) : ℝ) * K ≤ ((n - K * d : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n - K * d) K
    rw [hsub] at h1
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h1]
  have hR2 : u ≤ (((n - K * d) / K : ℕ) : ℝ) + d + 1 := by
    have h1 : n - K * d < ((n - K * d) / K + 1) * K := (Nat.div_lt_iff_lt_mul hKpos).1 (Nat.lt_succ_self _)
    have h2 : ((n - K * d : ℕ) : ℝ) ≤ ((((n - K * d) / K : ℕ) : ℝ) + 1) * K := by exact_mod_cast h1.le
    rw [hsub] at h2
    refine le_of_mul_le_mul_left ?_ hK0
    linarith only [h2]
  have p : SizeParams (K : ℝ) ℓ u d (((n - K * d) / K : ℕ) : ℝ) e :=
    { K_ge := hK432
      l_ge := hℓ3
      e_pos := he0
      e_le := he1
      l_sq := hK1
      u_pos := hu0
      u_ge := hu1
      d_nonneg := Nat.cast_nonneg d
      R_nonneg := Nat.cast_nonneg _
      hub_le := hd1
      hub_ge := hd2
      clique_le := hR1
      clique_ge := hR2 }
  let _ : DecidableRel (hubGraph n (K * d) d K).Adj := Classical.decRel _
  exact ⟨hubGraph n (K * d) d K, Classical.decRel _, univ.filter fun x => x.val < K * d, hubBlk (K * d) d K hKpos,
    robust_hubGraph hKpos hn1 hdpos hnu p hK2 (by linarith only [he0]) (le_of_eq (by ring)) heε hM2 (le_max_left _ _)
      (by linarith only [hℓ])⟩

end StrongDesign.HubGraph

end
