import RqcLean.Entropy.Pinching.Family
import Misc.RqcLean.Graph.ClusterWalk
import Designs.Graphs.ExpansionStatement
import Designs.KCopies.Pairs.NoPair
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# Cells of an order, the cell graph, leaves and the bad-pattern projector of a leaf

Fix an order `v : Fin n ≃ Fin n` of the sites and a cell size `m ≥ 2` with `n % m ≤ n / m`. The positions `[0, n)` are
cut into `n / m` consecutive cells: the first `n % m` cells have `m + 1` positions, the others `m`. Cell `i` starts at
the position `cellStart n m i = i m + min i (n % m)`, its sites are `cellSites v m i`, and `cellOf n m x` is the cell of
the position `x`. `cellQ` is the family of the projectors `Q_{cell i} = latQ (cellSites v m i)` ("no pair on the cell").
The cell graph `cellGraph G v m` joins two cells when an edge of `G` joins them. The leaf of the virtual edge `j`
(positions `j`, `j + 1`) is the set `leafCells n m j` of the one or two cells that contain these positions, with sites
`leafSites v m j`. `leafBadProj Q Gc L S` is the sum of the pattern projectors `patProj Q s` whose cluster of
paired cells around `L` has at least `S` members.

## Main definitions

* `cellStart`, `cellSites`, `cellOf`: the cells of the order.
* `cellQ`: the projectors of the cells.
* `cellGraph`: the cell graph.
* `leafCells`, `leafSites`: the leaf of a virtual edge.
* `leafBadProj`: the projector onto the bad patterns of a leaf.

## Main results

* `card_pathSitesV_le`: an interval `[a, b)` of positions has at most `b − a` sites.
* `cellStart_succ`, `cellStart_top`, `cellStart_le`, `card_cellSites`, `disjoint_cellSites`: the cells partition the
  positions into intervals of `m` or `m + 1` positions.
* `cellOf_spec`, `cellStart_le_iff`, `lt_cellStart_iff`, `mem_cellSites_iff`, `cellOf_mono`, `cellOf_succ_le`: the
  cell of a position.
* `isProjFamily_cellQ`: the cell projectors are a family of commuting orthogonal projections.
* `cellGraph_degree_le`: for `G` of maximum degree `d`, every cell has at most `(m + 1) d` neighbours.
* `mem_leafCells`, `card_leafCells_le`, `card_leafCells`, `mem_leafSites_iff`, `leafSites_eq_pathSitesV`,
  `card_leafSites_le`, `vEdge_mem_leafSites`: a leaf is one or two consecutive cells, an interval of at most
  `2 (m + 1)` positions containing the virtual edge.
* `card_leaves_mem_le`, `card_leaves_vEdge_le`: every cell, and every virtual pair, lies in at most `m + 2` leaves.
* `posSemidef_leafBadProj`, `one_sub_leafBadProj_posSemidef`, `conjTranspose_leafBadProj`,
  `leafBadProj_mul_self`: `leafBadProj` is an orthogonal projection, `0 ≤ B⁺ ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

section Positions

variable {m : ℕ}

/-- An interval of positions has at most as many sites as positions. -/
theorem card_pathSitesV_le (v : Fin n ≃ Fin n) (a b : ℕ) : (pathSitesV v a b).card ≤ b - a := by
  rw [pathSitesV, Finset.card_map, Finset.card_attachFin, Nat.card_Ico]
  omega

end Positions

/-! ## Positions of the cells -/

section Positions

/-- Start position of the cell `i`: the first `n % m` cells have `m + 1` positions, the others `m`. -/
def cellStart (n m i : ℕ) : ℕ := i * m + min i (n % m)

/-- The sites of the cell `i`: the positions `[cellStart i, cellStart (i + 1))` of `v`. -/
def cellSites (v : Fin n ≃ Fin n) (m i : ℕ) : Finset (Fin n) :=
  pathSitesV v (cellStart n m i) (cellStart n m (i + 1))

/-- Index of the cell containing the position `x`. -/
def cellOf (n m x : ℕ) : ℕ :=
  if x < (n % m) * (m + 1) then x / (m + 1) else n % m + (x - (n % m) * (m + 1)) / m

variable {m : ℕ}

theorem cellStart_succ (i : ℕ) :
    cellStart n m (i + 1) = cellStart n m i + m + (if i < n % m then 1 else 0) := by
  unfold cellStart
  split_ifs with h
  · rw [min_eq_left (by omega : i + 1 ≤ n % m), min_eq_left h.le]
    ring
  · rw [min_eq_right (by omega : n % m ≤ i + 1), min_eq_right (by omega : n % m ≤ i)]
    ring

theorem cellStart_mono {a b : ℕ} (h : a ≤ b) : cellStart n m a ≤ cellStart n m b :=
  Nat.add_le_add (Nat.mul_le_mul_right m h) (min_le_min h le_rfl)

theorem cellStart_top (_hm : 2 ≤ m) (hr : n % m ≤ n / m) : cellStart n m (n / m) = n := by
  rw [cellStart, min_eq_right hr, Nat.div_add_mod' n m]

theorem cellStart_le (hm : 2 ≤ m) (hr : n % m ≤ n / m) {i : ℕ} (hi : i ≤ n / m) : cellStart n m i ≤ n :=
  (cellStart_mono hi).trans (cellStart_top hm hr).le

theorem card_cellSites_le (v : Fin n ≃ Fin n) (m i : ℕ) : (cellSites v m i).card ≤ m + 1 := by
  have h := cellStart_succ (n := n) (m := m) i
  have h2 := card_pathSitesV_le v (cellStart n m i) (cellStart n m (i + 1))
  rw [cellSites]
  split_ifs at h <;> omega

theorem card_cellSites (hm : 2 ≤ m) (hr : n % m ≤ n / m) (v : Fin n ≃ Fin n) {i : ℕ} (hi : i < n / m) :
    m ≤ (cellSites v m i).card ∧ (cellSites v m i).card ≤ m + 1 := by
  have h := cellStart_succ (n := n) (m := m) i
  rw [cellSites, card_pathSitesV v (cellStart_le hm hr (show i + 1 ≤ n / m by omega))]
  split_ifs at h <;> omega

theorem disjoint_cellSites (v : Fin n ≃ Fin n) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cellSites v m i) (cellSites v m j) := by
  unfold cellSites
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact disjoint_pathSitesV_pathSitesV v (cellStart_mono (Nat.succ_le_of_lt h'))
  · exact (disjoint_pathSitesV_pathSitesV v (cellStart_mono (Nat.succ_le_of_lt h'))).symm

theorem cellOf_spec (hm : 2 ≤ m) (hr : n % m ≤ n / m) {x : ℕ} (hx : x < n) :
    cellOf n m x < n / m ∧ cellStart n m (cellOf n m x) ≤ x ∧ x < cellStart n m (cellOf n m x + 1) := by
  have hn : n / m * m + n % m = n := Nat.div_add_mod' n m
  have hrm : n % m < m := Nat.mod_lt n (by omega)
  unfold cellOf cellStart
  split_ifs with h
  · have h1 : x / (m + 1) * (m + 1) ≤ x := Nat.div_mul_le_self x (m + 1)
    have h2 : x < (x / (m + 1) + 1) * (m + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_add_one _)
    have h3 : x / (m + 1) < n % m := (Nat.div_lt_iff_lt_mul (by omega)).2 h
    generalize x / (m + 1) = c at *
    have e1 : c * (m + 1) = c * m + c := by ring
    have e2 : (c + 1) * (m + 1) = c * m + c + m + 1 := by ring
    have e3 : (c + 1) * m = c * m + m := by ring
    refine ⟨by omega, by omega, by omega⟩
  · have hrm' : n % m * m ≤ n / m * m := Nat.mul_le_mul_right m hr
    have e0 : n % m * (m + 1) = n % m * m + n % m := by ring
    have hy : x - n % m * (m + 1) < (n / m - n % m) * m := by
      rw [Nat.sub_mul]
      omega
    have h1 := Nat.div_mul_le_self (x - n % m * (m + 1)) m
    have h2 : x - n % m * (m + 1) < ((x - n % m * (m + 1)) / m + 1) * m :=
      (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_add_one _)
    have h3 : (x - n % m * (m + 1)) / m < n / m - n % m := (Nat.div_lt_iff_lt_mul (by omega)).2 hy
    generalize (x - n % m * (m + 1)) / m = t at *
    have e1 : (n % m + t) * m = n % m * m + t * m := by ring
    have e2 : (n % m + t + 1) * m = n % m * m + t * m + m := by ring
    have e3 : (t + 1) * m = t * m + m := by ring
    refine ⟨by omega, by omega, by omega⟩

theorem cellStart_le_iff (hm : 2 ≤ m) (hr : n % m ≤ n / m) {y : ℕ} (hy : y < n) {a : ℕ} :
    cellStart n m a ≤ y ↔ a ≤ cellOf n m y := by
  obtain ⟨-, h1, h2⟩ := cellOf_spec hm hr hy
  constructor
  · intro h
    by_contra hlt
    have := cellStart_mono (n := n) (m := m) (show cellOf n m y + 1 ≤ a by have := not_le.1 hlt; omega)
    omega
  · intro h
    exact (cellStart_mono h).trans h1

theorem lt_cellStart_iff (hm : 2 ≤ m) (hr : n % m ≤ n / m) {y : ℕ} (hy : y < n) {b : ℕ} :
    y < cellStart n m b ↔ cellOf n m y < b := by
  rw [← not_le, cellStart_le_iff hm hr hy, not_le]

theorem mem_cellSites_iff (hm : 2 ≤ m) (hr : n % m ≤ n / m) (v : Fin n ≃ Fin n) (x : Fin n) (i : Fin (n / m)) :
    x ∈ cellSites v m i ↔ cellOf n m (v.symm x) = i := by
  rw [cellSites, mem_pathSitesV_iff, cellStart_le_iff hm hr (v.symm x).2, lt_cellStart_iff hm hr (v.symm x).2]
  omega

theorem cellOf_mono (hm : 2 ≤ m) (hr : n % m ≤ n / m) {x y : ℕ} (hxy : x ≤ y) (hy : y < n) :
    cellOf n m x ≤ cellOf n m y :=
  (cellStart_le_iff hm hr hy).1 ((cellOf_spec hm hr (lt_of_le_of_lt hxy hy)).2.1.trans hxy)

theorem cellOf_succ_le (hm : 2 ≤ m) (hr : n % m ≤ n / m) {x : ℕ} (hx : x + 1 < n) :
    cellOf n m (x + 1) ≤ cellOf n m x + 1 := by
  have h := (cellOf_spec hm hr (show x < n by omega)).2.2
  have h2 := cellStart_succ (n := n) (m := m) (cellOf n m x + 1)
  have h3 : x + 1 < cellStart n m (cellOf n m x + 1 + 1) := by
    split_ifs at h2 <;> omega
  have := (lt_cellStart_iff hm hr hx).1 h3
  omega

end Positions

/-! ## The projectors of the cells -/

section CellQ

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The projectors `Q_{cell i}`, `i < n / m`, of the cells. -/
def cellQ (v : Fin n ≃ Fin n) (m : ℕ) : Fin (n / m) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  fun i => latQ p p' α (cellSites v m i)

theorem cellQ_apply (v : Fin n ≃ Fin n) (m : ℕ) (i : Fin (n / m)) :
    cellQ (q := q) p p' α v m i = latQ p p' α (cellSites v m i) :=
  rfl

/-- The projectors of the cells are a family of commuting orthogonal projections. -/
theorem isProjFamily_cellQ (v : Fin n ≃ Fin n) (m : ℕ) : IsProjFamily (cellQ (q := q) p p' α v m) where
  herm i := conjTranspose_latQ p p' α (cellSites v m i)
  idem i := latQ_mul_self p p' α (cellSites v m i)
  comm i j := by
    show Commute (latQ (q := q) p p' α (cellSites v m i)) (latQ p p' α (cellSites v m j))
    by_cases hij : i = j
    · subst hij
      exact Commute.refl _
    · exact commute_latQ_of_disjoint (disjoint_cellSites v fun h => hij (Fin.ext h))
        (actsOn_latQ p p' α (cellSites v m i))

end CellQ

/-! ## The cell graph -/

section CellGraph

variable {m : ℕ}

/-- The cell graph: two distinct cells are adjacent when an edge of `G` joins them. -/
def cellGraph (G : SimpleGraph (Fin n)) (v : Fin n ≃ Fin n) (m : ℕ) : SimpleGraph (Fin (n / m)) where
  Adj i j := i ≠ j ∧ ∃ x ∈ cellSites v m i, ∃ y ∈ cellSites v m j, G.Adj x y
  symm := by
    constructor
    intro i j h
    obtain ⟨hij, x, hx, y, hy, hxy⟩ := h
    exact ⟨hij.symm, y, hy, x, hx, hxy.symm⟩
  loopless := by constructor; intro i h; exact h.1 rfl

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n ≃ Fin n) (m : ℕ) :
    DecidableRel (cellGraph G v m).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ∃ x ∈ cellSites v m i, ∃ y ∈ cellSites v m j, G.Adj x y))

theorem cellGraph_adj {G : SimpleGraph (Fin n)} {v : Fin n ≃ Fin n} {i j : Fin (n / m)} :
    (cellGraph G v m).Adj i j ↔ i ≠ j ∧ ∃ x ∈ cellSites v m i, ∃ y ∈ cellSites v m j, G.Adj x y :=
  Iff.rfl

/-- For `G` of maximum degree `d`, every cell has at most `(m + 1) d` neighbours in the cell graph. -/
theorem cellGraph_degree_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {d : ℕ} (hdeg : MaxDegLe G d)
    (v : Fin n ≃ Fin n) (_hm : 2 ≤ m) (_hr : n % m ≤ n / m) (i : Fin (n / m)) :
    ((cellGraph G v m).neighborFinset i).card ≤ (m + 1) * d := by
  have hsub : (cellGraph G v m).neighborFinset i ⊆ (cellSites v m i).biUnion fun x =>
      (Finset.univ.filter fun y => G.Adj x y).biUnion fun y =>
        Finset.univ.filter fun j : Fin (n / m) => y ∈ cellSites v m j := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, cellGraph_adj] at hj
    obtain ⟨-, x, hx, y, hy, hxy⟩ := hj
    exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_biUnion.2
      ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩⟩
  have hone : ∀ y : Fin n, (Finset.univ.filter fun j : Fin (n / m) => y ∈ cellSites v m j).card ≤ 1 := by
    intro y
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    by_contra hab
    exact Finset.disjoint_left.1 (disjoint_cellSites v fun h => hab (Fin.ext h)) ha.2 hb.2
  calc ((cellGraph G v m).neighborFinset i).card
      ≤ ∑ x ∈ cellSites v m i, ((Finset.univ.filter fun y => G.Adj x y).biUnion fun y =>
          Finset.univ.filter fun j : Fin (n / m) => y ∈ cellSites v m j).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ cellSites v m i, d := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y),
              (Finset.univ.filter fun j : Fin (n / m) => y ∈ cellSites v m j).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Finset.univ.filter (fun y => G.Adj x y), 1 := Finset.sum_le_sum fun y _ => hone y
          _ = (Finset.univ.filter fun y => G.Adj x y).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ d := hdeg x
    _ = (cellSites v m i).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (m + 1) * d := Nat.mul_le_mul_right d (card_cellSites_le v m i)

end CellGraph

/-! ## Leaves -/

section Leaves

variable {m : ℕ}

/-- The cells of the leaf of the virtual edge `j` (positions `j`, `j + 1`): the cells `cellOf j` and
`cellOf (j + 1)` (one or two cells) if `j + 1 < n`, no cell otherwise. -/
def leafCells (n m j : ℕ) : Finset (Fin (n / m)) :=
  if j + 1 < n then
    Finset.univ.filter fun i : Fin (n / m) => (i : ℕ) = cellOf n m j ∨ (i : ℕ) = cellOf n m (j + 1)
  else ∅

/-- The sites of the leaf of the virtual edge `j`. -/
def leafSites (v : Fin n ≃ Fin n) (m j : ℕ) : Finset (Fin n) :=
  (leafCells n m j).biUnion fun i => cellSites v m i

theorem mem_leafCells {j : ℕ} {i : Fin (n / m)} :
    i ∈ leafCells n m j ↔ j + 1 < n ∧ ((i : ℕ) = cellOf n m j ∨ (i : ℕ) = cellOf n m (j + 1)) := by
  unfold leafCells
  split_ifs with h
  · rw [Finset.mem_filter]
    exact ⟨fun h' => ⟨h, h'.2⟩, fun h' => ⟨Finset.mem_univ _, h'.2⟩⟩
  · simp [h]

theorem card_leafCells_le (j : ℕ) : (leafCells n m j).card ≤ 2 := by
  unfold leafCells
  split_ifs
  · rw [← Finset.card_map Fin.valEmbedding]
    calc _ ≤ ({cellOf n m j, cellOf n m (j + 1)} : Finset ℕ).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
          have := (Finset.mem_filter.1 hi).2
          rw [Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]
          exact this
      _ ≤ 2 := Finset.card_le_two
  · simp

/-- A leaf has one or two cells. -/
theorem card_leafCells (hm : 2 ≤ m) (hr : n % m ≤ n / m) {j : ℕ} (hj : j + 1 < n) :
    (leafCells n m j).card = 1 ∨ (leafCells n m j).card = 2 := by
  have hc := (cellOf_spec hm hr (show j < n by omega)).1
  have hpos : 0 < (leafCells n m j).card :=
    Finset.card_pos.2 ⟨⟨cellOf n m j, hc⟩, mem_leafCells.2 ⟨hj, Or.inl rfl⟩⟩
  have := card_leafCells_le (n := n) (m := m) j
  omega

/-- A site lies in the leaf `j` iff its cell is a cell of the leaf. -/
theorem mem_leafSites_iff_exists (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m) (j : ℕ) (x : Fin n) :
    x ∈ leafSites v m j ↔ ∃ i ∈ leafCells n m j, (i : ℕ) = cellOf n m (v.symm x) := by
  unfold leafSites
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, ((mem_cellSites_iff hm hr v x i).1 hx).symm⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, (mem_cellSites_iff hm hr v x i).2 hx.symm⟩

theorem mem_leafSites_iff (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m) {j : ℕ} (hj : j + 1 < n)
    (x : Fin n) :
    x ∈ leafSites v m j ↔ cellOf n m (v.symm x) = cellOf n m j ∨ cellOf n m (v.symm x) = cellOf n m (j + 1) := by
  rw [mem_leafSites_iff_exists v hm hr j x]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [← hx]
    exact (mem_leafCells.1 hi).2
  · intro h
    have hy := (cellOf_spec hm hr (v.symm x).2).1
    exact ⟨⟨cellOf n m (v.symm x), hy⟩, mem_leafCells.2 ⟨hj, h⟩, rfl⟩

/-- The sites of a leaf are an interval of positions. -/
theorem leafSites_eq_pathSitesV (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m) {j : ℕ} (hj : j + 1 < n) :
    leafSites v m j = pathSitesV v (cellStart n m (cellOf n m j)) (cellStart n m (cellOf n m (j + 1) + 1)) := by
  ext x
  rw [mem_leafSites_iff v hm hr hj, mem_pathSitesV_iff, cellStart_le_iff hm hr (v.symm x).2,
    lt_cellStart_iff hm hr (v.symm x).2]
  have h1 := cellOf_succ_le hm hr hj
  have h2 := cellOf_mono hm hr (Nat.le_add_right j 1) hj
  omega

theorem card_leafSites_le (v : Fin n ≃ Fin n) (_hm : 2 ≤ m) (_hr : n % m ≤ n / m) (j : ℕ) :
    (leafSites v m j).card ≤ 2 * (m + 1) := by
  unfold leafSites
  calc _ ≤ ∑ i ∈ leafCells n m j, (cellSites v m i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ leafCells n m j, (m + 1) := Finset.sum_le_sum fun i _ => card_cellSites_le v m i
    _ = (leafCells n m j).card * (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (m + 1) := Nat.mul_le_mul_right _ (card_leafCells_le j)

/-- Both sites of the virtual edge `j` lie in the leaf `j`. -/
theorem vEdge_mem_leafSites (v : Fin n ≃ Fin n) (hm : 2 ≤ m) (hr : n % m ≤ n / m) {j : ℕ} (hj : j + 1 < n) :
    v ⟨j, by omega⟩ ∈ leafSites v m j ∧ v ⟨j + 1, hj⟩ ∈ leafSites v m j := by
  constructor <;> rw [mem_leafSites_iff v hm hr hj] <;> simp

/-- Each cell lies in at most `m + 2` leaves. -/
theorem card_leaves_mem_le (hm : 2 ≤ m) (hr : n % m ≤ n / m) (i : Fin (n / m)) :
    ((Finset.range (n - 1)).filter fun j => i ∈ leafCells n m j).card ≤ m + 2 := by
  have hsub : (Finset.range (n - 1)).filter (fun j => i ∈ leafCells n m j) ⊆
      Finset.Ico (cellStart n m i - 1) (cellStart n m (i + 1)) := by
    intro j hj
    rw [Finset.mem_filter, mem_leafCells] at hj
    obtain ⟨-, hj1, hj2⟩ := hj
    rw [Finset.mem_Ico]
    rcases hj2 with h | h
    · have := cellOf_spec hm hr (show j < n by omega)
      rw [← h] at this
      omega
    · have := cellOf_spec hm hr hj1
      rw [← h] at this
      omega
  have h2 := cellStart_succ (n := n) (m := m) i
  calc _ ≤ (Finset.Ico (cellStart n m i - 1) (cellStart n m (i + 1))).card := Finset.card_le_card hsub
    _ ≤ m + 2 := by
        rw [Nat.card_Ico]
        split_ifs at h2 <;> omega

/-- Each virtual pair lies in at most `m + 2` leaves. -/
theorem card_leaves_vEdge_le (hm : 2 ≤ m) (hr : n % m ≤ n / m) (j' : ℕ) :
    ((Finset.range (n - 1)).filter fun j => (∃ i ∈ leafCells n m j, (i : ℕ) = cellOf n m j') ∧
      (∃ i ∈ leafCells n m j, (i : ℕ) = cellOf n m (j' + 1)) ∧ j' + 1 < n).card ≤ m + 2 := by
  by_cases hj' : j' + 1 < n
  · have hc := (cellOf_spec hm hr (show j' < n by omega)).1
    refine le_trans (Finset.card_le_card ?_) (card_leaves_mem_le hm hr ⟨cellOf n m j', hc⟩)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨hjr, ⟨i, hi, hie⟩, -, -⟩ := hj
    refine ⟨hjr, ?_⟩
    have : i = ⟨cellOf n m j', hc⟩ := Fin.ext hie
    rw [← this]
    exact hi
  · have h0 : ((Finset.range (n - 1)).filter fun j => (∃ i ∈ leafCells n m j, (i : ℕ) = cellOf n m j') ∧
        (∃ i ∈ leafCells n m j, (i : ℕ) = cellOf n m (j' + 1)) ∧ j' + 1 < n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hj' h.2.2
    rw [h0, Finset.card_empty]
    omega

end Leaves

/-! ## The bad patterns of a leaf -/

section BadProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bad patterns of a leaf `L` and their projector: the sum of the `patProj Q s` such that the cluster of the
paired (`false`) cells of `s` around `L` in the graph `Gc` has at least `S` members. -/
def leafBadProj {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) (S : ℕ) :
    Matrix ι ι ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => S ≤ (clusterOf Gc L (pairedSet s)).card), patProj Q s

/-- `1 - B⁺` is the sum of the projectors of the good patterns. -/
theorem one_sub_leafBadProj_eq {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (Gc : SimpleGraph (Fin M))
    (L : Finset (Fin M)) (S : ℕ) :
    1 - leafBadProj Q Gc L S =
      ∑ s ∈ Finset.univ.filter (fun s : Fin M → Bool => ¬ S ≤ (clusterOf Gc L (pairedSet s)).card),
        patProj Q s := by
  rw [← sum_patProj Q, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin M → Bool => S ≤ (clusterOf Gc L (pairedSet s)).card), leafBadProj, add_sub_cancel_left]

theorem posSemidef_leafBadProj {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) (S : ℕ) : (leafBadProj Q Gc L S).PosSemidef :=
  Matrix.posSemidef_sum _ fun s _ => hQ.posSemidef_patProj s

theorem one_sub_leafBadProj_posSemidef {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) (S : ℕ) : (1 - leafBadProj Q Gc L S).PosSemidef := by
  rw [one_sub_leafBadProj_eq]
  exact Matrix.posSemidef_sum _ fun s _ => hQ.posSemidef_patProj s

theorem conjTranspose_leafBadProj {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) (S : ℕ) : (leafBadProj Q Gc L S)ᴴ = leafBadProj Q Gc L S := by
  unfold leafBadProj
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => hQ.conjTranspose_patProj s

theorem leafBadProj_mul_self {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q)
    (Gc : SimpleGraph (Fin M)) (L : Finset (Fin M)) (S : ℕ) :
    leafBadProj Q Gc L S * leafBadProj Q Gc L S = leafBadProj Q Gc L S := by
  unfold leafBadProj
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single s (fun t _ hts => hQ.patProj_mul_of_ne (Ne.symm hts)) (fun h => absurd hs h),
    hQ.patProj_mul_self s]

end BadProj

end StrongKDesign
