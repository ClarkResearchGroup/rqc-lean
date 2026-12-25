import Designs.Model.MiddleStatement
import Misc.Designs.StrongKDesign.BlockMiddle.TileTree
import Designs.KCopies.HilbertSchmidt.BlockSweeps

/-!
# The path cover of `K_n` for a tile length `ℓ`

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. The sites `0, …, n − 1` are cut into the intervals
`[iℓ, (i+1)ℓ)` (the last tile runs to `n`), tile `i` has parent `i − 1`, and the layer of tile `i` is its parity.

## Main results

* `pathTileTree n ℓ : TileTree n`: `t = max (n / ℓ) 1` tiles; for `n < 2ℓ` this is the single tile `univ`.
* `pathTileTree_tile_card_ge`: every tile has at least `ℓ` sites when `n ≥ ℓ` (`ℓ > 0`).
* `pathTileTree_block_interval`: every block is an interval `[a, b)` with `b ≤ n`, at most `3ℓ` sites, and at
  least `2` sites when `n ≥ 2` and `2 ≤ ℓ`.
* `pathSweep n a b`: the edges `(a+2j, a+2j+1)` followed by `(a+2j+1, a+2j+2)` inside `[a, b)`.
* `pathSweep_isBlockSweep`, `pathSweep_reverse_isBlockSweep`: `IsBlockSweep 2 [a, b)` for the sweep and its reverse.
* `pathEven_pairwise`, `pathOdd_pairwise`: each half is a matching layer.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The sites `a ≤ x < b`. -/
def ivl (n a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => a ≤ x.val ∧ x.val < b

theorem mem_ivl {a b : ℕ} {x : Fin n} : x ∈ ivl n a b ↔ a ≤ x.val ∧ x.val < b := by
  simp [ivl]

theorem card_ivl {a b : ℕ} (hb : b ≤ n) : (ivl n a b).card = b - a := by
  have : ivl n a b = (Finset.Ico a b).attachFin (fun m hm => lt_of_lt_of_le (Finset.mem_Ico.1 hm).2 hb) := by
    ext x; simp [ivl, Finset.mem_attachFin]
  rw [this, Finset.card_attachFin, Nat.card_Ico]

/-! ## The tile tree -/

/-- Number of tiles. -/
def pathT (n ℓ : ℕ) : ℕ := max (n / ℓ) 1

/-- The tile tree: tile `i` is `{x | min (x / ℓ) (t − 1) = i}`, parent `i − 1`, layer `i % 2 = 1`. -/
def pathTileTree (n ℓ : ℕ) : TileTree n where
  t := pathT n ℓ
  t_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
  tile i := Finset.univ.filter fun x => min (x.val / ℓ) (pathT n ℓ - 1) = i.val
  par i := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  par_lt i hi := by
    show i.val - 1 < i.val
    omega
  disj i j hij := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hij (Fin.ext (h1.symm.trans h2))
  cover x := ⟨⟨min (x.val / ℓ) (pathT n ℓ - 1), by
    have := lt_of_lt_of_le one_pos (le_max_right (n / ℓ) 1)
    unfold pathT at *; omega⟩, by simp⟩
  layer i := decide (i.val % 2 = 1)
  layer_par i hi := by
    simp only [ne_eq, decide_eq_decide]
    show ¬ (i.val % 2 = 1 ↔ (i.val - 1) % 2 = 1)
    omega

theorem mem_tile {ℓ : ℕ} (i : Fin (pathTileTree n ℓ).t) (x : Fin n) :
    x ∈ (pathTileTree n ℓ).tile i ↔ min (x.val / ℓ) (pathT n ℓ - 1) = i.val := by
  simp [pathTileTree]

theorem pathT_pos (n ℓ : ℕ) : 1 ≤ pathT n ℓ := le_max_right _ _

theorem pathT_lt {ℓ : ℕ} (hℓ : 0 < ℓ) : n < (pathT n ℓ + 1) * ℓ := by
  unfold pathT
  rcases le_total (n / ℓ) 1 with h | h
  · rw [max_eq_right h]
    have : n / ℓ + 1 ≤ 2 := by omega
    have := Nat.lt_succ_of_le (Nat.div_mul_le_self n ℓ)
    have h2 := Nat.lt_mul_div_succ n hℓ
    calc n < ℓ * (n / ℓ + 1) := h2
      _ ≤ ℓ * (1 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (1 + 1) * ℓ := by ring
  · rw [max_eq_left h]
    have h2 := Nat.lt_mul_div_succ n hℓ
    calc n < ℓ * (n / ℓ + 1) := h2
      _ = (n / ℓ + 1) * ℓ := by ring

theorem pathT_mul_le {ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) : pathT n ℓ * ℓ ≤ n := by
  have h1 : 1 ≤ n / ℓ := (Nat.le_div_iff_mul_le hℓ).2 (by omega)
  unfold pathT
  rw [max_eq_left h1]
  exact Nat.div_mul_le_self n ℓ

/-- The tile `i` is the interval `[iℓ, e_i)` with `e_i = n` for the last tile and `(i+1)ℓ` otherwise. -/
theorem tile_eq_ivl {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin (pathTileTree n ℓ).t) :
    (pathTileTree n ℓ).tile i = ivl n (i.val * ℓ) (if i.val + 1 = pathT n ℓ then n else (i.val + 1) * ℓ) := by
  have hi : i.val < pathT n ℓ := i.2
  ext x
  rw [mem_tile, mem_ivl]
  have e1 : i.val * ℓ ≤ x.val ↔ i.val ≤ x.val / ℓ := (Nat.le_div_iff_mul_le hℓ).symm
  have e2 : x.val < (i.val + 1) * ℓ ↔ x.val / ℓ < i.val + 1 := (Nat.div_lt_iff_lt_mul hℓ).symm
  split_ifs with h
  · have := x.2
    constructor
    · intro hm; refine ⟨e1.2 (by omega), this⟩
    · rintro ⟨h1, _⟩; have := e1.1 h1; omega
  · constructor
    · intro hm; exact ⟨e1.2 (by omega), e2.2 (by omega)⟩
    · rintro ⟨h1, h2⟩; have := e1.1 h1; have := e2.1 h2; omega

theorem tile_card_ge {ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (i : Fin (pathTileTree n ℓ).t) :
    ℓ ≤ ((pathTileTree n ℓ).tile i).card := by
  have hi : i.val < pathT n ℓ := i.2
  have h1 := pathT_mul_le hℓ hn
  rw [tile_eq_ivl hℓ]
  split_ifs with h
  · rw [card_ivl le_rfl]
    have : pathT n ℓ * ℓ = i.val * ℓ + ℓ := by rw [← h]; ring
    omega
  · rw [card_ivl (by
      have : (i.val + 1) * ℓ ≤ pathT n ℓ * ℓ := Nat.mul_le_mul_right _ (by omega)
      omega)]
    have : (i.val + 1) * ℓ = i.val * ℓ + ℓ := by ring
    omega

theorem pathTileTree_tile_card_ge {ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) (i : Fin (pathTileTree n ℓ).t) :
    ℓ ≤ ((pathTileTree n ℓ).tile i).card := tile_card_ge hℓ hn i

/-- A single tile when `n < 2ℓ`. -/
theorem pathTileTree_single {ℓ : ℕ} (hℓ : 0 < ℓ) (hn : n < 2 * ℓ) :
    (pathTileTree n ℓ).t = 1 ∧ (pathTileTree n ℓ).tile ⟨0, by
      have := pathT_pos n ℓ; show 0 < pathT n ℓ; omega⟩ = Finset.univ := by
  have ht : pathT n ℓ = 1 := by
    unfold pathT
    have : n / ℓ < 2 := (Nat.div_lt_iff_lt_mul hℓ).2 (by omega)
    omega
  refine ⟨ht, ?_⟩
  ext x
  rw [mem_tile]
  simp [ht]

/-- Every block is an interval `[a, b)` of at most `3ℓ` sites (at least 2 sites if `n ≥ 2`, `2 ≤ ℓ`). -/
theorem pathTileTree_block_interval {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin (pathTileTree n ℓ).t) :
    ∃ a b, b ≤ n ∧ (pathTileTree n ℓ).block i = ivl n a b ∧ b - a ≤ 3 * ℓ ∧ (2 ≤ n → 2 ≤ b - a) := by
  have hℓ0 : 0 < ℓ := by omega
  have hi : i.val < pathT n ℓ := i.2
  refine ⟨i.val * ℓ, if i.val + 2 ≥ pathT n ℓ then n else (i.val + 2) * ℓ, ?_, ?_, ?_, ?_⟩
  · split_ifs with h
    · exact le_rfl
    · have : (i.val + 2) * ℓ ≤ pathT n ℓ * ℓ := Nat.mul_le_mul_right _ (by omega)
      have h1 : ℓ ≤ n := by
        by_contra hc
        replace hc := not_le.1 hc
        have : pathT n ℓ = 1 := by
          unfold pathT
          have : n / ℓ = 0 := Nat.div_eq_of_lt hc
          omega
        omega
      have := pathT_mul_le hℓ0 h1
      omega
  · ext x
    have e1 : i.val * ℓ ≤ x.val ↔ i.val ≤ x.val / ℓ := (Nat.le_div_iff_mul_le hℓ0).symm
    have e2 : x.val < (i.val + 2) * ℓ ↔ x.val / ℓ < i.val + 2 := (Nat.div_lt_iff_lt_mul hℓ0).symm
    have hx := x.2
    rw [mem_ivl, TileTree.block, Finset.mem_union, Finset.mem_biUnion, mem_tile]
    simp only [TileTree.children, Finset.mem_filter, Finset.mem_univ, true_and, mem_tile]
    constructor
    · rintro (h | ⟨c, ⟨hc0, hc⟩, h⟩)
      · have : i.val ≤ x.val / ℓ := by
          have := (pathTileTree n ℓ).t
          omega
        refine ⟨e1.2 this, ?_⟩
        split_ifs with hb
        · exact hx
        · exact e2.2 (by omega)
      · have hc' : c.val - 1 = i.val := by
          have := congrArg Fin.val hc
          simpa [pathTileTree] using this
        refine ⟨e1.2 (by omega), ?_⟩
        split_ifs with hb
        · exact hx
        · exact e2.2 (by omega)
    · rintro ⟨h1, h2⟩
      have h1' := e1.1 h1
      by_cases hw : min (x.val / ℓ) (pathT n ℓ - 1) = i.val
      · exact Or.inl hw
      · right
        have hlt : min (x.val / ℓ) (pathT n ℓ - 1) < pathT n ℓ := by omega
        refine ⟨⟨min (x.val / ℓ) (pathT n ℓ - 1), hlt⟩, ⟨?_, ?_⟩, rfl⟩
        · show 0 < min (x.val / ℓ) (pathT n ℓ - 1)
          omega
        · apply Fin.ext
          show min (x.val / ℓ) (pathT n ℓ - 1) - 1 = i.val
          split_ifs at h2 with hb
          · omega
          · have := e2.1 h2; omega
  · split_ifs with h
    · have hlt := pathT_lt (n := n) hℓ0
      have hmul : (pathT n ℓ + 1) * ℓ ≤ (i.val + 3) * ℓ := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (i.val + 3) * ℓ = i.val * ℓ + 3 * ℓ := by ring
      have hm3 : (pathT n ℓ + 1) * ℓ = pathT n ℓ * ℓ + ℓ := by ring
      omega
    · have : (i.val + 2) * ℓ = i.val * ℓ + 2 * ℓ := by ring
      omega
  · intro hn2
    split_ifs with h
    · by_cases hT : pathT n ℓ = 1
      · have : i.val = 0 := by omega
        simp [this]; omega
      · have h1 : ℓ ≤ n := by
          by_contra hc
          replace hc := not_le.1 hc
          have : pathT n ℓ = 1 := by
            unfold pathT
            have : n / ℓ = 0 := Nat.div_eq_of_lt hc
            omega
          exact hT this
        have := pathT_mul_le hℓ0 h1
        have hmul : (i.val + 1) * ℓ ≤ pathT n ℓ * ℓ := Nat.mul_le_mul_right _ (by omega)
        have : (i.val + 1) * ℓ = i.val * ℓ + ℓ := by ring
        omega
    · have : (i.val + 2) * ℓ = i.val * ℓ + 2 * ℓ := by ring
      omega

/-! ## The path sweep -/

/-- The edge `(x, x + 1)` if `x + 1 < n`. -/
def mkEdge (n x : ℕ) : Option (Edge n) :=
  if h : x + 1 < n then some ⟨(⟨x, by omega⟩, ⟨x + 1, h⟩), by simp [Fin.ext_iff]⟩ else none

theorem mkEdge_eq_some {x : ℕ} {e : Edge n} (h : mkEdge n x = some e) :
    e.1.1.val = x ∧ e.1.2.val = x + 1 := by
  unfold mkEdge at h
  split_ifs at h with hx
  · cases h; exact ⟨rfl, rfl⟩

theorem mkEdge_exists {x : ℕ} (h : x + 1 < n) :
    ∃ e : Edge n, mkEdge n x = some e := by
  unfold mkEdge
  simp only [h, dite_true]
  exact ⟨_, rfl⟩

/-- The left endpoints of the edges of layer `r` of the path sweep on `[a, b)`. -/
def pathXs (a b r : ℕ) : List ℕ :=
  (List.range b).filter fun x => decide (a ≤ x ∧ (x - a) % 2 = r ∧ x + 1 < b)

theorem mem_pathXs {a b r x : ℕ} : x ∈ pathXs a b r ↔ a ≤ x ∧ (x - a) % 2 = r ∧ x + 1 < b := by
  simp only [pathXs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

/-- Layer `r` of the path sweep on `[a, b)`: the edges `(x, x + 1)` with `x ≡ a + r (mod 2)`. -/
def pathLayer (n a b r : ℕ) : List (Edge n) := (pathXs a b r).filterMap (mkEdge n)

/-- The edges `(a + 2j, a + 2j + 1)` inside `[a, b)`. -/
def pathEven (n a b : ℕ) : List (Edge n) := pathLayer n a b 0

/-- The edges `(a + 2j + 1, a + 2j + 2)` inside `[a, b)`. -/
def pathOdd (n a b : ℕ) : List (Edge n) := pathLayer n a b 1

/-- The path sweep of `[a, b)`: the even edges, then the odd edges. -/
def pathSweep (n a b : ℕ) : List (Edge n) := pathEven n a b ++ pathOdd n a b

theorem filterMap_mkEdge_map (l : List ℕ) (h : ∀ x ∈ l, x + 1 < n) :
    ((l.filterMap (mkEdge n)).map fun e => e.1.1.val) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨e, he⟩ := mkEdge_exists (n := n) (h x (List.mem_cons_self ..))
    rw [List.filterMap_cons_some he, List.map_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      (mkEdge_eq_some he).1]

theorem mem_pathLayer {a b r : ℕ} {e : Edge n} (he : e ∈ pathLayer n a b r) :
    a ≤ e.1.1.val ∧ (e.1.1.val - a) % 2 = r ∧ e.1.1.val + 1 < b ∧ e.1.2.val = e.1.1.val + 1 := by
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.1 he
  obtain ⟨h1, h2⟩ := mkEdge_eq_some hxe
  rw [mem_pathXs] at hx
  rw [h1, h2]
  exact ⟨hx.1, hx.2.1, hx.2.2, rfl⟩

theorem exists_mem_pathLayer {a b : ℕ} (hb : b ≤ n) {x : ℕ} (h1 : a ≤ x) (h2 : x + 1 < b) :
    ∃ e ∈ pathLayer n a b ((x - a) % 2), e.1.1.val = x ∧ e.1.2.val = x + 1 := by
  obtain ⟨e, he⟩ := mkEdge_exists (n := n) (x := x) (by omega)
  refine ⟨e, List.mem_filterMap.2 ⟨x, mem_pathXs.2 ⟨h1, rfl, h2⟩, he⟩, mkEdge_eq_some he⟩

theorem pathLayer_pairwise (a b r : ℕ) : (pathLayer n a b r).Pairwise fun e f => ¬ Touches e f := by
  unfold pathLayer
  rw [List.pairwise_filterMap]
  have h0 : (pathXs a b r).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  refine List.Pairwise.imp_of_mem ?_ h0
  intro x y hx hy hxy e he f hf
  have hx' := mem_pathXs.1 hx
  have hy' := mem_pathXs.1 hy
  obtain ⟨e1, e2⟩ := mkEdge_eq_some he
  obtain ⟨f1, f2⟩ := mkEdge_eq_some hf
  unfold Touches
  simp only [not_or]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> omega

theorem pathEven_pairwise (a b : ℕ) : (pathEven n a b).Pairwise fun e f => ¬ Touches e f :=
  pathLayer_pairwise a b 0

theorem pathOdd_pairwise (a b : ℕ) : (pathOdd n a b).Pairwise fun e f => ¬ Touches e f :=
  pathLayer_pairwise a b 1

theorem mem_pathSweep {a b : ℕ} {e : Edge n} :
    e ∈ pathSweep n a b ↔ ∃ r, (r = 0 ∨ r = 1) ∧ e ∈ pathLayer n a b r := by
  simp only [pathSweep, pathEven, pathOdd, List.mem_append]
  constructor
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr rfl, h⟩
  · rintro ⟨r, hr | hr, h⟩
    · subst hr; exact Or.inl h
    · subst hr; exact Or.inr h

theorem pathSweep_map_nodup {a b : ℕ} (hb : b ≤ n) :
    ((pathSweep n a b).map fun e => e.1.1.val).Nodup := by
  unfold pathSweep pathEven pathOdd pathLayer
  rw [List.map_append, filterMap_mkEdge_map _ (fun x hx => by have := (mem_pathXs.1 hx).2.2; omega),
    filterMap_mkEdge_map _ (fun x hx => by have := (mem_pathXs.1 hx).2.2; omega)]
  rw [List.nodup_append]
  refine ⟨List.Nodup.filter _ (List.nodup_range), List.Nodup.filter _ (List.nodup_range), ?_⟩
  intro x hx y hy hxy
  subst hxy
  have := (mem_pathXs.1 hx).2.1
  have := (mem_pathXs.1 hy).2.1
  omega

/-- A list of edges `(x, x + 1)` with distinct left endpoints: every edge touches at most two others. -/
theorem path_count_le {T : List (Edge n)} (hT : ∀ e ∈ T, e.1.2.val = e.1.1.val + 1)
    (hnd : (T.map fun e => e.1.1.val).Nodup) (i : Fin T.length) :
    (Finset.univ.filter fun j : Fin T.length => i < j ∧ Touches (T.get i) (T.get j)).card ≤ 2 ∧
    (Finset.univ.filter fun j : Fin T.length => j < i ∧ Touches (T.get i) (T.get j)).card ≤ 2 := by
  have hT' : T.Nodup := List.Nodup.of_map _ hnd
  have key : ∀ P : Fin T.length → Prop, [DecidablePred P] → (∀ j, P j → j ≠ i) →
      (Finset.univ.filter fun j : Fin T.length => P j ∧ Touches (T.get i) (T.get j)).card ≤ 2 := by
    intro P _ hP
    have hS : ({(T.get i).1.1.val - 1, (T.get i).1.1.val + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    refine le_trans ?_ hS
    refine Finset.card_le_card_of_injOn (fun j => (T.get j).1.1.val) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      obtain ⟨hPj, ht⟩ := hj
      have hji := hP j hPj
      have h1 := hT _ (List.get_mem T i)
      have h2 := hT _ (List.get_mem T j)
      have hne : (T.get j).1.1.val ≠ (T.get i).1.1.val := by
        intro h
        apply hji
        have := List.inj_on_of_nodup_map hnd (List.get_mem T j) (List.get_mem T i) h
        exact (hT'.get_inj_iff.1 this)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Touches at ht
      rcases ht with h | h | h | h <;> have := congrArg Fin.val h <;> omega
    · intro j _ j' _ h
      exact hT'.get_inj_iff.1 (List.inj_on_of_nodup_map hnd (List.get_mem T j) (List.get_mem T j') h)
  exact ⟨key (fun j => i < j) (fun j hj hh => by subst hh; exact lt_irrefl _ hj),
    key (fun j => j < i) (fun j hj hh => by subst hh; exact lt_irrefl _ hj)⟩

theorem pathSweep_count {a b : ℕ} (hb : b ≤ n) (i : Fin (pathSweep n a b).length) :
    (Finset.univ.filter fun j : Fin (pathSweep n a b).length => i < j ∧ Touches ((pathSweep n a b).get i)
      ((pathSweep n a b).get j)).card ≤ 2 ∧
    (Finset.univ.filter fun j : Fin (pathSweep n a b).length => j < i ∧ Touches ((pathSweep n a b).get i)
      ((pathSweep n a b).get j)).card ≤ 2 :=
  path_count_le (fun e he => by
    obtain ⟨r, _, h⟩ := mem_pathSweep.1 he
    exact (mem_pathLayer h).2.2.2) (pathSweep_map_nodup hb) i

theorem pathSweep_connected {a b : ℕ} (hb : b ≤ n) (T : List (Edge n)) (hT : ∀ e, e ∈ T ↔ e ∈ pathSweep n a b)
    {x y : Fin n} (hx : x ∈ ivl n a b) (hy : y ∈ ivl n a b) : (gateGraph T).Reachable x y := by
  rw [mem_ivl] at hx hy
  have step : ∀ m : ℕ, ∀ hm : m < b, a ≤ m → (gateGraph T).Reachable ⟨a, by omega⟩ ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm ha
      have : a = 0 := by omega
      subst this; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm ha
      by_cases hma : a ≤ m
      · refine (ih (by omega) hma).trans (SimpleGraph.Adj.reachable ?_)
        obtain ⟨e, he, e1, e2⟩ := exists_mem_pathLayer (a := a) hb hma (by omega : m + 1 < b)
        have hmem : e ∈ T := (hT e).2 (mem_pathSweep.2 ⟨_, by omega, he⟩)
        unfold gateGraph
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨⟨e, hmem, ?_⟩, ?_⟩
        · have h1 : e.1.1 = ⟨m, by omega⟩ := Fin.ext e1
          have h2 : e.1.2 = ⟨m + 1, by omega⟩ := Fin.ext e2
          simp [edgeSym, h1, h2]
        · intro h; have := congrArg Fin.val h; simp at this
      · have : m + 1 = a := by omega
        subst this; exact SimpleGraph.Reachable.refl _
  exact (step x.val hx.2 hx.1).symm.trans (step y.val hy.2 hy.1)

theorem pathSweep_isBlockSweep {a b : ℕ} (hb : b ≤ n) : IsBlockSweep 2 (ivl n a b) (pathSweep n a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨r, _, h⟩ := mem_pathSweep.1 he
    obtain ⟨h1, _, h3, h4⟩ := mem_pathLayer h
    rw [mem_ivl, mem_ivl]
    omega
  · intro x hx y hy
    exact pathSweep_connected hb _ (fun _ => Iff.rfl) hx hy
  · intro i
    exact pathSweep_count hb i

theorem pathSweep_reverse_isBlockSweep {a b : ℕ} (hb : b ≤ n) :
    IsBlockSweep 2 (ivl n a b) (pathSweep n a b).reverse := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact (pathSweep_isBlockSweep (a := a) hb).1 e (List.mem_reverse.1 he)
  · intro x hx y hy
    exact pathSweep_connected hb _ (fun e => List.mem_reverse) hx hy
  · intro i
    refine path_count_le (fun e he => ?_) ?_ i
    · obtain ⟨r, _, h⟩ := mem_pathSweep.1 (List.mem_reverse.1 he)
      exact (mem_pathLayer h).2.2.2
    · rw [List.map_reverse, List.nodup_reverse]
      exact pathSweep_map_nodup hb

end StrongKDesign
