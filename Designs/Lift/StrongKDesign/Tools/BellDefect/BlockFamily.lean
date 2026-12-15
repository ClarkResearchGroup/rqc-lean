import StrongKDesign.Tools.BellDefect.IvBlocks

/-!
# The block family on a graph with a virtual path

For a graph `G` on `n` sites, a virtual path `VP : VPath (gEdges G).toList` and a block length `M`
(`1 ≤ M`, `2 M ≤ n`), the index type `BlockIdx G n M` has one interval block for each `s < ivN n M` and one
edge block for each edge `z` of `G`. Every block is a connected set of edges `blkE i` of `G` with vertex set
`blkA i`, of `2 M` to `9 M + 1` sites.

* interval block `s`: the edges and sites of the segments of `VP` at the positions `[ivLo s, ivHi s)`, weight `1`;
* edge block of `z`, weight `1 / (25 M²)`: if an endpoint `c` of `z` has degree at least `2 M`, the edges from `c` to
  the group of `2 M` to `4 M - 1` neighbours of `c` that contains the other endpoint of `z` (the neighbours of `c`
  are cut by rank into consecutive groups of `2 M`, the last group absorbs the remainder); otherwise the edges of
  the interval block that contains an endpoint of `z`, together with `z`.

## Main results

* `connOn_blk`, `blkE_subset`, `two_mul_le_card_blkA`, `card_blkA_le`, `pathSitesV_subset_blkA`,
  `mem_blkA_of_mem_edge`;
* `blk_mult_le`: every edge `g` lies in blocks of total weight at most `6`;
* `sum_blkW_le`: the total weight is at most `n + |E|`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The index type of the blocks: interval blocks and edges. -/
abbrev BlockIdx {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (n M : ℕ) : Type :=
  Fin (ivN n M) ⊕ {z : Sym2 (Fin m) // z ∈ G.edgeFinset}

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Groups of neighbours -/

/-- The rank of `w` among the neighbours of `c`. -/
def nbrRank (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c w : Fin n) : ℕ :=
  ((G.neighborFinset c).filter (· < w)).card

/-- The group of the neighbour `w` of `c`: ranks are cut into groups of `2 M`, the last group takes the rest. -/
def chunkIdx (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) (c w : Fin n) : ℕ :=
  min (nbrRank G c w / (2 * M)) (G.degree c / (2 * M) - 1)

/-- The neighbours of `c` in the same group as `y`. -/
def chunk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) (c y : Fin n) : Finset (Fin n) :=
  (G.neighborFinset c).filter fun w => chunkIdx G M c w = chunkIdx G M c y

theorem chunk_subset (M : ℕ) (c y : Fin n) : chunk G M c y ⊆ G.neighborFinset c := Finset.filter_subset _ _

theorem mem_chunk {M : ℕ} {c y w : Fin n} :
    w ∈ chunk G M c y ↔ G.Adj c w ∧ chunkIdx G M c w = chunkIdx G M c y := by
  simp [chunk]

theorem nbrRank_lt {c w : Fin n} (hw : w ∈ G.neighborFinset c) : nbrRank G c w < G.degree c := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => lt_irrefl w (Finset.mem_filter.1 (h hw)).2⟩

theorem nbrRank_lt_of_lt {c w w' : Fin n} (hw : w ∈ G.neighborFinset c) (h : w < w') :
    nbrRank G c w < nbrRank G c w' := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · intro hsub
    have := hsub (Finset.mem_filter.2 ⟨hw, h⟩)
    exact lt_irrefl w (Finset.mem_filter.1 this).2

theorem nbrRank_injOn (c : Fin n) : Set.InjOn (nbrRank G c) ↑(G.neighborFinset c) := by
  intro w hw w' hw' h
  rcases lt_trichotomy w w' with h1 | h1 | h1
  · exact absurd h (nbrRank_lt_of_lt hw h1).ne
  · exact h1
  · exact absurd h (nbrRank_lt_of_lt hw' h1).ne'

theorem image_nbrRank (c : Fin n) :
    (G.neighborFinset c).image (nbrRank G c) = Finset.range (G.degree c) := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_range.2 (nbrRank_lt hw)
  · rw [Finset.card_image_of_injOn (nbrRank_injOn c), Finset.card_range,
      SimpleGraph.card_neighborFinset_eq_degree]

theorem card_chunk_eq (M : ℕ) (c y : Fin n) : (chunk G M c y).card =
    ((Finset.range (G.degree c)).filter fun p =>
      min (p / (2 * M)) (G.degree c / (2 * M) - 1) = chunkIdx G M c y).card := by
  rw [← Finset.card_image_of_injOn ((nbrRank_injOn c).mono (Finset.coe_subset.2 (chunk_subset M c y)))]
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, chunk]
  constructor
  · rintro ⟨w, ⟨hw, hidx⟩, rfl⟩
    exact ⟨nbrRank_lt hw, hidx⟩
  · rintro ⟨hp, hidx⟩
    have : p ∈ (G.neighborFinset c).image (nbrRank G c) := by
      rw [image_nbrRank]; exact Finset.mem_range.2 hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
    exact ⟨w, ⟨hw, hidx⟩, rfl⟩

theorem card_range_filter_min (L d k : ℕ) (hL : 0 < L) (hd : L ≤ d) (hk : k ≤ d / L - 1) :
    L ≤ ((Finset.range d).filter fun p => min (p / L) (d / L - 1) = k).card ∧
    ((Finset.range d).filter fun p => min (p / L) (d / L - 1) = k).card < 2 * L := by
  have hD : 1 ≤ d / L := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have h1 : d / L * L ≤ d := Nat.div_mul_le_self d L
  have h2 : d < (d / L + 1) * L := by
    have := Nat.lt_div_mul_add (a := d) hL
    rw [add_mul, one_mul]; omega
  by_cases hk' : k < d / L - 1
  · have hfil : ((Finset.range d).filter fun p => min (p / L) (d / L - 1) = k) =
        Finset.Ico (k * L) ((k + 1) * L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have e1 : k * L ≤ p ↔ k ≤ p / L := (Nat.le_div_iff_mul_le hL).symm
      have e2 : p < (k + 1) * L ↔ p / L < k + 1 := (Nat.div_lt_iff_lt_mul hL).symm
      have e3 : (k + 1) * L ≤ (d / L - 1) * L := Nat.mul_le_mul_right L (by omega)
      have e4 : (d / L - 1) * L ≤ d / L * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [hfil, Nat.card_Ico]
    have : (k + 1) * L = k * L + L := by ring
    omega
  · have hk2 : k = d / L - 1 := by omega
    subst hk2
    have hfil : ((Finset.range d).filter fun p => min (p / L) (d / L - 1) = d / L - 1) =
        Finset.Ico ((d / L - 1) * L) d := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have e1 : (d / L - 1) * L ≤ p ↔ d / L - 1 ≤ p / L := (Nat.le_div_iff_mul_le hL).symm
      omega
    rw [hfil, Nat.card_Ico]
    have e5 : (d / L - 1) * L + L = d / L * L := by
      calc (d / L - 1) * L + L = ((d / L - 1) + 1) * L := by ring
        _ = d / L * L := by rw [Nat.sub_add_cancel hD]
    have e6 : (d / L + 1) * L = d / L * L + L := by ring
    omega

theorem two_mul_le_card_chunk {M : ℕ} (hM : 1 ≤ M) {c : Fin n} (hd : 2 * M ≤ G.degree c) (y : Fin n) :
    2 * M ≤ (chunk G M c y).card := by
  rw [card_chunk_eq]
  exact (card_range_filter_min (2 * M) _ _ (by omega) hd (min_le_right _ _)).1

theorem card_chunk_lt {M : ℕ} (hM : 1 ≤ M) (c y : Fin n) : (chunk G M c y).card < 4 * M := by
  by_cases hd : 2 * M ≤ G.degree c
  · rw [card_chunk_eq]
    have := (card_range_filter_min (2 * M) (G.degree c) (chunkIdx G M c y) (by omega) hd (min_le_right _ _)).2
    omega
  · have := Finset.card_le_card (chunk_subset (G := G) M c y)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega


/-! ## The blocks -/

section Blocks

/-- An endpoint of `z` has degree at least `2 M`. -/
def IsStar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) (z : Sym2 (Fin n)) : Prop :=
  ∃ c ∈ z, 2 * M ≤ G.degree c

theorem exists_rep (z : Sym2 (Fin n)) : ∃ p : Fin n × Fin n, s(p.1, p.2) = z := by
  induction z using Sym2.ind with
  | _ a b => exact ⟨(a, b), rfl⟩

/-- A chosen ordered pair of endpoints of `z`. -/
def rep (z : Sym2 (Fin n)) : Fin n × Fin n := Classical.choose (exists_rep z)

theorem rep_spec (z : Sym2 (Fin n)) : s((rep z).1, (rep z).2) = z := Classical.choose_spec (exists_rep z)

theorem rep_fst_mem (z : Sym2 (Fin n)) : (rep z).1 ∈ z := by
  have h2 : (rep z).1 ∈ s((rep z).1, (rep z).2) := Sym2.mem_mk_left _ _
  rwa [rep_spec z] at h2

theorem adj_of_mem_edgeFinset {a b : Fin n} (h : s(a, b) ∈ G.edgeFinset) : G.Adj a b := by
  simpa using h

/-- The neighbours of `c` in the group of the other endpoint of `z = s(c, y)`. -/
def starChunk (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : ℕ) (c : Fin n) (z : Sym2 (Fin n)) :
    Finset (Fin n) :=
  (G.neighborFinset c).filter fun w => ∃ y, z = s(c, y) ∧ chunkIdx G M c w = chunkIdx G M c y

theorem starChunk_eq {M : ℕ} {c y : Fin n} {z : Sym2 (Fin n)} (h : z = s(c, y)) :
    starChunk G M c z = chunk G M c y := by
  subst h
  ext w
  simp only [starChunk, chunk, Finset.mem_filter]
  constructor
  · rintro ⟨hw, y', hy', hi⟩
    have := Sym2.congr_right.1 hy'
    subst this
    exact ⟨hw, hi⟩
  · rintro ⟨hw, hi⟩
    exact ⟨hw, y, rfl, hi⟩

/-- The sites of an edge. -/
def ends (z : Sym2 (Fin n)) : Finset (Fin n) := Finset.univ.filter (· ∈ z)

theorem mem_ends {z : Sym2 (Fin n)} {x : Fin n} : x ∈ ends z ↔ x ∈ z := by simp [ends]

theorem card_ends_le (z : Sym2 (Fin n)) : (ends z).card ≤ 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    refine le_trans (Finset.card_le_card (t := {a, b}) ?_) Finset.card_le_two
    intro x hx
    rw [mem_ends, Sym2.mem_iff] at hx
    simpa using hx

variable (VP : VPath (gEdges G).toList) (M : ℕ)

/-- The index of the interval block that contains the position of the first endpoint of `z`. -/
def blkS (z : Sym2 (Fin n)) : ℕ := min ((VP.v.symm (rep z).1).1 / M) (ivN n M - 1)

open Classical in
/-- The edges of the edge block of `z`. -/
def blkEz (z : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  if h : IsStar G M z then (starChunk G M h.choose z).image fun w => s(h.choose, w)
  else insert z (ivEdges VP (ivLo M (blkS VP M z)) (ivHi n M (blkS VP M z)))

open Classical in
/-- The sites of the edge block of `z`. -/
def blkAz (z : Sym2 (Fin n)) : Finset (Fin n) :=
  if h : IsStar G M z then insert h.choose (starChunk G M h.choose z)
  else ivVerts VP (ivLo M (blkS VP M z)) (ivHi n M (blkS VP M z)) ∪ ends z

/-- The weight of a block. -/
def blkW {M : ℕ} : BlockIdx G n M → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => 1 / (25 * (M : ℝ) ^ 2))

/-- The set of edges of a block. -/
def blkE {M : ℕ} : BlockIdx G n M → Finset (Sym2 (Fin n)) :=
  Sum.elim (fun s => ivEdges VP (ivLo M s) (ivHi n M s)) (fun z => blkEz VP M z.1)

/-- The set of sites of a block. -/
def blkA {M : ℕ} : BlockIdx G n M → Finset (Fin n) :=
  Sum.elim (fun s => ivVerts VP (ivLo M s) (ivHi n M s)) (fun z => blkAz VP M z.1)

variable {VP M}

@[simp] theorem blkW_inl (s : Fin (ivN n M)) : blkW (G := G) (Sum.inl s) = 1 := rfl

@[simp] theorem blkW_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    blkW (G := G) (M := M) (Sum.inr z) = 1 / (25 * (M : ℝ) ^ 2) := rfl

@[simp] theorem blkE_inl (s : Fin (ivN n M)) :
    blkE VP (G := G) (Sum.inl s) = ivEdges VP (ivLo M s) (ivHi n M s) := rfl

@[simp] theorem blkE_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    blkE VP (M := M) (Sum.inr z) = blkEz VP M z.1 := rfl

@[simp] theorem blkA_inl (s : Fin (ivN n M)) :
    blkA VP (G := G) (Sum.inl s) = ivVerts VP (ivLo M s) (ivHi n M s) := rfl

@[simp] theorem blkA_inr (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) :
    blkA VP (M := M) (Sum.inr z) = blkAz VP M z.1 := rfl

theorem blkW_nonneg (i : BlockIdx G n M) : 0 ≤ blkW i := by
  rcases i with s | z
  · simp
  · simp only [blkW_inr]; positivity

/-- A high-degree edge: the centre `c`, the other endpoint `y`, and the block in terms of `chunk c y`. -/
theorem star_data {z : Sym2 (Fin n)} (h : IsStar G M z) : ∃ c y, z = s(c, y) ∧ 2 * M ≤ G.degree c ∧
    blkEz VP M z = (chunk G M c y).image (fun w => s(c, w)) ∧ blkAz VP M z = insert c (chunk G M c y) := by
  classical
  have hc := h.choose_spec
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hc.1
  refine ⟨h.choose, y, hy, hc.2, ?_, ?_⟩
  · simp only [blkEz, h, ↓reduceDIte]
    rw [starChunk_eq hy]
  · simp only [blkAz, h, ↓reduceDIte]
    rw [starChunk_eq hy]

theorem low_data {z : Sym2 (Fin n)} (h : ¬ IsStar G M z) :
    blkEz VP M z = insert z (ivEdges VP (ivLo M (blkS VP M z)) (ivHi n M (blkS VP M z))) ∧
    blkAz VP M z = ivVerts VP (ivLo M (blkS VP M z)) (ivHi n M (blkS VP M z)) ∪ ends z := by
  classical
  exact ⟨by simp only [blkEz, h, ↓reduceDIte], by simp only [blkAz, h, ↓reduceDIte]⟩

theorem blkS_lt (hM : 1 ≤ M) (hn : 2 * M ≤ n) (z : Sym2 (Fin n)) : blkS VP M z < ivN n M := by
  have := one_le_ivN hM hn
  unfold blkS; omega

theorem rep_mem_pathSitesV (hM : 1 ≤ M) (hn : 2 * M ≤ n) (z : Sym2 (Fin n)) :
    (rep z).1 ∈ pathSitesV VP.v (ivLo M (blkS VP M z)) (ivHi n M (blkS VP M z)) := by
  have h1 := one_le_ivN hM hn
  have hj := (VP.v.symm (rep z).1).2
  rw [mem_pathSitesV_iff]
  set j := (VP.v.symm (rep z).1).1 with hjdef
  have hs : blkS VP M z = min (j / M) (ivN n M - 1) := rfl
  have hdiv : j / M * M ≤ j := Nat.div_mul_le_self j M
  have hlt := Nat.lt_div_mul_add (a := j) hM
  constructor
  · unfold ivLo
    rw [hs]
    exact le_trans (Nat.mul_le_mul_right M (min_le_left _ _)) hdiv
  · by_cases h : blkS VP M z + 1 = ivN n M
    · rw [ivHi_of_last h]; exact hj
    · rw [ivHi_of_not_last h]
      have hq : blkS VP M z = j / M := by omega
      have : (blkS VP M z + 2) * M = blkS VP M z * M + 2 * M := by ring
      rw [hq] at this ⊢
      omega

theorem pathSitesV_subset_blkA (hM : 1 ≤ M) (hn : 2 * M ≤ n) (s : Fin (ivN n M)) :
    pathSitesV VP.v (ivLo M s) (ivHi n M s) ⊆ blkA VP (G := G) (Sum.inl s) := by
  have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
  have h2 := ivHi_le hM hn s.2
  rw [blkA_inl]
  exact pathSitesV_subset_ivVerts VP (by omega) h2

theorem mem_blkA_of_mem_edge (z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset}) {x : Fin n} (hx : x ∈ z.1) :
    x ∈ blkA VP (M := M) (Sum.inr z) := by
  rw [blkA_inr]
  by_cases h : IsStar G M z.1
  · obtain ⟨c, y, hzy, _, _, hA⟩ := star_data (VP := VP) h
    rw [hA]
    have hadj : G.Adj c y := adj_of_mem_edgeFinset (hzy ▸ z.2)
    rw [hzy, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_chunk.2 ⟨hadj, rfl⟩)
  · rw [(low_data (VP := VP) h).2]
    exact Finset.mem_union_right _ (mem_ends.2 hx)

theorem blkE_subset (i : BlockIdx G n M) : ↑(blkE VP i) ⊆ G.edgeSet := by
  rcases i with s | z
  · exact ivEdges_subset_edgeSet VP
  · rw [blkE_inr]
    by_cases h : IsStar G M z.1
    · obtain ⟨c, y, hzy, _, hE, _⟩ := star_data (VP := VP) h
      rw [hE]
      intro e he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
      exact (mem_chunk.1 hw).1
    · rw [(low_data (VP := VP) h).1]
      intro e he
      rw [Finset.coe_insert, Set.mem_insert_iff] at he
      rcases he with rfl | he
      · exact SimpleGraph.mem_edgeFinset.1 z.2
      · exact ivEdges_subset_edgeSet VP he

/-- A star of edges from `c` to a nonempty set `T` of neighbours is connected. -/
theorem connOn_star {c : Fin n} {T : Finset (Fin n)} (hT : T.Nonempty) (hne : ∀ w ∈ T, c ≠ w) :
    ConnOn (T.image fun w => s(c, w)) (insert c T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    simpa using hne w hw
  · intro x
    constructor
    · intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · obtain ⟨w, hw⟩ := hT
        exact ⟨s(x, w), Finset.mem_image.2 ⟨w, hw, rfl⟩, by simp⟩
      · exact ⟨s(c, x), Finset.mem_image.2 ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨z, hz, hxz⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      rw [Sym2.mem_iff] at hxz
      rcases hxz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hw
  · have hto : ∀ x ∈ insert c T,
        (SimpleGraph.fromEdgeSet (↑(T.image fun w => s(c, w)) : Set (Sym2 (Fin n)))).Reachable x c := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, (hne x hx).symm⟩
        rw [Finset.mem_coe, Sym2.eq_swap]
        exact Finset.mem_image.2 ⟨x, hx, rfl⟩
    intro x hx y hy
    exact (hto x hx).trans (hto y hy).symm

theorem connOn_blk (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : BlockIdx G n M) : ConnOn (blkE VP i) (blkA VP i) := by
  rcases i with s | z
  · have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have h2 := ivHi_le hM hn s.2
    exact connOn_ivEdges VP (by omega) h2
  · rw [blkE_inr, blkA_inr]
    by_cases h : IsStar G M z.1
    · obtain ⟨c, y, hzy, hd, hE, hA⟩ := star_data (VP := VP) h
      rw [hE, hA]
      have hcard := two_mul_le_card_chunk hM hd y
      refine connOn_star (Finset.card_pos.1 (by omega)) ?_
      intro w hw
      exact (mem_chunk.1 hw).1.ne
    · obtain ⟨hE, hA⟩ := low_data (VP := VP) h
      rw [hE, hA]
      have h1 := two_mul_le_ivHi_sub_ivLo hM hn (blkS_lt (VP := VP) hM hn z.1)
      have h2 := ivHi_le hM hn (blkS_lt (VP := VP) hM hn z.1)
      have hc := connOn_ivEdges VP (lo := ivLo M (blkS VP M z.1)) (by omega) h2
      have hu : (rep z.1).1 ∈ ivVerts VP (ivLo M (blkS VP M z.1)) (ivHi n M (blkS VP M z.1)) :=
        pathSitesV_subset_ivVerts VP (by omega) h2 (rep_mem_pathSitesV hM hn z.1)
      have hadj : G.Adj (rep z.1).1 (rep z.1).2 := adj_of_mem_edgeFinset (by rw [rep_spec]; exact z.2)
      have key := connOn_insert_edge hc hu hadj.ne
      rw [rep_spec] at key
      have hU : ivVerts VP (ivLo M (blkS VP M z.1)) (ivHi n M (blkS VP M z.1)) ∪ ends z.1 =
          insert (rep z.1).2 (ivVerts VP (ivLo M (blkS VP M z.1)) (ivHi n M (blkS VP M z.1))) := by
        ext x
        rw [Finset.mem_union, Finset.mem_insert, mem_ends, ← rep_spec z.1, Sym2.mem_iff, rep_spec]
        constructor
        · rintro (h | h | h)
          · exact Or.inr h
          · exact Or.inr (h ▸ hu)
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
      rw [hU]
      exact key

theorem two_mul_le_card_blkA (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : BlockIdx G n M) :
    2 * M ≤ (blkA VP i).card := by
  rcases i with s | z
  · have h1 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have h2 := ivHi_le hM hn s.2
    have := le_card_ivVerts VP (lo := ivLo M s) (hi := ivHi n M s) (by omega) h2
    rw [blkA_inl]; omega
  · rw [blkA_inr]
    by_cases h : IsStar G M z.1
    · obtain ⟨c, y, hzy, hd, _, hA⟩ := star_data (VP := VP) h
      rw [hA]
      exact (two_mul_le_card_chunk hM hd y).trans (Finset.card_le_card (Finset.subset_insert _ _))
    · obtain ⟨_, hA⟩ := low_data (VP := VP) h
      rw [hA]
      have h1 := two_mul_le_ivHi_sub_ivLo hM hn (blkS_lt (VP := VP) hM hn z.1)
      have h2 := ivHi_le hM hn (blkS_lt (VP := VP) hM hn z.1)
      have := le_card_ivVerts VP (lo := ivLo M (blkS VP M z.1)) (hi := ivHi n M (blkS VP M z.1)) (by omega) h2
      exact (by omega : 2 * M ≤ _).trans (Finset.card_le_card Finset.subset_union_left)

theorem card_blkA_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (i : BlockIdx G n M) :
    (blkA VP i).card ≤ 9 * M + 1 := by
  rcases i with s | z
  · have h1 := ivHi_sub_ivLo_lt hM hn s.2
    have h2 := ivHi_le hM hn s.2
    have h3 := two_mul_le_ivHi_sub_ivLo hM hn s.2
    have := card_ivVerts_le VP (lo := ivLo M s) (hi := ivHi n M s) (by omega) h2
    rw [blkA_inl]; omega
  · rw [blkA_inr]
    by_cases h : IsStar G M z.1
    · obtain ⟨c, y, hzy, hd, _, hA⟩ := star_data (VP := VP) h
      rw [hA]
      have := card_chunk_lt (G := G) hM c y
      exact (Finset.card_insert_le _ _).trans (by omega)
    · obtain ⟨_, hA⟩ := low_data (VP := VP) h
      rw [hA]
      have h1 := ivHi_sub_ivLo_lt hM hn (blkS_lt (VP := VP) hM hn z.1)
      have h2 := ivHi_le hM hn (blkS_lt (VP := VP) hM hn z.1)
      have h3 := two_mul_le_ivHi_sub_ivLo hM hn (blkS_lt (VP := VP) hM hn z.1)
      have := card_ivVerts_le VP (lo := ivLo M (blkS VP M z.1)) (hi := ivHi n M (blkS VP M z.1)) (by omega) h2
      have h4 := card_ends_le z.1
      exact (Finset.card_union_le _ _).trans (by omega)

/-! ## Multiplicity -/

/-- At most four interval blocks contain a given edge. -/
theorem card_blocks_mem_le_four (hM : 1 ≤ M) (hn : 2 * M ≤ n) (g : Sym2 (Fin n)) :
    ((Finset.range (ivN n M)).filter fun s => g ∈ ivEdges VP (ivLo M s) (ivHi n M s)).card ≤ 4 := by
  have hsub : ((Finset.range (ivN n M)).filter fun s => g ∈ ivEdges VP (ivLo M s) (ivHi n M s)) ⊆
      (Finset.univ.filter fun j : Fin (n - 1) => g ∈ segEdges VP j).biUnion fun j =>
        (Finset.range (ivN n M)).filter fun s => ivLo M s ≤ j.1 ∧ j.1 + 1 < ivHi n M s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨j, hj, hgj⟩ := Finset.mem_biUnion.1 hs.2
    rw [mem_ivJ] at hj
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgj⟩,
      Finset.mem_filter.2 ⟨hs.1, hj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have := Finset.sum_le_card_nsmul (Finset.univ.filter fun j : Fin (n - 1) => g ∈ segEdges VP j)
    (fun j => ((Finset.range (ivN n M)).filter fun s => ivLo M s ≤ j.1 ∧ j.1 + 1 < ivHi n M s).card) 2
    (fun j _ => card_blocks_pair_le_two hM hn j.1)
  refine this.trans ?_
  have h2 := card_seg_mem_le_two VP g
  simp only [smul_eq_mul]
  omega

open Classical in
/-- The edges of low degree at the positions of an interval block. -/
theorem card_lowset_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) {s : ℕ} (hs : s < ivN n M) :
    ((G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s).card ≤ 6 * M ^ 2 := by
  classical
  set P := (pathSitesV VP.v (ivLo M s) (ivHi n M s)).filter fun u => G.degree u < 2 * M with hP
  have hsub : ((G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s) ⊆
      P.biUnion fun u => (G.neighborFinset u).image fun w => s(u, w) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzE, hstar, hs'⟩ := hz
    have hadj : G.Adj (rep z).1 (rep z).2 := adj_of_mem_edgeFinset (by rw [rep_spec]; exact hzE)
    refine Finset.mem_biUnion.2 ⟨(rep z).1, ?_, ?_⟩
    · rw [hP, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have := rep_mem_pathSitesV (VP := VP) hM hn z
        rwa [hs'] at this
      · by_contra hlt
        exact hstar ⟨(rep z).1, rep_fst_mem z, not_lt.1 hlt⟩
    · exact Finset.mem_image.2 ⟨(rep z).2, SimpleGraph.mem_neighborFinset _ _ _ |>.2 hadj, rep_spec z⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hc : ∀ u ∈ P, ((G.neighborFinset u).image fun w => s(u, w)).card ≤ 2 * M := by
    intro u hu
    rw [hP, Finset.mem_filter] at hu
    refine Finset.card_image_le.trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hu.2.le
  refine (Finset.sum_le_card_nsmul _ _ _ hc).trans ?_
  have h1 : P.card ≤ ivHi n M s - ivLo M s := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [card_pathSitesV _ (ivHi_le hM hn hs)]
  have h2 := ivHi_sub_ivLo_lt hM hn hs
  simp only [smul_eq_mul]
  calc P.card * (2 * M) ≤ (3 * M) * (2 * M) := Nat.mul_le_mul (by omega) le_rfl
    _ = 6 * M ^ 2 := by ring

open Classical in
/-- The edges whose block contains `g`. -/
theorem card_edgeBlocks_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (a b : Fin n) :
    ((G.edgeFinset).filter fun z => s(a, b) ∈ blkEz VP M z).card ≤ 33 * M ^ 2 := by
  classical
  set Sg := (Finset.range (ivN n M)).filter fun s => s(a, b) ∈ ivEdges VP (ivLo M s) (ivHi n M s) with hSg
  have hsub : ((G.edgeFinset).filter fun z => s(a, b) ∈ blkEz VP M z) ⊆
      (({s(a, b)} ∪ Sg.biUnion fun s => (G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s) ∪
        (chunk G M a b).image (fun y => s(a, y))) ∪ (chunk G M b a).image (fun y => s(b, y)) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzE, hg⟩ := hz
    by_cases h : IsStar G M z
    · obtain ⟨c, y, hzy, hd, hE, _⟩ := star_data (VP := VP) h
      rw [hE] at hg
      obtain ⟨w, hw, hgw⟩ := Finset.mem_image.1 hg
      have hadj : G.Adj c y := adj_of_mem_edgeFinset (hzy ▸ hzE)
      rw [Sym2.eq_iff] at hgw
      rcases hgw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, ?_, hzy.symm⟩))
        exact mem_chunk.2 ⟨hadj, ((mem_chunk.1 hw).2).symm⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, ?_, hzy.symm⟩)
        exact mem_chunk.2 ⟨hadj, ((mem_chunk.1 hw).2).symm⟩
    · rw [(low_data (VP := VP) h).1, Finset.mem_insert] at hg
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rcases hg with rfl | hg
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨blkS VP M z, ?_, ?_⟩)
        · rw [hSg, Finset.mem_filter, Finset.mem_range]
          exact ⟨blkS_lt hM hn z, hg⟩
        · exact Finset.mem_filter.2 ⟨hzE, h, rfl⟩
  have hSgc := card_blocks_mem_le_four (VP := VP) hM hn s(a, b)
  have hlow : ∀ s ∈ Sg,
      ((G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s).card ≤ 6 * M ^ 2 := by
    intro s hs
    rw [hSg, Finset.mem_filter, Finset.mem_range] at hs
    exact card_lowset_le hM hn hs.1
  have hbi : (Sg.biUnion fun s => (G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s).card ≤
      4 * (6 * M ^ 2) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ hlow).trans ?_)
    simp only [smul_eq_mul]
    exact Nat.mul_le_mul hSgc le_rfl
  have hA := (Finset.card_image_le (s := chunk G M a b) (f := fun y => s(a, y))).trans (card_chunk_lt hM a b).le
  have hB := (Finset.card_image_le (s := chunk G M b a) (f := fun y => s(b, y))).trans (card_chunk_lt hM b a).le
  have h1 : ({s(a, b)} ∪ Sg.biUnion fun s =>
      (G.edgeFinset).filter fun z => ¬ IsStar G M z ∧ blkS VP M z = s).card ≤ 1 + 4 * (6 * M ^ 2) :=
    (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; omega)
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM1 : 1 ≤ M ^ 2 := by nlinarith
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have := (Finset.card_union_le ({s(a, b)} ∪ Sg.biUnion fun s => (G.edgeFinset).filter fun z => ¬ IsStar G M z ∧
    blkS VP M z = s) ((chunk G M a b).image (fun y => s(a, y))))
  omega

theorem blk_mult_le (hM : 1 ≤ M) (hn : 2 * M ≤ n) (g : Sym2 (Fin n)) :
    ∑ i : BlockIdx G n M, (if g ∈ blkE VP i then blkW i else 0) ≤ 6 := by
  induction g using Sym2.ind with
  | _ a b =>
  have h1 : ∑ s : Fin (ivN n M),
      (if s(a, b) ∈ blkE VP (G := G) (Sum.inl s) then blkW (G := G) (Sum.inl s) else (0 : ℝ)) ≤ 4 := by
    have e1 := Fin.sum_univ_eq_sum_range
      (fun s => if s(a, b) ∈ ivEdges VP (ivLo M s) (ivHi n M s) then (1 : ℝ) else 0) (ivN n M)
    have e2 : ∑ s : Fin (ivN n M),
        (if s(a, b) ∈ blkE VP (G := G) (Sum.inl s) then blkW (G := G) (Sum.inl s) else (0 : ℝ)) =
        ∑ s : Fin (ivN n M), (if s(a, b) ∈ ivEdges VP (ivLo M s) (ivHi n M s) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp
      congr
    rw [e2, e1, Finset.sum_boole]
    exact_mod_cast card_blocks_mem_le_four (VP := VP) hM hn s(a, b)
  have h2 : ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
      (if s(a, b) ∈ blkE VP (M := M) (Sum.inr z) then blkW (M := M) (Sum.inr z) else (0 : ℝ)) ≤ 33 / 25 := by
    have e : ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
        (if s(a, b) ∈ blkE VP (M := M) (Sum.inr z) then blkW (M := M) (Sum.inr z) else (0 : ℝ)) =
        ∑ z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset},
          (if s(a, b) ∈ blkEz VP M z.1 then 1 / (25 * (M : ℝ) ^ 2) else (0 : ℝ)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp
    rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 : (Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP M z.1).card ≤ 33 * M ^ 2 := by
      refine le_trans ?_ (card_edgeBlocks_le (VP := VP) hM hn a b)
      refine Finset.card_le_card_of_injOn (fun z => z.1) ?_ Subtype.val_injective.injOn
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      exact ⟨z.2, hz.2⟩
    have h3' : ((Finset.univ.filter fun z : {z : Sym2 (Fin n) // z ∈ G.edgeFinset} =>
        s(a, b) ∈ blkEz VP M z.1).card : ℝ) ≤ 33 * (M : ℝ) ^ 2 := by exact_mod_cast h3
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h4 : (33 * (M : ℝ) ^ 2) * (1 / (25 * (M : ℝ) ^ 2)) = 33 / 25 := by field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_right h3' (by positivity)
  rw [Fintype.sum_sum_type]
  linarith

theorem sum_blkW_le (hM : 1 ≤ M) : ∑ i : BlockIdx G n M, blkW i ≤ n + G.edgeFinset.card := by
  rw [Fintype.sum_sum_type]
  simp only [blkW_inl, blkW_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Fintype.card_coe]
  have h1 : ivN n M ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 1 / (25 * (M : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h3 : ((G.edgeFinset.card : ℕ) : ℝ) * (1 / (25 * (M : ℝ) ^ 2)) ≤ G.edgeFinset.card := by
    calc _ ≤ ((G.edgeFinset.card : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_one _
  have h4 : (ivN n M : ℝ) ≤ n := by exact_mod_cast h1
  linarith

end Blocks

end StrongKDesign
