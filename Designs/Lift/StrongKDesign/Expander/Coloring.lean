import StrongKDesign.Hyp

/-!
# Greedy edge colouring of a bounded-degree graph into matching layers

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, seed of the expander row. For a graph `G` on `Fin n` of maximum degree
`≤ D` (`1 ≤ D`) the edges of `G` are split into at most `2D − 1` matching layers (lists of edges that pairwise share no
site), by greedy colouring: an edge touches at most `2D − 2` other edges.

## Main definitions and results

* `DegLe G D`: every vertex has at most `D` neighbours; `gEdges G`: the edges of `G` as `Edge n`, each oriented from the
  smaller to the larger site.
* `card_touching_le`: an edge of `gEdges G` touches at most `2D − 2` other edges of `gEdges G`.
* `exists_proper_coloring`: there is `c : Edge n → ℕ` with values `< 2D − 1`, distinct on touching edges of `gEdges G`.
* `exists_matching_layers`: a list of at most `2D − 1` lists of edges, each pairwise non-touching, whose concatenation
  `W` is duplicate-free and contains every edge of `G` exactly once (in the orientation small-to-large), and nothing else.
* `gateGraph_flatten_eq`: the gate graph of `W` is `G`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- Every vertex of `G` has at most `D` neighbours. -/
def DegLe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter fun w => G.Adj v w).card ≤ D

/-- The edges of `G` as gates, each oriented from the smaller to the larger site. -/
def gEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2

theorem mem_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : Edge n} :
    e ∈ gEdges G ↔ e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 := by
  simp [gEdges]

theorem Touches.symm' {e f : Edge n} (h : Touches e f) : Touches f e := by
  unfold Touches at *; tauto

/-- The gates of `gEdges G` through the site `a`. -/
def incEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) : Finset (Edge n) :=
  (gEdges G).filter fun f => f.1.1 = a ∨ f.1.2 = a

theorem card_incEdges_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D) (a : Fin n) :
    (incEdges G a).card ≤ D := by
  refine le_trans ?_ (hD a)
  refine Finset.card_le_card_of_injOn (fun f => if f.1.1 = a then f.1.2 else f.1.1) ?_ ?_
  · intro f hf
    simp only [incEdges, Finset.coe_filter, Set.mem_ofPred_eq, mem_gEdges] at hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    obtain ⟨⟨hlt, hadj⟩, h⟩ := hf
    by_cases h1 : f.1.1 = a
    · simp only [h1, ↓reduceIte]; rw [← h1]; exact hadj
    · simp only [h1, ↓reduceIte]
      have h2 : f.1.2 = a := h.resolve_left h1
      rw [← h2]; exact hadj.symm
  · intro f hf f' hf' hff
    simp only [incEdges, Finset.coe_filter, Set.mem_ofPred_eq, mem_gEdges] at hf hf'
    obtain ⟨⟨hlt, hadj⟩, h⟩ := hf
    obtain ⟨⟨hlt', hadj'⟩, h'⟩ := hf'
    obtain ⟨⟨x, y⟩, hxy⟩ := f
    obtain ⟨⟨x', y'⟩, hxy'⟩ := f'
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at hlt hlt' h h' hff ⊢
    split_ifs at hff <;> omega

/-- An edge of `gEdges G` touches at most `2D − 2` other edges of `gEdges G`. -/
theorem card_touching_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    {e : Edge n} (he : e ∈ gEdges G) :
    ((gEdges G).filter fun f => f ≠ e ∧ Touches e f).card ≤ 2 * D - 2 := by
  have hea : e ∈ incEdges G e.1.1 := by simp [incEdges, he]
  have heb : e ∈ incEdges G e.1.2 := by simp [incEdges, he]
  have hsub : ((gEdges G).filter fun f => f ≠ e ∧ Touches e f) ⊆
      (incEdges G e.1.1).erase e ∪ (incEdges G e.1.2).erase e := by
    intro f hf
    obtain ⟨hf, hne, ht⟩ := Finset.mem_filter.1 hf
    unfold Touches at ht
    simp only [Finset.mem_union, Finset.mem_erase, incEdges, Finset.mem_filter]
    rcases ht with h | h | h | h
    · exact Or.inl ⟨hne, hf, Or.inl h.symm⟩
    · exact Or.inl ⟨hne, hf, Or.inr h.symm⟩
    · exact Or.inr ⟨hne, hf, Or.inl h.symm⟩
    · exact Or.inr ⟨hne, hf, Or.inr h.symm⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  rw [Finset.card_erase_of_mem hea, Finset.card_erase_of_mem heb]
  have h1 := card_incEdges_le hD e.1.1
  have h2 := card_incEdges_le hD e.1.2
  omega

/-- `c` is a proper colouring of the edge set `S` with colours `< K`: touching distinct edges get distinct colours. -/
def ProperCol (S : Finset (Edge n)) (c : Edge n → ℕ) (K : ℕ) : Prop :=
  (∀ e ∈ S, c e < K) ∧ ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Touches e f → c e ≠ c f

theorem exists_proper_coloring_aux {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) (S : Finset (Edge n)) (hS : S ⊆ gEdges G) : ∃ c : Edge n → ℕ, ProperCol S c (2 * D - 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [ProperCol]⟩
  | insert e S heS ih =>
    obtain ⟨c, hc1, hc2⟩ := ih ((Finset.subset_insert _ _).trans hS)
    have heG : e ∈ gEdges G := hS (Finset.mem_insert_self _ _)
    have hsubG : S ⊆ gEdges G := (Finset.subset_insert _ _).trans hS
    have hcard : ((S.filter fun f => Touches e f).image c).card < (Finset.range (2 * D - 1)).card := by
      rw [Finset.card_range]
      refine lt_of_le_of_lt (Finset.card_image_le.trans ?_) (by omega : 2 * D - 2 < 2 * D - 1)
      refine le_trans (Finset.card_le_card ?_) (card_touching_le hD heG)
      intro f hf
      simp only [Finset.mem_filter] at hf ⊢
      exact ⟨hsubG hf.1, fun h => heS (h ▸ hf.1), hf.2⟩
    obtain ⟨col, hcol, hcol'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update c e col, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · simpa using Finset.mem_range.1 hcol
      · have hfe : f ≠ e := fun h => heS (h ▸ hf)
        rw [Function.update_of_ne hfe]; exact hc1 f hf
    · have hS' : ∀ x ∈ insert e S, x ≠ e → x ∈ S := fun x hx hxe => (Finset.mem_insert.1 hx).resolve_left hxe
      intro f hf g hg hfg ht
      by_cases hfe : f = e <;> by_cases hge : g = e
      · exact absurd (hfe.trans hge.symm) hfg
      · subst hfe
        rw [Function.update_self, Function.update_of_ne hge]
        intro h; apply hcol'
        rw [h]; exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hS' g hg hge, ht⟩)
      · subst hge
        rw [Function.update_self, Function.update_of_ne hfe]
        intro h; apply hcol'
        rw [← h]; exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hS' f hf hfe, ht.symm'⟩)
      · rw [Function.update_of_ne hfe, Function.update_of_ne hge]
        exact hc2 f (hS' f hf hfe) g (hS' g hg hge) hfg ht

/-- A proper colouring of the edges of `G` with `2D − 1` colours (greedy). -/
theorem exists_proper_coloring {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) : ∃ c : Edge n → ℕ, ProperCol (gEdges G) c (2 * D - 1) :=
  exists_proper_coloring_aux hD hD1 _ subset_rfl

/-- The edges of `G` split into at most `2D − 1` matching layers. Each layer is pairwise non-touching and consists of
edges of `gEdges G`; the concatenation lists every edge of `gEdges G` exactly once. The colouring `c` is returned so that
later files can use the layers as colour classes. -/
theorem exists_matching_layers {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    (hD1 : 1 ≤ D) :
    ∃ layers : List (List (Edge n)), layers.length = 2 * D - 1 ∧
      (∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f) ∧
      layers.flatten.Nodup ∧ (∀ e, e ∈ layers.flatten ↔ e ∈ gEdges G) := by
  obtain ⟨c, hc1, hc2⟩ := exists_proper_coloring hD hD1
  classical
  let layer : ℕ → List (Edge n) := fun i => (gEdges G).toList.filter fun e => decide (c e = i)
  have hmem : ∀ i e, e ∈ layer i ↔ e ∈ gEdges G ∧ c e = i := by
    intro i e; simp [layer]
  refine ⟨(List.range (2 * D - 1)).map layer, by simp, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
    have hnd : (layer i).Nodup := (Finset.nodup_toList _).filter _
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro e f he hf hne ht
    rw [hmem] at he hf
    exact hc2 e he.1 f hf.1 hne ht (he.2.trans hf.2.symm)
  · rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro L hL
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hL
      exact (Finset.nodup_toList _).filter _
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (List.nodup_range (n := 2 * D - 1))
      intro i j hij
      rw [List.disjoint_left]
      intro e hi hj
      rw [hmem] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  · intro e
    simp only [List.mem_flatten, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨L, ⟨i, hi, rfl⟩, he⟩
      exact ((hmem i e).1 he).1
    · intro he
      exact ⟨layer (c e), ⟨c e, hc1 e he, rfl⟩, (hmem _ _).2 ⟨he, rfl⟩⟩

/-- Every adjacent pair of `G` is the sites of exactly the gate of `gEdges G` of that pair. -/
theorem exists_gEdge_of_adj {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u v : Fin n} (h : G.Adj u v) :
    ∃ e ∈ gEdges G, edgeSym e = s(u, v) := by
  rcases lt_or_gt_of_ne h.ne with huv | huv
  · refine ⟨⟨(u, v), h.ne⟩, ?_, rfl⟩
    exact mem_gEdges.2 ⟨huv, h⟩
  · refine ⟨⟨(v, u), h.ne'⟩, ?_, Sym2.eq_swap⟩
    exact mem_gEdges.2 ⟨huv, h.symm⟩

/-- The gate graph of any list whose members are exactly `gEdges G` is `G`. -/
theorem gateGraph_eq_of_mem {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {W : List (Edge n)}
    (hW : ∀ e, e ∈ W ↔ e ∈ gEdges G) : gateGraph W = G := by
  ext u v
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, hz⟩, huv⟩
    have := mem_gEdges.1 ((hW e).1 he)
    have h2 : s(u, v) = s(e.1.1, e.1.2) := hz
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; exact this.2
    · rw [h3, h4]; exact this.2.symm
  · intro h
    obtain ⟨e, he, hz⟩ := exists_gEdge_of_adj h
    exact ⟨⟨e, (hW e).2 he, hz.symm⟩, h.ne⟩

end StrongKDesign
