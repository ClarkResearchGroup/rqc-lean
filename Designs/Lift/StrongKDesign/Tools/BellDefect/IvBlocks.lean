import StrongKDesign.Middle.ArbBase
import StrongKDesign.Middle.PathBlockReg
import StrongKDesign.Graph.Expander.Coloring
import RqcLean.Graph.EdgeBoundary
import StrongKDesign.Tools.BellDefect.EdgeSet
import StrongKDesign.Tools.BellDefect.BlockGlue

/-!
# Interval blocks of a virtual path as connected edge sets

For a virtual path `VP : VPath B` (`Middle/ArbBase.lean`) the segments `VP.seg j` for the positions `j` with
`lo ≤ j` and `j + 1 < hi` form a connected set of edges `ivEdges VP lo hi` with vertex set `ivVerts VP lo hi`,
which contains the sites `pathSitesV VP.v lo hi`.

## Main definitions

* `GoodSet G Γ S`: `Γ` is a set of edges of `G` and `S` lies in the vertex set of a connected `Γ`.
* `segEdges VP j`, `ivEdges VP lo hi`, `ivVerts VP lo hi`.

## Main results

* `goodSet_step`, `goodSet_inc`: adding a boundary edge keeps `GoodSet`; every site of the vertex set has an
  incident edge of `Γ`.
* `connOn_ivEdges`, `pathSitesV_subset_ivVerts`, `card_ivVerts_le`, `le_card_ivVerts`.
* `nonempty_of_connOn`: a set of sites connected by edges is nonempty; `add_card_edgeFinset_le_sq`:
  `n + |E(G)| ≤ n²`.
* `card_seg_mem_le_two`, `ivEdges_subset_edgeSet` (for `B = (gEdges G).toList`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Good sets -/

/-- `Γ` is a set of edges of `G`, and `S` lies in the vertex set of a connected `Γ`. -/
def GoodSet (G : SimpleGraph (Fin n)) (Γ : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
  (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ ∃ U, ConnOn Γ U ∧ S ⊆ U

/-- Attaching a new site `y` to a connected edge set by one edge from a site `u` of it. -/
theorem connOn_insert_edge {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)} {u y : Fin n}
    (hU : ConnOn Γ U) (hu : u ∈ U) (huy : u ≠ y) : ConnOn (insert s(u, y) Γ) (insert y U) := by
  obtain ⟨hd, hm, hr⟩ := hU
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · simpa using huy
    · exact hd z hz
  · intro x
    rw [Finset.mem_insert, hm x]
    constructor
    · rintro (rfl | ⟨z, hz, hx⟩)
      · exact ⟨s(u, x), Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨z, Finset.mem_insert_of_mem hz, hx⟩
    · rintro ⟨z, hz, hx⟩
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · right; exact (hm _).1 hu
        · left; rfl
      · exact Or.inr ⟨z, hz, hx⟩
  · have hmono : SimpleGraph.fromEdgeSet (↑Γ : Set (Sym2 (Fin n))) ≤
        SimpleGraph.fromEdgeSet (↑(insert s(u, y) Γ) : Set (Sym2 (Fin n))) :=
      SimpleGraph.fromEdgeSet_mono (by simp)
    have hto : ∀ x ∈ insert y U,
        (SimpleGraph.fromEdgeSet (↑(insert s(u, y) Γ) : Set (Sym2 (Fin n)))).Reachable x u := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, huy.symm⟩
        simp [Sym2.eq_swap]
      · exact (hr x hx u hu).mono hmono
    intro x hx y hy
    exact (hto x hx).trans (hto y hy).symm

theorem goodSet_step {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Γ : Finset (Sym2 (Fin n))}
    {A : Finset (Fin n)} {p : Fin n × Fin n} (h : GoodSet G Γ A) (hp : p ∈ SetChain.bd G A) :
    GoodSet G (insert s(p.1, p.2) Γ) (insert p.2 A) ∧ GoodSet G (insert s(p.1, p.2) Γ) (A.erase p.1) := by
  obtain ⟨hΓ, U, hU, hAU⟩ := h
  rw [SetChain.mem_bd] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hsub : (↑(insert s(p.1, p.2) Γ) : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
    intro z hz
    rw [Finset.coe_insert, Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact h3
    · exact hΓ hz
  have hU' := connOn_insert_edge hU (hAU h1) h3.ne
  exact ⟨⟨hsub, _, hU', Finset.insert_subset_insert _ hAU⟩, ⟨hsub, _, hU', (Finset.erase_subset _ _).trans
    (hAU.trans (Finset.subset_insert _ _))⟩⟩

theorem goodSet_inc {G : SimpleGraph (Fin n)} {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)}
    (hΓ : (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hU : ConnOn Γ U) :
    ∀ x ∈ U, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := (hU.2.1 x).1 hx
  induction z using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := hΓ hz
    rw [Sym2.mem_iff] at hxz
    rcases hxz with rfl | rfl
    · exact ⟨b, hadj, hz⟩
    · exact ⟨a, hadj.symm, by rwa [Sym2.eq_swap]⟩

/-! ## Segments -/

section Interval

variable {B : List (Edge n)} (VP : VPath B)

/-- The edges `(seg j i, seg j (i + 1))` of the segment `j`, as unordered pairs. -/
def segEdges (j : Fin (n - 1)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun i : Fin (VP.len j - 1) => edgeSym (blockEdge (VP.seg j) i)

/-- The sites of the segment `j`. -/
def segVerts (j : Fin (n - 1)) : Finset (Fin n) := Finset.univ.image (VP.seg j)

/-- The two sites `v j` and `v (j + 1)` joined by the segment `j`. -/
def segEnds (j : Fin (n - 1)) : Finset (Fin n) :=
  {VP.v ⟨j.1, by have := j.2; omega⟩, VP.v ⟨j.1 + 1, by have := j.2; omega⟩}

variable (n) in
/-- The positions `j` of the segments in the block `[lo, hi)`. -/
def ivJ (lo hi : ℕ) : Finset (Fin (n - 1)) := Finset.univ.filter fun j => lo ≤ j.1 ∧ j.1 + 1 < hi

/-- The edges of the segments of the block `[lo, hi)`. -/
def ivEdges (lo hi : ℕ) : Finset (Sym2 (Fin n)) := (ivJ n lo hi).biUnion (segEdges VP)

/-- The sites of the segments of the block `[lo, hi)`. -/
def ivVerts (lo hi : ℕ) : Finset (Fin n) := (ivJ n lo hi).biUnion (segVerts VP)

theorem mem_ivJ {lo hi : ℕ} {j : Fin (n - 1)} : j ∈ ivJ n lo hi ↔ lo ≤ j.1 ∧ j.1 + 1 < hi := by
  simp [ivJ]

theorem mem_segEdges {j : Fin (n - 1)} {z : Sym2 (Fin n)} :
    z ∈ segEdges VP j ↔ ∃ i : Fin (VP.len j - 1), edgeSym (blockEdge (VP.seg j) i) = z := by
  simp [segEdges]

theorem mem_segVerts {j : Fin (n - 1)} {x : Fin n} : x ∈ segVerts VP j ↔ ∃ k, VP.seg j k = x := by
  simp [segVerts]

theorem edgeSym_blockEdge {b : ℕ} (s : Fin b ↪ Fin n) (i : Fin (b - 1)) :
    edgeSym (blockEdge s i) = s(s ⟨i.1, by have := i.2; omega⟩, s ⟨i.1 + 1, by have := i.2; omega⟩) := rfl

theorem segEdges_not_diag (j : Fin (n - 1)) : ∀ z ∈ segEdges VP j, ¬ z.IsDiag := by
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_segEdges VP).1 hz
  rw [edgeSym_blockEdge, Sym2.mk_isDiag_iff]
  intro h
  have := (VP.seg j).injective h
  simp [Fin.ext_iff] at this

theorem mem_segVerts_of_mem_segEdges {j : Fin (n - 1)} {z : Sym2 (Fin n)} {x : Fin n}
    (hz : z ∈ segEdges VP j) (hx : x ∈ z) : x ∈ segVerts VP j := by
  obtain ⟨i, rfl⟩ := (mem_segEdges VP).1 hz
  rw [edgeSym_blockEdge, Sym2.mem_iff] at hx
  rw [mem_segVerts]
  rcases hx with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem exists_segEdge_of_mem_segVerts {j : Fin (n - 1)} {x : Fin n} (hx : x ∈ segVerts VP j) :
    ∃ z ∈ segEdges VP j, x ∈ z := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := (mem_segVerts VP).1 hx
  have h2 := VP.two_le_len j
  by_cases hk1 : k + 1 < VP.len j
  · refine ⟨_, (mem_segEdges VP).2 ⟨⟨k, by omega⟩, rfl⟩, ?_⟩
    rw [edgeSym_blockEdge]; simp
  · refine ⟨_, (mem_segEdges VP).2 ⟨⟨k - 1, by omega⟩, rfl⟩, ?_⟩
    rw [edgeSym_blockEdge]
    have : k - 1 + 1 = k := by omega
    simp [this]

theorem segEnds_subset_segVerts (j : Fin (n - 1)) : segEnds VP j ⊆ segVerts VP j := by
  intro x hx
  have h1 := (VP.ends_mem j).1
  have h2 := (VP.ends_mem j).2
  simp only [segEnds, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · obtain ⟨k, hk⟩ := h1
    exact (mem_segVerts VP).2 ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := h2
    exact (mem_segVerts VP).2 ⟨k, hk⟩

theorem card_segEnds (j : Fin (n - 1)) : (segEnds VP j).card = 2 := by
  unfold segEnds
  rw [Finset.card_pair]
  intro h
  have := congrArg Fin.val (VP.v.injective h)
  simp at this

theorem card_segVerts_le (j : Fin (n - 1)) : (segVerts VP j).card ≤ 4 :=
  (Finset.card_image_le).trans (by simpa using VP.len_le_four j)

/-- The sites of a segment are joined along its edges. -/
theorem seg_reach (Γ : Finset (Sym2 (Fin n))) (j : Fin (n - 1)) (hsub : segEdges VP j ⊆ Γ) :
    ∀ k (hk : k < VP.len j), (SimpleGraph.fromEdgeSet (↑Γ : Set (Sym2 (Fin n)))).Reachable
      (VP.seg j ⟨0, by have := VP.two_le_len j; omega⟩) (VP.seg j ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero => intro hk; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, ?_⟩
    · exact hsub ((mem_segEdges VP).2 ⟨⟨k, by omega⟩, rfl⟩)
    · intro h
      have := (VP.seg j).injective h
      simp [Fin.ext_iff] at this

theorem segVerts_reach (Γ : Finset (Sym2 (Fin n))) (j : Fin (n - 1)) (hsub : segEdges VP j ⊆ Γ)
    {x y : Fin n} (hx : x ∈ segVerts VP j) (hy : y ∈ segVerts VP j) :
    (SimpleGraph.fromEdgeSet (↑Γ : Set (Sym2 (Fin n)))).Reachable x y := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := (mem_segVerts VP).1 hx
  obtain ⟨⟨k', hk'⟩, rfl⟩ := (mem_segVerts VP).1 hy
  exact (seg_reach VP Γ j hsub k hk).symm.trans (seg_reach VP Γ j hsub k' hk')

theorem v_mem_segVerts_left (j : Fin (n - 1)) :
    VP.v ⟨j.1, by have := j.2; omega⟩ ∈ segVerts VP j := by
  obtain ⟨k, hk⟩ := (VP.ends_mem j).1
  exact (mem_segVerts VP).2 ⟨k, hk⟩

theorem v_mem_segVerts_right (j : Fin (n - 1)) :
    VP.v ⟨j.1 + 1, by have := j.2; omega⟩ ∈ segVerts VP j := by
  obtain ⟨k, hk⟩ := (VP.ends_mem j).2
  exact (mem_segVerts VP).2 ⟨k, hk⟩

/-! ## Interval blocks -/

theorem connOn_ivEdges {lo hi : ℕ} (hlo : lo + 2 ≤ hi) (hhi : hi ≤ n) :
    ConnOn (ivEdges VP lo hi) (ivVerts VP lo hi) := by
  have hsub : ∀ j ∈ ivJ n lo hi, segEdges VP j ⊆ ivEdges VP lo hi := fun j hj =>
    Finset.subset_biUnion_of_mem (segEdges VP) hj
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hz
    exact segEdges_not_diag VP j z hzj
  · intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨z, hz, hxz⟩ := exists_segEdge_of_mem_segVerts VP hxj
      exact ⟨z, Finset.mem_biUnion.2 ⟨j, hj, hz⟩, hxz⟩
    · rintro ⟨z, hz, hxz⟩
      obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.1 hz
      exact Finset.mem_biUnion.2 ⟨j, hj, mem_segVerts_of_mem_segEdges VP hzj hxz⟩
  · have key : ∀ t, ∀ ht : lo + t < hi, (SimpleGraph.fromEdgeSet
        (↑(ivEdges VP lo hi) : Set (Sym2 (Fin n)))).Reachable (VP.v ⟨lo, by omega⟩)
          (VP.v ⟨lo + t, by omega⟩) := by
      intro t
      induction t with
      | zero => intro ht; exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro ht
        have hj : (⟨lo + t, by omega⟩ : Fin (n - 1)) ∈ ivJ n lo hi := by
          rw [mem_ivJ]; exact ⟨by simp, by simp; omega⟩
        refine (ih (by omega)).trans ?_
        exact segVerts_reach VP _ _ (hsub _ hj) (v_mem_segVerts_left VP ⟨lo + t, by omega⟩)
          (v_mem_segVerts_right VP ⟨lo + t, by omega⟩)
    have toLo : ∀ x ∈ ivVerts VP lo hi, (SimpleGraph.fromEdgeSet
        (↑(ivEdges VP lo hi) : Set (Sym2 (Fin n)))).Reachable x (VP.v ⟨lo, by omega⟩) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
      rw [mem_ivJ] at hj
      have e : lo + (j.1 - lo) = j.1 := by omega
      have h2 : VP.v ⟨lo + (j.1 - lo), by have := j.2; omega⟩ = VP.v ⟨j.1, by have := j.2; omega⟩ :=
        congrArg VP.v (Fin.ext e)
      have h3 := key (j.1 - lo) (by omega)
      rw [h2] at h3
      exact (segVerts_reach VP _ _ (hsub _ (mem_ivJ.2 hj)) hxj (v_mem_segVerts_left VP j)).trans h3.symm
    intro x hx y hy
    exact (toLo x hx).trans (toLo y hy).symm

theorem pathSitesV_subset_ivVerts {lo hi : ℕ} (hlo : lo + 2 ≤ hi) (hhi : hi ≤ n) :
    pathSitesV VP.v lo hi ⊆ ivVerts VP lo hi := by
  intro x hx
  rw [mem_pathSitesV_iff] at hx
  obtain ⟨h1, h2⟩ := hx
  have hm := (VP.v.symm x).2
  have hx' : x = VP.v (VP.v.symm x) := by simp
  by_cases hc : (VP.v.symm x).1 + 1 < hi
  · have hj : (⟨(VP.v.symm x).1, by omega⟩ : Fin (n - 1)) ∈ ivJ n lo hi := by
      rw [mem_ivJ]; exact ⟨h1, hc⟩
    refine Finset.mem_biUnion.2 ⟨_, hj, ?_⟩
    have := v_mem_segVerts_left VP ⟨(VP.v.symm x).1, by omega⟩
    have h4 : VP.v ⟨(VP.v.symm x).1, hm⟩ = x := by simp
    simpa [h4] using this
  · have hj : (⟨(VP.v.symm x).1 - 1, by omega⟩ : Fin (n - 1)) ∈ ivJ n lo hi := by
      rw [mem_ivJ]; exact ⟨by simp; omega, by simp; omega⟩
    refine Finset.mem_biUnion.2 ⟨_, hj, ?_⟩
    have := v_mem_segVerts_right VP ⟨(VP.v.symm x).1 - 1, by omega⟩
    have e : (VP.v.symm x).1 - 1 + 1 = (VP.v.symm x).1 := by omega
    have h4 : VP.v ⟨(VP.v.symm x).1 - 1 + 1, by omega⟩ = x := by
      have : (⟨(VP.v.symm x).1 - 1 + 1, by omega⟩ : Fin n) = VP.v.symm x := Fin.ext e
      rw [this]; simp
    simpa [h4] using this

theorem le_card_ivVerts {lo hi : ℕ} (hlo : lo + 2 ≤ hi) (hhi : hi ≤ n) :
    hi - lo ≤ (ivVerts VP lo hi).card := by
  have := Finset.card_le_card (pathSitesV_subset_ivVerts VP hlo hhi)
  rwa [card_pathSitesV _ hhi] at this

theorem card_ivJ_le (lo hi : ℕ) : (ivJ n lo hi).card ≤ hi - lo - 1 := by
  have : (ivJ n lo hi).card ≤ (Finset.Ico lo (hi - 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j => j.1) ?_ (fun a _ b _ h => Fin.ext h)
    intro j hj
    simp only [Finset.mem_coe, mem_ivJ] at hj
    simp only [Finset.mem_coe, Finset.mem_Ico]; omega
  have h2 : (Finset.Ico lo (hi - 1)).card = hi - lo - 1 := by rw [Nat.card_Ico]; omega
  rwa [h2] at this

theorem card_ivVerts_le {lo hi : ℕ} (hlo : lo + 2 ≤ hi) (hhi : hi ≤ n) :
    (ivVerts VP lo hi).card ≤ 3 * (hi - lo) := by
  have hsub : ivVerts VP lo hi ⊆ pathSitesV VP.v lo hi ∪
      (ivJ n lo hi).biUnion (fun j => segVerts VP j \ segEnds VP j) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
    by_cases he : x ∈ segEnds VP j
    · rw [mem_ivJ] at hj
      refine Finset.mem_union_left _ ?_
      rw [mem_pathSitesV_iff]
      simp only [segEnds, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp <;> omega
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_sdiff.2 ⟨hxj, he⟩⟩)
  have hc : ∀ j ∈ ivJ n lo hi, (segVerts VP j \ segEnds VP j).card ≤ 2 := by
    intro j _
    rw [Finset.card_sdiff_of_subset (segEnds_subset_segVerts VP j), card_segEnds]
    have := card_segVerts_le VP j
    omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := (Finset.card_biUnion_le (s := ivJ n lo hi) (t := fun j => segVerts VP j \ segEnds VP j))
  have h3 : ∑ j ∈ ivJ n lo hi, (segVerts VP j \ segEnds VP j).card ≤ (ivJ n lo hi).card * 2 := by
    have := Finset.sum_le_card_nsmul (ivJ n lo hi) (fun j => (segVerts VP j \ segEnds VP j).card) 2 hc
    simpa using this
  have h4 := card_ivJ_le (n := n) lo hi
  rw [card_pathSitesV _ hhi] at h1
  omega

/-! ## Edges of the graph -/

theorem exists_gate_of_mem_segEdges {j : Fin (n - 1)} {z : Sym2 (Fin n)} (hz : z ∈ segEdges VP j) :
    ∃ i, z = edgeSym (B.get (VP.gate j i)) := by
  obtain ⟨i, rfl⟩ := (mem_segEdges VP).1 hz
  exact ⟨i, (VP.gate_sym j i).symm⟩

theorem ivEdges_subset_edgeSet {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (VP : VPath (gEdges G).toList) {lo hi : ℕ} : ↑(ivEdges VP lo hi) ⊆ G.edgeSet := by
  intro z hz
  rw [Finset.mem_coe] at hz
  obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨i, rfl⟩ := exists_gate_of_mem_segEdges VP hzj
  have hm : (gEdges G).toList.get (VP.gate j i) ∈ gEdges G :=
    Finset.mem_toList.1 (List.get_mem _ _)
  exact (mem_gEdges.1 hm).2

theorem edge_eq_of_edgeSym_eq {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e e' : Edge n}
    (he : e ∈ gEdges G) (he' : e' ∈ gEdges G) (h : edgeSym e = edgeSym e') : e = e' := by
  have h1 := (mem_gEdges.1 he).1
  have h2 := (mem_gEdges.1 he').1
  unfold edgeSym at h
  rw [Sym2.eq_iff] at h
  apply Subtype.ext
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Prod.ext a b
  · exfalso; omega

theorem card_seg_mem_le_two {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (VP : VPath (gEdges G).toList) (g : Sym2 (Fin n)) :
    (Finset.univ.filter fun j : Fin (n - 1) => g ∈ segEdges VP j).card ≤ 2 := by
  by_cases hex : ∃ j, g ∈ segEdges VP j
  · obtain ⟨j0, hj0⟩ := hex
    obtain ⟨i0, hi0⟩ := exists_gate_of_mem_segEdges VP hj0
    set m := VP.gate j0 i0 with hm
    have hnd : (gEdges G).toList.Nodup := Finset.nodup_toList _
    have hsub : (Finset.univ.filter fun j : Fin (n - 1) => g ∈ segEdges VP j) ⊆
        (Finset.univ.filter fun x : (Σ j : Fin (n - 1), Fin (VP.len j - 1)) => VP.gate x.1 x.2 = m).image
          Sigma.fst := by
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨i, hi⟩ := exists_gate_of_mem_segEdges VP hj.2
      refine Finset.mem_image.2 ⟨⟨j, i⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have e1 : (gEdges G).toList.get (VP.gate j i) ∈ gEdges G := Finset.mem_toList.1 (List.get_mem _ _)
      have e2 : (gEdges G).toList.get m ∈ gEdges G := Finset.mem_toList.1 (List.get_mem _ _)
      exact (List.nodup_iff_injective_get.1 hnd) (edge_eq_of_edgeSym_eq e1 e2 (hi.symm.trans hi0))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (VP.cong m))
  · have : (Finset.univ.filter fun j : Fin (n - 1) => g ∈ segEdges VP j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hj => hex ⟨j, hj⟩
    rw [this]; simp

end Interval

/-! ## Two facts on edge sets -/

section Counting

/-- `n + |E(G)| ≤ n²`. -/
theorem add_card_edgeFinset_le_sq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    n + G.edgeFinset.card ≤ n ^ 2 := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin, Nat.choose_two_right] at h1
  rcases n with _ | m
  · simp only [zero_mul, Nat.zero_div, nonpos_iff_eq_zero] at h1
    simp [h1]
  · have h2 : (m + 1) * (m + 1 - 1) / 2 ≤ (m + 1) * (m + 1 - 1) := Nat.div_le_self _ _
    have e : (m + 1) * (m + 1 - 1) + (m + 1) = (m + 1) ^ 2 := by
      rw [Nat.add_sub_cancel]; ring
    omega

/-- A connected edge set on a nonempty vertex set is nonempty. -/
theorem nonempty_of_connOn {V : Type*} {Γ : Finset (Sym2 V)} {U : Finset V} (h : ConnOn Γ U)
    (hU : U.Nonempty) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz, _⟩ := (h.2.1 x).1 hx
  exact ⟨z, hz⟩

end Counting

end StrongKDesign
