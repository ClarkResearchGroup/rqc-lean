import Designs.Model.LayeredSweep
import Designs.Model.WindowSequenceStatement
import Designs.Weak.Relative.HigherMoments.OneCopy.ConnectedWindows
import RqcLean.Graph.EdgeBoundary

/-!
# Small weights decay in the number of cut edges of a graph

Part E of the plan. For a connected graph `G` the size of a partition is the number of edges of `G` between different
blocks. If every window contains every edge of `G`, uses no other pairs and has at most `χ` layers, then a small
weight `w · (number of cut edges)` decreases exponentially in the number of windows. The constants depend on `χ` only,
and in particular not on `q`, the graph or the number of sites.

## Main definitions and results

* `cutCount G P`: the number of edges of `G` that are not inside a block of `P`.
* `isSize_cutCount`: for a connected graph the number of blocks is at most the number of cut edges plus one.
* `openEdges G l P`: the edges between different blocks of `P` that have no gate in the word `l`.
* `IsGraphWindow.degree_le`: the degrees of `G` are at most `χ`.
* **`MergeRec.le_exp_openEdges`**: for a function with the merge recursion, a weight for every cut edge becomes a weight
  for the cut edges without a gate and a multiple of the potential `potPhi`. The order of the gates and their
  multiplicities do not matter, and only the degrees of `G` enter the constant.
* **`exists_fineDecay_isGraphWindow`**: the condition `FineDecay` for the size `cutCount G`.

**Proof idea.** The first window that acts turns a small weight `w · (cut edges)` into a weight `C w · (blocks - 1)`
(`exists_fineBound_extraBlocks`). Indeed, read this window backwards. After a gate its two ends are in one block, also
if the merge fails, because a failed merge keeps the pair of the gate as a block (`keepGateP`). Later only a failure at
one of the two ends separates them. So a failure adds at most `2 χ` edges to the cut edges whose gate has been read, and
the merging inequality with an additional cost of each failure pays for them (`exp_potPhi_merge_le_add`). At the end of
the window every edge has been read, which leaves a multiple of the potential. In the other windows the weight
`C w · (blocks - 1)` decays, because they connect all sites (`exists_fineDecay_of_isWindow`), and `blocks - 1` is at
most the number of cut edges.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

open Classical in
/-- The number of edges of `G` between different blocks of `P`. -/
def cutCount (G : SimpleGraph (Fin n)) (P : List (Finset (Fin n))) : ℝ :=
  ((Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ G.edgeSet ∧ ∀ A ∈ P, ¬ ∀ x ∈ e, x ∈ A).card : ℝ)

/-! ## Cut edges without a gate -/

section OpenEdges

variable {G : SimpleGraph (Fin n)} {l : List (Edge n)} {e : Edge n} {A B : Finset (Fin n)}
  {P P' R : List (Finset (Fin n))} {z : Sym2 (Fin n)}

open Classical in
/-- The edges of `G` between different blocks of `P` that have no gate in the word `l`. -/
def openEdges (G : SimpleGraph (Fin n)) (l : List (Edge n)) (P : List (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun z => z ∈ G.edgeSet ∧ (∀ A ∈ P, ¬ ∀ x ∈ z, x ∈ A) ∧ ∀ e ∈ l, edgeSym e ≠ z

open Classical in
/-- The edges of `G` at the site `x`. -/
def edgesAt (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun z => z ∈ G.edgeSet ∧ x ∈ z

theorem mem_openEdges : z ∈ openEdges G l P ↔
    z ∈ G.edgeSet ∧ (∀ A ∈ P, ¬ ∀ x ∈ z, x ∈ A) ∧ ∀ e ∈ l, edgeSym e ≠ z := by
  unfold openEdges
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ z)

theorem mem_edgesAt {x : Fin n} : z ∈ edgesAt G x ↔ z ∈ G.edgeSet ∧ x ∈ z := by
  unfold edgesAt
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ z)

theorem mem_edgeSym {x : Fin n} : x ∈ edgeSym e ↔ x = e.1.1 ∨ x = e.1.2 := by
  unfold edgeSym
  exact Sym2.mem_iff

/-- The number of cut edges is the number of cut edges without a gate in the empty word. -/
theorem cutCount_eq (G : SimpleGraph (Fin n)) (P : List (Finset (Fin n))) :
    cutCount G P = ((openEdges G [] P).card : ℝ) := by
  have h : ∀ s t : Finset (Sym2 (Fin n)), (∀ z, z ∈ s ↔ z ∈ t) → (s.card : ℝ) = (t.card : ℝ) := fun s t h => by
    rw [Finset.ext h]
  unfold cutCount
  refine h _ _ fun z => ?_
  rw [mem_openEdges, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2.1, h.2.2, fun f hf => absurd hf List.not_mem_nil⟩, fun h => ⟨Finset.mem_univ z, h.1, h.2.1⟩⟩

/-- The order of the blocks does not matter. -/
theorem openEdges_perm (h : P.Perm P') : openEdges G l P = openEdges G l P' := by
  ext z
  simp only [mem_openEdges, h.mem_iff]

/-- If every edge of `G` has a gate, then no edge is left. -/
theorem openEdges_eq_empty (h : ∀ x y, G.Adj x y → ∃ e ∈ l, edgeSym e = s(x, y)) (P : List (Finset (Fin n))) :
    openEdges G l P = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  induction z using Sym2.ind with
  | _ a b =>
    obtain ⟨h1, -, h3⟩ := mem_openEdges.1 hz
    obtain ⟨e, he, hez⟩ := h a b (by simpa using h1)
    exact h3 e he hez

/-- If the ends of the gate `e` are in one block of `P'`, then an open edge of `P'` that is cut by `P` is still open
after the gate `e` has been added to the word. -/
theorem mem_openEdges_append (hz : z ∈ openEdges G l P') (he : ∃ S ∈ P', e.1.1 ∈ S ∧ e.1.2 ∈ S)
    (hc : ∀ S ∈ P, ¬ ∀ x ∈ z, x ∈ S) : z ∈ openEdges G (l ++ [e]) P := by
  obtain ⟨h1, h2, h3⟩ := mem_openEdges.1 hz
  refine mem_openEdges.2 ⟨h1, hc, fun f hf hfz => ?_⟩
  rcases List.mem_append.1 hf with hf | hf
  · exact h3 f hf hfz
  · obtain ⟨S, hS, hS1, hS2⟩ := he
    rw [List.mem_singleton.1 hf] at hfz
    refine h2 S hS fun x hx => ?_
    rw [← hfz] at hx
    rcases mem_edgeSym.1 hx with h | h
    · rw [h]
      exact hS1
    · rw [h]
      exact hS2

/-- A gate inside a block. -/
theorem openEdges_inside_subset (hA : A ∈ P) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ A) :
    openEdges G l P ⊆ openEdges G (l ++ [e]) P := fun _ hz =>
  mem_openEdges_append hz ⟨A, hA, h₁, h₂⟩ (mem_openEdges.1 hz).2.1

/-- A gate that merges two blocks. -/
theorem openEdges_merge_subset (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    openEdges G l ((A ∪ B) :: R) ⊆ openEdges G (l ++ [e]) (A :: B :: R) := by
  intro z hz
  have hcut := (mem_openEdges.1 hz).2.1
  refine mem_openEdges_append hz
    ⟨A ∪ B, List.mem_cons_self, Finset.mem_union_left _ h₁, Finset.mem_union_right _ h₂⟩ fun S hS hzS => ?_
  simp only [List.mem_cons] at hS
  rcases hS with hS | hS | hS
  · rw [hS] at hzS
    exact hcut (A ∪ B) List.mem_cons_self fun x hx => Finset.mem_union_left _ (hzS x hx)
  · rw [hS] at hzS
    exact hcut (A ∪ B) List.mem_cons_self fun x hx => Finset.mem_union_right _ (hzS x hx)
  · exact hcut S (List.mem_cons_of_mem _ hS) hzS

/-- A failed merge opens at most the edges at the two ends of the gate. -/
theorem card_openEdges_keepGateP_le {Δ : ℕ} (hΔ : ∀ x, (edgesAt G x).card ≤ Δ) :
    (openEdges G l (keepGateP e A B R)).card ≤ (openEdges G (l ++ [e]) (A :: B :: R)).card + 2 * Δ := by
  have hsub : openEdges G l (keepGateP e A B R) ⊆
      openEdges G (l ++ [e]) (A :: B :: R) ∪ (edgesAt G e.1.1 ∪ edgesAt G e.1.2) := by
    intro z hz
    have hG := (mem_openEdges.1 hz).1
    have hcut := (mem_openEdges.1 hz).2.1
    by_cases h1 : e.1.1 ∈ z
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_edgesAt.2 ⟨hG, h1⟩))
    by_cases h2 : e.1.2 ∈ z
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_edgesAt.2 ⟨hG, h2⟩))
    refine Finset.mem_union_left _ (mem_openEdges_append hz
      ⟨{e.1.1, e.1.2}, by simp [keepGateP], by simp, by simp⟩ fun S hS hzS => ?_)
    simp only [List.mem_cons] at hS
    rcases hS with hS | hS | hS
    · rw [hS] at hzS
      exact hcut (A.erase e.1.1) (by simp [keepGateP]) fun x hx =>
        Finset.mem_erase.2 ⟨fun h => h1 (h ▸ hx), hzS x hx⟩
    · rw [hS] at hzS
      exact hcut (B.erase e.1.2) (by simp [keepGateP]) fun x hx =>
        Finset.mem_erase.2 ⟨fun h => h2 (h ▸ hx), hzS x hx⟩
    · exact hcut S (by simp [keepGateP, hS]) hzS
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (openEdges G (l ++ [e]) (A :: B :: R)) (edgesAt G e.1.1 ∪ edgesAt G e.1.2)
  have h5 := Finset.card_union_le (edgesAt G e.1.1) (edgesAt G e.1.2)
  have h6 := hΔ e.1.1
  have h7 := hΔ e.1.2
  omega

end OpenEdges

/-! ## Blocks and cut edges -/

/-- A partition with at most one nonempty block has a block that contains all sites. -/
theorem ValidP.exists_forall_mem {P : List (Finset (Fin n))} (hP : ValidP P) (hn : 1 ≤ n) (h1 : nBlocks P ≤ 1) :
    ∃ A ∈ P, ∀ x, x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := hP.2 ⟨0, hn⟩
  refine ⟨A, hA, fun x => ?_⟩
  obtain ⟨B, hB, hxB⟩ := hP.2 x
  have h : B = A := Finset.card_le_one.1 (hP.card_blocks.trans_le h1) B
    (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hB, Finset.ne_empty_of_mem hxB⟩) A
    (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hA, Finset.ne_empty_of_mem hxA⟩)
  rw [← h]
  exact hxB

/-- For a connected graph the number of blocks is at most the number of cut edges plus one: merge two blocks at a cut
edge. -/
theorem nBlocks_le_card_openEdges {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 1 ≤ n) :
    ∀ (m : ℕ) (P : List (Finset (Fin n))), ValidP P → nBlocks P = m → m ≤ (openEdges G [] P).card + 1 := by
  classical
  intro m
  induction m with
  | zero => exact fun P _ _ => Nat.zero_le _
  | succ m ih =>
    intro P hP hm
    by_cases hm1 : m = 0
    · omega
    obtain ⟨A, hA, hxA⟩ := hP.2 ⟨0, hn⟩
    obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ A := by
      by_contra h
      push Not at h
      exact hP.not_absorbed (by omega) hA ⟨_, hxA⟩ (Or.inr (Finset.eq_univ_iff_forall.2 h))
    obtain ⟨⟨x, y⟩, hp⟩ := SetChain.bd_nonempty (G := G) hG hxA hy₀
    obtain ⟨hx, hy, hxy⟩ : x ∈ A ∧ y ∉ A ∧ G.Adj x y := SetChain.mem_bd.1 hp
    obtain ⟨B, hB, hyB⟩ := hP.2 y
    have hAB : A ≠ B := fun h => hy (h ▸ hyB)
    have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
      (List.perm_cons_erase hA).trans
        ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
    generalize (P.erase A).erase B = R at hperm
    have hP' := hP.perm hperm
    obtain ⟨e, he₁, he₂⟩ : ∃ e : Edge n, e.1.1 = x ∧ e.1.2 = y := ⟨⟨(x, y), hxy.ne⟩, rfl, rfl⟩
    have h₁ : e.1.1 ∈ A := by rwa [he₁]
    have h₂ : e.1.2 ∈ B := by rwa [he₂]
    have hN : nBlocks P = nBlocks (A :: B :: R) := hperm.countP_eq _
    have h3 := ih _ hP'.merge (by have h := nBlocks_merge (R := R) h₁ h₂; omega)
    have h4 := Finset.card_le_card (openEdges_merge_subset (G := G) (l := []) (R := R) h₁ h₂)
    have h5 : openEdges G ([] ++ [e]) (A :: B :: R) ⊆ (openEdges G [] (A :: B :: R)).erase (edgeSym e) := by
      intro z hz
      obtain ⟨z1, z2, z3⟩ := mem_openEdges.1 hz
      exact Finset.mem_erase.2 ⟨fun h => z3 e (by simp) h.symm,
        mem_openEdges.2 ⟨z1, z2, fun f hf => absurd hf List.not_mem_nil⟩⟩
    have h6 : edgeSym e ∈ openEdges G [] (A :: B :: R) := by
      refine mem_openEdges.2 ⟨?_, fun S hS hzS => ?_, fun f hf => absurd hf List.not_mem_nil⟩
      · unfold edgeSym
        rw [he₁, he₂]
        simpa using hxy
      · have hS1 := hzS _ (mem_edgeSym.2 (Or.inl rfl))
        have hS2 := hzS _ (mem_edgeSym.2 (Or.inr rfl))
        have hSA := iter_eq_of_mem hP' hS List.mem_cons_self hS1 h₁
        rw [hSA, he₂] at hS2
        exact hy hS2
    have h7 := Finset.card_le_card h5
    have h8 := Finset.card_erase_lt_of_mem h6
    rw [openEdges_perm hperm]
    omega

/-- For a connected graph the number of cut edges is a size of partitions. -/
theorem isSize_cutCount {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2 ≤ n) : IsSize (cutCount G) where
  nonneg P _ := by
    rw [cutCount_eq]
    exact Nat.cast_nonneg _
  nBlocks_le P hP := by
    rw [cutCount_eq]
    exact_mod_cast nBlocks_le_card_openEdges hG (by omega) _ P hP rfl
  le_sq P _ := by
    have h1 : Function.Surjective fun p : Fin n × Fin n => s(p.1, p.2) := fun z => by
      induction z using Sym2.ind with
      | _ a b => exact ⟨(a, b), rfl⟩
    have h2 : Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 :=
      (Fintype.card_le_of_surjective _ h1).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])
    rw [cutCount_eq]
    exact_mod_cast (Finset.card_le_univ (openEdges G [] P)).trans h2

/-! ## Windows on a graph -/

/-- The reversed list has the same number of layers. -/
theorem HasLayers.reverse {χ : ℕ} {B : List (Edge n)} (h : HasLayers χ B) : HasLayers χ B.reverse := by
  obtain ⟨Ls, h1, h2, h3⟩ := h
  obtain ⟨Ls', h1', h3', h2'⟩ := layers_reverse ⟨Ls, h1, h3, h2⟩
  exact ⟨Ls', h1', h2', h3'⟩

/-- In a list of `χ` layers every site is in at most `χ` gates. -/
theorem HasLayers.countP_onSite_le {χ : ℕ} {B : List (Edge n)} (h : HasLayers χ B) (x : Fin n) :
    B.countP (OnSite x) ≤ χ := by
  obtain ⟨Ls, h1, h2, rfl⟩ := h
  refine le_trans ?_ h1
  clear h1
  induction Ls with
  | nil => simp
  | cons M Ls ih =>
    have h3 := countP_onSite_le_one (h2 M List.mem_cons_self) x
    have h4 := ih fun M' hM' => h2 M' (List.mem_cons_of_mem _ hM')
    rw [List.flatten_cons, List.countP_append, List.length_cons]
    omega

/-- The reversed window is a window on the same graph. -/
theorem IsGraphWindow.reverse {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B) :
    IsGraphWindow G χ B.reverse := by
  refine ⟨fun e he => h.1 e (List.mem_reverse.1 he), fun x y hxy => ?_, h.2.2.reverse⟩
  obtain ⟨e, he, hez⟩ := h.2.1 x y hxy
  exact ⟨e, List.mem_reverse.2 he, hez⟩

/-- A window on a connected graph touches every site. -/
theorem IsGraphWindow.touches {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (hG : G.Connected) (hn : 2 ≤ n) (x : Fin n) : ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x := by
  classical
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ ({x} : Finset (Fin n)) := by
    by_contra h
    push Not at h
    have h1 := congrArg Finset.card (Finset.eq_univ_iff_forall.2 h)
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨⟨u, v⟩, hp⟩ := SetChain.bd_nonempty (G := G) hG (Finset.mem_singleton_self x) hy₀
  obtain ⟨hu, -, huv⟩ : u ∈ ({x} : Finset (Fin n)) ∧ v ∉ ({x} : Finset (Fin n)) ∧ G.Adj u v :=
    SetChain.mem_bd.1 hp
  obtain ⟨e, he, hez⟩ := h.2.1 u v huv
  have hx : x ∈ edgeSym e := by
    rw [hez, ← Finset.mem_singleton.1 hu]
    exact Sym2.mem_mk_left u v
  exact ⟨e, he, (mem_edgeSym.1 hx).imp Eq.symm Eq.symm⟩

/-- A window on a connected graph connects all sites. -/
theorem IsGraphWindow.isWindow {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (hG : G.Connected) : IsWindow B := by
  refine hG.mono fun u v huv => ?_
  unfold StrongDesign.gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  obtain ⟨e, he, hez⟩ := h.2.1 u v huv
  exact ⟨⟨e, he, hez.symm⟩, huv.ne⟩

/-- If every edge of `G` has a gate in `B`, then the number of edges at a site is at most the number of gates at it. -/
theorem card_edgesAt_le {G : SimpleGraph (Fin n)} {B : List (Edge n)}
    (hB : ∀ x y, G.Adj x y → ∃ e ∈ B, edgeSym e = s(x, y)) (x : Fin n) :
    (edgesAt G x).card ≤ B.countP (OnSite x) := by
  have hsub : edgesAt G x ⊆ ((B.filter (OnSite x)).map edgeSym).toFinset := by
    intro z hz
    induction z using Sym2.ind with
    | _ a b =>
      obtain ⟨h1, h2⟩ := mem_edgesAt.1 hz
      obtain ⟨e, he, hez⟩ := hB a b (by simpa using h1)
      rw [← hez] at h2
      exact List.mem_toFinset.2 (List.mem_map.2
        ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ((mem_edgeSym.1 h2).imp Eq.symm Eq.symm)⟩, hez⟩)
  refine (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq ?_)
  rw [List.length_map, List.countP_eq_length_filter]

/-- A site has at most `χ` edges of the graph of a window with `χ` layers. -/
theorem IsGraphWindow.card_edgesAt_le {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)}
    (h : IsGraphWindow G χ B) (x : Fin n) : (edgesAt G x).card ≤ χ :=
  (StrongKDesign.card_edgesAt_le h.2.1 x).trans (h.2.2.countP_onSite_le x)

open Classical in
/-- Every edge at a site is in a different layer, so the degrees are at most the number of layers. -/
theorem IsGraphWindow.degree_le {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (x : Fin n) : G.degree x ≤ χ := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  refine (Finset.card_le_card (t := edgesAt G x) fun z hz => ?_).trans (h.card_edgesAt_le x)
  rw [SimpleGraph.mem_incidenceFinset] at hz
  exact mem_edgesAt.2 ⟨hz.1, hz.2⟩

/-! ## The merge recursion with a weight for cut edges -/

theorem two_le_splitCost (a b : ℕ) : 2 ≤ splitCost a b := by
  unfold splitCost
  split_ifs <;> norm_num

/-- If one block contains all sites, then every gate is inside it, and the value is at most the one without gates. -/
theorem MergeRec.le_nil {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K)
    {P : List (Finset (Fin n))} (hP : ValidP P) {A : Finset (Fin n)} (hA : A ∈ P) (hAu : ∀ x, x ∈ A)
    (l : List (Edge n)) : K l P ≤ K [] P := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l e ih => exact (hK.inside l P e A hP hA (hAu _) (hAu _)).trans ih

/-- **Cut edges are paid by failed merges.** Let `K` satisfy the merge recursion, let `G` be a graph with at most `Δ`
edges at every site, and let `K [] P ≤ exp (b + w · (cut edges of P))` for all partitions. After the gates `l`, in any
order and with any multiplicities, the weight `w` remains only for the cut edges without a gate in `l`, at the cost of
`a Φ(P)`, where `58 Δ w ≤ a ≤ 1` and `Φ = potPhi`. -/
theorem MergeRec.le_exp_openEdges {K : List (Edge n) → List (Finset (Fin n)) → ℝ} (hK : MergeRec K)
    {G : SimpleGraph (Fin n)} {Δ : ℕ} (hΔ : ∀ x, (edgesAt G x).card ≤ Δ) {a b w : ℝ} (hw : 0 ≤ w)
    (hwa : 58 * (Δ * w) ≤ a) (ha' : a ≤ 1)
    (h0 : ∀ P, ValidP P → K [] P ≤ Real.exp (b + w * ((openEdges G [] P).card : ℝ))) (l : List (Edge n)) :
    ∀ P, ValidP P → K l P ≤ Real.exp (b + w * ((openEdges G l P).card : ℝ) + a * potPhi P) := by
  have ha : 0 ≤ a := le_trans (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg Δ) hw)) hwa
  induction l using List.reverseRecOn with
  | nil =>
    intro P hP
    exact (h0 P hP).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right (mul_nonneg ha (potPhi_nonneg P))))
  | append_singleton l e ih =>
    intro P hP
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · rw [← hAB] at h₂
      have h3 : ((openEdges G l P).card : ℝ) ≤ ((openEdges G (l ++ [e]) P).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (openEdges_inside_subset hA h₁ h₂))
      refine (hK.inside l P e A hP hA h₁ h₂).trans ((ih P hP).trans (Real.exp_le_exp.2 ?_))
      linarith only [mul_le_mul_of_nonneg_left h3 hw]
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      rw [hK.perm _ _ _ hP hperm, iter_potPhi_perm hperm, openEdges_perm hperm]
      have c1 : ((openEdges G l ((A ∪ B) :: R)).card : ℝ) ≤ ((openEdges G (l ++ [e]) (A :: B :: R)).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card (openEdges_merge_subset h₁ h₂))
      have c2 : ((openEdges G l (keepGateP e A B R)).card : ℝ) ≤
          ((openEdges G (l ++ [e]) (A :: B :: R)).card : ℝ) + 2 * (Δ : ℝ) := by
        exact_mod_cast card_openEdges_keepGateP_le hΔ
      have h3 := ih _ hP'.merge
      have h4 := ih _ (hP'.keepGate h₁ h₂)
      have h5 := hK.merge l e A B R hP' h₁ h₂
      have h6 := exp_potPhi_merge_le_add hP' h₁ h₂ ha ha'
      have h7 := two_le_splitCost A.card B.card
      obtain ⟨hc, hc'⟩ := mergeP_mem A.card B.card
      rw [← sub_nonneg] at hc'
      generalize ((openEdges G (l ++ [e]) (A :: B :: R)).card : ℝ) = N at c1 c2 ⊢
      generalize ((openEdges G l ((A ∪ B) :: R)).card : ℝ) = N₁ at c1 h3
      generalize ((openEdges G l (keepGateP e A B R)).card : ℝ) = N₂ at c2 h4
      generalize mergeP A.card B.card = c at *
      generalize splitCost A.card B.card = s at *
      have hx : K l ((A ∪ B) :: R) ≤ Real.exp (b + w * N) * Real.exp (a * potPhi ((A ∪ B) :: R)) := by
        rw [← Real.exp_add]
        refine h3.trans (Real.exp_le_exp.2 ?_)
        linarith only [mul_le_mul_of_nonneg_left c1 hw]
      have hy : K l (keepGateP e A B R) ≤
          Real.exp (b + w * N) * Real.exp (a * (potPhi (keepGateP e A B R) + s / 58)) := by
        rw [← Real.exp_add]
        refine h4.trans (Real.exp_le_exp.2 ?_)
        linarith only [mul_le_mul_of_nonneg_left c2 hw, mul_le_mul_of_nonneg_left h7 ha, hwa]
      have hE := (Real.exp_pos (b + w * N)).le
      have h8 : (1 - a / 29) * Real.exp (a * potPhi (A :: B :: R)) ≤ Real.exp (a * potPhi (A :: B :: R)) :=
        mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [ha])
      calc K (l ++ [e]) (A :: B :: R) ≤ c * K l ((A ∪ B) :: R) + (1 - c) * K l (keepGateP e A B R) := h5
        _ ≤ c * (Real.exp (b + w * N) * Real.exp (a * potPhi ((A ∪ B) :: R))) +
            (1 - c) * (Real.exp (b + w * N) * Real.exp (a * (potPhi (keepGateP e A B R) + s / 58))) :=
          add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hc')
        _ = Real.exp (b + w * N) * (c * Real.exp (a * potPhi ((A ∪ B) :: R)) +
            (1 - c) * Real.exp (a * (potPhi (keepGateP e A B R) + s / 58))) := by ring
        _ ≤ Real.exp (b + w * N) * Real.exp (a * potPhi (A :: B :: R)) :=
          mul_le_mul_of_nonneg_left (h6.trans h8) hE
        _ = Real.exp (b + w * N + a * potPhi (A :: B :: R)) := (Real.exp_add _ _).symm

/-- **One window turns cut edges into blocks.** A small weight `w · cutCount G P` before a window becomes a weight
`K w · (number of blocks - 1)` after it. -/
theorem exists_fineBound_extraBlocks (χ : ℕ) : ∃ a₁ K : ℝ, 0 < a₁ ∧ 1 ≤ K ∧ ∀ {n q : ℕ} {G : SimpleGraph (Fin n)}
    {B : List (Edge n)}, 2 ≤ q → 2 ≤ n → G.Connected → IsGraphWindow G χ B → ∀ (t : ℕ) (α : Type) [Fintype α]
      [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b w : ℝ), 0 ≤ w → w ≤ a₁ →
        FineBound (cutCount G) t w b Y → FineBound extraBlocks t (K * w) b (chanList t 0 α B Y) := by
  have hχ : (0 : ℝ) ≤ χ := Nat.cast_nonneg χ
  have hχ1 : (0 : ℝ) < 58 * (χ + 1) := by linarith only [hχ]
  refine ⟨1 / (58 * (χ + 1)), 116 * (χ + 1), one_div_pos.2 hχ1, by linarith only [hχ], ?_⟩
  intro n q G B hq hn hG hB t α _ _ Y b w hw hwa hY P hP
  have hK := mergeRec_procK t α hq Y
  have h0 : ∀ P, ValidP P → procK t α Y [] P ≤ Real.exp (b + w * ((openEdges G [] P).card : ℝ)) := by
    intro P hP
    have h := hY P hP
    rw [cutCount_eq] at h
    exact h
  have he : 0 ≤ extraBlocks P := extraBlocks_nonneg (by omega) hP
  show procK t α Y B P ≤ _
  by_cases h1 : nBlocks P ≤ 1
  · -- one block: all gates are inside it and no edge is cut
    obtain ⟨A, hA, hAu⟩ := hP.exists_forall_mem (by omega) h1
    have h2 : openEdges G [] P = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      (mem_openEdges.1 hz).2.1 A hA fun x _ => hAu x
    refine (hK.le_nil hP hA hAu B).trans ((h0 P hP).trans (Real.exp_le_exp.2 ?_))
    rw [h2, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact add_le_add le_rfl (mul_nonneg (mul_nonneg (by linarith only [hχ]) hw) he)
  · have ha' : 58 * (χ + 1) * w ≤ 1 := by
      rw [le_div_iff₀ hχ1] at hwa
      linarith only [hwa]
    have h2 := hK.le_exp_openEdges hB.card_edgesAt_le (a := 58 * (χ + 1) * w) hw (by linarith only [hw]) ha' h0 B P hP
    rw [openEdges_eq_empty hB.2.1, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h2
    refine h2.trans (Real.exp_le_exp.2 (add_le_add le_rfl ?_))
    -- at least two blocks: the potential is at most twice the number of blocks minus one
    have h3 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast (by omega : 2 ≤ nBlocks P)
    have h4 : potPhi P ≤ 2 * extraBlocks P := by
      unfold extraBlocks
      linarith only [potPhi_le P, h3]
    linarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg hχ1.le hw)]

/-- **Small weights in the number of cut edges decay exponentially.** -/
theorem exists_fineDecay_isGraphWindow (χ : ℕ) : ∃ a₀ K ζ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ K ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    ∀ {n q : ℕ} {G : SimpleGraph (Fin n)} {Ws : List (List (Edge n))}, 2 ≤ q → 2 ≤ n → G.Connected →
      (∀ B ∈ Ws, IsGraphWindow G χ B) → FineDecay q (cutCount G) a₀ K ζ Ws := by
  obtain ⟨a₁, K₁, ha₁, hK₁, h₁⟩ := exists_fineBound_extraBlocks χ
  obtain ⟨a₂, K₂, ζ, ha₂, -, hK₂, hζ, hζ1, h₂⟩ := exists_fineDecay_of_isWindow
  have hK₁0 : 0 < K₁ := one_pos.trans_le hK₁
  have hz0 : (0 : ℝ) < max ζ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hz1 : max ζ (1 / 2) < 1 := max_lt hζ1 (by norm_num)
  have hK : 1 ≤ K₁ * K₂ / max ζ (1 / 2) :=
    (one_le_div hz0).2 (hz1.le.trans (one_le_mul_of_one_le_of_one_le hK₁ hK₂))
  refine ⟨min (min a₁ (a₂ / K₁)) 1, K₁ * K₂ / max ζ (1 / 2), max ζ (1 / 2),
    lt_min (lt_min ha₁ (div_pos ha₂ hK₁0)) one_pos, min_le_right _ _, hK, hz0.le, hz1, ?_⟩
  intro n q G Ws hq hn hG hWs t α _ _ Y b w hw hwa hY
  have hf := isSize_cutCount hG hn
  have hwa₁ : w ≤ a₁ := hwa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwa₂ : K₁ * w ≤ a₂ := by
    have h := hwa.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hK₁0, mul_comm] at h
  cases Ws with
  | nil =>
    refine FineBound.mono_weight hf (v := w) ?_ hY
    rw [List.length_nil, pow_zero, mul_one]
    exact le_mul_of_one_le_left hw hK
  | cons B Ws =>
    rw [List.flatten_cons, chanList_append]
    have h3 := h₁ hq hn hG (hWs B List.mem_cons_self) t α Y b w hw hwa₁ hY
    have h4 := h₂ hq (by omega) (fun B' hB' => (hWs B' (List.mem_cons_of_mem _ hB')).isWindow hG) t α
      (chanList t 0 α B Y) b (K₁ * w) (mul_nonneg hK₁0.le hw) hwa₂ h3
    intro P hP
    refine (h4 P hP).trans (Real.exp_le_exp.2 (add_le_add le_rfl ?_))
    have h5 : extraBlocks P ≤ cutCount G P := by
      have h := hf.nBlocks_le P hP
      unfold extraBlocks
      linarith only [h]
    have h6 : ζ ^ Ws.length ≤ max ζ (1 / 2) ^ Ws.length := pow_le_pow_left₀ hζ (le_max_left _ _) _
    have h7 := (isSize_extraBlocks (n := n) (by omega)).nonneg P hP
    have h8 : 0 ≤ K₂ * max ζ (1 / 2) ^ Ws.length * (K₁ * w) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hK₂) (pow_nonneg hz0.le _)) (mul_nonneg hK₁0.le hw)
    have h9 : K₂ * ζ ^ Ws.length * (K₁ * w) ≤ K₂ * max ζ (1 / 2) ^ Ws.length * (K₁ * w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hK₂)) (mul_nonneg hK₁0.le hw)
    refine (mul_le_mul h9 h5 h7 h8).trans (le_of_eq ?_)
    have h10 : K₁ * K₂ / max ζ (1 / 2) * (max ζ (1 / 2) ^ Ws.length * max ζ (1 / 2)) =
        K₁ * K₂ * max ζ (1 / 2) ^ Ws.length := by
      rw [mul_comm (max ζ (1 / 2) ^ Ws.length), ← mul_assoc, div_mul_cancel₀ _ hz0.ne']
    rw [List.length_cons, pow_succ]
    linear_combination (-(w * cutCount G P)) * h10

end StrongKDesign

end
