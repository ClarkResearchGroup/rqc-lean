import StrongKDesign.RandomEdge.CutStatement
import StrongKDesign.RandomEdge.TreePacking
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.Tools.SetChain.Basic

/-!
# Spanning-tree packings of a graph from its edge connectivity

A `GraphPacking G σ` is a probability distribution on spanning trees of `G` (duplicate-free windows whose gates are
edges of `G`) in which every edge, in either orientation, has probability at most `1/σ`.

## Main results

* `rcSigma_le`, `one_le_rcSigma`, `rcSigma_pos`: elementary facts on `rcSigma c = max 1 (c/2)`.
* `graphPacking_one`: every connected graph has a packing of value `1` (one tree).
* `card_bd_ge_of_isEdgeConnected`: a `c`-edge-connected graph has at least `c` edges across every cut.
* `graphPacking_of_isEdgeConnected`: a `c`-edge-connected graph (`c ≥ 2`) has a packing of value `c/2`.
* `graphPacking_rcSigma`: a `c`-edge-connected graph has a packing of value `rcSigma c`.
* `rcSigma_le_card_bd`: `rcSigma c ≤ |∂A|` for `1 ≤ |A| < n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Finset

variable {n : ℕ}

/-- A fractional packing of spanning trees of `G` of value `σ`: a probability distribution on duplicate-free windows
whose gates are edges of `G`, in which every edge, in either orientation, has probability at most `1/σ`. -/
def GraphPacking (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∃ (m : ℕ) (π : Fin m → ℝ) (T : Fin m → List (Edge n)),
    (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ (∀ i, IsWindow (T i) ∧ (T i).Nodup) ∧
    (∀ i, ∀ e ∈ T i, G.Adj e.1.1 e.1.2) ∧
    ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤ 1 / σ

theorem one_le_rcSigma (c : ℕ) : 1 ≤ rcSigma c := le_max_left _ _

theorem rcSigma_pos (c : ℕ) : 0 < rcSigma c := lt_of_lt_of_le one_pos (one_le_rcSigma c)

theorem rcSigma_le {c : ℕ} (hc : 1 ≤ c) : rcSigma c ≤ (c : ℝ) := by
  have h : (1 : ℝ) ≤ c := by exact_mod_cast hc
  unfold rcSigma
  exact max_le h (by linarith)

/-! ## One tree -/

theorem graphPacking_one {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    GraphPacking G 1 := by
  have hnd : (gEdges G).toList.Nodup := Finset.nodup_toList _
  refine ⟨1, fun _ => 1, fun _ => (gEdges G).toList, fun _ => zero_le_one, by simp,
    fun _ => ⟨isWindow_gEdges hconn, hnd⟩, fun i e he => ?_, fun e => ?_⟩
  · exact (mem_gEdges.mp (Finset.mem_toList.mp he)).2
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, div_one]
    have hs : ∀ f : Edge n, f ∈ (gEdges G).toList ↔ (f.1.1 < f.1.2 ∧ G.Adj f.1.1 f.1.2) := fun f => by
      rw [Finset.mem_toList, mem_gEdges]
    by_cases h1 : e ∈ (gEdges G).toList
    · have h2 : edgeSwap e ∉ (gEdges G).toList := fun h => by
        have a := (hs _).mp h
        have b := (hs _).mp h1
        exact absurd a.1 (not_lt.mpr b.1.le)
      rw [List.count_eq_one_of_mem hnd h1, List.count_eq_zero_of_not_mem h2]
      norm_num
    · rw [List.count_eq_zero_of_not_mem h1]
      by_cases h2 : edgeSwap e ∈ (gEdges G).toList
      · rw [List.count_eq_one_of_mem hnd h2]; norm_num
      · rw [List.count_eq_zero_of_not_mem h2]; norm_num

/-! ## Cuts of an edge-connected graph -/

theorem card_bd_ge_of_isEdgeConnected {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}
    (hc : G.IsEdgeConnected c) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    c ≤ (SetChain.bd G A).card := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    exact hA' (Finset.eq_univ_of_forall h)
  let S : Finset (Sym2 (Fin n)) := (SetChain.bd G A).image fun p => s(p.1, p.2)
  have hS : (S : Set (Sym2 (Fin n))).encard < (c : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have : S.card ≤ (SetChain.bd G A).card := Finset.card_image_le
    exact_mod_cast lt_of_le_of_lt this hlt
  obtain ⟨p⟩ := hc u v hS
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑A : Set (Fin n)) (by simpa using hu) (by simpa using hv)
  have hadj := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hadj
  apply hadj.2
  have hmem : (d.fst, d.snd) ∈ SetChain.bd G A := by
    simp only [SetChain.bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨by simpa using hd1, by simpa using hd2⟩, hadj.1⟩
  exact_mod_cast Finset.mem_image_of_mem (fun p : Fin n × Fin n => s(p.1, p.2)) hmem

/-! ## The packing from edge connectivity -/

theorem isCutBoundE_reW {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected) {c : ℕ}
    (hc : G.IsEdgeConnected c) : IsCutBoundE (reW G) ((c : ℝ) / reE G) := by
  classical
  have hE := reE_pos hn hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  refine ⟨reW_nonneg G, sum_reW hE, by positivity, fun A hA hA' => ?_⟩
  have hcard := card_bd_ge_of_isEdgeConnected hc hA hA'
  -- split the cut weight into the two orientations
  set K : ℝ := 1 / (2 * (reE G : ℝ)) with hK
  have hpt : ∀ e : Edge n, (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then (0 : ℝ) else reW G e) =
      (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then K else 0) +
      (if e.1.1 ∉ A ∧ e.1.2 ∈ A ∧ G.Adj e.1.1 e.1.2 then K else 0) := by
    intro e
    by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> by_cases h3 : G.Adj e.1.1 e.1.2 <;>
      simp [reW, h1, h2, h3, hK]
  simp only [hpt, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  have c1 : (univ.filter fun e : Edge n => e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2).card =
      (SetChain.bd G A).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [SetChain.bd, he.1, he.2.1, he.2.2]
    · intro e _ f _ h
      exact Subtype.ext h
    · intro p hp
      simp only [SetChain.bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      have hne : p.1 ≠ p.2 := fun h => hp.1.2 (h ▸ hp.1.1)
      exact ⟨⟨p, hne⟩, by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
  have c2 : (univ.filter fun e : Edge n => e.1.1 ∉ A ∧ e.1.2 ∈ A ∧ G.Adj e.1.1 e.1.2).card =
      (SetChain.bd G A).card := by
    refine Finset.card_bij (fun e _ => (e.1.2, e.1.1)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [SetChain.bd, he.1, he.2.1, he.2.2.symm]
    · intro e _ f _ h
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.2 h.1)
    · intro p hp
      simp only [SetChain.bd, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      have hne : p.2 ≠ p.1 := fun h => hp.1.2 (h ▸ hp.1.1)
      exact ⟨⟨(p.2, p.1), hne⟩, by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩
  rw [c1, c2, nsmul_eq_mul, hK]
  have hcr : (c : ℝ) ≤ (SetChain.bd G A).card := by exact_mod_cast hcard
  have : ((SetChain.bd G A).card : ℝ) * (1 / (2 * (reE G : ℝ))) + ((SetChain.bd G A).card : ℝ) *
      (1 / (2 * (reE G : ℝ))) = ((SetChain.bd G A).card : ℝ) / reE G := by
    field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right hcr hEr.le

theorem graphPacking_of_isEdgeConnected {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hn : 2 ≤ n)
    (hconn : G.Connected) (hc2 : 2 ≤ c) (hc : G.IsEdgeConnected c) : GraphPacking G ((c : ℝ) / 2) := by
  classical
  have hE := reE_pos hn hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hcr : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have hcpos : (0 : ℝ) < (c : ℝ) / reE G := by positivity
  obtain ⟨m, π, T, hπ0, hπ1, hT, hcount⟩ :=
    treePackingE_of_cutBound hn hcpos (isCutBoundE_reW hn hconn hc)
  -- the weight bound in terms of adjacency
  have hbound : ∀ e : Edge n, (2 / ((c : ℝ) / reE G)) * (reW G e + reW G (edgeSwap e)) =
      if G.Adj e.1.1 e.1.2 then 2 / (c : ℝ) else 0 := by
    intro e
    by_cases h : G.Adj e.1.1 e.1.2
    · have h' : G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := h.symm
      simp only [reW, h, h', ite_true]
      field_simp
      ring
    · have h' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun hh => h hh.symm
      simp [reW, h, h']
  -- trees with positive weight use only edges of `G`
  have hadj : ∀ i, 0 < π i → ∀ e ∈ T i, G.Adj e.1.1 e.1.2 := by
    intro i hi e he
    by_contra hne
    have h0 := hcount e
    rw [hbound e] at h0
    simp only [hne, ↓reduceIte] at h0
    have hnn : ∀ j, 0 ≤ π j * (((T j).count e + (T j).count (edgeSwap e) : ℕ) : ℝ) := fun j =>
      mul_nonneg (hπ0 j) (Nat.cast_nonneg _)
    have hle := (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans h0
    have hpos : 0 < π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) :=
      mul_pos hi (by exact_mod_cast Nat.add_pos_left (List.count_pos_iff.mpr he) _)
    linarith
  refine ⟨m, π, fun i => if π i = 0 then (gEdges G).toList else T i, hπ0, hπ1, fun i => ?_, fun i e he => ?_,
    fun e => ?_⟩
  · by_cases h : π i = 0
    · simp only [h, ite_true]; exact ⟨isWindow_gEdges hconn, Finset.nodup_toList _⟩
    · simp only [h, ite_false]; exact hT i
  · by_cases h : π i = 0
    · simp only [h, ite_true] at he
      exact (mem_gEdges.mp (Finset.mem_toList.mp he)).2
    · simp only [h, ite_false] at he
      exact hadj i (lt_of_le_of_ne (hπ0 i) (Ne.symm h)) e he
  · have hterm : ∀ i, π i * (((if π i = 0 then (gEdges G).toList else T i).count e +
        (if π i = 0 then (gEdges G).toList else T i).count (edgeSwap e) : ℕ) : ℝ) =
        π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
      intro i
      by_cases h : π i = 0
      · simp [h]
      · simp [h]
    simp only [hterm]
    refine (hcount e).trans ?_
    rw [hbound e]
    split_ifs
    · exact le_of_eq (by field_simp)
    · positivity

theorem graphPacking_rcSigma {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hn : 2 ≤ n)
    (hconn : G.Connected) (hc : G.IsEdgeConnected c) : GraphPacking G (rcSigma c) := by
  by_cases h : c < 2
  · have : rcSigma c = 1 := by
      unfold rcSigma
      have : (c : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
      exact max_eq_left (by linarith)
    rw [this]
    exact graphPacking_one hconn
  · have h2 : 2 ≤ c := not_lt.mp h
    have : rcSigma c = (c : ℝ) / 2 := by
      unfold rcSigma
      have : (2 : ℝ) ≤ c := by exact_mod_cast h2
      exact max_eq_right (by linarith)
    rw [this]
    exact graphPacking_of_isEdgeConnected hn hconn h2 hc

theorem rcSigma_le_card_bd {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) (A : Finset (Fin n)) (h1 : 1 ≤ A.card) (h2 : A.card < n) :
    rcSigma c ≤ ((SetChain.bd G A).card : ℝ) := by
  have hne : A.Nonempty := Finset.card_pos.mp h1
  have hne' : A ≠ Finset.univ := fun h => by simp [h] at h2
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact hne' (Finset.eq_univ_of_forall h)
  obtain ⟨x, hx⟩ := hne
  have h1b : 1 ≤ (SetChain.bd G A).card := SetChain.one_le_card_bd G hconn hx hy
  have hcb := card_bd_ge_of_isEdgeConnected hc ⟨x, hx⟩ hne'
  have a : (1 : ℝ) ≤ (SetChain.bd G A).card := by exact_mod_cast h1b
  have b : (c : ℝ) ≤ (SetChain.bd G A).card := by exact_mod_cast hcb
  have : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  exact max_le a (by linarith)

end StrongKDesign

end
