import StrongKDesign.RandomEdge.PackingDefs
import StrongKDesign.RandomEdge.WeakStatement
import RqcLean.Analysis.SimplexSeparation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Fractional spanning-tree packings from a cut bound

Plan `Notes/plans/WEAK_RANDOM_EDGE_PROOF.md`, step 3a (weighted Nash-Williams–Tutte, fractional form, with the
constant `2 / c`). If every nonempty proper set of sites has cut weight at least `c > 0`, there is a probability
distribution on connected duplicate-free gate lists in which every unordered edge `{i, j}` is used with probability
at most `(2 / c) (w (i, j) + w (j, i))`.

Proof. The families are all finite sets `s` of ordered edges whose graph is connected (`s.toList` is then a window
without duplicates; it need not be a tree). By the separation lemma `Rqc.exists_simplex_le_of_forall_exists`
it suffices that for every length function `ℓ ≥ 0` some connected `s` has `c Σ_{e ∈ s} ℓ e ≤ 2 Σ_e w e ℓ e`
(`exists_connected_cost_le`). This is proved by induction on the number of edges with `ℓ > 0`: with `Z` the edges
of length `0`, `τ > 0` the least positive length and `ℓ' = (ℓ − τ)₊`, a connected set `F` for `ℓ'` is pruned to
`F'' ⊆ F` with `Z ∪ F''` connected and `|F''| ≤ N(Z) − 1`, `N(Z)` the number of components of the graph of `Z`
(`exists_subset_connected`); and the edges between components of `Z` have weight at least `c (N(Z) − 1) / 2`,
since every component has cut weight at least `c` (`cut_comp_le`).

## Main definitions

* `edgeGraph Z`: the graph of a finite set of ordered edges; `ncomp Z`: its number of connected components.

## Main results

* `cut_comp_le`: `c (N(Z) − 1) ≤ 2 Σ_{e between components of Z} w e`;
* `exists_subset_connected`: pruning a connected `Z ∪ F` to `Z ∪ F''` with `|F''| + 1 ≤ N(Z)`;
* `exists_connected_cost_le`: for `ℓ ≥ 0` some connected `s` has `c Σ_{e ∈ s} ℓ e ≤ 2 Σ_e w e ℓ e`;
* `treePackingE_of_cutBound`: `IsCutBoundE w c → TreePackingE w c` for `n ≥ 2`, `c > 0`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Finset

variable {n : ℕ}

/-! ## The graph of a set of edges -/

/-- The graph of a finite set of ordered edges (the `gateGraph` of its list). -/
def edgeGraph (Z : Finset (Edge n)) : SimpleGraph (Fin n) := gateGraph Z.toList

/-- The number of connected components of `edgeGraph Z`. -/
def ncomp (Z : Finset (Edge n)) : ℕ := Nat.card (edgeGraph Z).ConnectedComponent

theorem edgeGraph_adj {Z : Finset (Edge n)} {u v : Fin n} :
    (edgeGraph Z).Adj u v ↔ ∃ e ∈ Z, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := by
  simp only [edgeGraph, gateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_toList, edgeSym]
  constructor
  · rintro ⟨⟨e, he, hz⟩, -⟩
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨⟨e, he, rfl⟩, e.2⟩
    · exact ⟨⟨e, he, Sym2.eq_swap⟩, e.2.symm⟩

theorem adj_of_mem {Z : Finset (Edge n)} {e : Edge n} (he : e ∈ Z) : (edgeGraph Z).Adj e.1.1 e.1.2 :=
  edgeGraph_adj.mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem edgeGraph_mono {Z Z' : Finset (Edge n)} (h : Z ⊆ Z') : edgeGraph Z ≤ edgeGraph Z' := by
  intro u v huv
  obtain ⟨e, he, hz⟩ := edgeGraph_adj.mp huv
  exact edgeGraph_adj.mpr ⟨e, h he, hz⟩

theorem one_le_ncomp (Z : Finset (Edge n)) (h : Nonempty (Fin n)) : 1 ≤ ncomp Z := by
  have := h
  exact Nat.card_pos

/-! ## Cut counting -/

open Classical in
/-- The ordered edges between different components of `edgeGraph Z` carry weight at least `c (N(Z) − 1) / 2`. -/
theorem cut_comp_le {w : Edge n → ℝ} {c : ℝ} (hw : IsCutBoundE w c) (Z : Finset (Edge n)) :
    c * ((ncomp Z : ℝ) - 1) ≤
      2 * ∑ e : Edge n, if (edgeGraph Z).connectedComponentMk e.1.1 = (edgeGraph Z).connectedComponentMk e.1.2
        then 0 else w e := by
  obtain ⟨hw0, -, hc0, hcut⟩ := hw
  set G := edgeGraph Z
  set X := ∑ e : Edge n, if G.connectedComponentMk e.1.1 = G.connectedComponentMk e.1.2 then 0 else w e
  have hX : 0 ≤ X := sum_nonneg fun e _ => by split_ifs <;> simp [hw0]
  rw [ncomp, Nat.card_eq_fintype_card]
  by_cases hN : Fintype.card G.ConnectedComponent ≤ 1
  · have h1 : ((Fintype.card G.ConnectedComponent : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hN
    have h2 : c * (((Fintype.card G.ConnectedComponent : ℕ) : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
    linarith
  push Not at hN
  have hA : ∀ C : G.ConnectedComponent, c ≤ ∑ e : Edge n,
      if (G.connectedComponentMk e.1.1 = C ↔ G.connectedComponentMk e.1.2 = C) then 0 else w e := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨C', hC'⟩ := Fintype.exists_ne_of_one_lt_card hN (G.connectedComponentMk v)
      induction C' using SimpleGraph.ConnectedComponent.ind with
      | h v' =>
        have := hcut (univ.filter fun x => G.connectedComponentMk x = G.connectedComponentMk v)
          ⟨v, by simp⟩ (fun hu => by
            have hv' : v' ∈ univ.filter fun x => G.connectedComponentMk x = G.connectedComponentMk v := by
              rw [hu]
              exact mem_univ v'
            exact hC' (mem_filter.mp hv').2)
        simpa only [mem_filter, mem_univ, true_and] using this
  have hsum : ∑ C : G.ConnectedComponent, ∑ e : Edge n,
      (if (G.connectedComponentMk e.1.1 = C ↔ G.connectedComponentMk e.1.2 = C) then 0 else w e) ≤ 2 * X := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun e _ => ?_
    by_cases he : G.connectedComponentMk e.1.1 = G.connectedComponentMk e.1.2
    · rw [ite_eq_left he, mul_zero]
      refine le_of_eq (sum_eq_zero fun C _ => ?_)
      rw [ite_eq_left (by rw [he])]
    · rw [ite_eq_right he]
      calc ∑ C, (if (G.connectedComponentMk e.1.1 = C ↔ G.connectedComponentMk e.1.2 = C) then 0 else w e)
          ≤ ∑ C, ((if G.connectedComponentMk e.1.1 = C then w e else 0) +
              (if G.connectedComponentMk e.1.2 = C then w e else 0)) := by
            refine sum_le_sum fun C _ => ?_
            split_ifs <;> first | linarith [hw0 e] | (exfalso; tauto)
        _ = 2 * w e := by
            rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
            ring
  have hlow : ∑ _C : G.ConnectedComponent, c ≤ ∑ C : G.ConnectedComponent, ∑ e : Edge n,
      (if (G.connectedComponentMk e.1.1 = C ↔ G.connectedComponentMk e.1.2 = C) then 0 else w e) :=
    sum_le_sum fun C _ => hA C
  rw [sum_const, card_univ, nsmul_eq_mul] at hlow
  nlinarith

/-! ## Pruning a connected set of edges -/

/-- If `Z ∪ F` is connected and `Z` is not, some edge of `F` joins two components of `Z`. -/
theorem exists_cross {Z F : Finset (Edge n)} (hZF : (edgeGraph (Z ∪ F)).Connected)
    (hZ : ¬(edgeGraph Z).Connected) :
    ∃ f ∈ F, (edgeGraph Z).connectedComponentMk f.1.1 ≠ (edgeGraph Z).connectedComponentMk f.1.2 := by
  by_contra hcon
  push Not at hcon
  apply hZ
  have hadj : ∀ u v, (edgeGraph (Z ∪ F)).Adj u v →
      (edgeGraph Z).connectedComponentMk u = (edgeGraph Z).connectedComponentMk v := by
    intro u v h
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edgeGraph_adj.mp h
    · rcases mem_union.mp he with he | he
      · exact SimpleGraph.ConnectedComponent.eq.mpr (adj_of_mem he).reachable
      · exact hcon e he
    · rcases mem_union.mp he with he | he
      · exact (SimpleGraph.ConnectedComponent.eq.mpr (adj_of_mem he).reachable).symm
      · exact (hcon e he).symm
  have hwalk : ∀ u v (p : (edgeGraph (Z ∪ F)).Walk u v),
      (edgeGraph Z).connectedComponentMk u = (edgeGraph Z).connectedComponentMk v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => SimpleGraph.ConnectedComponent.eq.mp (hwalk u v (hZF.preconnected u v).some),
    hZF.nonempty⟩

/-- Adding an edge between two components of `Z` lowers the number of components. -/
theorem ncomp_insert_lt {Z : Finset (Edge n)} {f : Edge n}
    (hf : (edgeGraph Z).connectedComponentMk f.1.1 ≠ (edgeGraph Z).connectedComponentMk f.1.2) :
    ncomp (insert f Z) < ncomp Z := by
  classical
  have hle : edgeGraph Z ≤ edgeGraph (insert f Z) := edgeGraph_mono (subset_insert f Z)
  let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  rw [ncomp, ncomp, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective φ ?_ ?_
  · intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨(edgeGraph Z).connectedComponentMk v, rfl⟩
  · intro hinj
    apply hf
    apply hinj
    simp only [φ, SimpleGraph.ConnectedComponent.map_mk]
    exact SimpleGraph.ConnectedComponent.eq.mpr (adj_of_mem (mem_insert_self f Z)).reachable

/-- Pruning: if `Z ∪ F` is connected, some `F'' ⊆ F` with `|F''| + 1 ≤ N(Z)` keeps `Z ∪ F''` connected. -/
theorem exists_subset_connected (F : Finset (Edge n)) :
    ∀ k (Z : Finset (Edge n)), ncomp Z ≤ k + 1 → (edgeGraph (Z ∪ F)).Connected →
      ∃ F'' ⊆ F, (edgeGraph (Z ∪ F'')).Connected ∧ F''.card + 1 ≤ ncomp Z := by
  intro k
  induction k with
  | zero =>
    intro Z hk hZF
    have h1 := one_le_ncomp Z hZF.nonempty
    refine ⟨∅, empty_subset _, ?_, by simpa using h1⟩
    by_contra h
    obtain ⟨f, -, hf⟩ := exists_cross hZF (by simpa using h)
    have := ncomp_insert_lt hf
    have := one_le_ncomp (insert f Z) hZF.nonempty
    omega
  | succ k ih =>
    intro Z hk hZF
    by_cases h : (edgeGraph Z).Connected
    · exact ⟨∅, empty_subset _, by simpa using h, by simpa using one_le_ncomp Z hZF.nonempty⟩
    obtain ⟨f, hfF, hf⟩ := exists_cross hZF h
    have hlt := ncomp_insert_lt hf
    have hU : insert f Z ∪ F = Z ∪ F := by rw [insert_union, insert_eq_of_mem (mem_union_right _ hfF)]
    obtain ⟨F', hF', hc, hcard⟩ := ih (insert f Z) (by omega) (hU ▸ hZF)
    refine ⟨insert f F', insert_subset hfF hF', ?_, ?_⟩
    · rw [union_insert, ← insert_union]
      exact hc
    · have := card_insert_le f F'
      omega

/-! ## Cheap connected sets -/

open Classical in
/-- For every length function `ℓ ≥ 0` some connected set `s` of edges has `c Σ_{e ∈ s} ℓ e ≤ 2 Σ_e w e ℓ e`. -/
theorem exists_connected_cost_le {w : Edge n → ℝ} {c : ℝ} (hn : 1 ≤ n) (hw : IsCutBoundE w c)
    (ℓ : Edge n → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) :
    ∃ s : Finset (Edge n), (edgeGraph s).Connected ∧ c * ∑ e ∈ s, ℓ e ≤ 2 * ∑ e, w e * ℓ e := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcut := cut_comp_le hw
  obtain ⟨hw0, -, hc0, -⟩ := hw
  induction hk : (univ.filter fun e => 0 < ℓ e).card using Nat.strong_induction_on generalizing ℓ with
  | _ k ih =>
  rcases (univ.filter fun e => 0 < ℓ e).eq_empty_or_nonempty with h | h
  · -- all lengths vanish: take every edge
    have h0 : ∀ e, ℓ e = 0 := fun e =>
      le_antisymm (not_lt.mp (filter_eq_empty_iff.mp h (mem_univ e))) (hℓ e)
    refine ⟨univ, ?_, by simp [h0]⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, hne⟩
    by_cases huv : u = v
    · subst huv
      exact SimpleGraph.Reachable.refl u
    · exact (edgeGraph_adj.mpr ⟨⟨(u, v), huv⟩, mem_univ _, Or.inl ⟨rfl, rfl⟩⟩).reachable
  obtain ⟨e0, he0, hmin⟩ := exists_min_image _ ℓ h
  have hτ : 0 < ℓ e0 := (mem_filter.mp he0).2
  let ℓ' : Edge n → ℝ := fun e => if 0 < ℓ e then ℓ e - ℓ e0 else 0
  let g : Edge n → ℝ := fun e => if 0 < ℓ e then 1 else 0
  have hdec : ∀ e, ℓ e = ℓ' e + ℓ e0 * g e := by
    intro e
    simp only [ℓ', g]
    split_ifs with he
    · ring
    · linarith [hℓ e, not_lt.mp he]
  have hℓ' : ∀ e, 0 ≤ ℓ' e := by
    intro e
    simp only [ℓ']
    split_ifs with he
    · linarith [hmin e (mem_filter.mpr ⟨mem_univ e, he⟩)]
    · exact le_rfl
  have hg0 : ∀ e, 0 ≤ g e := fun e => by simp only [g]; split_ifs <;> norm_num
  have hg1 : ∀ e, g e ≤ 1 := fun e => by simp only [g]; split_ifs <;> norm_num
  have hsub : (univ.filter fun e => 0 < ℓ' e) ⊂ univ.filter fun e => 0 < ℓ e := by
    rw [ssubset_iff_of_subset]
    · refine ⟨e0, he0, ?_⟩
      simp only [mem_filter, mem_univ, true_and, ℓ', ite_eq_left hτ, sub_self, lt_irrefl, not_false_eq_true]
    · intro e he
      simp only [mem_filter, mem_univ, true_and, ℓ'] at he ⊢
      split_ifs at he with h'
      · exact h'
      · exact absurd he (lt_irrefl 0)
  obtain ⟨F, hFc, hF⟩ := ih _ (hk ▸ card_lt_card hsub) ℓ' hℓ' rfl
  set Z := univ.filter fun e => ¬ 0 < ℓ e
  have hZF : (edgeGraph (Z ∪ F)).Connected := hFc.mono (edgeGraph_mono subset_union_right)
  obtain ⟨F'', hF''F, hc'', hcard⟩ := exists_subset_connected F (ncomp Z) Z (by omega) hZF
  refine ⟨Z ∪ F'', hc'', ?_⟩
  -- cost of `Z ∪ F''`
  have hZ0 : ∑ e ∈ Z, ℓ e = 0 := sum_eq_zero fun e he =>
    le_antisymm (not_lt.mp (mem_filter.mp he).2) (hℓ e)
  have hun : ∑ e ∈ Z ∪ F'', ℓ e ≤ ∑ e ∈ F'', ℓ e := by
    have := sum_union_inter (s₁ := Z) (s₂ := F'') (f := ℓ)
    have : 0 ≤ ∑ e ∈ Z ∩ F'', ℓ e := sum_nonneg fun e _ => hℓ e
    linarith
  have hF''sum : ∑ e ∈ F'', ℓ e = ∑ e ∈ F'', ℓ' e + ℓ e0 * ∑ e ∈ F'', g e := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => hdec e
  have hgcard : ∑ e ∈ F'', g e ≤ F''.card := by
    have := sum_le_card_nsmul F'' g 1 fun e _ => hg1 e
    simpa using this
  have hcardR : (F''.card : ℝ) + 1 ≤ ncomp Z := by exact_mod_cast hcard
  have hsubF : ∑ e ∈ F'', ℓ' e ≤ ∑ e ∈ F, ℓ' e := sum_le_sum_of_subset_of_nonneg hF''F fun e _ _ => hℓ' e
  have h1 : ∑ e ∈ Z ∪ F'', ℓ e ≤ ∑ e ∈ F, ℓ' e + ℓ e0 * ((ncomp Z : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left hgcard hτ.le
    nlinarith
  -- weight between the components of `Z`
  have h3 : c * ((ncomp Z : ℝ) - 1) ≤ 2 * ∑ e, w e * g e := by
    refine (hcut Z).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) zero_le_two)
    split_ifs with hs
    · exact mul_nonneg (hw0 e) (hg0 e)
    · have he : 0 < ℓ e := by
        by_contra hle
        exact hs (SimpleGraph.ConnectedComponent.eq.mpr
          (adj_of_mem (mem_filter.mpr ⟨mem_univ e, hle⟩)).reachable)
      simp [g, he]
  have h4 : ∑ e, w e * ℓ e = ∑ e, w e * ℓ' e + ℓ e0 * ∑ e, w e * g e := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [hdec e]; ring
  have p1 := mul_le_mul_of_nonneg_left h1 hc0
  have p3 := mul_le_mul_of_nonneg_left h3 hτ.le
  linarith

/-! ## The packing -/

/-- `edgeSwap` as an involutive permutation of the ordered edges. -/
def edgeSwapEquiv : Edge n ≃ Edge n := ⟨edgeSwap, edgeSwap, fun _ => rfl, fun _ => rfl⟩

theorem sum_mul_add_swap (y a : Edge n → ℝ) :
    ∑ e, y e * (a e + a (edgeSwap e)) = ∑ e, a e * (y e + y (edgeSwap e)) := by
  have h : ∑ e, y e * a (edgeSwap e) = ∑ e, y (edgeSwap e) * a e :=
    edgeSwapEquiv.sum_comp (fun e => y (edgeSwap e) * a e)
  simp only [mul_add, sum_add_distrib, h]
  congr 1 <;> exact sum_congr rfl fun e _ => mul_comm _ _

/-- **Fractional spanning-tree packing** (weighted Nash-Williams–Tutte with constant `2 / c`): a cut bound `c > 0`
gives a probability distribution on connected duplicate-free gate lists in which every edge, in either orientation,
has probability at most `(2 / c) (w e + w (edgeSwap e))`. -/
theorem treePackingE_of_cutBound {w : Edge n → ℝ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hw : IsCutBoundE w c) :
    TreePackingE w c := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = (univ.filter fun s : Finset (Edge n) => (edgeGraph s).Connected).toList := ⟨_, rfl⟩
  have hmemL : ∀ s, s ∈ L ↔ (edgeGraph s).Connected := fun s => by rw [hL]; simp
  let T : Fin L.length → Finset (Edge n) := fun i => L[i.1]'i.2
  have hT : ∀ i, (edgeGraph (T i)).Connected := fun i => (hmemL _).mp (List.getElem_mem i.2)
  have key : ∀ y : Edge n → ℝ, (∀ e, 0 ≤ y e) → ∃ i, ∑ e, y e *
      ((((T i).toList.count e + (T i).toList.count (edgeSwap e) : ℕ)) : ℝ) ≤
        ∑ e, y e * ((2 / c) * (w e + w (edgeSwap e))) := by
    intro y hy
    obtain ⟨s, hs, hcost⟩ := exists_connected_cost_le (by omega) hw (fun e => y e + y (edgeSwap e))
      (fun e => add_nonneg (hy e) (hy _))
    obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp ((hmemL s).mpr hs)
    refine ⟨⟨j, hj⟩, ?_⟩
    have hTs : T ⟨j, hj⟩ = s := hjs
    have hcnt : ∀ e, ((((T ⟨j, hj⟩).toList.count e : ℕ)) : ℝ) = if e ∈ s then 1 else 0 := by
      intro e
      rw [List.Nodup.count (nodup_toList _), hTs]
      simp
    calc ∑ e, y e * ((((T ⟨j, hj⟩).toList.count e + (T ⟨j, hj⟩).toList.count (edgeSwap e) : ℕ)) : ℝ)
        = ∑ e, y e * ((if e ∈ s then (1 : ℝ) else 0) + (if edgeSwap e ∈ s then (1 : ℝ) else 0)) := by
          refine sum_congr rfl fun e _ => ?_
          rw [Nat.cast_add, hcnt, hcnt]
      _ = ∑ e, (if e ∈ s then (1 : ℝ) else 0) * (y e + y (edgeSwap e)) :=
          sum_mul_add_swap y (fun e => if e ∈ s then (1 : ℝ) else 0)
      _ = ∑ e ∈ s, (y e + y (edgeSwap e)) := by simp [ite_mul]
      _ ≤ (2 / c) * ∑ e, w e * (y e + y (edgeSwap e)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith
      _ = ∑ e, y e * ((2 / c) * (w e + w (edgeSwap e))) := by
          rw [← sum_mul_add_swap y w, mul_sum]
          exact sum_congr rfl fun e _ => by ring
  obtain ⟨π, hπ0, hπ1, hπ⟩ := Rqc.exists_simplex_le_of_forall_exists _ _ key
  exact ⟨L.length, π, fun i => (T i).toList, hπ0, hπ1, fun i => ⟨hT i, nodup_toList _⟩, hπ⟩

end StrongKDesign
