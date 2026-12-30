import Designs.Weak.Relative.SecondMoments.Collision.Slices.Defs
import RqcLean.Graph.TreeRounding

/-!
# A random list of all vertices with few colour changes

`exists_listLaw`: let `D i` be connected sets of edges on a finite set `V`, with weights `w i` that add up to one. There
is a random list of all elements of `V` such that for every colouring the number of colour changes along the list has
exponential moments that are controlled by the weighted number of edges of `D i` with ends of different colours.

A spanning tree is listed such that every edge of the tree is used by at most two steps (`Rqc.exists_listing_cube`), so
that the number of colour changes is at most twice the number of edges of the tree with ends of different colours
(`exists_listing_of_tree`). The random tree is the one of `TreeRounding.exists_law_exp_le`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {V : Type}

/-! ## Colour changes along a path -/

/-- `1` if the two entries have different colours. -/
private def colourSep (col : V → Bool) (a b : V) : ℕ := if col a = col b then 0 else 1

/-- `colourSep` as a function of the unordered pair. -/
private def colourSepPair (col : V → Bool) (z : Sym2 V) : ℕ := if crosses col z = true then 1 else 0

private theorem colourSep_self (col : V → Bool) (a : V) : colourSep col a a = 0 := by
  unfold colourSep
  exact ite_eq_left rfl

private theorem colourSep_triangle (col : V → Bool) (a b c : V) :
    colourSep col a c ≤ colourSep col a b + colourSep col b c := by
  unfold colourSep
  generalize col a = x
  generalize col b = y
  generalize col c = z
  revert x y z
  decide

private theorem colourSepPair_mk (col : V → Bool) (a b : V) : colourSepPair col s(a, b) = colourSep col a b := by
  unfold colourSepPair colourSep
  rw [crosses_mk]
  generalize col a = x
  generalize col b = y
  revert x y
  decide

/-- `colourChanges` as a sum over the positions of the list. -/
private theorem colourChanges_eq_sum (col : V → Bool) : ∀ L : List V, colourChanges L col =
    ∑ j ∈ range (L.length - 1), if h : j + 1 < L.length then colourSep col (L[j]'(by omega)) L[j + 1] else 0
  | [] => by
    show 0 = _
    simp
  | [_] => by
    show 0 = _
    simp
  | a :: b :: L => by
    have ih := colourChanges_eq_sum col (b :: L)
    have hlen : (a :: b :: L).length - 1 = ((b :: L).length - 1) + 1 := by
      show L.length + 1 + 1 - 1 = L.length + 1 - 1 + 1
      omega
    have hc : colourChanges (a :: b :: L) col = colourSep col a b + colourChanges (b :: L) col := rfl
    rw [hc, ih, hlen, sum_range_succ' _ ((b :: L).length - 1), add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_
    · by_cases h : j + 1 < (b :: L).length
      · have h' : j + 1 + 1 < (a :: b :: L).length := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [dite_eq_left h, dite_eq_left h']
        rfl
      · have h' : ¬ j + 1 + 1 < (a :: b :: L).length := by
          simp only [List.length_cons] at h ⊢
          omega
        rw [dite_eq_right h, dite_eq_right h']
    · have h' : 0 + 1 < (a :: b :: L).length := by
        simp only [List.length_cons]
        omega
      rw [dite_eq_left h']
      rfl

/-- If the ends of a path have different colours, so have the ends of one of its steps. -/
private theorem colourSep_le_sum_listEdges (col : V → Bool) : ∀ (l : List V) (a b : V), l.head? = some a →
    l.getLast? = some b → colourSep col a b ≤ ((Rqc.listEdges l).map (colourSepPair col)).sum
  | [], _, _, ha, _ => by simp at ha
  | [c], a, b, ha, hb => by
    have h1 : c = a := by simpa using ha
    have h2 : c = b := by simpa using hb
    subst h1
    subst h2
    rw [colourSep_self]
    exact Nat.zero_le _
  | c :: d :: l, a, b, ha, hb => by
    have h1 : c = a := by simpa using ha
    subst h1
    have hb' : (d :: l).getLast? = some b := by
      rw [List.getLast?_cons_cons] at hb
      exact hb
    have ih := colourSep_le_sum_listEdges col (d :: l) d b rfl hb'
    rw [Rqc.listEdges_cons_cons, List.map_cons, List.sum_cons, colourSepPair_mk]
    exact (colourSep_triangle col c d b).trans (Nat.add_le_add_left ih _)

/-- A sum over a list as a sum over all values with multiplicity. -/
theorem sum_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ z, l.count z * f z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ∀ z, (a :: l).count z * f z = l.count z * f z + if a = z then f z else 0 := by
      intro z
      rw [List.count_cons]
      by_cases hz : a = z
      · subst hz
        simp [add_mul]
      · have hz' : (a == z) = false := by simpa using hz
        simp [hz, hz']
    rw [List.map_cons, List.sum_cons, ih]
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    exact add_comm _ _

/-! ## The lists -/

variable [Fintype V] [DecidableEq V]

/-- **The list of a tree**, or of any connected set of edges. -/
theorem exists_listing_of_tree {T : Finset (Sym2 V)} (hT : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Connected) :
    ∃ L : List V, L.Nodup ∧ (∀ x, x ∈ L) ∧
      ∀ col : V → Bool, colourChanges L col ≤ 2 * (T.filter fun e => crosses col e = true).card := by
  obtain ⟨L, π, hnd, hmem, hπ, hcount⟩ := Rqc.exists_listing_cube hT
  refine ⟨L, hnd, hmem, fun col => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset (Sym2 V), P = T.filter fun e => crosses col e = true := ⟨_, rfl⟩
  rw [← hP]
  -- an edge of a path whose ends have different colours is in `P`
  have hedge : ∀ j ∈ range (L.length - 1), ∀ z : Sym2 V,
      (Rqc.listEdges (π j)).count z * colourSepPair col z ≤ if z ∈ P then (Rqc.listEdges (π j)).count z else 0 := by
    intro j hj z
    have hj' : j + 1 < L.length := by
      have := mem_range.1 hj
      omega
    obtain ⟨-, -, -, -, -, hchain⟩ := hπ j hj'
    by_cases hz : z ∈ Rqc.listEdges (π j)
    · by_cases hc : crosses col z = true
      · obtain ⟨a, b, hab, hzab⟩ := Rqc.exists_rel_of_mem_listEdges hchain hz
        have hzT : z ∈ T := by
          rw [hzab]
          exact mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 hab).1
        have hzP : z ∈ P := by
          rw [hP]
          exact mem_filter.2 ⟨hzT, hc⟩
        have h1 : colourSepPair col z = 1 := ite_eq_left hc
        rw [h1, mul_one, ite_eq_left hzP]
      · have h0 : colourSepPair col z = 0 := ite_eq_right hc
        rw [h0, mul_zero]
        exact Nat.zero_le _
    · rw [List.count_eq_zero_of_not_mem hz, zero_mul]
      exact Nat.zero_le _
  have hstep : ∀ j ∈ range (L.length - 1),
      (if h : j + 1 < L.length then colourSep col (L[j]'(by omega)) L[j + 1] else 0) ≤
        ∑ z ∈ P, (Rqc.listEdges (π j)).count z := by
    intro j hj
    have hj' : j + 1 < L.length := by
      have := mem_range.1 hj
      omega
    obtain ⟨hh, hl, -⟩ := hπ j hj'
    rw [dite_eq_left hj']
    calc colourSep col (L[j]'(by omega)) L[j + 1]
        ≤ ((Rqc.listEdges (π j)).map (colourSepPair col)).sum := colourSep_le_sum_listEdges col (π j) _ _ hh hl
      _ = ∑ z, (Rqc.listEdges (π j)).count z * colourSepPair col z := sum_map_eq_sum_count _ _
      _ ≤ ∑ z, if z ∈ P then (Rqc.listEdges (π j)).count z else 0 := sum_le_sum fun z _ => hedge j hj z
      _ = ∑ z ∈ P, (Rqc.listEdges (π j)).count z := by rw [sum_ite_mem, univ_inter]
  calc colourChanges L col
      = ∑ j ∈ range (L.length - 1), if h : j + 1 < L.length then colourSep col (L[j]'(by omega)) L[j + 1] else 0 :=
        colourChanges_eq_sum col L
    _ ≤ ∑ j ∈ range (L.length - 1), ∑ z ∈ P, (Rqc.listEdges (π j)).count z := sum_le_sum hstep
    _ = ∑ z ∈ P, ∑ j ∈ range (L.length - 1), (Rqc.listEdges (π j)).count z := sum_comm
    _ ≤ ∑ _z ∈ P, 2 := sum_le_sum fun z _ => hcount z
    _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **A random list of all vertices.** -/
theorem exists_listLaw {ι : Type} [Fintype ι] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {D : ι → Finset (Sym2 V)} (hD : ∀ i, (SimpleGraph.fromEdgeSet (D i : Set (Sym2 V))).Connected) :
    ∃ ℒ : ListLaw V, (∀ l, (ℒ.list l).Nodup ∧ ∀ x, x ∈ ℒ.list l) ∧ ∀ (col : V → Bool) (R : ℝ), 1 ≤ R →
      ℒ.mean (fun L => R ^ colourChanges L col) ≤
        Real.exp ((R ^ 2 - 1) * ∑ i, w i * (((D i).filter fun e => crosses col e = true).card : ℝ)) := by
  obtain ⟨𝒯, h𝒯⟩ := Rqc.TreeRounding.exists_law_exp_le hw0 hw1 hD
  -- a list for every set of edges; it matters only for the spanning trees
  have hex : ∀ T : Finset (Sym2 V), ∃ L : List V, L.Nodup ∧ (∀ x, x ∈ L) ∧ (𝒯.p T ≠ 0 → ∀ col : V → Bool,
      colourChanges L col ≤ 2 * (T.filter fun e => crosses col e = true).card) := by
    intro T
    by_cases hT : 𝒯.p T = 0
    · exact ⟨(univ : Finset V).toList, Finset.nodup_toList _, fun x => Finset.mem_toList.2 (mem_univ x),
        fun h => absurd hT h⟩
    · obtain ⟨L, h1, h2, h3⟩ := exists_listing_of_tree (𝒯.isSpanTree T hT).1
      exact ⟨L, h1, h2, fun _ => h3⟩
  choose L hnd hmem hL using hex
  refine ⟨{ Λ := Finset (Sym2 V), fin := inferInstance, p := 𝒯.p, list := L, nonneg := 𝒯.nonneg,
            sum_eq_one := 𝒯.sum_eq_one }, fun T => ⟨hnd T, hmem T⟩, fun col R hR => ?_⟩
  have key := h𝒯 (univ.filter fun e => crosses col e = true) (R ^ 2) (one_le_pow₀ hR)
  have hinter : ∀ E : Finset (Sym2 V),
      E ∩ (univ.filter fun e => crosses col e = true) = E.filter fun e => crosses col e = true := by
    intro E
    ext e
    simp only [mem_inter, mem_filter, mem_univ, true_and]
  simp only [hinter] at key
  show ∑ T : Finset (Sym2 V), 𝒯.p T * R ^ colourChanges (L T) col ≤ _
  refine le_trans (sum_le_sum fun T _ => ?_) key
  by_cases hT : 𝒯.p T = 0
  · rw [hT, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (𝒯.nonneg T)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hR (hL T hT col)

end BlockEquilibration.Collision

end
