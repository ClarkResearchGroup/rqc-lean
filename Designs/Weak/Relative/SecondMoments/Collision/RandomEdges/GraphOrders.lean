import Designs.Graphs.GraphPacking
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step
import Designs.Weak.Relative.SecondMoments.Collision.Slices.RandomListing

/-!
# A random order of the sites of a graph with large cuts

`exists_graph_orders`: a connected graph whose cuts all have at least `c` edges has a random order of its sites along
which the number of cuts of any set `A` has the exponential moments
`E exp (h cuts) ≤ exp (2 (exp (2h) - 1) |∂A| / c)`. A single order can have `2 |∂A|` cuts, whatever `c` is.

The graph has spanning trees `T i` with weights `π i` such that every edge has total weight at most `1/σ`,
`σ = max 1 (c/2) ≥ c/2` (`graphPacking_rcSigma`). The random order is the one of `exists_listLaw` for these trees. The
trees have in total weight at most `|∂A| / σ ≤ 2 |∂A| / c` across the boundary of `A`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign

variable {n : ℕ}

/-- The unordered pairs of the edges of a window are a connected set of edges. -/
theorem connected_edgeSym_window {W : List (Edge n)} (hW : StrongDesign.IsWindow W) :
    (SimpleGraph.fromEdgeSet ((W.map edgeSym).toFinset : Set (Sym2 (Fin n)))).Connected := by
  have hset : ((W.map edgeSym).toFinset : Set (Sym2 (Fin n))) = {z | ∃ e ∈ W, z = edgeSym e} := by
    ext z
    rw [mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
    · rintro ⟨e, he, h⟩
      exact ⟨e, he, h.symm⟩
  rw [hset]
  exact hW

/-- The weight of the trees of a packing across the boundary of `A`. -/
theorem sum_crosses_packing_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    {π : Fin m → ℝ} {T : Fin m → List (Edge n)} (hπ : ∀ i, 0 ≤ π i) (hT : ∀ i, ∀ e ∈ T i, G.Adj e.1.1 e.1.2)
    (hcap : ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤ 1 / σ)
    (A : Finset (Fin n)) :
    ∑ i, π i * ((((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true).card : ℝ) ≤
      (SetChain.bd G A).card / σ := by
  -- the boundary edges, directed out of `A`
  obtain ⟨B, hB⟩ : ∃ B : Finset (Edge n), ∀ e, e ∈ B ↔ e.1 ∈ SetChain.bd G A :=
    ⟨univ.filter fun e => e.1 ∈ SetChain.bd G A, fun e => by simp only [mem_filter, mem_univ, true_and]⟩
  have hBcard : B.card ≤ (SetChain.bd G A).card := by
    refine card_le_card_of_injOn (fun e : Edge n => e.1) ?_ (fun a _ b _ h => Subtype.ext h)
    intro e he
    exact (hB e).1 he
  have hi : ∀ i, (((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true).card ≤
      ∑ e ∈ B, ((T i).count e + (T i).count (edgeSwap e)) := by
    intro i
    have hsub : (((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true) ⊆
        (B.filter fun e => 1 ≤ (T i).count e + (T i).count (edgeSwap e)).image edgeSym := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz1)
      have hadj := hT i e he
      have hcount : 0 < (T i).count e := List.count_pos_iff.2 he
      have hz3 : (decide (e.1.1 ∈ A) != decide (e.1.2 ∈ A)) = true := hz2
      by_cases h1 : e.1.1 ∈ A
      · have h2 : e.1.2 ∉ A := by
          intro h2
          simp [h1, h2] at hz3
        have hc : 1 ≤ (T i).count e + (T i).count (edgeSwap e) := by omega
        exact mem_image.2 ⟨e, mem_filter.2 ⟨(hB e).2 (SetChain.mem_bd.2 ⟨h1, h2, hadj⟩), hc⟩, rfl⟩
      · have h2 : e.1.2 ∈ A := by
          by_contra h2
          simp [h1, h2] at hz3
        have hc : 1 ≤ (T i).count (edgeSwap e) + (T i).count (edgeSwap (edgeSwap e)) := by
          have h3 : edgeSwap (edgeSwap e) = e := rfl
          rw [h3]
          omega
        have hs : edgeSym (edgeSwap e) = edgeSym e := by
          show s(e.1.2, e.1.1) = s(e.1.1, e.1.2)
          exact Sym2.eq_swap
        have hmem : edgeSwap e ∈ B := (hB (edgeSwap e)).2 (SetChain.mem_bd.2 ⟨h2, h1, hadj.symm⟩)
        exact mem_image.2 ⟨edgeSwap e, mem_filter.2 ⟨hmem, hc⟩, hs⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_filter]
    refine sum_le_sum fun e _ => ?_
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  have hi' : ∀ i, ((((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true).card : ℝ) ≤
      ∑ e ∈ B, (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) := by
    intro i
    have h : ((((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true).card : ℝ) ≤
        ((∑ e ∈ B, ((T i).count e + (T i).count (edgeSwap e)) : ℕ) : ℝ) := Nat.cast_le.2 (hi i)
    rw [Nat.cast_sum] at h
    exact h
  calc ∑ i, π i * ((((T i).map edgeSym).toFinset.filter fun e => crosses (fun j => decide (j ∈ A)) e = true).card : ℝ)
      ≤ ∑ i, π i * ∑ e ∈ B, (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi' i) (hπ i)
    _ = ∑ e ∈ B, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) :=
        (sum_congr rfl fun i _ => mul_sum _ _ _).trans sum_comm
    _ ≤ ∑ _e ∈ B, 1 / σ := sum_le_sum fun e _ => hcap e
    _ = (B.card : ℝ) / σ := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((SetChain.bd G A).card : ℝ) / σ := div_le_div_of_nonneg_right (Nat.cast_le.2 hBcard) hσ.le

/-- **The random order.** -/
theorem exists_graph_orders (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : G.IsEdgeConnected c) :
    ∃ ℒ : ListLaw (Fin n), (∀ l, IsOrder (ℒ.list l)) ∧ ∀ (A : Finset (Fin n)) (h : ℝ), 0 ≤ h →
      ℒ.mean (fun F => Real.exp (h * (cuts F A : ℝ))) ≤
        Real.exp ((Real.exp (2 * h) - 1) * (2 * ((SetChain.bd G A).card : ℝ) / c)) := by
  obtain ⟨m, π, T, hπ0, hπ1, hT, hadj, hcap⟩ := graphPacking_rcSigma hn hG hc
  obtain ⟨ℒ, hℒ, hmean⟩ := exists_listLaw hπ0 hπ1 (D := fun i => ((T i).map edgeSym).toFinset)
    fun i => connected_edgeSym_window (hT i).1
  refine ⟨ℒ, hℒ, fun A h hh => ?_⟩
  have h0 : ℒ.mean (fun F => Real.exp (h * (cuts F A : ℝ))) =
      ℒ.mean (fun F => Real.exp h ^ colourChanges F fun j => decide (j ∈ A)) := by
    refine congrArg ℒ.mean (funext fun F => ?_)
    rw [cuts_eq_colourChanges A F, ← Real.exp_nat_mul]
    exact congrArg Real.exp (mul_comm _ _)
  have h1 := hmean (fun j => decide (j ∈ A)) (Real.exp h) (Real.one_le_exp hh)
  have h2 := sum_crosses_packing_le (rcSigma_pos c) hπ0 hadj hcap A
  have h3 : Real.exp h ^ 2 = Real.exp (2 * h) := by
    rw [two_mul, Real.exp_add, sq]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have h4 : ((SetChain.bd G A).card : ℝ) / rcSigma c ≤ 2 * ((SetChain.bd G A).card : ℝ) / c := by
    have h5 : (c : ℝ) / 2 ≤ rcSigma c := le_max_right _ _
    have h6 : (0 : ℝ) ≤ 2 * ((SetChain.bd G A).card : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ (rcSigma_pos c) hc0]
    calc ((SetChain.bd G A).card : ℝ) * c = 2 * ((SetChain.bd G A).card : ℝ) * ((c : ℝ) / 2) := by ring
      _ ≤ 2 * ((SetChain.bd G A).card : ℝ) * rcSigma c := mul_le_mul_of_nonneg_left h5 h6
  have h7 : 0 ≤ Real.exp (2 * h) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg zero_le_two hh))
  rw [h3] at h1
  rw [h0]
  exact h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h2.trans h4) h7))

end BlockEquilibration.Collision

end
