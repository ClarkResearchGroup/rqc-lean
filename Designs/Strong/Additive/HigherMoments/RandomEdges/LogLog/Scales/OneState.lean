import Designs.Graphs.TreePacking
import Designs.KCopies.Step6DefectShrinks.Scaled
import Designs.Graphs.CutClasses

/-!
# Weights on the edges of a graph: cuts and boundaries of connected blocks

## Main results

* `isCutBoundE_normalised`: an edge weight whose cuts all have weight at least `κ`, normalised to a weight on ordered
  pairs of sum `1`, satisfies the condition of the fractional spanning-tree packing.
* `le_sum_bd_weight`: every cut has weight at least `κ` for the edge weight `1 + κ 1_F`, if `F` meets the boundary of
  every nonempty proper union of classes at cut level `κ`.
* `sum_adj_edgeSym`: a sum over ordered pairs of adjacent sites as a sum over edges.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ}

/-- A sum over ordered adjacent pairs counts every edge twice. -/
theorem sum_adj_edgeSym (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Sym2 (Fin n) → ℝ) :
    ∑ e : Edge n, (if G.Adj e.1.1 e.1.2 then f (edgeSym e) else 0) = 2 * ∑ z ∈ G.edgeFinset, f z := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := edgeSym)
    (fun e he => by simpa [edgeSym] using he), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
  congr 1
  induction z using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by simpa using hz
    have hset : ((univ.filter fun e : Edge n => G.Adj e.1.1 e.1.2).filter fun e => edgeSym e = s(u, v)) =
        {⟨(u, v), hadj.ne⟩, ⟨(v, u), hadj.ne'⟩} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [mem_filter, mem_univ, true_and, edgeSym, Sym2.eq_iff, mem_insert, mem_singleton,
        Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    rw [hset, card_pair (fun h => hadj.ne (congrArg (fun e : Edge n => e.1.1) h))]
    norm_num

/-- Lists of positive probability use only pairs of positive weight. -/
theorem weight_ne_zero_of_mem {m : ℕ} {π : Fin m → ℝ} {T : Fin m → List (Edge n)} {w : Edge n → ℝ} {c : ℝ}
    (hπ : ∀ i, 0 ≤ π i)
    (hT : ∀ e : Edge n, ∑ i, π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) ≤
      (2 / c) * (w e + w (edgeSwap e))) {i : Fin m} (hi : 0 < π i) {e : Edge n} (he : e ∈ T i) :
    w e + w (edgeSwap e) ≠ 0 := by
  intro h0
  have h := hT e
  rw [h0, mul_zero] at h
  have hle := (single_le_sum (f := fun i => π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ))
    (fun j _ => mul_nonneg (hπ j) (Nat.cast_nonneg _)) (mem_univ i)).trans h
  have hpos : 0 < π i * (((T i).count e + (T i).count (edgeSwap e) : ℕ) : ℝ) :=
    mul_pos hi (by exact_mod_cast Nat.add_pos_left (List.count_pos_iff.2 he) _)
  exact absurd hle (not_le.2 hpos)

/-- Every cut has weight at least `κ` for the edge weight `1 + κ 1_F`. -/
theorem le_sum_bd_weight {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {κ : ℕ} {F : Finset (Sym2 (Fin n))}
    (hlink : ∀ W : Finset (Fin n), W.Nonempty → W ≠ univ → (∀ x ∈ W, cls G κ x ⊆ W) →
      ∃ p ∈ bd G W, s(p.1, p.2) ∈ F) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ univ) :
    (κ : ℝ) ≤ ∑ p ∈ bd G A, (1 + κ * if s(p.1, p.2) ∈ F then (1 : ℝ) else 0) := by
  have hnn : ∀ p : Fin n × Fin n, (0 : ℝ) ≤ κ * if s(p.1, p.2) ∈ F then (1 : ℝ) else 0 := fun p => by
    split_ifs <;> simp
  by_cases h : ∀ x ∈ A, cls G κ x ⊆ A
  · obtain ⟨p, hp, hpF⟩ := hlink A hA hA' h
    refine le_trans ?_ (single_le_sum (fun p _ => add_nonneg zero_le_one (hnn p)) hp)
    simp only [hpF, ite_true]
    linarith
  · push Not at h
    obtain ⟨x, hx, hxA⟩ := h
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hxA
    have hκ : (κ : ℝ) ≤ (bd G A).card := by exact_mod_cast mem_cls.1 hy A hx hyA
    refine hκ.trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => hnn p)

/-- An edge weight whose cuts all have weight at least `κ`, normalised to a weight on ordered pairs of sum `1`. -/
theorem isCutBoundE_normalised {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {f : Sym2 (Fin n) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hW : 0 < ∑ z ∈ G.edgeFinset, f z) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → κ ≤ ∑ p ∈ bd G A, f s(p.1, p.2)) :
    IsCutBoundE (fun e : Edge n => if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * ∑ z ∈ G.edgeFinset, f z) else 0)
      (κ / ∑ z ∈ G.edgeFinset, f z) := by
  set W := ∑ z ∈ G.edgeFinset, f z with hWdef
  refine ⟨fun e => ?_, ?_, div_nonneg hκ hW.le, fun A hA hA' => ?_⟩
  · dsimp only
    split_ifs
    · exact div_nonneg (hf _) (by linarith)
    · exact le_rfl
  · rw [sum_adj_edgeSym G fun z => f z / (2 * W), ← sum_div, ← hWdef]
    field_simp
  · have hpt : ∀ e : Edge n, (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then (0 : ℝ) else
        if G.Adj e.1.1 e.1.2 then f (edgeSym e) / (2 * W) else 0) =
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          (fun p : Fin n × Fin n => f s(p.1, p.2) / (2 * W)) e.1 else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          (fun p : Fin n × Fin n => f s(p.1, p.2) / (2 * W)) (e.1.2, e.1.1) else 0) := by
      intro e
      have hs : s(e.1.2, e.1.1) = s(e.1.1, e.1.2) := Sym2.eq_swap
      by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> by_cases h3 : G.Adj e.1.1 e.1.2 <;>
        simp [edgeSym, h1, h2, h3, hs]
    rw [sum_congr rfl fun e _ => hpt e, sum_add_distrib,
      sum_edge_cross G A (fun p => f s(p.1, p.2) / (2 * W)),
      sum_edge_cross' G A (fun p => f s(p.1, p.2) / (2 * W)), ← sum_div]
    have h := div_le_div_of_nonneg_right (hcut A hA hA') hW.le
    refine h.trans (le_of_eq ?_)
    field_simp
    ring

end StrongKDesign.ScaleChain

end
