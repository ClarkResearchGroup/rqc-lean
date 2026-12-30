import Designs.Weak.Relative.HigherMoments.Steps.Corollaries
import Designs.Weak.Relative.HigherMoments.Steps.Proof

/-!
# Fixed circuits in terms of the boundaries of small sets: `C ((k + log n) / h + log (1/ε))` windows

## Main results

* `hasBoundary_of_coversG`: a gate list that contains every edge of a graph with degrees at most `Δ`, in which at least
  `η cutCap k A` edges lead out of every `A`, has boundary at least `η / Δ`.
* **`relWindowsBoundary : RelWindowsBoundary`** (`Results/Weak/Relative/HigherMomentsBoundary.lean`), a special case of
  `RelIndependentSteps`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Windows that contain every edge of a graph -/

theorem ends_of_edgeSym_eq {e f : Edge n} (h : edgeSym f = edgeSym e) :
    (f.1.1 = e.1.1 ∧ f.1.2 = e.1.2) ∨ (f.1.1 = e.1.2 ∧ f.1.2 = e.1.1) := by
  simpa only [edgeSym, Sym2.eq_iff] using h

/-- At most `G.degree v` edges of `G` have an end at `v`. -/
theorem card_incident_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((reEdges G).filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun e => if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    have hadj := (Finset.mem_filter.1 he).2.2
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    dsimp only
    split_ifs with h
    · exact h ▸ hadj
    · exact (hv.resolve_left h) ▸ hadj.symm
  · intro e he e' he' hee
    obtain ⟨he, hv⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    obtain ⟨he', hv'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he')
    have hlt := (Finset.mem_filter.1 he).2.1
    have hlt' := (Finset.mem_filter.1 he').2.1
    dsimp only at hee
    refine Subtype.ext (Prod.ext ?_ ?_)
    all_goals
      split_ifs at hee with h h'
      all_goals omega

/-- `cutEdges G A` is at most the number of edges of `G` with exactly one end in `A`. -/
theorem cutEdges_le_card_filter (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    cutEdges G A ≤ ((reEdges G).filter (IsConflict A)).card := by
  refine Finset.card_le_card_of_surjOn (fun e : Edge n => if e.1.1 ∈ A then (e.1.1, e.1.2) else (e.1.2, e.1.1)) ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨h, hadj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hxy)
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 h
  have hy := Finset.mem_compl.1 hy
  dsimp only at hx hy hadj
  rcases lt_or_gt_of_ne hadj.ne with h | h
  · exact ⟨⟨(x, y), hadj.ne⟩, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj⟩, Or.inl ⟨hx, hy⟩⟩), ite_eq_left hx⟩
  · exact ⟨⟨(y, x), hadj.ne'⟩, Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hadj.symm⟩, Or.inr ⟨hy, hx⟩⟩), ite_eq_right hy⟩

/-- A gate list that contains every edge of a graph with degrees at most `Δ`, in which at least `η · cutCap k A` edges
lead out of every nonempty proper set `A`, has boundary at least `η / Δ`: one gate for every edge gets the weight
`1 / Δ`. -/
theorem hasBoundary_of_coversG {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {k Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) {η : ℝ}
    (hG : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → η * cutCap k A ≤ cutEdges G A) {W : List (Edge n)}
    (hW : CoversG G W) : HasBoundary k (η / Δ) W := by
  classical
  intro A hA hA'
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hex : ∀ e : reEdges G, ∃ i : Fin W.length, edgeSym (W.get i) = edgeSym e.1 := fun e => by
    obtain ⟨f, hf, hfe⟩ := hW _ _ (Finset.mem_filter.1 e.2).2.2
    obtain ⟨i, rfl⟩ := List.get_of_mem hf
    exact ⟨i, hfe⟩
  choose f hf using hex
  have hsum : ∀ (p : Edge n → Prop) {_ : DecidablePred p}, (∀ e e', edgeSym e = edgeSym e' → (p e ↔ p e')) →
      ∑ i with p (W.get i), (∑ e : reEdges G, if f e = i then 1 / (Δ : ℝ) else 0) =
        ((reEdges G).filter p).card * (1 / (Δ : ℝ)) := fun p _ hp => by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
      ← Finset.sum_coe_sort (reEdges G)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp _ _ (hf e)]
  refine ⟨fun i => ∑ e : reEdges G, if f e = i then 1 / (Δ : ℝ) else 0,
    fun i => Finset.sum_nonneg fun e _ => ?_, fun v => ?_, ?_⟩
  · split_ifs
    exacts [(one_div_pos.2 hΔ0).le, le_rfl]
  · refine (hsum (fun e => e.1.1 = v ∨ e.1.2 = v) fun e e' h => ?_).trans_le ?_
    · rcases ends_of_edgeSym_eq h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exact or_comm
    rw [mul_one_div, div_le_one hΔ0]
    exact_mod_cast (card_incident_le G v).trans (hdeg v)
  · rw [hsum (IsConflict A) fun e e' h => by
      rcases ends_of_edgeSym_eq h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [IsConflict, a, b]
      tauto]
    rw [mul_one_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((hG A hA hA').trans (by exact_mod_cast cutEdges_le_card_filter G A)) hΔ0.le

/-! ## The design -/

/-- **Fixed circuits, in terms of the gates across the boundaries of small sets**: the proof of `RelWindowsBoundary`.
-/
theorem relWindowsBoundary : RelWindowsBoundary := relWindowsBoundary_of_steps relIndependentSteps

end StrongKDesign

end
