import Designs.KCopies.HilbertSchmidt.WindowGap
import Designs.KCopies.Step2GatesToRegion.PathBlock
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# Relative-error `k`-designs: the path gap for two blocks

Let `A` and `B` be disjoint sets of sites, joined by a gate `e` with one end in each. On matrices that are fixed by the
Haar twirls of `A` and of `B` and killed by the twirl of `A ∪ B`, the twirl of the single gate `e` contracts the
squared Hilbert-Schmidt norm by the factor `1 - Δ`, for every lower bound `Δ` on the path gap.

* `pathPair_exists_order`: the sites of `A ∪ B` can be ordered as a path in which `e` is the only edge between `A`
  and `B`.
* `pairGapAt_of_pathGapGe`: the contraction by `1 - Δ`, for blocks of any sizes.

**Proof idea.** Order the sites as `A` without the end of `e`, then the two ends of `e`, then the rest of `B`. The path
gap bounds `Δ` times the squared norm by the sum of the losses of the path edges. An edge inside `A` or inside `B`
loses nothing, because the matrix is fixed by the twirl of that block, so only the loss of `e` remains.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The sites of `A ∪ B` can be ordered as a path in which `e` is one of the edges and every other edge has both ends in
`A` or both ends in `B`. -/
theorem pathPair_exists_order {n : ℕ} {A B : Finset (Fin n)} {e : Edge n} (hAB : Disjoint A B)
    (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    ∃ (b : ℕ) (s : Fin b ↪ Fin n) (a : Fin (b - 1)), 2 ≤ b ∧ (∀ x, x ∈ A ∪ B ↔ ∃ j, s j = x) ∧
      blockEdge s a = e ∧ ∀ i, i ≠ a →
        ((blockEdge s i).1.1 ∈ A ∧ (blockEdge s i).1.2 ∈ A) ∨
          ((blockEdge s i).1.1 ∈ B ∧ (blockEdge s i).1.2 ∈ B) := by
  set LA := (A.erase e.1.1).toList with hLA
  set LB := (B.erase e.1.2).toList with hLB
  have mA : ∀ x, x ∈ LA ↔ x ≠ e.1.1 ∧ x ∈ A := fun x => by simp [hLA]
  have mB : ∀ x, x ∈ LB ↔ x ≠ e.1.2 ∧ x ∈ B := fun x => by simp [hLB]
  have hd : ∀ x, x ∈ A → x ∈ B → False := fun x hx hy => Finset.disjoint_left.1 hAB hx hy
  set P := LA ++ [e.1.1] with hP
  set Q := e.1.2 :: LB with hQ
  have hPA : ∀ x, x ∈ P ↔ x ∈ A := fun x => by
    rw [hP, List.mem_append, mA, List.mem_singleton]
    by_cases hx : x = e.1.1
    · simp [hx, h₁]
    · simp [hx]
  have hQB : ∀ x, x ∈ Q ↔ x ∈ B := fun x => by
    rw [hQ, List.mem_cons, mB]
    by_cases hx : x = e.1.2
    · simp [hx, h₂]
    · simp [hx]
  have hPn : P.Nodup := by
    rw [hP, List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    exact ((mA x).1 hx).1 (hxy.trans (List.mem_singleton.1 hy))
  have hQn : Q.Nodup := List.nodup_cons.2 ⟨fun h => ((mB _).1 h).1 rfl, Finset.nodup_toList _⟩
  have hn : (P ++ Q).Nodup := List.nodup_append.2 ⟨hPn, hQn, fun x hx y hy hxy =>
    hd x ((hPA x).1 hx) (hxy ▸ (hQB y).1 hy)⟩
  have hPl : P.length = LA.length + 1 := by simp [hP]
  have hQl : Q.length = LB.length + 1 := by simp [hQ]
  have hl : (P ++ Q).length = LA.length + 1 + (LB.length + 1) := by rw [List.length_append, hPl, hQl]
  have gA : ∀ (j : ℕ) (hj : j < (P ++ Q).length), j ≤ LA.length → (P ++ Q)[j] ∈ A := fun j hj hja => by
    rw [List.getElem_append_left (by omega)]
    exact (hPA _).1 (List.getElem_mem _)
  have gB : ∀ (j : ℕ) (hj : j < (P ++ Q).length), LA.length < j → (P ++ Q)[j] ∈ B := fun j hj hja => by
    rw [List.getElem_append_right (by omega)]
    exact (hQB _).1 (List.getElem_mem _)
  refine ⟨(P ++ Q).length, ⟨(P ++ Q).get, List.nodup_iff_injective_get.1 hn⟩, ⟨LA.length, by omega⟩, by omega,
    fun x => ?_, ?_, fun i hi => ?_⟩
  · rw [Finset.mem_union, ← hPA, ← hQB, ← List.mem_append, List.mem_iff_get]
    rfl
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (P ++ Q)[LA.length]'(by omega) = e.1.1
      simp [hP]
    · change (P ++ Q)[LA.length + 1]'(by omega) = e.1.2
      simp [hP, hQ]
  · have hi' : (i : ℕ) ≠ LA.length := fun h => hi (Fin.ext h)
    have hib := i.2
    rcases lt_or_gt_of_ne hi' with h | h
    · exact Or.inl ⟨gA i (by omega) h.le, gA (i + 1) (by omega) h⟩
    · exact Or.inr ⟨gB i (by omega) h, gB (i + 1) (by omega) (by omega)⟩

/-- **The path gap for two blocks.** If `Δ` is a lower bound on the path gap up to order `k` and the gate `e` joins the
disjoint blocks `A` and `B`, then the twirl of `e` contracts the squared Hilbert-Schmidt norm by `1 - Δ` on matrices
that are fixed by the twirls of `A` and `B` and killed by the twirl of `A ∪ B`. -/
theorem pairGapAt_of_pathGapGe {n q k t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {Δ : ℝ}
    (hgap : PathGapGe q k Δ) (ht : 1 ≤ t) (htk : t ≤ k) {A B : Finset (Fin n)} {e : Edge n} (hAB : Disjoint A B)
    (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) : PairGapAt t α q A B e Δ := by
  intro V hA hB h0
  obtain ⟨b, s, a, hb, hs, hsa, hin⟩ := pathPair_exists_order hAB h₁ h₂
  have h := hsGap_blockTwirl s t 0 α hgap ht htk hb
    (fun i => (parRepA t 0 α).comp (gateRep (blockEdge s i))) (fun i u => rfl) V
  rw [← regionCE_eq_blockTwirl s hs t 0 α, h0, sub_zero] at h
  change Δ * hsN V ≤ ∑ i, hsF (gateCE t 0 α (blockEdge s i)) V at h
  have hfix : ∀ f : Edge n, gateCE t 0 α f V = V → hsF (gateCE t 0 α f) V = 0 := fun f hf => by
    simp [hsF, hf]
  rw [Finset.sum_eq_single a (fun i _ hi => hfix _ ?_) (fun h => absurd (Finset.mem_univ a) h), hsa,
    hsF_eq_sub (isCondExp_gateCE t 0 α e)] at h
  · linarith
  · rcases hin i hi with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rw [← hA, gateCE_regionCE t 0 α _ h₃ h₄]
    · rw [← hB, gateCE_regionCE t 0 α _ h₃ h₄]

end StrongKDesign

end
