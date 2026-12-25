import Misc.Designs.StrongKDesign.Middle.PathGapPos.Defs

/-!
# The edge twirls of a path have the global twirl as common fixed space

Part D1 of `Notes/plans/PATHGAP_POS_INTERFACE.md`.

* `globalTwirlR_of_edge_fixed`: if an operator is fixed by every edge twirl of the path on `b ≥ 2` sites, it is
  fixed by the global twirl. The input `hunion` says that an operator fixed by the twirls of two regions that share
  a site is fixed by the twirl of their union; the proof adds one site at a time.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {q : ℕ}

theorem pathIco_zero_self (b : ℕ) : pathIco b 0 b = Finset.univ := by
  ext i
  simp

/-- An operator fixed by every edge twirl of the path is fixed by the global twirl. The hypothesis `2 ≤ q` is only
needed for `hunion`. -/
theorem globalTwirlR_of_edge_fixed (hq : 2 ≤ q) {r b : ℕ} (hb : 2 ≤ b)
    (hunion : ∀ S T : Finset (Fin b), (S ∩ T).Nonempty → ∀ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
      regTwirlR q r S X = X → regTwirlR q r T X = X → regTwirlR q r (S ∪ T) X = X)
    (X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ)
    (h : ∀ i : Fin (b - 1), edgeTwirlR q r (pathEdge b i) X = X) : globalTwirlR q r b X = X := by
  have _ := hq
  have hedge : ∀ i (hi : i + 1 < b), regTwirlR q r (pathIco b i (i + 2)) X = X := fun i hi => by
    have h1 := h ⟨i, by omega⟩
    rw [edgeTwirlR_eq_regTwirlR] at h1
    have hS : ({(pathEdge b ⟨i, by omega⟩).1.1, (pathEdge b ⟨i, by omega⟩).1.2} : Finset (Fin b)) =
        pathIco b i (i + 2) := by
      ext j
      simp only [pathEdge, Finset.mem_insert, Finset.mem_singleton, mem_pathIco, Fin.ext_iff]
      omega
    rwa [hS] at h1
  have hind : ∀ c, 2 ≤ c → c ≤ b → regTwirlR q r (pathIco b 0 c) X = X := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => exact fun _ => hedge 0 (by omega)
    | succ c hc ih =>
      intro hcb
      have hU : pathIco b 0 (c + 1) = pathIco b 0 c ∪ pathIco b (c - 1) (c - 1 + 2) := by
        ext j
        simp only [Finset.mem_union, mem_pathIco]
        omega
      rw [hU]
      refine hunion _ _ ⟨⟨c - 1, by omega⟩, ?_⟩ X (ih (by omega)) (hedge (c - 1) (by omega))
      simp only [Finset.mem_inter, mem_pathIco]
      omega
  rw [globalTwirlR_eq_regTwirlR_univ, ← pathIco_zero_self]
  exact hind b hb le_rfl

end StrongKDesign

end
