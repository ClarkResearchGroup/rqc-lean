import Designs.Graphs.EdgeWeight
import Designs.Graphs.GridDAdj

/-!
# The graph of a `D`-dimensional grid: degrees, edges, connectedness

## Main results

* `gridDGraph L D`: the grid on `L^D` sites as a `SimpleGraph`. The lemmas are stated for every graph whose adjacency is
  `gridDAdj L D`.
* `gridD_degree_le`: the degrees are at most `2 D`.
* `gridD_reE_le`: there are at most `D L^D` edges.
* `gridD_connected`: the grid is connected.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Finset

variable {L D : ℕ} {G : SimpleGraph (Fin (L ^ D))} [DecidableRel G.Adj]

/-- The graph of the `D`-dimensional grid. -/
def gridDGraph (L D : ℕ) : SimpleGraph (Fin (L ^ D)) where
  Adj := gridDAdj L D
  symm := ⟨fun _ _ h => GridD.gridDAdj_symm h⟩
  loopless := ⟨fun _ h => GridD.gridDAdj_ne h rfl⟩

/-- The degrees of the `D`-dimensional grid are at most `2 D`. -/
theorem gridD_degree_le (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) (x : Fin (L ^ D)) : G.degree x ≤ 2 * D := by
  classical
  set f := finFunctionFinEquiv.symm x with hf
  let φ : Fin D × Bool → Fin (L ^ D) := fun p => finFunctionFinEquiv (Function.update f p.1
    (if p.2 then ⟨((f p.1).1 + 1) % L, Nat.mod_lt _ (f p.1).pos⟩
      else ⟨(f p.1).1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) (f p.1).2⟩))
  have hsub : G.neighborFinset x ⊆ (univ : Finset (Fin D × Bool)).image φ := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, hG, GridD.gridDAdj_iff] at hy
    obtain ⟨i, hi, h⟩ := hy
    have key : ∀ v : Fin L, v = finFunctionFinEquiv.symm y i →
        finFunctionFinEquiv (Function.update f i v) = y := by
      intro v hv
      rw [← Equiv.eq_symm_apply]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, hv]
      · rw [Function.update_of_ne hj, hf, hi j hj]
    have hlt := (finFunctionFinEquiv.symm y i).2
    rcases h with h | h
    · refine mem_image.2 ⟨(i, true), mem_univ _, key _ (Fin.ext ?_)⟩
      simp only [ite_true]
      rw [hf, h, Nat.mod_eq_of_lt hlt]
    · refine mem_image.2 ⟨(i, false), mem_univ _, key _ (Fin.ext ?_)⟩
      simp only [Bool.false_eq_true, ite_false]
      rw [hf]
      omega
  calc G.degree x = (G.neighborFinset x).card := (SimpleGraph.card_neighborFinset_eq_degree G x).symm
    _ ≤ (univ : Finset (Fin D × Bool)).card := (card_le_card hsub).trans card_image_le
    _ = 2 * D := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The `D`-dimensional grid on `L^D` sites has at most `D L^D` edges. -/
theorem gridD_reE_le (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : reE G ≤ D * L ^ D := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h' : ∑ v, G.degree v ≤ ∑ _v : Fin (L ^ D), 2 * D := sum_le_sum fun v _ => gridD_degree_le hG v
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h'
  rw [reE_eq_card_edgeFinset]
  have e : L ^ D * (2 * D) = 2 * (D * L ^ D) := by ring
  omega

omit [DecidableRel G.Adj] in
/-- The `D`-dimensional grid is connected. -/
theorem gridD_connected (hL : 0 < L) (hG : ∀ x y, G.Adj x y ↔ gridDAdj L D x y) : G.Connected := by
  classical
  set B : List (Edge (L ^ D)) := (univ.filter fun e : Edge (L ^ D) => gridDAdj L D e.1.1 e.1.2).toList with hB
  have hmem : ∀ e, e ∈ B ↔ gridDAdj L D e.1.1 e.1.2 := fun e => by simp [hB]
  have hW : IsGridDWindow L D B :=
    ⟨fun e he => (hmem e).1 he, fun x y hxy => ⟨⟨(x, y), GridD.gridDAdj_ne hxy⟩, (hmem _).2 hxy, rfl⟩⟩
  refine SimpleGraph.Connected.mono ?_ (GridD.isWindow_of_gridD hL hW)
  intro x y hxy
  unfold gateGraph at hxy
  rw [SimpleGraph.fromEdgeSet_adj] at hxy
  obtain ⟨⟨e, he, hs⟩, -⟩ := hxy
  have hadj := (hG _ _).2 ((hmem e).1 he)
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact hadj
  · rw [h1, h2]
    exact hadj.symm

end StrongKDesign

end
