import Designs.Graphs.EdgeWeight
import Designs.Graphs.GraphPacking

/-!
# The probability that a random edge leaves a set of sites

A connected graph with `E` edges and at least `c ≥ 1` edges in every cut. A uniformly random edge leaves a set of sites
that is neither empty nor full with probability at least `c/E` (`inv_edges_div_cut_le_cutW`), and `E/c ≥ 1`
(`one_le_edges_div_cut`).
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign StrongKDesign

variable {n : ℕ}

/-- The probability that a random edge leaves a set that is neither empty nor full is at least `c/E`. -/
theorem inv_edges_div_cut_le_cutW (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ}
    (hc : G.IsEdgeConnected c) (A : Finset (Fin n)) (h0 : A ≠ ∅) (h1 : A ≠ univ) :
    ((reE G : ℝ) / c)⁻¹ ≤ cutW (reW G) A := by
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hG
  have h2 : (c : ℝ) ≤ ((SetChain.bd G A).card : ℝ) := by
    exact_mod_cast card_bd_ge_of_isEdgeConnected hc (Finset.nonempty_iff_ne_empty.2 h0) h1
  have h3 : cutW (reW G) A = ((SetChain.bd G A).card : ℝ) / (reE G : ℝ) := cutW_reW G A
  rw [h3, inv_div]
  exact div_le_div_of_nonneg_right h2 hE.le

/-- `1 ≤ E/c`. -/
theorem one_le_edges_div_cut (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : G.IsEdgeConnected c) : (1 : ℝ) ≤ (reE G : ℝ) / c := by
  have hE : 0 < reE G := reE_pos hn hG
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u = (⟨0, by omega⟩ : Fin n) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v = (⟨1, by omega⟩ : Fin n) := ⟨_, rfl⟩
  have huv : v ≠ u := by
    intro h
    rw [hu, hv] at h
    have h' : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  have hne : ({u} : Finset (Fin n)) ≠ univ := by
    intro h
    have h' : v ∈ ({u} : Finset (Fin n)) := by
      rw [h]
      exact Finset.mem_univ v
    exact huv (Finset.mem_singleton.1 h')
  have h1 : ((reE G : ℝ) / c)⁻¹ ≤ cutW (reW G) {u} :=
    inv_edges_div_cut_le_cutW hn G hG hc {u} (Finset.singleton_ne_empty u) hne
  have h2 : cutW (reW G) {u} ≤ ∑ e, reW G e := by
    unfold cutW
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => reW_nonneg G e
  rw [sum_reW hE] at h2
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos hE0 hc0).le
  rw [mul_inv_cancel₀ (div_pos hE0 hc0).ne', mul_one] at h3
  exact h3

end BlockEquilibration.Collision

end
