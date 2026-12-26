import Designs.Graphs.MinCuts
import Designs.Graphs.EdgeWeight
import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages

/-!
# The complete graph

Gates on uniformly random pairs of the `n` sites are gates on uniformly random edges of the complete graph.

## Main results

* `card_bd_top`, `reE_top`, `reE_top_pos`: the number of edges that leave a set of sites, and of all edges;
* `connected_top`, `isEdgeConnected_top`: the complete graph is connected and `(n − 1)`-edge-connected; `reE_top_div`: it has
  `n/2` times `n − 1` edges;
* `permAvg_posEdge_eq`: a fixed edge, moved by a uniformly random permutation of the sites, is a uniformly random edge.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

theorem card_bd_top (A : Finset (Fin n)) :
    ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) = (A.card : ℝ) * ((n : ℝ) - A.card) := by
  have h : SetChain.bd (⊤ : SimpleGraph (Fin n)) A = A ×ˢ Aᶜ := by
    refine filter_true_of_mem fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact fun e => mem_compl.1 h2 (e ▸ h1)
  have hle : A.card ≤ n := by simpa using card_le_univ A
  rw [h, card_product, card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hle]

theorem reE_top (n : ℕ) : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [reE_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.cast_choose_two]

theorem reE_top_pos (hn : 2 ≤ n) : 0 < reE (⊤ : SimpleGraph (Fin n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin n)) := by
    rw [reE_top]
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  exact_mod_cast h

theorem isEdgeConnected_top (hn : 2 ≤ n) : (⊤ : SimpleGraph (Fin n)).IsEdgeConnected (n - 1) := by
  refine me_isEdgeConnected fun S hS hS' => ?_
  have h1 : 1 ≤ S.card := Finset.card_pos.2 hS
  have h2 : S.card < n := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have h3 := card_bd_top S
  have h4 : ((n - 1 : ℕ) : ℝ) ≤ ((SetChain.bd (⊤ : SimpleGraph (Fin n)) S).card : ℝ) := by
    rw [h3, Nat.cast_sub (by omega), Nat.cast_one]
    have h1' : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
    have h2' : (S.card : ℝ) + 1 ≤ n := by exact_mod_cast h2
    nlinarith only [h1', h2']
  exact_mod_cast h4

theorem reE_top_div (hn : 2 ≤ n) : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) / (n - 1 : ℕ) = n / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [reE_top, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

theorem connected_top (hn : 2 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

/-- A fixed edge moved by a uniformly random permutation is a uniformly random edge of the complete graph. -/
theorem permAvg_posEdge_eq (hn : 2 ≤ n) (f : Edge n → ℝ) (g : Edge n) :
    permAvg n (fun v => f (posEdge v g)) = ∑ e, reW (⊤ : SimpleGraph (Fin n)) e * f e := by
  rw [me_reW_top hn]
  have h1 : ∀ g' : Edge n, permAvg n (fun v => f (posEdge v g')) = permAvg n (fun v => f (posEdge v g)) := by
    intro g'
    obtain ⟨τ, h1, h2, -⟩ := exists_perm_pair g.2 g'.2 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
    have hτ : posEdge τ g = g' := Subtype.ext (Prod.ext h1 h2)
    unfold permAvg
    congr 1
    rw [← hτ]
    exact Equiv.sum_comp (Equiv.mulRight τ) fun v => f (posEdge v g)
  calc permAvg n (fun v => f (posEdge v g))
      = ∑ g' : Edge n, unifW n g' * permAvg n (fun v => f (posEdge v g)) := by
        rw [← Finset.sum_mul, sum_unifW hn, one_mul]
    _ = ∑ g' : Edge n, permAvg n (fun v => unifW n g' * f (posEdge v g')) :=
        Finset.sum_congr rfl fun g' _ => by rw [permAvg_const_mul, h1 g']
    _ = permAvg n (fun v => ∑ g' : Edge n, unifW n g' * f (posEdge v g')) := (permAvg_sum _ _).symm
    _ = permAvg n (fun _ => ∑ e : Edge n, unifW n e * f e) := by
        congr 1
        funext v
        exact Equiv.sum_comp (posEdgeEquiv v) fun e => unifW n e * f e
    _ = ∑ e : Edge n, unifW n e * f e := permAvg_const _

end StrongKDesign

end
