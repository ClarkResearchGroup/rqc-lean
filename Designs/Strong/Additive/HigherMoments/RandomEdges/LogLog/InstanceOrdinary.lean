import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Blocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Data

/-!
# Edge entropies in sectors with one family of copies

## Main results

* `Drel_haarCE_le_tree_edgeDE`: factorization on a tree, the relative entropy to the global Haar twirl is at most
  `singleTreeC` times the sum of the edge entropies `edgeDE` over a connected list of edges that reaches all sites.
* `Drel_haarCE_step_edgeDE`: one gate lowers the relative entropy to the global Haar twirl by the average of `edgeDE`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain

variable {n q k : ℕ}

/-- The constant of the comparison along a connected list of edges in sectors with one family of copies. -/
def singleTreeC (q k : ℕ) (Δ : ℝ) : ℝ := 3 * arbK4 q k Δ * pfCpath q k Δ

theorem singleTreeC_pos (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < singleTreeC q k Δ := by
  have h1 : 0 < arbK4 q k Δ := by linarith [arbK4_ge_four (k := k) hq hΔ]
  have h2 : 0 < pfKleaf q k Δ := by linarith [pfKleaf_ge_four (k := k) hq hΔ]
  have h3 : 0 < pfCpath q k Δ := mul_pos h2 (by unfold pfGamma; positivity)
  unfold singleTreeC
  positivity

section State

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
  {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}

/-- Index bound for the gate twirl of an edge. -/
theorem edgeDE_le_index (hq : 1 ≤ q) (hpk : p + p' ≤ k) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (z : Sym2 (Fin n)) : edgeDE p p' α ρ z ≤ 4 * k * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold edgeDE
  split_ifs with h
  · have h1 := Rqc.Drel_le_log hρ ((isCondExp_gateCE (q := q) p p' α ⟨Quot.out z, h⟩).posDef hρ) htr
      (pow_pos hq0 (4 * k)) (posSemidef_smul_gateCE_sub p p' α hq hpk _ hρ.posSemidef)
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq))

/-- One gate, for the global relative entropy, as a sum over the edges of `G`. -/
theorem Drel_haarCE_step_edgeDE {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hE : 0 < reE G) (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel (avgGateCEw p p' α (reW G) ρ) (haarCE p p' α (avgGateCEw p p' α (reW G) ρ)) ≤
      Rqc.Drel ρ (haarCE p p' α ρ) - 1 / G.edgeFinset.card * ∑ z ∈ G.edgeFinset, edgeDE p p' α ρ z := by
  have h := Drel_haarCE_avgGateCEw_le p p' α (reW G) (reW_nonneg G) (sum_reW hE) hρ htr
  have hE' : (reE G : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  rwa [sum_edgeFinset_edgeDE, ← reE_eq_card_edgeFinset, ← mul_assoc, one_div_mul_cancel hE', one_mul]

/-- Comparison along a connected list of edges, with the edge terms `edgeDE`. -/
theorem Drel_haarCE_le_tree_edgeDE (hq : 2 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (hn : 2 ≤ n) {B : List (Edge n)} (hB : IsWindow B)
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ singleTreeC q k Δ * (B.map fun e => edgeDE p p' α ρ (edgeSym e)).sum := by
  refine (Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn hB hρ htr).trans_eq ?_
  simp only [edgeDE_edgeSym]
  rw [← Fin.sum_univ_fun_getElem B fun e => Rqc.Drel ρ (gateCE p p' α e ρ)]
  rfl

end State

end StrongKDesign

end
