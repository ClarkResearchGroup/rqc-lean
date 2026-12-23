import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.Exp.Static
import StrongKDesign.RandomEdge.Exp.Const

/-!
# Ordinary sectors for random edges of a `c`-edge-connected graph

## Main results

* `Drel_gateCE_nonneg'`: `D(ρ‖E_e ρ) ≥ 0` in every sector `(p, p')`.
* `Drel_haarCE_le_rcAord`: for `p = 0` or `p' = 0`, a connected `c`-edge-connected graph `G` and a state `ρ ≻ 0`,
  `D(ρ‖Eρ) ≤ rcAord q k E c Δ · g_{w_G}(ρ)`, by averaging the single-tree bound over a packing of value `rcSigma c`
  (`graphPacking_rcSigma`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q k : ℕ} {Δ : ℝ}

theorem Drel_gateCE_nonneg' (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (e : Edge n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    0 ≤ Rqc.Drel ρ (gateCE p p' α e ρ) := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- Ordinary sectors on a `c`-edge-connected graph: `D(ρ‖Eρ) ≤ rcAord q k E c Δ · g_{w_G}(ρ)`. -/
theorem Drel_haarCE_le_rcAord (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {c : ℕ} (hconn : G.Connected) (hc : G.IsEdgeConnected c) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ rcAord q k (reE G) c Δ * gAvgW p p' α (reW G) ρ := by
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hadj, hcount⟩ := graphPacking_rcSigma hn hconn hc
  have hσ := rcSigma_pos c
  have hE : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  set C := 3 * arbK4 q k Δ * pfCpath q k Δ with hCdef
  have hC : 0 ≤ C :=
    (mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) (pfCpath_pos (by omega) hΔ)).le
  set D : Edge n → ℝ := fun e => Rqc.Drel ρ (gateCE p p' α e ρ) with hDdef
  have hD0 : ∀ e, 0 ≤ D e := fun e => Drel_gateCE_nonneg' p p' α e hρ htr
  have hDs : ∀ e, D (edgeSwap e) = D e := fun e => by simp only [hDdef, gateCE_edgeSwap]
  set a : Edge n → ℝ := fun e => ∑ i, π i * ((Tr i).count e : ℝ) with hadef
  set x := Rqc.Drel ρ (haarCE p p' α ρ)
  have hx : x ≤ C * ∑ e, a e * D e := by
    have h : ∀ i, x ≤ C * ∑ e, ((Tr i).count e : ℝ) * D e := fun i => by
      have h := Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn (hTr i).1 hρ htr
      rwa [sum_getElem_eq_sum_count (Tr i) D] at h
    calc x = ∑ i, π i * x := by rw [← Finset.sum_mul, hπ1, one_mul]
      _ ≤ ∑ i, π i * (C * ∑ e, ((Tr i).count e : ℝ) * D e) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ0 i)
      _ = C * ∑ e, a e * D e := by
          simp only [hadef, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring
  let σ : Equiv.Perm (Edge n) := Function.Involutive.toPerm edgeSwap edgeSwap_edgeSwap
  have hsym : ∀ f : Edge n → ℝ, ∑ e, f (edgeSwap e) = ∑ e, f e := fun f =>
    Equiv.sum_comp σ f
  have hsplit : 2 * ∑ e, a e * D e = ∑ e, (a e + a (edgeSwap e)) * D e := by
    rw [two_mul]
    nth_rewrite 2 [← hsym (fun e => a e * D e)]
    simp only [hDs, ← Finset.sum_add_distrib, add_mul]
  have hae : ∀ e, a e + a (edgeSwap e) ≤ 1 / rcSigma c * (2 * (reE G : ℝ) * reW G e) := fun e => by
    by_cases h : G.Adj e.1.1 e.1.2
    · have : 2 * (reE G : ℝ) * reW G e = 1 := by
        simp only [reW, h, ite_true]; field_simp
      rw [this, mul_one]
      refine le_trans (le_of_eq ?_) (hcount e)
      simp only [hadef, ← Finset.sum_add_distrib, Nat.cast_add, mul_add]
    · have h' : ¬ G.Adj (edgeSwap e).1.1 (edgeSwap e).1.2 := fun hh => h hh.symm
      have h0 : ∀ f : Edge n, ¬ G.Adj f.1.1 f.1.2 → a f = 0 := fun f hf => by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [List.count_eq_zero.mpr fun hm => hf (hadj i f hm)]
        simp
      rw [h0 e h, h0 _ h']
      simp [reW, h]
  have hsum : 2 * ∑ e, a e * D e ≤ 1 / rcSigma c * (2 * (reE G : ℝ)) * gAvgW p p' α (reW G) ρ := by
    rw [hsplit, gAvgW, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    calc (a e + a (edgeSwap e)) * D e ≤ 1 / rcSigma c * (2 * (reE G : ℝ) * reW G e) * D e :=
          mul_le_mul_of_nonneg_right (hae e) (hD0 e)
      _ = 1 / rcSigma c * (2 * (reE G : ℝ) * (reW G e * Rqc.Drel ρ (gateCE p p' α e ρ))) := by
          simp only [hDdef]; ring
  have hsum' : ∑ e, a e * D e ≤ (reE G : ℝ) / rcSigma c * gAvgW p p' α (reW G) ρ := by
    have : 1 / rcSigma c * (2 * (reE G : ℝ)) * gAvgW p p' α (reW G) ρ =
        2 * ((reE G : ℝ) / rcSigma c * gAvgW p p' α (reW G) ρ) := by ring
    linarith
  calc x ≤ C * ∑ e, a e * D e := hx
    _ ≤ C * ((reE G : ℝ) / rcSigma c * gAvgW p p' α (reW G) ρ) := mul_le_mul_of_nonneg_left hsum' hC
    _ = rcAord q k (reE G) c Δ * gAvgW p p' α (reW G) ρ := by
      unfold rcAord randTreeC
      rw [randEdgeCpath_eq]
      ring

theorem rcAord_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) (E c : ℕ) : 0 ≤ rcAord q k E c Δ := by
  unfold rcAord
  exact mul_nonneg (randTreeC_pos hq hΔ).le (div_nonneg (Nat.cast_nonneg _) (rcSigma_pos c).le)

end StrongKDesign

end
