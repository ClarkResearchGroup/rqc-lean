import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Blocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Data

/-!
# The numerical input of the scale engine: sectors with one family of copies

## Main results

* `singleDC`, `singleDC_valid`: the constants. All coefficients of the Bell defect are `0`, and the blocks have scale
  `1` (at most `10` sites, multiplicity at most `33`).
* `decayData_single`: if `p = 0` or `p' = 0`, every positive definite state of trace one gives a `DecayData` in which
  `y t` is the relative entropy from the state after `t` gates to its global Haar twirl. No condition on the state is
  needed.

In these sectors `H = D = P = 0`, and `jj = dd = edgeDE` is the relative entropy to the gate twirl of an edge. The
inequality (E5) is the factorization on a tree, `Drel_haarCE_le_tree`; (E3) holds because an edge lies in its own block.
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

/-- The constants for sectors with one family of copies, given a lower bound `Δ` on the path gap. -/
def singleDC (q k : ℕ) (Δ : ℝ) : DC where
  lam := 1 / 2
  qi := 1 / 2
  cS := 0
  cD := singleTreeC q k Δ
  cI := 2 * k * Real.log q
  cH := 0
  jmax := 4 * k * Real.log q
  a' := 1
  h := 0
  C₀ := 1
  b₀ := 1
  a := 9 * 1 + 1
  mult := 33 * 1 ^ 2

theorem singleDC_valid (hq : 1 ≤ q) {Δ : ℝ} (hΔ : 0 < Δ) : (singleDC q k Δ).Valid := by
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  exact
    { lam_pos := by norm_num [singleDC]
      lam_lt := by norm_num [singleDC]
      qi_pos := by norm_num [singleDC]
      qi_le := le_rfl
      nonneg := ⟨le_rfl, singleTreeC_pos hq hΔ, mul_nonneg (by positivity) hlq, le_rfl,
        mul_nonneg (by positivity) hlq, le_rfl, le_rfl, le_rfl⟩
      b₀_ge := le_rfl
      room := ⟨2, by norm_num [singleDC], by norm_num [singleDC]⟩
      a_ge := by norm_num [singleDC]
      mult_ge := by norm_num [singleDC]
      small := by norm_num [singleDC] }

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

/-- **Sectors with one family of copies**: the inequalities (E1) to (E8) hold for every positive definite state of
trace one. -/
theorem decayData_single (hq : 2 ≤ q) {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) :
    ∃ d : DC, d.Valid ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → d.a ≤ n → 2 ≤ n →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
        ρ.PosDef → ρ.trace.re = 1 →
        ∃ Y : DecayData d G, ∀ t, Y.y t = Rqc.Drel (annChanW p p' α (reW G) t ρ) (haarCE p p' α ρ) := by
  obtain ⟨Δ, hΔ, hgapAll⟩ := exists_pathGapGe hq
  have hgap := hgapAll k
  have hq1 : 1 ≤ q := by omega
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
  refine ⟨singleDC q k Δ, singleDC_valid hq1 hΔ, ?_⟩
  intro n G _ hconn _ hn α _ _ ρ hρ htr
  have hE := reE_pos hn hconn
  have hw1 := sum_reW hE
  obtain ⟨B, -⟩ := exists_edgeBlocks hconn hn le_rfl (by omega : 2 * 1 ≤ n)
  set σ := fun t => annChanW p p' α (reW G) t ρ with hσ
  have hpd : ∀ t, (σ t).PosDef := fun t => posDef_annChanW p p' α _ (reW_nonneg G) hw1 t hρ
  have hst : ∀ t, (σ t).trace.re = 1 := fun t => by rw [hσ]; simp only [trace_annChanW p p' α _ hw1, htr]
  have hfix : ∀ t, haarCE p p' α (σ t) = haarCE p p' α ρ := fun t => haarCE_annChanW p p' α _ hw1 t ρ
  have hnn : ∀ t z, 0 ≤ edgeDE p p' α (σ t) z := fun t z => edgeDE_nonneg p p' α (hpd t) (hst t) z
  have hcD := (singleTreeC_pos (k := k) hq1 hΔ).le
  exact ⟨
    { B := B
      H := fun _ _ => 0
      D := fun _ _ => 0
      P := fun _ _ => 0
      jj := fun t => edgeDE p p' α (σ t)
      dd := fun t => edgeDE p p' α (σ t)
      y := fun t => Rqc.Drel (σ t) (haarCE p p' α ρ)
      H_nonneg := fun _ _ => le_rfl
      D_nonneg := fun _ _ => le_rfl
      jj_nonneg := hnn
      dd_nonneg := hnn
      y_nonneg := fun t => by
        have hc := isCondExp_haarCE (n := n) (q := q) p p' α
        exact Rqc.Drel_nonneg (hpd t).posSemidef (hc.posDef hρ) (hst t) (by rw [hc.trace]; exact htr)
      H_empty := fun _ => rfl
      H_step := fun _ _ _ => by simp [SetChain.Qe]
      D_local := fun t Γ _ _ _ _ _ _ => mul_nonneg hcD (Finset.sum_nonneg fun z _ => hnn t z)
      D_index := fun _ A => mul_nonneg (mul_nonneg (by positivity) hlq) (Nat.cast_nonneg A.card)
      jj_le := fun t z _ => edgeDE_le_index hq1 hpk (hpd t) (hst t) z
      block := fun t g hg => by
        have h := Finset.single_le_sum (f := edgeDE p p' α (σ t)) (fun z _ => hnn t z) (B.self g hg)
        simpa [singleDC] using h
      y_step := fun t => by
        have h := Drel_haarCE_step_edgeDE hE (hpd t) (hst t)
        have hs' : avgGateCEw p p' α (reW G) (σ t) = σ (t + 1) := (annChanW_succ p p' α _ t ρ).symm
        rwa [hs', hfix, hfix] at h
      y_le := fun t => by
        have h := Drel_haarCE_le_index_n p p' α hq1 (hpd t) (hst t)
        rw [hfix] at h
        refine h.trans ?_
        have hk : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
        have h2 := mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlq)
        rw [Nat.cast_mul]
        change _ ≤ 2 * (k : ℝ) * Real.log q * n
        linarith
      y_tree := fun t L hL _ _ => by
        have h := Drel_haarCE_le_tree_edgeDE hq hΔ hgap hs hpk hn hL (hpd t) (hst t)
        rwa [hfix] at h
      P_step := fun _ _ _ => by simp [SetChain.Qe]
      P_empty := fun _ => zero_le_one
      H_le := fun _ _ _ => by simp [singleDC]
      P_zero := fun _ => by simp [singleDC] },
    fun _ => rfl⟩

end StrongKDesign

end
