import StrongKDesign.Middle.PathGapPos
import StrongKDesign.RandomEdge.MatchedLog.ErrDivNStatement
import StrongKDesign.RandomEdge.MatchedLog.CascProof

/-!
# Matched reduction from a 2-design of error `θ/n`, with a constant factor: proofs

`G` is a connected graph with `E` edges and edge connectivity `c`. A strong 2-design of error `δ ≤ 1/4` needs
`T₂ ≥ (1/24) (E/c) log (1/δ)` gates. For `δ ≤ 1/n` this absorbs the term `(E/c) log n` of
`RandomEdgeMatchedLogConstCasc`.

## Main results

* `div_mul_log_le_of_inv`: `(E/c) log n ≤ 24 T₂` if `T₂` gates have strong 2-error at most `δ ≤ min (1/n) (1/4)`.
* `matchedLog_of_le_inv`: at every error `δ ≤ min (1/n) (1/4)`, `T ≥ 25 · matchedLogCascC q k · T₂` gates suffice.
* **`randomEdgeMatchedErrDivN`, `randomEdgeMatchedErrDivNConst`**: the case `δ = θ/n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- **The term `(E/c) log n` is at most `24 T₂`** if `T₂` gates have strong 2-error at most `δ ≤ min (1/n) (1/4)`. -/
theorem div_mul_log_le_of_inv (hq : 2 ≤ q) (hn : 2 ≤ n) (hconn : G.Connected) {c T₂ : ℕ} (hc : IsMinCut G c) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδn : δ ≤ 1 / n) (h : SErrLe (iidLawW n q (reW G) T₂) 2 δ) :
    (reE G : ℝ) / c * Real.log n ≤ 24 * T₂ := by
  have hA : AFwdLe (iidLawW n q (reW G) T₂) 2 δ := aFwdLe_iidLawW_of_sErrLe (by omega) h
  have hE := reE_pos hn hconn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (hc.bounds hconn).1
  have hEc0 : 0 ≤ (reE G : ℝ) / c := by positivity
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one edge, and at least one gate
    subst h2
    have hT1 : (1 : ℝ) ≤ T₂ := by
      exact_mod_cast one_le_of_parErrLe hq le_rfl (reW_nonneg G) (sum_reW hE) (by linarith) (hA 2 0 (by omega))
    have hE1 : (reE G : ℝ) ≤ 1 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_self] at h1
      rw [reE_eq_card_edgeFinset]
      exact_mod_cast h1
    have hl : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    have hEc : (reE G : ℝ) / c ≤ 1 := (div_le_self (Nat.cast_nonneg _) hc1).trans hE1
    have h5 := mul_le_mul hEc hl (Real.log_natCast_nonneg 2) one_pos.le
    linarith
  · obtain ⟨-, S, hS, hS', hcard⟩ := hc
    have h1 := graph_log_lower_of_parErrLe hq h3 hS hS' hcard hδ4 (hA 2 0 (by omega))
    have h2 : Real.log n ≤ Real.log (1 / δ) := by
      refine Real.log_le_log hn0 ?_
      rw [le_div_iff₀ hδ, mul_comm]
      exact (le_div_iff₀ hn0).mp hδn
    have h4 := mul_le_mul_of_nonneg_left h2 hEc0
    linarith

/-- **Constant loss at every error `δ ≤ min (1/n) (1/4)`**: if `T₂` gates have strong 2-error at most `δ`, then
`T ≥ 25 · matchedLogCascC q k · T₂` gates have strong `k`-error at most `δ`. -/
theorem matchedLog_of_le_inv (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hconn : G.Connected) {T₂ T : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδn : δ ≤ 1 / n) (h : SErrLe (iidLawW n q (reW G) T₂) 2 δ)
    (hT : 25 * matchedLogCascC q k * (T₂ : ℝ) ≤ T) : SErrLe (iidLawW n q (reW G) T) k δ := by
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine randomEdgeMatchedLogConstCasc q k hq (by omega) n c δ G T₂ T hn hδ hδ4 hconn hc
    (aFwdLe_iidLawW_of_sErrLe (by omega) h) (le_trans ?_ hT)
  have h1 := mul_le_mul_of_nonneg_left (div_mul_log_le_of_inv hq hn hconn hc hδ hδ4 hδn h)
    (matchedLogCascC_pos hq (by omega : 2 ≤ k)).le
  linarith

/-- **Matched reduction at 2-design error `θ/n`, explicit constant.** -/
theorem randomEdgeMatchedErrDivNConst : RandomEdgeMatchedErrDivNConst := by
  intro q k hq hk n θ G _ T₂ T hn hθ hθ4 hconn hS hT
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  exact matchedLog_of_le_inv hq hk hn hconn (div_pos hθ hn0) ((div_le_self hθ.le hn1).trans hθ4)
    (div_le_div_of_nonneg_right (by linarith) hn0.le) hS hT

/-- **Matched reduction at 2-design error `θ/n`, random edges of any connected graph.** -/
theorem randomEdgeMatchedErrDivN : RandomEdgeMatchedErrDivN := fun q k hq hk =>
  ⟨25 * matchedLogCascC q k, mul_pos (by norm_num) (matchedLogCascC_pos hq (by omega)),
    randomEdgeMatchedErrDivNConst q k hq hk⟩

end StrongKDesign

end
