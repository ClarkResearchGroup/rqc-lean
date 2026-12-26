import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.CutBounds.ManyCuts

/-!
# Matched strong additive reduction on expanders: the lower bound

`G` has `E` edges and maximum degree at most `d`. The lower bound turns a gate count `O((E/d) (log n + 1))` into a
multiple of the strong 2-design time `T₂` at accuracy `1/4`.

## Main results

* `me_lower`: a parallel error at most `1/4` in every sector `p + p' ≤ 2` after `T₂` gates needs
  `(E/d) (log n + 1) ≤ 202 T₂` on at least three sites. It is the lower bound used in
  `MatchedExpanderCascProof.lean`.

`RandomEdgeMatchedExpanderEx` and `RandomEdgeMatchedAllToAllEx`, the versions with existential constants, are stated in
`Misc/Designs/Architectures/RandomEdges/MatchedExpanderStatement.lean` and proved in
`Misc/Designs/Architectures/RandomEdges/MatchedExpander.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d : ℕ} {Δ θ h A : ℝ}

/-! ## The lower bound -/

/-- **Lower bound at `k = 2`, accuracy `1/4`**, on at least three sites: `(E/d) (log n + 1) ≤ 202 T₂`. -/
theorem me_lower {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hq : 2 ≤ q) (hn : 3 ≤ n) (hconn : G.Connected)
    (hd : 0 < d) (hdeg : MaxDegLe G d) {T₂ : ℕ} (h2 : AFwdLe (iidLawW n q (reW G) T₂) 2 (1 / 4)) :
    (reE G : ℝ) / d * (Real.log n + 1) ≤ 202 * T₂ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdeg' : ∀ v, G.degree v ≤ d := fun v => by
    refine le_trans (le_of_eq ?_) (hdeg v)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have h1 := lowDegree_lower_maxDeg hq (by omega) le_rfl (h2 2 0 le_rfl) hdeg
  have h3 := mc_lower hq hn hconn hdeg' le_rfl h2
  rw [me_log_quarter] at h3
  have hE : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ G.diam := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (SimpleGraph.connected_iff_diam_ne_zero.1 hconn)
  have h4 : (reE G : ℝ) / d * (23 / 10) ≤ 36 * T₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
    have : (reE G : ℝ) * (23 / 10) ≤ reE G * (G.diam + Real.log 4) :=
      mul_le_mul_of_nonneg_left (by linarith [ma_log_four.1]) hE
    linarith
  have e : (reE G : ℝ) / (4 * d) = (reE G : ℝ) / d / 4 := by
    field_simp
  rw [e] at h1
  linarith

end StrongKDesign

end
