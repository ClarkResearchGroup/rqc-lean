import Misc.Designs.Architectures.AllToAll.CutUniform
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Chan
import Misc.Designs.StrongDesign.ProofMeasurable
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement

/-!
# The case `k = 2` for i.i.d. uniformly random gates

`T` gates on i.i.d. uniformly random ordered pairs of distinct sites, each Haar on `U(q²)`, have law `iidLaw n q T`.
`StrongDesign` bounds the measurable error of this ensemble (`strongDesignRandomEdgeMeas`, with the uniform weight
`unifW n` and the sparsest-cut constant `ĉ = 2/(n(n − 1))`, for which the cut condition is the equality
`cutW_uniform`). This file transfers that bound to the error notions of `Designs/Model/ErrorStatement.lean` at `k = 2`,
as
`Designs/Model/TwoCopies.lean` does for a fixed schedule: the four `Bridge2` arguments only rewrite the outcome
probabilities, so they hold for any ensemble `μ` in place of `lawAvg S` (private copies `wordErrLe_two_of_measErrLeμ`,
`sErrLe_two_of_measErrLeμ`, `parErrLe11_of_measErrLeμ`, with the measurable error of `μ` as `MeasErrLeμ`). The
inverse law is not needed: `iidLaw` is its own inverse.

## Main results

* `k2_iidLaw`: for `T ≥ annT2 n q ε`, `s_2(iidLaw n q T) ≤ ε` and the `(1,1)` sector of `iidLaw n q T` has error at
  most `ε`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The measurable error of an ensemble: every two-query comb, of any query types, has error at most `ε`. -/
private def MeasErrLeμ (μ : Avg n q) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω),
    tv (fun o => μ fun U => combProb Q₁ Q₂ c U o) (fun o => haarLaw fun U => combProb Q₁ Q₂ c U o) ≤ ε

/-- The i.i.d. law only sees the values of test functions on unitaries. -/
private theorem unitarySupp_iidLaw (T : ℕ) : UnitarySupp (iidLaw n q T) := by
  intro f g h
  unfold iidLaw
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [unitarySupp_lawAvg S f g h]

private theorem wordErrLe_two_of_measErrLeμ {μ : Avg n q} {ε : ℝ} (h : MeasErrLeμ μ ε) (w : Word 2) :
    WordErrLe μ w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 := h (w 0) (w 1) α κ Ω (toComb c)
  simp_rw [combProb_toComb] at h1
  exact h1

private theorem sErrLe_two_of_measErrLeμ {μ : Avg n q} (hμ : UnitarySupp μ) {ε : ℝ} (h : MeasErrLeμ μ ε) :
    SErrLe μ 2 ε := by
  intro r hr w
  have h2 := wordErrLe_two_of_measErrLeμ h
  interval_cases r
  · exact wordErrLe_of_snoc hμ .fwd (wordErrLe_of_snoc hμ .fwd (h2 _))
  · exact wordErrLe_of_snoc hμ .fwd (h2 _)
  · exact h2 w

private theorem parErrLe11_of_measErrLeμ {μ : Avg n q} {ε : ℝ} (h : MeasErrLeμ μ ε) : ParErrLe μ 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .fwd .conj (Reg n q × α) Unit Ω (parComb t)
  simp_rw [combProb_parComb] at h1
  exact h1

/-- The measurable error of `iidLaw` from `strongDesignRandomEdgeMeas` at `ĉ = 2/(n(n − 1))`. -/
private theorem measErrLeμ_iidLaw (hq : 2 ≤ q) (hn : 2 ≤ n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {T : ℕ}
    (hT : randMixedTime n q (2 / ((n : ℝ) * (n - 1))) ε ≤ T)
    (hT' : randSameTime n q (2 / ((n : ℝ) * (n - 1))) ε ≤ T) :
    MeasErrLeμ (iidLaw n q T) ε := by
  have : NeZero q := ⟨by omega⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < 2 / ((n : ℝ) * (n - 1)) := by
    have : 0 < (n : ℝ) * (n - 1) := mul_pos (by linarith) (by linarith)
    positivity
  have hcut : ∀ A : Finset (Fin n), ¬ Absorbed A →
      2 / ((n : ℝ) * (n - 1)) * (A.card * (n - A.card : ℝ)) ≤ cutW (unifW n) A := by
    intro A _
    have h := cutW_uniform (n := n) A
    unfold unifW
    rw [h]
    exact le_of_eq (by ring)
  intro Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact strongDesignRandomEdgeMeas n q (unifW n) _ ε hq hn unifW_nonneg (sum_unifW hn) hc hcut h0 h1 T hT hT'
    Q₁ Q₂ α κ Ω c

/-- **The case `k = 2` for i.i.d. gates.** After `T ≥ annT2 n q ε` i.i.d. uniformly random gates, the law has strong
2-error at most `ε` and `(1,1)`-sector error at most `ε`. -/
theorem k2_iidLaw (hq : 2 ≤ q) (hn : 2 ≤ n) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {T : ℕ} (hT : annT2 n q ε ≤ T) :
    SErrLe (iidLaw n q T) 2 ε ∧ ParErrLe (iidLaw n q T) 1 1 ε := by
  have hT0 : (annT2 n q ε : ℝ) ≤ T := by exact_mod_cast hT
  have hc := Nat.le_ceil (max (randMixedTime n q (2 / ((n : ℝ) * (n - 1))) ε)
    (randSameTime n q (2 / ((n : ℝ) * (n - 1))) ε))
  have hm := measErrLeμ_iidLaw hq hn h0 h1 (T := T)
    (le_trans (le_max_left _ _) (le_trans hc hT0)) (le_trans (le_max_right _ _) (le_trans hc hT0))
  exact ⟨sErrLe_two_of_measErrLeμ (unitarySupp_iidLaw T) hm, parErrLe11_of_measErrLeμ hm⟩

end StrongKDesign
