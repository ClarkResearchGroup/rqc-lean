import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Weights
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Constants

/-!
# The weights of the Bell defects, with explicit constants

`exists_weightHyp` (`LogLog/Scales/Weights.lean`) chooses the rates `β` and `b₁` and all constants by existence. Here
`β` and `b₁` are given and the constants are those of `Constants.lean`.

## Main results

* `invF_ratio_le`: the ratio of the lower to the upper weight is at most `1/(1 + x)`, `x = (β - b₁)/(β + 1/β)`.
* `exists_weightHyp_explicit`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- The ratio of the two weights of `exists_ratio`, with an explicit bound. -/
theorem invF_ratio_le {β b₁ : ℝ} (hb₁ : 1 < b₁) (hβ : b₁ < β) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + (β - b₁) / (β + 1 / β)) * invF (Fb (1 / β) + (Fb b₁ - Fb (1 / β)) * u) ≤ invF (Fb β * u) := by
  sorry

/-- **The weights of the Bell defects.** After a waiting time of `burnC (X + (E/c)(1 + log K))` gates the Bell defects
obey the weights `Rw`. The waiting time and the size cut-off do not depend on the initial prefactor `d.C₀`. -/
theorem exists_weightHyp_explicit {d : DC} (hd : d.Valid) {β b₁ : ℝ} (hr : Room d β b₁) {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J : ℕ} {X : ℝ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hc : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card) (hK : cutC0 d β b₁ * (1 + Real.log n) ≤ K) (hKn : 4 * K ≤ n)
    (hJ1 : K ≤ 2 ^ J) (hJ2 : 2 ^ J < 2 * K)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) :
    ∃ (TB : ℕ) (eps : ℕ → ℝ) (epsK : ℝ) (b : ℕ → Fin n → ℝ),
      (TB : ℝ) ≤ burnC d β * (X + (G.edgeFinset.card : ℝ) / c * (1 + Real.log K)) ∧
      (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1 ∧
      WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b := by
  sorry

end StrongKDesign.ScaleChain

end
