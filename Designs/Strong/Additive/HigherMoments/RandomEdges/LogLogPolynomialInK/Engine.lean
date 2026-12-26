import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ScaleRecursion
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.LevelStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Weights

/-!
# Decay of the global entropy, with an explicit number of gates

The recursion over the cut levels `κ = 2^l c`, `l = J, …, 0`, for the potential of `LevelStep.lean`. Level `l` runs for
about `(E/κ) (Lc + log r(l+1) - log r(l)) / stepRate` gates, `r(l)` the number of classes. The sum of these durations
over the levels is `(E/c)` times a constant plus `X` times the logarithm of the number of levels that matter, which is
of order `log (1 + log n)`.

## Main results

* `level_induction`: the induction over the levels for real sequences, with a factor two at each change of level.
* `engine_decay_explicit`: `y N ≤ v` for every `N ≥ engineCount`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- The induction over the levels `l = J, …, 0`, for real sequences. `W l t` is the potential of level `l` at time `t`.
Level `l` runs for `s l` steps, decreases by the factor `1 - a l` per step up to an error `C₆ r l` (`hstep`), and a
passage to the next level costs a factor two and `C₅ r (l + 1)` (`hchange`). -/
theorem level_induction {J TB N : ℕ} (hJ : 1 ≤ J) {W : ℕ → ℕ → ℝ} {a r : ℕ → ℝ} {s : ℕ → ℕ}
    {C₆ C₅ B₀ D v : ℝ} (hC₆ : 0 ≤ C₆) (hC₅ : 0 ≤ C₅) (hB₀ : 0 ≤ B₀) (hD : 0 ≤ D) (hr : ∀ l, 0 ≤ r l)
    (ha : ∀ l ≤ J, a l ≤ 1)
    (hstep : ∀ l, 1 ≤ l → l ≤ J → ∀ t, TB ≤ t → t < N → W l (t + 1) ≤ (1 - a l) * W l t + a l * (C₆ * r l))
    (hstep0 : ∀ t, TB ≤ t → t < N → W 0 (t + 1) ≤ (1 - a 0) * W 0 t + a 0 * B₀)
    (hchange : ∀ l < J, ∀ t, TB ≤ t → t ≤ N → W l t ≤ 2 * W (l + 1) t + C₅ * r (l + 1))
    (hcrude : ∀ t, TB ≤ t → t ≤ N → W J t ≤ D)
    (hsJ : Real.exp (-(a J * s J)) * D ≤ C₆ * r J)
    (hs : ∀ l, 1 ≤ l → l < J → Real.exp (-(a l * s l)) * ((4 * C₆ + C₅) * r (l + 1)) ≤ C₆ * r l)
    (hs0 : Real.exp (-(a 0 * s 0)) * ((4 * C₆ + C₅) * r 1) ≤ v / 2) (hB₀v : B₀ ≤ v / 2)
    (hN : TB + ∑ l ∈ range (J + 1), s l ≤ N) : W 0 N ≤ v := by
  sorry

/-- **Decay of the global entropy.** `c` is a lower bound on all cuts, `E` the number of edges, `K ≤ n/4` a size cut-off
of order at least `1 + log n + log (1/v)`, and `X` bounds `E/c` and `(E/κ) log |classes G κ|` for all `c ≤ κ ≤ E`. After
`engineCount` gates the global relative entropy is at most `v`. -/
theorem engine_decay_explicit {d : DC} {M : ℕ} (hd : TreeValid d M) {β b₁ : ℝ} (hr : Room d β b₁) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Y : TreeData d M G) {c K : ℕ} {v X : ℝ} (hn : 3 ≤ n)
    (hconn : G.Connected) (hc : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card)
    (hcn : c * n ≤ 2 * G.edgeFinset.card) (hv : 0 < v) (hv1 : v ≤ 1)
    (hK : cutC d β b₁ * (1 + Real.log n + Real.log (1 / v)) ≤ K) (hKn : 4 * K ≤ n)
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
      (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    (hXc : (G.edgeFinset.card : ℝ) / c ≤ X) {N : ℕ}
    (hN : engineCount d β b₁ K n ((G.edgeFinset.card : ℝ) / c) X v ≤ N) : Y.y N ≤ v := by
  sorry

end StrongKDesign.ScaleChain

end
