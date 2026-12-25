import Designs.Model.GraphWeightStatement
import Designs.Model.LayeredSweepStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Weak `k`-designs with relative error

Bob queries only `U`, `k` times, and every outcome has the right probability up to a factor `1 ± ε`
(`ApproxDesign.IsRelativeDesign`).

* `RelKDesign`: every fixed schedule with `C log (n/ε)` disjoint connected windows; `C` depends on `q` and `k`.
* `RelRandomEdge`: random gates with any distribution of the pairs, in terms of the least weight of a cut.
* `RelRandomEdgeMatchedAdd`, `RelRandomEdgeMatched`: random edges of a connected graph, from a 2-design count for the
  same graph with a factor of order `log log n`. The 2-design may have additive or relative error.
* `WeakRelSweep`: a repeated sweep of a graph of bounded degree, with a constant that does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw IsWeakDesign)

/-- **Weak relative-error `k`-designs on every architecture.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that every
schedule on `n ≥ 2` sites with `K ≥ C log (n/ε)` disjoint consecutive windows has weak relative error `ε` of order
`k`. -/
def RelKDesign : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      HasWindows S K IsWindow → C * Real.log (n / ε) ≤ K →
      IsRelativeDesign (circuitLaw q S) k ε

/-- **Weak relative-error `k`-designs from random edges.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that for every
law `w` of the pairs on `n ≥ 2` sites whose cuts all have weight at least `c > 0`, `T ≥ (C / c) log (n/ε)` random gates
have weak relative error `ε` of order `k`. -/
def RelRandomEdge : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **From additive 2-error to relative `k`-error, random edges of any connected graph.** Let `ε ≤ 1/4`. If `T₂`
uniformly random edges of `G` form a weak `ε`-approximate 2-design, then `T ≥ C (1 + log (1 + log n)) T₂` of them form
a weak `k`-design with relative error `ε`, with `C` depending on `q` and `k` only. -/
def RelRandomEdgeMatchedAdd : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsWeakDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **The same with relative error in the hypothesis.** Let `ε ≤ 1/4`. If `T₂`
uniformly random edges of `G` have weak relative error `ε` of order 2, then `T ≥ C (1 + log (1 + log n)) T₂` of them
have weak relative error `ε` of order `k`, with `C` depending on `q` and `k` only. -/
def RelRandomEdgeMatched : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

namespace StrongKDesign.IntervalProj

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- The count of sweeps up to a constant: `k L log (1 + n / L) + log (1/ε)` with `L = log (2k)`. -/
def relCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + Real.log (1 / ε)

/-- **Weak `k`-designs in relative error from a fixed sweep.** The constant is chosen after `q, Δ, χ` and before
`k, n, G, B, ε`. -/
def WeakRelSweep : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      1 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → IsRelativeDesign (circuitLaw q S) k ε

end StrongKDesign.IntervalProj

end
