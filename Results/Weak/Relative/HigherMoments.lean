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

* `RelKDesign`: every fixed schedule that contains `C log (n/ε)` disjoint windows. A window is a block of consecutive
  gates that connects all sites. `C` depends on `q` and `k` and is only shown to exist.
* `RelRandomEdge`: random gates with any distribution of the pairs, in terms of the least weight of a cut.
* `RelRandomEdgeMatchedAdd`, `RelRandomEdgeMatched`: random edges of a connected graph, from a 2-design count for the
  same graph with a factor of order `log log n`. The 2-design may have additive or relative error.
* `WeakRelSweep`: a repeated sweep of a graph of bounded degree, with a constant that does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw IsWeakDesign)

/-- **Weak relative-error `k`-designs on every architecture.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that
every fixed schedule on `n ≥ 2` sites that contains `K ≥ C log (n/ε)` disjoint windows is a weak `k`-design with
relative error `ε ≤ 1`. A window is a block of consecutive gates that connects all `n` sites; the gates between the
windows are arbitrary. `C` does not depend on `n`, the schedule or `ε`. -/
def RelKDesign : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      HasWindows S K IsWindow → C * Real.log (n / ε) ≤ K →
      IsRelativeDesign (circuitLaw q S) k ε

/-- **Weak relative-error `k`-designs from random edges.** Each gate acts on a pair of sites drawn independently from
a probability distribution `w`. For all `q ≥ 2` and `k ≥ 1` there is `C` such that, if for every nonempty proper set
of sites a gate has exactly one end in the set with probability at least `c > 0`, then `T ≥ (C / c) log (n/ε)` gates
form a weak `k`-design with relative error `ε ≤ 1`. `C` does not depend on `n`, `w`, `c` or `ε`. -/
def RelRandomEdge : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **From a weak 2-design with additive error to a weak `k`-design with relative error**, random edges of any
connected graph. If `T₂` uniformly random edges of `G` form a weak 2-design with additive error `ε ≤ 1/4`, then
`T ≥ C (1 + log (1 + log n)) T₂` of them form a weak `k`-design with relative error `ε`, the same `ε`. `C` depends on
`q` and `k` only. -/
def RelRandomEdgeMatchedAdd : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsWeakDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **From a weak 2-design to a weak `k`-design, both with relative error**, random edges of any connected graph. If
`T₂` uniformly random edges of `G` form a weak 2-design with relative error `ε ≤ 1/4`, then
`T ≥ C (1 + log (1 + log n)) T₂` of them form a weak `k`-design with relative error `ε`. `C` depends on `q` and `k`
only. This is a special case of `RelRandomEdgeMatchedAdd`. -/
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

/-- The number of sweeps in `WeakRelSweep`, without its constant: `k ℓ log(1 + n/ℓ) + log(1/ε)` with `ℓ = log(2k)`. -/
def relCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + Real.log (1 / ε)

/-- **Weak `k`-designs with relative error from a repeated sweep.** Let `G` be connected with maximum degree at most
`Δ`, and let the sweep `B` contain every edge of `G` exactly once, in at most `χ` layers of disjoint gates. A circuit
that contains `t ≥ C (k log(2k) log(1 + n/log(2k)) + log(1/ε))` consecutive repetitions of `B`, with arbitrary gates
before and after them, is a weak `k`-design with relative error `ε ≤ 1`, for every `k ≥ 1`. The constant `C` depends
on `q`, `Δ` and `χ` only, not on `k`, `n`, `G`, `B` or `ε`. -/
def WeakRelSweep : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      1 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → IsRelativeDesign (circuitLaw q S) k ε

end StrongKDesign.IntervalProj

end
