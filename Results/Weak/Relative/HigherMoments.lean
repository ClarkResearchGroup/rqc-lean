import Designs.Model.GraphWeightStatement
import Designs.Model.LayeredSweepStatement
import Designs.Model.MatchingStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Weak `k`-designs with relative error

Bob queries only `U`, `k` times, and every outcome has the right probability up to a factor `1 ± ε`
(`ApproxDesign.IsRelativeDesign`).

The constants of `RelKDesign`, `RelRandomEdge`, `RelMatching` and `RelMatchingRate` are explicit; the numerical factors in
front of `log q` are far from optimal. `RelMatchingRate` holds for `n ≥ n₀(q, r)`, with `n₀` not explicit. The constant of
`RelMatchingLinear` depends on `q` only and is not explicit. In the two
matched statements `C` depends on the local dimension `q` only, and in `WeakRelSweep` also on the degree bound `Δ` and the
number of layers `χ`. The dependence on `k` is explicit: through
`relCount k n ε = k min(L, n) + L log n + log(1/ε)` with `L = log(2k)`, or, in the two matched statements, through the factor
`log(2k) (k + log(1 + log n))`. The number of copies and the number of sites enter `relCount` as a sum: it is of order
`log n` for fixed `k`, and of order `k` for fixed `n`.

* `RelKDesign`: every fixed schedule that contains `4 · 10¹¹ log(q) relCount k n ε` disjoint windows. A window is a block of
  consecutive gates that connects all sites.
* `RelRandomEdge`: random gates with any distribution of the pairs, in terms of the least weight of a cut.
* `RelMatching`: `3 · 10¹² log(q) relCount k n ε` independent random matchings of all sites.
* `RelMatchingRate`: the same with the coefficient `1 / log (1/r)` of `log (1/ε)`, for every `r > 2 / (q² + 1)` and many
  sites.
* `RelMatchingLinear`: for `k⁸ ≤ qⁿ`, of order `k + log n` random matchings, without the factor `log (2k)`.
  One-dimensional brickwork does not need this factor either, for any `k`: `RelBrickworkLinear` in
  `HigherMomentsBrickwork.lean`. For random gates, and for fixed circuits that repeat all edges of a graph,
  `HigherMomentsBoundary.lean` replaces it by a factor that depends on the boundaries of small sets of sites.
* `RelRandomEdgeMatchedAdd`, `RelRandomEdgeMatched`: random edges of a connected graph, from a 2-design count for the
  same graph with a factor of order `log(2k) (k + log log n)`. The 2-design may have additive or relative error.
* `WeakRelSweep`: a repeated sweep of a graph of bounded degree, a special case of `RelKDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw scheduleLaw IsWeakDesign)

/-- The number of windows in `RelKDesign`, without its constant: `k min(L, n) + L log n + log(1/ε)` with `L = log(2k)`. -/
def relCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * min (Real.log (2 * k)) n + Real.log (2 * k) * Real.log n + Real.log (1 / ε)

/-- **Weak relative-error `k`-designs on every architecture.** For `q ≥ 2` and `k ≥ 1`, every fixed schedule on `n ≥ 2`
sites that contains `K ≥ 4 · 10¹¹ log(q) (k min(L, n) + L log n + log(1/ε))` disjoint windows, where `L = log(2k)`, is a weak
`k`-design with relative error `ε ≤ 1`. A window is a block of consecutive gates that connects all `n` sites; the gates
between the windows are arbitrary. -/
def RelKDesign : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S K IsWindow → 4 * 10 ^ 11 * Real.log q * relCount k n ε ≤ K →
    IsRelativeDesign (circuitLaw q S) k ε

/-- **Weak relative-error `k`-designs from random edges.** Each gate acts on a pair of sites drawn independently from
a probability distribution `w`. Let `q ≥ 2` and `k ≥ 1`. If for every nonempty proper set of sites a gate has exactly one
end in the set with probability at least `c > 0`, then `T ≥ (2 · 10¹² log(q) / c) (k min(L, n) + L log n + log(1/ε))` gates,
where `L = log(2k)`, form a weak `k`-design with relative error `ε ≤ 1`. -/
def RelRandomEdge : Prop :=
  ∀ (q k n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c →
    IsCutBoundE w c → 2 * 10 ^ 12 * Real.log q / c * relCount k n ε ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Weak relative-error `k`-designs from independent random matchings.** Each layer is a uniformly random maximum
matching of the `n` sites with independent Haar gates; one site is idle when `n` is odd. For `q ≥ 2`, `k ≥ 1` and `n ≥ 2`,
`T ≥ 3 · 10¹² log(q) (k min(L, n) + L log n + log(1/ε))` layers, where `L = log(2k)`, form a weak `k`-design with relative error
`ε ≤ 1`. -/
def RelMatching : Prop :=
  ∀ (q k n T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    3 * 10 ^ 12 * Real.log q * relCount k n ε ≤ T →
    IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **The dependence on `ε` for random matchings.** For every `r > 2 / (q² + 1)` and all large `n`,
`4 · 10¹² log(q) (k min(L, n) + L log n) + log(1/ε) / log(1/r)` layers, where `L = log(2k)`, form a weak `k`-design with relative
error `ε ≤ 1`. How large `n` must be depends on `q` and `r` only, not on `k` or `ε`. -/
def RelMatchingRate : Prop :=
  ∀ (q : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 → ∀ T : ℕ,
      4 * 10 ^ 12 * Real.log q * relCount k n 1 + Real.log (1 / ε) / Real.log (1 / r) ≤ T →
      IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Random matchings without the factor `log (2k)`.** For every `r > 2 / (q² + 1)` and all large `n`,
`C (k + log n) + log(1/ε) / log(1/r)` layers form a weak `k`-design with relative error `ε ≤ 1`, if `k⁸ ≤ qⁿ`. `C` depends
on `q` only, and how large `n` must be depends on `q` and `r` only. -/
def RelMatchingLinear : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 →
    ∃ n₀ : ℕ, ∀ (n k T : ℕ) (ε : ℝ), n₀ ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 →
      C * (k + Real.log n) + Real.log (1 / ε) / Real.log (1 / r) ≤ T →
      IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **From a weak 2-design with additive error to a weak `k`-design with relative error**, random edges of any
connected graph. If `T₂` uniformly random edges of `G` form a weak 2-design with additive error `ε ≤ 1/4`, then
`T ≥ C log(2k) (k + log (1 + log n)) T₂` of them form a weak `k`-design with relative error `ε`, the same `ε`, for
every `k ≥ 1`. `C` depends on `q` only. -/
def RelRandomEdgeMatchedAdd : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsWeakDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (Real.log (2 * k) * (k + Real.log (1 + Real.log n))) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **From a weak 2-design to a weak `k`-design, both with relative error**, random edges of any connected graph. If
`T₂` uniformly random edges of `G` form a weak 2-design with relative error `ε ≤ 1/4`, then
`T ≥ C log(2k) (k + log (1 + log n)) T₂` of them form a weak `k`-design with relative error `ε`, for every `k ≥ 1`.
`C` depends on `q` only. This is a special case of `RelRandomEdgeMatchedAdd`. -/
def RelRandomEdgeMatched : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 / 4 → G.Connected →
      IsRelativeDesign (randomEdgeLaw q (reW G) T₂) 2 ε →
      C * (Real.log (2 * k) * (k + Real.log (1 + Real.log n))) * T₂ ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

end StrongKDesign

namespace StrongKDesign.IntervalProj

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak `k`-designs with relative error from a repeated sweep.** Let `G` be connected with maximum degree at most
`Δ`, and let the sweep `B` contain every edge of `G` exactly once, in at most `χ` layers of disjoint gates. A circuit
that contains `t ≥ C (k min(L, n) + L log n + log(1/ε))`, `L = log(2k)`, consecutive repetitions of `B`, with arbitrary gates
before and after them, is a weak `k`-design with relative error `ε ≤ 1`, for every `k ≥ 1`. The constant `C` depends
on `q`, `Δ` and `χ` only, not on `k`, `n`, `G`, `B` or `ε`. This is a special case of `RelKDesign`, where the
constant depends on `q` only. -/
def WeakRelSweep : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      1 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → IsRelativeDesign (circuitLaw q S) k ε

end StrongKDesign.IntervalProj

end
