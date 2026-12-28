import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Sharp lower bounds for every circuit and for every law of random edges

Lower bounds for `k ≥ 2` whose leading term as `n → ∞` is reached by some circuit with `k = 2`. The circuits are arbitrary:
the schedule is fixed or random, and nothing is assumed about its graph. The numbers in brackets are for qubits.

**Every circuit.**

* `StrongDepthLowerSharp`: strong additive error, `log n / log m + log n / (2 L)` layers (`2.67 log n`), where
  `m = 2 q² / (q² + 1)` and `L = log ((q² + 1)/2)`. `TwoDesignPerfectMatchingsLower` (`Results/LowerBounds/TwoDesignsSharp`)
  is the case of random perfect matchings, with a second term for small `ε`.
* `StrongRelGatesLowerSharp`, `StrongRelDepthLowerSharp`: strong relative error, `2 n log q / L` gates per site or layers
  (`1.51 n`).

The bounds for weak additive and weak relative error are `GateCountLower` (`Results/LowerBounds/GateCount`) and
`RelativeGatesLowerSharp`, `RelativeDepthLowerSharp` (`Results/LowerBounds/WeakRelativeError`).

**Independent random edges.** Every gate acts on a pair of sites drawn with the same probabilities `w`; `w = reW G` is the
case of uniformly random edges of a graph `G`. Let `γ = (q² - 1)/(q² + 1)`. In gates per site the bounds are

* `RandomEdgeAdditiveLowerSharp`: weak additive error, `log n / (2 γ)` (`0.83 log n`);
* `RandomEdgeRelativeLowerSharp`: weak relative error, `log (n/ε) / γ` (`1.67 log (n/ε)`);
* `RandomEdgeStrongRelLowerSharp`: strong relative error, `2 n log q / γ` (`2.31 n`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign IsRelativeDesign IsStrongDesign IsStrongRelativeDesign scheduleLaw)

/-- **Every circuit, strong additive error, depth.** Let `η > 0` and `ε < 1`. For all large `n`, a circuit of `T` layers of
disjoint gates, with a fixed or random schedule, that is a strong `k`-design, `k ≥ 2`, with additive error `ε` has
`T ≥ (1 - η) (log n / log m + log n / (2 L))`, where `m = 2 q² / (q² + 1)` and `L = log ((q² + 1)/2)`. A layer need not touch
every site. How large `n` must be depends on `q`, `η` and `ε` only. -/
def StrongDepthLowerSharp : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → ε < 1 → ∃ n₀ : ℕ, ∀ (n k T : ℕ) (X : RandomSchedule n), n₀ ≤ n → 2 ≤ k →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → IsStrongDesign (scheduleLaw q X) k ε →
      (1 - η) * (Real.log n / Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) +
        Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T

/-- **Every circuit, strong relative error, number of gates.** If the circuit with the random schedule `X` is a strong
`k`-design, `k ≥ 2`, with relative error `ε` and `m` is the expected number of gates, then
`(2/(q² + 1))^(2m/n) ≤ (1 + ε) n (q² - 1)/(q^(2n) - 1)`. For fixed `ε` this is `m ≥ (1 - o(1)) n² log q / log ((q² + 1)/2)`. -/
def StrongRelGatesLowerSharp : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k → 0 ≤ ε →
    IsStrongRelativeDesign (scheduleLaw q X) k ε →
      (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * X.mean (fun S => (S.length : ℝ)) / n) ≤
        (1 + ε) * (n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1))

/-- **Every circuit, strong relative error, depth.** If the circuit consists of `T` layers of disjoint gates and is a strong
`k`-design, `k ≥ 2`, with relative error `ε`, then
`T ≥ (2 (n - 1) log q - log ((1 + ε) n)) / log ((q² + 1)/2)`. For qubits this is `1.51 n` to leading order. -/
def StrongRelDepthLowerSharp : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k → 0 ≤ ε →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → IsStrongRelativeDesign (scheduleLaw q X) k ε →
      (2 * ((n : ℝ) - 1) * Real.log q - Real.log ((1 + ε) * n)) / Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ T

/-- **Random edges, weak additive error.** Let `η > 0` and `ε < 1`. For all large `n` and all probabilities `w` of the pairs,
if `T` independent gates form a weak `k`-design, `k ≥ 2`, with additive error `ε`, then
`T ≥ (1 - η) (q² + 1)/(4 (q² - 1)) n log n`. How large `n` must be does not depend on `w`. A strong design is a weak one, so
the bound holds for strong additive error too. -/
def RandomEdgeAdditiveLowerSharp : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → ε < 1 → ∃ n₀ : ℕ, ∀ (n k T : ℕ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1), n₀ ≤ n → 2 ≤ k → IsWeakDesign (scheduleLaw q (randomEdges w h0 h1 T)) k ε →
      (1 - η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T

/-- **Random edges, weak relative error.** `RelativeDesignPairsLower` (`Results/LowerBounds/WeakRelativeError`) for all
probabilities `w` of the pairs: if `T` independent gates on `n ≥ 8 q` sites form a weak `k`-design, `k ≥ 2`, with relative
error `ε`, and `ρ^n ≤ ε ≤ 1` with `ρ² = 1 - ((q - 1)/(q + 1))⁴`, then `((q - 1)/(q + 1)) n (1 - 2γ/n)^T ≤ 3 ε` with
`γ = (q² - 1)/(q² + 1)`. -/
def RandomEdgeRelativeLowerSharp : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1),
    2 ≤ q → 8 * q ≤ n → 2 ≤ k → ε ≤ 1 → Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q (randomEdges w h0 h1 T)) k ε →
      ((q : ℝ) - 1) / (q + 1) * n * (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T ≤ 3 * ε

/-- **Random edges, strong relative error.** For all probabilities `w` of the pairs, if `T` independent gates on `n ≥ 2` sites
form a strong `k`-design, `k ≥ 2`, with relative error `ε`, then `(1 - 2γ/n)^T ≤ (1 + ε) n (q² - 1)/(q^(2n) - 1)` with
`γ = (q² - 1)/(q² + 1)`. For fixed `ε` this is `T ≥ (1 - o(1)) n² log q / γ`. -/
def RandomEdgeStrongRelLowerSharp : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1),
    2 ≤ q → 2 ≤ n → 2 ≤ k → 0 ≤ ε → IsStrongRelativeDesign (scheduleLaw q (randomEdges w h0 h1 T)) k ε →
      (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T ≤
        (1 + ε) * (n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1))

end StrongKDesign

end
