import Designs.ApproxDesign.Additive
import Designs.ApproxDesign.MomentOrder
import Designs.ApproxDesign.StrongMono
import Designs.Graphs.EdgeWeight
import Designs.Graphs.GridDAdj
import Designs.Graphs.GridDBrick
import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.ErrorDependence.Proof
import Designs.LowerBounds.EveryCircuitDepth.Proof
import Designs.LowerBounds.EveryCircuitStrongRel.Proof
import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.RandomEdgeSharp.Additive
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.WeakAdditiveBrickwork.Proof
import Designs.LowerBounds.WeakRelative.Proof
import Designs.Model.RandomEdgeUniform
import Designs.Model.TwoQueries.WindowLists
import Designs.Operational.AdditiveFromRelative
import Designs.Operational.Graph
import Designs.Operational.Strong
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.Strong.Relative.BrickworkNorm
import Designs.Strong.Relative.BurnIn
import Designs.Strong.Relative.Matchings.Design
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.HigherMoments.Brickwork.Layers
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import Designs.Weak.Relative.HigherMoments.Steps.Laws
import Designs.KCopies.Step2GatesToRegion.ParityLayers
import Designs.KCopies.TwoHalves.Lift
import Misc.Designs.Sharpenings.GridStrongAdd.Proof
import Misc.Designs.Sharpenings.GridWeak.Final
import Misc.Designs.Sharpenings.HubCircuit.Proof
import Misc.Designs.Sharpenings.Sharp1D.Proof
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Matchings
import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsFinal

/-!
# Leading constants of the depth: both bounds as `n → ∞`

Entries of Table 3 of `docs/27_12_design_summary.tex` as single statements. A constant `c` in front of `log n` means: for
every `η > 0` and all large `n`, `(1 - η) c log n` layers are necessary and `(1 + η) c log n` layers are enough. All
statements hold for every local dimension `q ≥ 2`; the numbers in brackets are for qubits. Throughout
`λ = log ((q² + 1)/2)` and `ℓ = log ((q² + 1)/(2 q))`.

Weak additive error means here the diamond norm between the `k`-copy channels (`DiamondLe`), so the queries to `U` are made
in parallel. This makes the lower bounds stronger than for adaptive queries. The norm is not halved: the error `δ` is
smaller than `2` for every nontrivial statement.

## Weak additive error

* `WeakAdditiveGatesLower`, `WeakAdditiveLayersLower`: every circuit, fixed or random, needs `n (log n - C)/(4 λ)` gates and
  `(log n - C)/(2 λ)` layers, with the explicit constant `C = gateConst q (δ/2)`. A layer has at most `n/2` gates
  (`OrderLower.two_mul_card_le_of_isLayered`), so the second bound follows from the first.
* `WeakAdditiveLayersSharp`: `log n/(2 λ)` layers (`0.55 log n`) are necessary for every circuit and enough for random
  perfect matchings. `WeakAdditiveGatesSharp`: the same for `n log n/(4 λ)` gates (`0.27 n log n`).
* `GridWeakAdditiveLowerAnyOrder`: brickwork on a grid of any dimension, any order of the layers and any `k ≥ 2`.
* `RandomGatesWeakAdditiveSharp`: independent gates on random pairs of sites need `(q² + 1)/(4 (q² - 1)) n log n` gates
  (`0.42 n log n`) for every distribution of the pair, and this is enough for the uniform one.
  `FastestGraphWeakAdditive`: the same for the random edges of a graph; the complete graph reaches the minimum.

## Weak relative error

* `BrickworkWeakRelLower`: one-dimensional brickwork needs depth `(log n - log 224)/ℓ - 2`, for even and odd `n` and every
  `k ≥ 2`. `BrickworkWeakRelConstant`: the depth is `log n/ℓ` (`4.48 log n`) to leading order, for every `k ≥ 2`.
* `GridWeakRelLargeQ`: brickwork on a grid of dimension at least 2, `k = 2`. As `q → ∞` the depth is `log n/λ` to leading
  order.

## Strong error

* `StrongRelGatesSharp`: relative error, `n² log q/λ` gates (`0.76 n²`), reached by random perfect matchings.
* `FewestGatesStrongAdditive`: additive error. Some fixed circuit has `n log n/(4 λ)` gates (`0.27 n log n`), the minimum.
  Random perfect matchings need `(1 + 2 λ/log m) n log n/(4 λ)`, `m = 2 q²/(q² + 1)` (`1.34 n log n`).
* `FewestGatesNotRelative`: such a circuit has less than a third of the gates of random perfect matchings, but it is not a
  design with relative error at most `1/4`, weak or strong.
* `GridStrongAddLargeQ`: brickwork on a grid with side `L` in `D` dimensions. As `q → ∞` the depth is `D L` to leading
  order, so `2 √n` in two dimensions.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (DiamondLe IsRelativeDesign IsStrongDesign IsStrongRelativeDesign IsWeakDesign circuitLaw randomEdgeLaw
  scheduleLaw)

/-! ## Statements: weak additive error -/

/-- The constant in the lower bounds on the number of gates, `log (16 q (q² + 1) (q - 1)⁻³ log (3/(1 - ε)))`. -/
def gateConst (q : ℕ) (ε : ℝ) : ℝ :=
  Real.log (16 * q * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) - 1) ^ 3 * Real.log (3 / (1 - ε)))

/-- **Weak additive error, number of gates.** A circuit with a fixed or random schedule of at most `L` gates whose error for
`k ≥ 2` parallel queries to `U` is at most `δ < 2` has `L ≥ n (log n - C)/(4 log ((q² + 1)/2))`, `C = gateConst q (δ/2)`. -/
def WeakAdditiveGatesLower : Prop :=
  ∀ (n q k L : ℕ) (X : RandomSchedule n) (δ : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k → δ < 2 →
    (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) → DiamondLe (scheduleLaw q X) (fun _ : Fin k => Query.fwd) δ →
      n * (Real.log n - gateConst q (δ / 2)) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ L

/-- **Weak additive error, number of layers.** A circuit of `T` layers of disjoint gates, with a fixed or random schedule,
whose error for `k ≥ 2` parallel queries to `U` is at most `δ < 2` has
`T ≥ (log n - C)/(2 log ((q² + 1)/2))`, `C = gateConst q (δ/2)`. -/
def WeakAdditiveLayersLower : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (δ : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k → δ < 2 →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → DiamondLe (scheduleLaw q X) (fun _ : Fin k => Query.fwd) δ →
      (Real.log n - gateConst q (δ / 2)) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T

/-- **Weak additive error, the smallest number of layers**: `log n/(2 log ((q² + 1)/2))` to leading order. No circuit, fixed
or random, has fewer layers, for any `k ≥ 2`. For `k = 2` random perfect matchings reach it. -/
def WeakAdditiveLayersSharp : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → δ < 2 → ∃ n₀ : ℕ,
    (∀ (n k T : ℕ) (X : RandomSchedule n), n₀ ≤ n → 2 ≤ k → (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) →
      DiamondLe (scheduleLaw q X) (fun _ : Fin k => Query.fwd) δ →
        (1 - η) * (Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T) ∧
    ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T →
      (∀ ω, IsLayered ((matchingSchedule n T).sched ω).get T) ∧
        DiamondLe (scheduleLaw q (matchingSchedule n T)) (fun _ : Fin 2 => Query.fwd) δ

/-- **Weak additive error, the smallest number of gates**: `n log n/(4 log ((q² + 1)/2))` to leading order. No circuit, fixed
or random, has fewer gates, for any `k ≥ 2`. For `k = 2` random perfect matchings reach it. -/
def WeakAdditiveGatesSharp : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → δ < 2 → ∃ n₀ : ℕ,
    (∀ (n k L : ℕ) (X : RandomSchedule n), n₀ ≤ n → 2 ≤ k → (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) →
      DiamondLe (scheduleLaw q X) (fun _ : Fin k => Query.fwd) δ →
        (1 - η) * (n * Real.log n / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ L) ∧
    ∀ n : ℕ, n₀ ≤ n → Even n → ∃ T : ℕ,
      (∀ ω, (((matchingSchedule n T).sched ω).length : ℝ) ≤
        (1 + η) * (n * Real.log n / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)))) ∧
        DiamondLe (scheduleLaw q (matchingSchedule n T)) (fun _ : Fin 2 => Query.fwd) δ

/-- **Weak additive error, brickwork on the grid of side `L` in `D` dimensions**, any order `σ` of the layers, any `k ≥ 2`:
at least `log n/(2 log ((q² + 1)/2))` layers to leading order, `n = L^D`. -/
def GridWeakAdditiveLowerAnyOrder : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → δ < 2 → ∃ n₀ : ℕ, ∀ (L D T k : ℕ) (σ : ℕ → Fin D × Fin 2),
    n₀ ≤ L ^ D → 2 ≤ k → DiamondLe (circuitLaw q (brickwork L D T σ).get) (fun _ : Fin k => Query.fwd) δ →
      (1 - η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T

/-- **Independent gates on random pairs of sites, weak additive error**: `(q² + 1)/(4 (q² - 1)) n log n` gates to leading
order. They are necessary for all probabilities `w` of the pairs and every `k ≥ 2`. For `k = 2` they are enough if the pairs
are uniformly random. How large `n` must be does not depend on `w`. -/
def RandomGatesWeakAdditiveSharp : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → δ < 2 → ∃ n₀ : ℕ,
    (∀ (n k T : ℕ) (w : Edge n → ℝ), n₀ ≤ n → 2 ≤ k → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
      DiamondLe (randomEdgeLaw q w T) (fun _ : Fin k => Query.fwd) δ →
        (1 - η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T) ∧
    ∀ n T : ℕ, n₀ ≤ n → (1 + η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T →
      DiamondLe (randomEdgeLaw q (unifW n) T) (fun _ : Fin 2 => Query.fwd) δ

/-- **The fastest graph, weak additive error.** Independent gates on uniformly random edges of a graph `G`: at least
`(q² + 1)/(4 (q² - 1)) n log n` gates to leading order, for every graph with an edge and every `k ≥ 2`. For `k = 2` the
complete graph reaches this. -/
def FastestGraphWeakAdditive : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → δ < 2 → ∃ n₀ : ℕ,
    (∀ (n k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n₀ ≤ n → 2 ≤ k → 0 < reE G →
      DiamondLe (randomEdgeLaw q (reW G) T) (fun _ : Fin k => Query.fwd) δ →
        (1 - η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T) ∧
    ∀ n T : ℕ, n₀ ≤ n → (1 + η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T →
      DiamondLe (randomEdgeLaw q (reW (⊤ : SimpleGraph (Fin n))) T) (fun _ : Fin 2 => Query.fwd) δ

/-! ## Statements: weak relative error -/

/-- **One-dimensional brickwork, weak relative error, lower bound**, open ends, any `n`, either type of first layer: a
`k`-design, `k ≥ 2`, with relative error `ε ≤ 1` has depth `T ≥ (log n - log 224)/log ((q² + 1)/(2 q)) - 2`. -/
def BrickworkWeakRelLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε ≤ 1 → IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
    (Real.log n - Real.log 224) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) - 2 ≤ T

/-- **One-dimensional brickwork, weak relative error, the leading constant**: for every fixed `k ≥ 2` and `ε`, the smallest
depth is `log n/log ((q² + 1)/(2 q))` to leading order as `n → ∞`. The constant does not depend on `k`. -/
def BrickworkWeakRelConstant : Prop :=
  ∀ (q k : ℕ) (η ε : ℝ), 2 ≤ q → 2 ≤ k → 0 < η → 0 < ε → ε ≤ 1 → ∃ n₀ : ℕ, ∀ n s T : ℕ, n₀ ≤ n →
    (IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      (1 - η) * (Real.log n / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T) ∧
    ((1 + η) * (Real.log n / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T →
      IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε)

/-- **Brickwork on a grid, weak relative error, `q → ∞`.** For `κ > 0` and all large `q` the following holds for brickwork on
the grid in `D ≥ 2` dimensions if the two layers of each direction follow each other, for every fixed error `ε ≤ 1` and all
large sides `L`; `n = L^D`. Depth `(1 + κ) log n/log ((q² + 1)/2)` gives a 2-design, and a `k`-design, `k ≥ 2`, has depth at
least `(1 - κ) log n/log ((q² + 1)/2)`. -/
def GridWeakRelLargeQ : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ q₀ : ℕ, ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), q₀ ≤ q → 2 ≤ D → IsBrickOrder D σ →
    (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) → 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
      (∀ k : ℕ, 2 ≤ k → IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε →
        (1 - κ) * (Real.log ((L : ℝ) ^ D) / Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T) ∧
      ((1 + κ) * (Real.log ((L : ℝ) ^ D) / Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T →
        IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε)

/-! ## Statements: strong error -/

/-- **Strong relative error, the smallest number of gates**: `n² log q/log ((q² + 1)/2)` to leading order. The lower bound is
for the mean number of gates of every circuit, fixed or random, and every `k ≥ 2`. For `k = 2` random perfect matchings
reach it. -/
def StrongRelGatesSharp : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ε ≤ 1 → ∃ n₀ : ℕ,
    (∀ (n k : ℕ) (X : RandomSchedule n), n₀ ≤ n → 2 ≤ k → IsStrongRelativeDesign (scheduleLaw q X) k ε →
      (1 - η) * ((n : ℝ) ^ 2 * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ X.mean fun S => (S.length : ℝ)) ∧
    ∀ n : ℕ, n₀ ≤ n → ∃ T : ℕ,
      (∀ ω, (((matchingSchedule n T).sched ω).length : ℝ) ≤
        (1 + η) * ((n : ℝ) ^ 2 * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / 2))) ∧
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

/-- **Strong additive error, the smallest number of gates**, `n = 2^D` sites, `Y = n log n/(4 log ((q² + 1)/2))`.
A fixed circuit with at most `(1 + η) Y` gates is a 2-design. Every design has at least `(1 - η) Y` gates. Random perfect
matchings (`T` layers of `n/2` gates) that form a design have at least `(1 - η) (1 + 2 log ((q² + 1)/2)/log m) Y` gates, where
`m = 2 q²/(q² + 1)`. -/
def FewestGatesStrongAdditive : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ε < 1 → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    (∃ (L : ℕ) (S : Fin L → Edge (2 ^ D)),
      (L : ℝ) ≤ (1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ∧
        IsStrongDesign (circuitLaw q S) 2 ε) ∧
    (∀ (k L : ℕ) (X : RandomSchedule (2 ^ D)), 2 ≤ k → (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) →
      IsStrongDesign (scheduleLaw q X) k ε →
        (1 - η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ L) ∧
    ∀ k T : ℕ, 2 ≤ k → IsStrongDesign (scheduleLaw q (matchingSchedule (2 ^ D) T)) k ε →
      (1 - η) * (1 + 2 * Real.log (((q : ℝ) ^ 2 + 1) / 2) / Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1))) *
        ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ ((T * (2 ^ D / 2) : ℕ) : ℝ)

/-- **The circuit with the fewest gates for strong additive error is not the best one for relative error.** For large
`n = 2^D` some fixed circuit is a strong 2-design with additive error `ε` and has at most a third of the gates of any strong
design from random perfect matchings. The same circuit is not a `k`-design, `k ≥ 2`, with relative error at most `1/4`,
neither a weak nor a strong one. Random perfect matchings have the fewest gates for weak additive error
(`WeakAdditiveGatesSharp`), weak relative error (`RelativeDesignMatchingsSharp`, `RelativeGatesLowerSharp`) and strong
relative error (`StrongRelGatesSharp`). For weak additive error the circuit is as good as the matchings, to leading
order, because every strong design is a weak one. -/
def FewestGatesNotRelative : Prop :=
  ∀ (q : ℕ) (ε : ℝ), 2 ≤ q → 0 < ε → ε < 1 → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ (L : ℕ) (S : Fin L → Edge (2 ^ D)), IsStrongDesign (circuitLaw q S) 2 ε ∧
      (∀ k T : ℕ, 2 ≤ k → IsStrongDesign (scheduleLaw q (matchingSchedule (2 ^ D) T)) k ε → 3 * L ≤ T * (2 ^ D / 2)) ∧
      ∀ (k : ℕ) (ε' : ℝ), 2 ≤ k → ε' ≤ 1 / 4 →
        ¬ IsRelativeDesign (circuitLaw q S) k ε' ∧ ¬ IsStrongRelativeDesign (circuitLaw q S) k ε'

/-- **Brickwork on a grid, strong additive error, `q → ∞`.** For `κ > 0` and all large `q` the following holds for brickwork
on the grid of side `L` in `D ≥ 1` dimensions, any order `σ` of the layers, if `L` is large. Depth `(D + κ) L` gives a strong
2-design with error `ε`. At depth `(D - κ) L` the circuit is not a strong `k`-design with error `1 - δ`, for any `k ≥ 2`.
For `D = 2` the depth is `2 √n` to leading order, `n = L²`. -/
def GridStrongAddLargeQ : Prop :=
  ∀ (D : ℕ) (κ : ℝ), 1 ≤ D → 0 < κ → ∃ q₀ : ℕ, ∀ (q : ℕ) (σ : ℕ → Fin D × Fin 2) (ε δ : ℝ), q₀ ≤ q → IsBrickOrder D σ →
    0 < ε → 0 < δ → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
      (((D : ℝ) + κ) * L ≤ T → IsStrongDesign (circuitLaw q (brickwork L D T σ).get) 2 ε) ∧
      ((T : ℝ) ≤ ((D : ℝ) - κ) * L → ∀ k : ℕ, 2 ≤ k →
        ¬ IsStrongDesign (circuitLaw q (brickwork L D T σ).get) k (1 - δ))

namespace ConstantsTable

/-! ## Parallel queries: from the diamond norm to measurements -/

section Parallel

open ApproxDesign (measureLaw queryMoment queryMoment_isHermitian queryOutput queryPow re_trace_mul_queryMoment
  tensorPow tensorPow_kronecker_one traceNorm trace_queryMoment)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- `t + 1` copies and a reference system, split into the first `t` copies with the reference and the last copy. -/
def lastCopy (ι R : Type) (t : ℕ) : (Fin (t + 1) → ι) × R ≃ ((Fin t → ι) × R) × ι where
  toFun a := ((fun k => a.1 k.castSucc, a.2), a.1 (Fin.last t))
  invFun b := (Fin.snoc (α := fun _ => ι) b.1.1 b.2, b.1.2)
  left_inv a := Prod.ext (Fin.snoc_init_self (α := fun _ => ι) a.1) rfl
  right_inv b := by
    refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) ?_
    · exact Fin.snoc_castSucc (α := fun _ => ι) b.2 b.1.1 k
    · exact Fin.snoc_last (α := fun _ => ι) b.2 b.1.1

omit [Fintype ι] [DecidableEq ι] in
/-- `U^{⊗(t+1)} ⊗ 1` is `(U^{⊗t} ⊗ 1) ⊗ U` after the last copy is split off. -/
theorem kronecker_succ {R : Type} [DecidableEq R] (U : Matrix ι ι ℂ) :
    queryPow (fun _ : Fin (t + 1) => Query.fwd) U ⊗ₖ (1 : Matrix R R ℂ) =
      ApproxDesign.join (lastCopy ι R t) (queryPow (fun _ : Fin t => Query.fwd) U ⊗ₖ (1 : Matrix R R ℂ)) U := by
  ext a b
  have h : (∏ k : Fin (t + 1), U (a.1 k) (b.1 k)) * (1 : Matrix R R ℂ) a.2 b.2 =
      (∏ k : Fin t, U (a.1 k.castSucc) (b.1 k.castSucc)) * (1 : Matrix R R ℂ) a.2 b.2 *
        U (a.1 (Fin.last t)) (b.1 (Fin.last t)) := by
    rw [Fin.prod_univ_castSucc]
    ring
  exact h

/-- Every measurement after `t` parallel queries to `U` has total variation distance at most `δ/2` from its Haar value. -/
def ParallelTVLe (ν : Measure (UG ι)) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ (R Ω : Type) [Fintype R] [DecidableEq R] [Fintype Ω] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ), X.PosSemidef → X.trace = 1 → (∀ o, (M o).PosSemidef) →
    ∑ o, M o = 1 →
      ∑ o, |(∫ U : UG ι, (M o * queryOutput (fun _ : Fin t => Query.fwd) X (U : Matrix ι ι ℂ)).trace.re ∂ν) -
        ∫ U : UG ι, (M o * queryOutput (fun _ : Fin t => Query.fwd) X (U : Matrix ι ι ℂ)).trace.re ∂haar ι| ≤ δ

theorem parallelTVLe_of_diamondLe {ν : Measure (UG ι)} [IsProbabilityMeasure ν] {δ : ℝ}
    (h : DiamondLe ν (fun _ : Fin t => Query.fwd) δ) : ParallelTVLe ν t δ := by
  intro R Ω _ _ _ X M hX hX1 hM hM1
  have hA := (queryMoment_isHermitian ν (fun _ : Fin t => Query.fwd) hX.1).sub
    (queryMoment_isHermitian (haar ι) (fun _ : Fin t => Query.fwd) hX.1)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_))
    ((ApproxDesign.sum_abs_trace_le_traceNorm hA hM hM1).trans (h R X hX hX1))
  have e1 := re_trace_mul_queryMoment ν (fun _ : Fin t => Query.fwd) (M o) X
  have e2 := re_trace_mul_queryMoment (haar ι) (fun _ : Fin t => Query.fwd) (M o) X
  rw [← e1, ← e2, Matrix.mul_sub, trace_sub, Complex.sub_re]

/-- A measurement after `t` queries is a measurement after `t + 1` queries that ignores the last copy. -/
theorem ParallelTVLe.of_succ [Nonempty ι] {ν : Measure (UG ι)} {δ : ℝ} (h : ParallelTVLe ν (t + 1) δ) :
    ParallelTVLe ν t δ := by
  intro R Ω _ _ _ X M hX hX1 hM hM1
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨τ, hτ, hτ1⟩ : ∃ τ : Matrix ι ι ℂ, τ.PosSemidef ∧ τ.trace = 1 :=
    ⟨Matrix.diagonal (Pi.single i 1), PosSemidef.diagonal (Pi.single_nonneg.2 zero_le_one), by simp [trace_diagonal]⟩
  have h1 := h R Ω (ApproxDesign.join (lastCopy ι R t) X τ) (fun o => ApproxDesign.join (lastCopy ι R t) (M o) 1)
    ((hX.kronecker hτ).submatrix (lastCopy ι R t)) (by rw [ApproxDesign.join_trace, hX1, hτ1, one_mul])
    (fun o => ((hM o).kronecker PosSemidef.one).submatrix (lastCopy ι R t))
    (by rw [ApproxDesign.join_sum, hM1, ApproxDesign.join_one])
  have key : ∀ (o : Ω) (U : UG ι),
      (ApproxDesign.join (lastCopy ι R t) (M o) 1 * queryOutput (fun _ : Fin (t + 1) => Query.fwd)
        (ApproxDesign.join (lastCopy ι R t) X τ) (U : Matrix ι ι ℂ)).trace =
      (M o * queryOutput (fun _ : Fin t => Query.fwd) X (U : Matrix ι ι ℂ)).trace := by
    intro o U
    have hU : (U : Matrix ι ι ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have hτU : ((U : Matrix ι ι ℂ) * τ * (U : Matrix ι ι ℂ)ᴴ).trace = 1 := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hτ1]
    show (ApproxDesign.join (lastCopy ι R t) (M o) 1 *
        ((queryPow (fun _ : Fin (t + 1) => Query.fwd) (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) *
          ApproxDesign.join (lastCopy ι R t) X τ *
          (queryPow (fun _ : Fin (t + 1) => Query.fwd) (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace =
      (M o * ((queryPow (fun _ : Fin t => Query.fwd) (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ)) * X *
          (queryPow (fun _ : Fin t => Query.fwd) (U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace
    rw [kronecker_succ, ApproxDesign.join_conjTranspose, ApproxDesign.join_mul, ApproxDesign.join_mul,
      ApproxDesign.join_mul, ApproxDesign.join_trace, Matrix.one_mul, hτU, mul_one]
  simp only [key] at h1
  exact h1

theorem ParallelTVLe.of_le [Nonempty ι] {ν : Measure (UG ι)} {δ : ℝ} {s : ℕ} (hst : s ≤ t) (h : ParallelTVLe ν t δ) :
    ParallelTVLe ν s δ := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- In terms of the parallel error `ParErrLe`, which is a total variation distance. -/
theorem parErrLe_of_parallelTVLe {n q p : ℕ} {ν : Measure (UG (Reg n q))} {δ : ℝ} (h : ParallelTVLe ν p δ) :
    ParErrLe (measureLaw ν) p 0 (δ / 2) := by
  intro α Ω _ _ _ y
  have hM : ∑ o, (y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α) = 1 := by
    calc ∑ o, (y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α)
        = (∑ o, y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α) := by
          ext a b
          simp [Matrix.sum_apply]
      _ = 1 := by rw [y.M_sum, submatrix_one_equiv]
  have hp (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
      ((y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α) *
        queryOutput (fun _ : Fin p => Query.fwd)
          (y.ρ.submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α)) U).trace.re = parProb y U o := by
    show ((y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α) *
        ((tensorPow p U ⊗ₖ (1 : Matrix α α ℂ)) * y.ρ.submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α) *
          (tensorPow p U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re =
      (y.M o * ((parRep p 0 U ⊗ₖ (1 : Matrix α α ℂ)) * y.ρ * (parRep p 0 U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re
    rw [tensorPow_kronecker_one, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
  have h1 := h α Ω (y.ρ.submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α))
    (fun o => (y.M o).submatrix (ApproxDesign.fwdEquiv n q p α) (ApproxDesign.fwdEquiv n q p α)) (y.ρ_psd.submatrix _)
    (by rw [Rqc.trace_submatrix_equiv, y.ρ_trace]) (fun o => (y.M_psd o).submatrix _) hM
  simp only [hp] at h1
  have h2 : parErr (measureLaw ν) y =
      1 / 2 * ∑ o, |(∫ U : UG (Reg n q), parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂ν) -
        ∫ U : UG (Reg n q), parProb y (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q)| := rfl
  rw [h2]
  linarith only [h1]

/-- The error of a random circuit for `k ≥ 2` parallel queries bounds its error for two. -/
theorem parErrLe_two_of_diamondLe {n q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) {X : RandomSchedule n} {δ : ℝ}
    (h : DiamondLe (scheduleLaw q X) (fun _ : Fin k => Query.fwd) δ) : ParErrLe (randLaw q X) 2 0 (δ / 2) := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have h1 : ParErrLe (measureLaw (scheduleLaw q X)) 2 0 (δ / 2) :=
    parErrLe_of_parallelTVLe ((parallelTVLe_of_diamondLe h).of_le hk)
  exact (IidMeas.parErrLe_congr fun _ hf => ApproxDesign.measureLaw_scheduleLaw X hf).1 h1

/-- **A weak `ε`-design has error at most `2ε` for parallel queries**: the diamond norm is attained by a measurement. -/
theorem diamondLe_of_isWeakDesign [Nonempty ι] {ν : Measure (UG ι)} {ε : ℝ} (h : IsWeakDesign ν t ε) :
    DiamondLe ν (fun _ : Fin t => Query.fwd) (2 * ε) := by
  intro R _ _ X hX hX1
  have := h.1
  set Δ := queryMoment ν (fun _ : Fin t => Query.fwd) X - queryMoment (haar ι) (fun _ : Fin t => Query.fwd) X with hΔ
  have hH : Δ.IsHermitian := (queryMoment_isHermitian ν (fun _ : Fin t => Query.fwd) hX.1).sub
    (queryMoment_isHermitian (haar ι) (fun _ : Fin t => Query.fwd) hX.1)
  have h0 : Δ.trace = 0 := by rw [hΔ, trace_sub, trace_queryMoment, trace_queryMoment, sub_self]
  obtain ⟨E, hE, hE1, hEΔ⟩ := ApproxDesign.exists_effect_eq_traceNorm hH h0
  obtain ⟨x, e, hxU, hx⟩ := ApproxDesign.exists_parallel t X hX hX1 (fun o : Bool => if o then E else 1 - E)
    (fun o => by cases o <;> simpa) (by simp)
  have hp (μ : Measure (UG ι)) [IsProbabilityMeasure μ] (o : x.Outcome) :
      x.prob μ o = ((if e o then E else 1 - E) * queryMoment μ (fun _ : Fin t => Query.fwd) X).trace.re := by
    rw [re_trace_mul_queryMoment]
    exact integral_congr_ae (.of_forall fun U => congrArg Complex.re (hx U o))
  have htv := x.tv_le_of_successProb_le ν (h.2 x hxU)
  have hsum : ∑ o, |x.prob ν o - x.prob (haar ι) o| = |traceNorm Δ / 2| + |traceNorm Δ / 2| := by
    simp only [hp, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, ← hΔ]
    rw [e.sum_comp fun o : Bool => |((if o then E else 1 - E) * Δ).trace.re|, Fintype.sum_bool]
    simp [Matrix.sub_mul, h0, hEΔ]
  rw [tv, hsum] at htv
  linarith [le_abs_self (traceNorm Δ / 2)]

/-- The form for a register of `n` sites, with the error `δ` in the normalization of the diamond norm. -/
theorem diamondLe_of_isWeakDesign_half {n q : ℕ} (hq : 1 ≤ q) {ν : Measure (UG (Reg n q))} {δ : ℝ}
    (h : IsWeakDesign ν t (δ / 2)) : DiamondLe ν (fun _ : Fin t => Query.fwd) δ := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have h1 := diamondLe_of_isWeakDesign h
  rwa [mul_div_cancel₀ δ (two_ne_zero' ℝ)] at h1

end Parallel

/-! ## Logarithms -/

variable {n q k : ℕ}

theorem lam_pos (hq : 2 ≤ q) : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.log_pos ?_
  rw [lt_div_iff₀ two_pos]
  nlinarith only [hq']

theorem ell_pos (hq : 2 ≤ q) : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by linarith only [hq'])]
  nlinarith only [hq']

/-- A logarithm is smaller than every linear function, for large real arguments. -/
theorem exists_log_le_real (A C : ℝ) {c : ℝ} (hc : 0 < c) : ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → A * Real.log y + C ≤ c * y := by
  have h1 := (Real.isLittleO_log_id_atTop.const_mul_left A).bound (half_pos hc)
  have hlim : ∀ᶠ x : ℝ in Filter.atTop, A * Real.log x + C ≤ c * x := by
    filter_upwards [h1, Filter.eventually_ge_atTop 0, Filter.eventually_ge_atTop (C / (c / 2))] with x hx hx0 hxC
    rw [id, Real.norm_of_nonneg hx0] at hx
    rw [div_le_iff₀ (half_pos hc)] at hxC
    have h2 := (Real.le_norm_self _).trans hx
    linarith only [h2, hxC]
  exact Filter.eventually_atTop.1 hlim

theorem exists_log_le (A C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * Real.log (n : ℝ) + C ≤ c * n := by
  obtain ⟨y₀, h⟩ := exists_log_le_real A C hc
  obtain ⟨N, hN⟩ := exists_nat_ge y₀
  exact ⟨N, fun n hn => h n (hN.trans (Nat.cast_le.2 hn))⟩

/-- A constant is smaller than every multiple of `log n`, for large `n`. -/
theorem exists_le_log (C : ℝ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ c * Real.log (n : ℝ) := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, C / c ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [div_le_iff₀ hc] at h1
  linarith only [h1]

/-- An iterated logarithm is smaller than every multiple of `log n`, for large `n`. -/
theorem exists_loglog_le {A c ε : ℝ} (C : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * Real.log (1 + Real.log (n / ε)) + C ≤ c * Real.log (n : ℝ) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = (2 * A + c) / c := ⟨_, rfl⟩
  have hM : 0 < M := by
    rw [hMdef]
    exact div_pos (by linarith only [hA, hc]) hc
  have hcM : c * M = 2 * A + c := by
    rw [hMdef]
    exact mul_div_cancel₀ _ hc.ne'
  obtain ⟨N, hN⟩ := exists_le_log (c / 2 * (1 - Real.log ε) + A * (Real.log M - 1) + C) (half_pos hc)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have h1 := hN n ((le_max_left N 1).trans hn)
  have hlog : Real.log (n / ε) = Real.log n - Real.log ε :=
    Real.log_div (one_pos.trans_le hn1).ne' hε.ne'
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + Real.log (n / ε) := ⟨_, rfl⟩
  have hy1 : y = 1 - Real.log ε + Real.log n := by
    rw [hy, hlog]
    ring
  have hy0 : 0 < y := by linarith only [hy1, hle, hln]
  rw [← hy]
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy0 hM)
  rw [Real.log_div hy0.ne' hM.ne'] at h2
  have h3 : A * (y / M) ≤ c / 2 * y := by
    rw [← mul_div_assoc, div_le_iff₀ hM]
    have e : c / 2 * y * M = y / 2 * (c * M) := by ring
    have h4 := mul_pos hc hy0
    rw [e, hcM]
    linarith only [h4]
  have h4 := mul_le_mul_of_nonneg_left h2 hA
  have h5 : c / 2 * y = c / 2 * (1 - Real.log ε) + c / 2 * Real.log n := by
    rw [hy1]
    ring
  linarith only [h1, h3, h4, h5]

/-! ## Weak additive error, every circuit -/

/-- The number of layers from the number of gates: `T` layers have at most `T n / 2` gates. -/
theorem length_le_half {T : ℕ} {S : List (Edge n)} (h : IsLayered S.get T) : S.length ≤ T * n / 2 := by
  have h1 := OrderLower.two_mul_card_le_of_isLayered h
  generalize T * n = m at h1 ⊢
  omega

theorem gates_of_parErrLe {L : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) (hε : ε < 1)
    (hlen : ∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) (h : ParErrLe (randLaw q X) 2 0 ε) :
    n * (Real.log n - gateConst q ε) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ L := by
  have hlam := lam_pos hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n - gateConst q ε ≤ 4 * L / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) :=
    gateCount_general n q L hq hn X hε hlen h
  have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn0.ne'] at h2
  rw [div_le_iff₀ (by linarith only [hlam])]
  linarith only [h2]

theorem layers_of_parErrLe {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (X : RandomSchedule n) (hε : ε < 1)
    (hT : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) (h : ParErrLe (randLaw q X) 2 0 ε) :
    (Real.log n - gateConst q ε) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T := by
  have hlam := lam_pos hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n - gateConst q ε ≤ 4 * ((T * n / 2 : ℕ) : ℝ) / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) :=
    gateCount_general n q (T * n / 2) hq hn X hε (fun ω h0 => length_le_half (hT ω h0)) h
  have h2 : ((T * n / 2 : ℕ) : ℝ) ≤ T * n / 2 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := T * n) (n := 2)
  have h3 : 4 * ((T * n / 2 : ℕ) : ℝ) / n ≤ 2 * T := by
    rw [div_le_iff₀ hn0]
    linarith only [h2]
  have h4 := mul_le_mul_of_nonneg_right h3 hlam.le
  rw [div_le_iff₀ (by linarith only [hlam])]
  linarith only [h1, h4]

theorem exists_gates {η ε : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hε : ε < 1) : ∃ N : ℕ, ∀ (n L : ℕ) (X : RandomSchedule n),
    N ≤ n → (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) → ParErrLe (randLaw q X) 2 0 ε →
      (1 - η) * (n * Real.log n / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ L := by
  obtain ⟨N, hN⟩ := exists_le_log (gateConst q ε) hη
  refine ⟨max N 1, fun n L X hn hL h => ?_⟩
  have h1 := gates_of_parErrLe hq ((le_max_right N 1).trans hn) X hε hL h
  have h2 := hN n ((le_max_left N 1).trans hn)
  refine le_trans ?_ h1
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [lam_pos hq])
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [h3]

theorem exists_layers {η ε : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hε : ε < 1) : ∃ N : ℕ, ∀ (n T : ℕ) (X : RandomSchedule n),
    N ≤ n → (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → ParErrLe (randLaw q X) 2 0 ε →
      (1 - η) * (Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T := by
  obtain ⟨N, hN⟩ := exists_le_log (gateConst q ε) hη
  refine ⟨max N 1, fun n T X hn hT h => ?_⟩
  have h1 := layers_of_parErrLe hq ((le_max_right N 1).trans hn) X hε hT h
  have h2 := hN n ((le_max_left N 1).trans hn)
  refine le_trans ?_ h1
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith only [lam_pos hq])
  linarith only [h2]

/-- The number of gates of `T` perfect matchings, as a real number. -/
theorem length_matchSched_le {T : ℕ} (ω : (matchingSchedule n T).Ω) {x : ℝ} (h : (T : ℝ) * n / 2 ≤ x) :
    (((matchingSchedule n T).sched ω).length : ℝ) ≤ x := by
  have e : ((matchingSchedule n T).sched ω).length = T * (n / 2) := OrderLower.length_matchSched (n := n) ω
  have h1 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 2)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  rw [e, Nat.cast_mul]
  linarith only [h, h2]

/-! ## Weak additive error, random pairs -/

theorem scheduleLaw_randomEdges {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    scheduleLaw q (randomEdges w h0 h1 T) = randomEdgeLaw q w T := by
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1 T]
  refine scheduleLaw_congr fun f => ?_
  exact StrongDesign.Boundary.mean_concat_edgeBlock w h0 h1 T f

open RandomEdgeSharp in
/-- **Random pairs, lower bound for parallel queries**: `RandomEdgeAdditiveLowerSharp` with the error against two parallel
queries in the hypothesis. -/
theorem exists_randomEdges {η ε : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hε : ε < 1) : ∃ N : ℕ, ∀ (n T : ℕ) (w : Edge n → ℝ)
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1), N ≤ n → ParErrLe (randLaw q (randomEdges w h0 h1 T)) 2 0 ε →
      (1 - η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hE : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [hqr]
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by linarith only [hE]
  have hδ : 0 < 1 - ε := sub_pos.2 hε
  have hκ := gapConst_pos hq
  obtain ⟨B, hBdef⟩ : ∃ B, B = ((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBdef]
    exact div_pos hD (by linarith only [hE])
  -- the size of `n`
  have hlim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (η / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show 0 < η / 4 by linarith only [hη])).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (Filter.eventually_ge_atTop ((3 / gapConst q + 64 * B / η) / (1 - ε) + 1)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / B)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / (B * η))
  refine ⟨N₀ + N₁ + N₂ + 2, fun n T w h0 h1 hn herr => ?_⟩
  rw [← hBdef]
  by_contra hT
  push Not at hT
  have : NeZero q := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hBn : 1 ≤ B * n := by
    have h2 : (N₁ : ℝ) ≤ n := by exact_mod_cast (show N₁ ≤ n by omega)
    have h3 := (div_le_iff₀ hB).1 (hN₁.trans h2)
    linarith only [h3]
  have hBηn : 1 ≤ B * n * η := by
    have h2 : (N₂ : ℝ) ≤ n := by exact_mod_cast (show N₂ ≤ n by omega)
    have h3 := (div_le_iff₀ (mul_pos hB hη)).1 (hN₂.trans h2)
    linarith only [h3]
  have hy : (3 / gapConst q + 64 * B / η) / (1 - ε) + 1 ≤ (n : ℝ) ^ (η / 4) := hN₀ n (by omega)
  have hC : 0 < 3 / gapConst q + 64 * B / η :=
    add_pos (div_pos (by norm_num) hκ) (div_pos (mul_pos (by norm_num) hB) hη)
  have hy1 : 1 ≤ (n : ℝ) ^ (η / 4) := by
    have h2 : 0 < (3 / gapConst q + 64 * B / η) / (1 - ε) := div_pos hC hδ
    linarith only [hy, h2]
  -- the rate `a = 2γ/n`
  obtain ⟨a, hadef⟩ : ∃ a, a = 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [hadef]
    exact div_pos (by linarith only [hE]) (mul_pos hD hn0)
  have ha : a * (2 * B * n) = 1 := by
    have a1 : ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
    have a2 : ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - 1)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
    have a3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
    rw [hadef, hBdef]
    generalize (q : ℝ) ^ 2 + 1 = D at a1 ⊢
    generalize (q : ℝ) ^ 2 - 1 = F at a2 ⊢
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination F * F⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹) * a1 + ((n : ℝ) * (n : ℝ)⁻¹) * a2 + a3
  have ha1 : a ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hBn ha0.le
    linarith only [h2, ha]
  have ha2 : a ≤ η / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hBηn ha0.le
    have h3 : a * (B * n * η) = η / 2 := by linear_combination (η / 2) * ha
    rw [h3, mul_one] at h2
    exact h2
  -- the mass
  have hsq := mul_rpow_le_mass_sq hn1 ha ha0 ha1 ha2 hT.le
  have hyy : (n : ℝ) ^ (η / 2) = (n : ℝ) ^ (η / 4) * (n : ℝ) ^ (η / 4) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  rw [hyy] at hsq
  have hM : 0 < (n : ℝ) * (1 - a) ^ T := mul_pos hn0 (pow_pos (by linarith only [ha1]) T)
  have hMT : (n : ℝ) * (1 - a) ^ T ≤ RandomEdgeSharp.siteMass (1 / ((q : ℝ) ^ 2 + 1)) w T := by
    rw [hadef]
    exact pow_rate_le_siteMass hn2 h0 h1 T
  have hTle : (T : ℝ) ≤ B * n * (4 / η * (n : ℝ) ^ (η / 4)) := by
    have h2 : 0 ≤ B * n * Real.log n := mul_nonneg (mul_pos hB hn0).le (Real.log_nonneg hn1)
    have h3 := mul_le_mul_of_nonneg_left (log_le_mul_rpow hn0 hη) (mul_pos hB hn0).le
    have h4 := mul_nonneg hη.le h2
    refine hT.le.trans (le_trans ?_ h3)
    linarith only [h4]
  have h5 := (one_sub_le_random hq (by omega) h0 h1 hM hMT herr).trans
    (error_le hκ hy1 hn0 (Nat.cast_nonneg T) hsq hTle)
  -- the contradiction
  have hy0 : 0 < (n : ℝ) ^ (η / 4) := by linarith only [hy1]
  rw [le_div_iff₀ hy0] at h5
  have h6 : (3 / gapConst q + 64 * B / η) / (1 - ε) < (n : ℝ) ^ (η / 4) := by linarith only [hy]
  rw [div_lt_iff₀ hδ] at h6
  exact lt_irrefl _ (h5.trans_lt (h6.trans_eq (mul_comm _ _)))

/-! ## One-dimensional brickwork: twice the depth and the merged middle layer -/

/-- Relative error depends only on the `k`-copy average of the circuit. -/
theorem isRelativeDesign_of_chanList_eq (hq : 1 ≤ q) {L L' : ℕ} {S : Fin L → Edge n} {S' : Fin L' → Edge n} {ε : ℝ}
    (h : ∀ (R : Type) [Fintype R] [DecidableEq R] (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ),
      chanList k 0 R (List.ofFn S) Y = chanList k 0 R (List.ofFn S') Y)
    (hS : IsRelativeDesign (circuitLaw q S) k ε) : IsRelativeDesign (circuitLaw q S') k ε := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hm : ∀ (R : Type) [Fintype R] [DecidableEq R]
      (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      ApproxDesign.moment (circuitLaw q S') k X = ApproxDesign.moment (circuitLaw q S) k X := by
    intro R _ _ X
    obtain ⟨Y, rfl⟩ : ∃ Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ,
        X = Y.submatrix (ApproxDesign.fwdEquiv n q k R) (ApproxDesign.fwdEquiv n q k R) :=
      ⟨X.submatrix (ApproxDesign.fwdEquiv n q k R).symm (ApproxDesign.fwdEquiv n q k R).symm, by
        rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]⟩
    rw [moment_submatrix_fwdEquiv, moment_submatrix_fwdEquiv, groupTwirl_circuitLaw_parRepA,
      groupTwirl_circuitLaw_parRepA, h]
  have h1 := (ApproxDesign.relativeIffMomentOrder (Reg n q) (circuitLaw q S) k ε).1 hS
  refine (ApproxDesign.relativeIffMomentOrder (Reg n q) (circuitLaw q S') k ε).2 ?_
  intro R _ _ X hX
  rw [hm R X]
  exact h1 R X hX

/-- More layers do not increase the relative error. -/
theorem isRelativeDesign_chainBrickwork_add (hq : 1 ≤ q) {s T : ℕ} {ε : ℝ} (b : ℕ)
    (h : IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε) :
    IsRelativeDesign (circuitLaw q (chainBrickwork n s (T + b)).get) k ε := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have e : circuitLaw q (Fin.append (chainBrickwork n s T).get (chainBrickwork n (s + T) b).get) =
      circuitLaw q (chainBrickwork n s (T + b)).get := by
    refine circuitLaw_congr ?_
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get, List.ofFn_get, chainBrickwork_add]
  rw [← e, ApproxDesign.circuitLaw_append]
  exact h.mconv_left _

/-- `a + 1` layers of brickwork followed by the reversed circuit act like `2 a + 1` layers, because the two equal layers in
the middle merge. -/
theorem chanList_round (s a : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (Y : Matrix (PReg n q k 0 × R) (PReg n q k 0 × R) ℂ) :
    chanList k 0 R (List.ofFn (Fin.append (chainBrickwork n s (a + 1)).get (rev (chainBrickwork n s (a + 1)).get))) Y =
      chanList k 0 R (List.ofFn (chainBrickwork n s (a + 1 + a)).get) Y := by
  have hidem : chanList k 0 R (chainLayer n ((s + a) % 2)).reverse (chanList k 0 R (chainBrickwork n s (a + 1)) Y) =
      chanList k 0 R (chainBrickwork n s (a + 1)) Y := by
    rw [chainBrickwork_succ, chanList_append, chanList_reverse_apply (pairwise_chainLayer n _),
      chanList_chanList_of_subset (pairwise_chainLayer n _) fun e he => he]
  have hrev : (chainBrickwork n s (a + 1)).reverse =
      (chainLayer n ((s + a) % 2)).reverse ++ (chainBrickwork n s a).reverse := by
    rw [chainBrickwork_succ, List.reverse_append]
  have hadd : chainBrickwork n s (a + 1 + a) = chainBrickwork n s (a + 1) ++ chainBrickwork n (s + a + 1) a :=
    chainBrickwork_add n s (a + 1) a
  calc chanList k 0 R
        (List.ofFn (Fin.append (chainBrickwork n s (a + 1)).get (rev (chainBrickwork n s (a + 1)).get))) Y
      = chanList k 0 R (chainBrickwork n s (a + 1)).reverse (chanList k 0 R (chainBrickwork n s (a + 1)) Y) := by
        rw [List.ofFn_fin_append, chanList_append, chanList_ofFn_rev, List.ofFn_get]
    _ = chanList k 0 R (chainBrickwork n s a).reverse (chanList k 0 R (chainBrickwork n s (a + 1)) Y) := by
        rw [hrev, chanList_append, hidem]
    _ = chanList k 0 R (chainBrickwork n (s + a + 1) a) (chanList k 0 R (chainBrickwork n s (a + 1)) Y) :=
        chanList_chainBrickwork_reverse s a _
    _ = chanList k 0 R (List.ofFn (chainBrickwork n s (a + 1 + a)).get) Y := by
        rw [List.ofFn_get, hadd, chanList_append]

/-- Relative error `1` at depth `T` gives parallel error `1/2` at depth `⌊T/2⌋ + 1`. -/
theorem weakErrLe_of_isRelativeDesign (hq : 1 ≤ q) {s T : ℕ}
    (h : IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) 2 1) :
    WeakErrLe (lawAvg (q := q) (chainBrickwork n s (T / 2 + 1)).get) 2 (1 / 2) := by
  have : Nonempty (Reg n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have h2 := isRelativeDesign_chainBrickwork_add hq (T / 2 + 1 + T / 2 - T) h
  have e : T + (T / 2 + 1 + T / 2 - T) = T / 2 + 1 + T / 2 := by omega
  rw [e] at h2
  have h3 : IsRelativeDesign (circuitLaw q
      (Fin.append (chainBrickwork n s (T / 2 + 1)).get (rev (chainBrickwork n s (T / 2 + 1)).get))) 2 ((1 : ℝ) ^ 2) := by
    rw [one_pow]
    exact isRelativeDesign_of_chanList_eq hq (fun R _ _ Y => (chanList_round s (T / 2) Y).symm) h2
  have h4 : DiamondLe (circuitLaw q (chainBrickwork n s (T / 2 + 1)).get) (fun _ : Fin 2 => Query.fwd) 1 :=
    ApproxDesign.additiveOfRelativeCircuit n q _ (chainBrickwork n s (T / 2 + 1)).get 2 1 hq zero_le_one h3
  intro p hp
  have h5 : ParErrLe (ApproxDesign.measureLaw (circuitLaw q (chainBrickwork n s (T / 2 + 1)).get)) p 0 (1 / 2) :=
    parErrLe_of_parallelTVLe ((parallelTVLe_of_diamondLe h4).of_le hp)
  exact (IidMeas.parErrLe_congr fun _ hf => ApproxDesign.measureLaw_circuitLaw _ hf).1 h5

/-! ## Strong designs with few gates -/

/-- `26 log m ≤ 20 log ((q² + 1)/2)` for the growth factor `m = 2 q²/(q² + 1) ≤ 2`. -/
theorem growth_log_le (hq : 2 ≤ q) : 0 < Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) ∧
    26 / 10 * Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) ≤ 2 * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have hm1 : 1 < 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
    rw [lt_div_iff₀ (by linarith only [hQ])]
    linarith only [hQ]
  have hm2 : 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [hQ])]
    linarith only
  refine ⟨Real.log_pos hm1, ?_⟩
  have h1 := Real.log_le_log (by linarith only [hm1]) hm2
  have h2 := Real.log_le_log (show (0 : ℝ) < 5 / 2 by norm_num) (show (5 : ℝ) / 2 ≤ ((q : ℝ) ^ 2 + 1) / 2 by linarith only [hQ])
  have h3 := Real.log_le_log (show (0 : ℝ) < 2 ^ 13 by norm_num) (show (2 : ℝ) ^ 13 ≤ (5 / 2) ^ 10 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  linarith only [h1, h2, h3]

theorem cast_two_pow (D : ℕ) : ((2 ^ D : ℕ) : ℝ) = (2 : ℝ) ^ D := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- The number of gates of `T` perfect matchings of `2^D` sites that form a strong design. -/
theorem exists_matching_gates {η ε : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hε : ε < 1) : ∃ D₀ : ℕ, ∀ D k T : ℕ, D₀ ≤ D → 2 ≤ k →
    IsStrongDesign (scheduleLaw q (matchingSchedule (2 ^ D) T)) k ε →
      (1 - η) * (1 + 2 * Real.log (((q : ℝ) ^ 2 + 1) / 2) / Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1))) *
        ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤
          ((T * (2 ^ D / 2) : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := strongDepthLowerSharp q η ε hq hη hε
  have hlam := lam_pos hq
  have hm := (growth_log_le hq).1
  refine ⟨N + 1, fun D k T hD hk h => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  have h1 := hN (2 ^ (d + 1)) k T (matchingSchedule (2 ^ (d + 1)) T)
    ((by omega : N ≤ d + 1).trans Nat.lt_two_pow_self.le) hk (fun ω _ => isLayered_matchSched ω) h
  rw [cast_two_pow] at h1
  have e1 : 2 ^ (d + 1) / 2 = 2 ^ d := by
    rw [pow_succ]
    exact Nat.mul_div_cancel _ two_pos
  have e2 : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by
    rw [pow_succ]
    ring
  rw [e1, Nat.cast_mul, cast_two_pow]
  have hP : (0 : ℝ) < 2 ^ d := pow_pos two_pos d
  have h2 := mul_le_mul_of_nonneg_right h1 hP.le
  refine le_trans (le_of_eq ?_) h2
  generalize Real.log ((2 : ℝ) ^ (d + 1)) = x
  rw [e2]
  generalize Real.log (((q : ℝ) ^ 2 + 1) / 2) = lam at hlam ⊢
  generalize Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) = lm at hm ⊢
  generalize (2 : ℝ) ^ d = P
  have hl : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (1 - η) * P * x * lm⁻¹ * hl

/-- For large `n` the number `ρ^n` is small, `ρ² = 1 - ((q - 1)/(q + 1))⁴`. -/
theorem exists_rho_le {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h0, h1, h2⟩ := StrongDesign.WeakRelativeLower.rho_spec hq'
  have h3 : 0 < (((q : ℝ) - 1) / (q + 1)) ^ 4 :=
    pow_pos (div_pos (by linarith only [hq']) (by linarith only [hq'])) 4
  have h4 : Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) < 1 := by
    refine lt_of_le_of_ne h1 fun e => ?_
    rw [e, one_pow] at h2
    linarith only [h2, h3]
  exact Filter.eventually_atTop.1 ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h4).eventually (ge_mem_nhds hε))

/-- In a fixed circuit with small error every site has a gate. -/
theorem everyTouched_of_isWeakDesign {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hε : 0 < ε) (hε1 : 6 * ε < 1) (h : IsWeakDesign (circuitLaw q S) k ε) : EveryTouched S := by
  intro v
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 := siteGatesErrorLowerFixed n q k L S ε hq hn hk h v
  have h2 : 0 < Real.log (1 / (6 * ε)) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by linarith only [hε])]
    linarith only [hε1]
  have h3 : 0 < Real.log ((q : ℝ) + 1 / q) := by
    have : 0 < 1 / (q : ℝ) := one_div_pos.2 (by linarith only [hq'])
    exact Real.log_pos (by linarith only [hq', this])
  have h4 : (0 : ℝ) < siteGates v (List.ofFn S) := (div_pos h2 (by linarith only [h3])).trans_le h1
  have h5 : 0 < siteGates v (List.ofFn S) := by exact_mod_cast h4
  unfold siteGates at h5
  obtain ⟨e, he, h6⟩ := List.countP_pos_iff.1 h5
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  exact ⟨i, of_decide_eq_true h6⟩

/-- **Weak relative error `1/4` needs almost `n log n/(2 λ)` gates**, for a fixed circuit; here in the form that
`(21/20) n log n/(4 λ)` gates are not enough. -/
theorem exists_not_isRelativeDesign (hq : 2 ≤ q) : ∃ N : ℕ, ∀ (n k L : ℕ) (S : Fin L → Edge n), N ≤ n → 2 ≤ k →
    (L : ℝ) ≤ (1 + 1 / 20) * (n * Real.log n / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) →
      ¬ IsRelativeDesign (circuitLaw q S) k (1 / 4) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlam := lam_pos hq
  obtain ⟨N₁, hN₁⟩ := exists_rho_le (q := q) hq (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_le_log (1 - Real.log (((q : ℝ) - 1) / (q + 1))) (show (0 : ℝ) < 19 / 40 by norm_num)
  refine ⟨max (max N₁ N₂) 3, fun n k L S hn hk hL h => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := hN₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  have h2 := hN₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hT : EveryTouched S :=
    everyTouched_of_isWeakDesign hq hn3 hk (by norm_num) (by norm_num) h.isWeakDesign
  have hT' : EveryTouched (List.ofFn S).get :=
    (StrongDesign.Boundary.apply_get_ofFn S fun _ R => EveryTouched R).mpr hT
  have h3 := relativeGatesLowerSharp n q k (RandomSchedule.fixed (List.ofFn S)) (1 / 4) hq (by omega) hk
    (fun _ _ => hT') (by norm_num) h1 (by rw [ApproxDesign.scheduleLaw_fixed]; exact h)
  rw [RandomSchedule.mean_fixed, List.length_ofFn] at h3
  -- the logarithm of the bound
  have hc : 0 < ((q : ℝ) - 1) / (q + 1) := div_pos (by linarith only [hq']) (by linarith only [hq'])
  have hr : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hlr : Real.log (2 / ((q : ℝ) ^ 2 + 1)) = -Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
    rw [← Real.log_inv, inv_div]
  have h4 := Real.log_le_log (mul_pos (mul_pos hc hn0) (Real.rpow_pos_of_pos hr (2 * (L : ℝ) / n))) h3
  rw [Real.log_mul (mul_pos hc hn0).ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_mul hc.ne' hn0.ne', Real.log_rpow hr,
    hlr] at h4
  have h5 : Real.log (3 * (1 / 4) : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  -- the number of gates
  have h6 : 2 * (L : ℝ) / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ 21 / 40 * Real.log n := by
    have h7 : (L : ℝ) * (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ (1 + 1 / 20) * (n * Real.log n) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hlam])] at hL
      exact hL
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    linarith only [h7]
  linarith only [h2, h4, h5, h6]

/-! ## Strong relative error -/

theorem mean_gates_lower {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 2 ≤ k) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : RandomSchedule n)
    (h : IsStrongRelativeDesign (scheduleLaw q X) k ε) :
    n * (2 * ((n : ℝ) - 1) * Real.log q - (Real.log 2 + Real.log n)) ≤
      2 * (X.mean fun S => (S.length : ℝ)) * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have h1 := strongRelGatesLowerSharp n q k X ε hq hn hk hε h
  obtain ⟨M, hM⟩ : ∃ M, M = X.mean fun S => (S.length : ℝ) := ⟨_, rfl⟩
  rw [← hM] at h1 ⊢
  obtain ⟨m, hnm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hB : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1) ≤ (((q : ℝ) ^ 2) ^ m)⁻¹ := by
    rw [hnm]
    exact EveryCircuitStrongRel.haarValue_le hq m
  have hc : 0 < (1 + ε) * n := mul_pos (by linarith only [hε]) hn0
  have hQm : 0 < ((q : ℝ) ^ 2) ^ m := pow_pos (by linarith only [hQ]) m
  have h2 : (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * M / n) ≤ (1 + ε) * n * (((q : ℝ) ^ 2) ^ m)⁻¹ := by
    refine h1.trans ?_
    rw [mul_div_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hB hc.le
  have hr : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hlr : Real.log (2 / ((q : ℝ) ^ 2 + 1)) = -Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
    rw [← Real.log_inv, inv_div]
  have h3 := Real.log_le_log (Real.rpow_pos_of_pos hr _) h2
  have hlQ : Real.log (((q : ℝ) ^ 2) ^ m) = m * (2 * Real.log q) := by
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_rpow hr, hlr, Real.log_mul hc.ne' (inv_pos.2 hQm).ne', Real.log_inv, hlQ,
    Real.log_mul (show (0 : ℝ) < 1 + ε by linarith only [hε]).ne' hn0.ne'] at h3
  have h4 := Real.log_le_log (by linarith only [hε]) (show 1 + ε ≤ 2 by linarith only [hε1])
  have hm' : (n : ℝ) - 1 = m := by
    rw [hnm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h5 : 2 * ((n : ℝ) - 1) * Real.log q - (Real.log 2 + Real.log n) ≤
      2 * M / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by
    rw [hm']
    linarith only [h3, h4]
  have h6 := mul_le_mul_of_nonneg_left h5 hn0.le
  rw [← mul_assoc, mul_div_cancel₀ _ hn0.ne'] at h6
  exact h6

/-! ## Grids -/

theorem layered_brickwork (L D T : ℕ) (σ : ℕ → Fin D × Fin 2) : IsLayered (brickwork L D T σ).get T :=
  StrongDesign.GridDBrick.brickwork_layered (List.ofFn_get _)

theorem everyTouched_brickwork {L D T : ℕ} (hL : 2 ≤ L) (hD : 1 ≤ D) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hT : 2 * D ≤ T) : EveryTouched (brickwork L D T σ).get := by
  refine StrongDesign.Grid.everyTouched_of (R := T / (2 * D)) (StrongDesign.GridD.two_le_pow hD hL) _ ?_
    (StrongDesign.hasWindows_mono (fun B hB => StrongDesign.GridD.isWindow_of_gridD (by omega) hB)
      (StrongDesign.GridDBrick.hasWindows_brickwork hσ (List.ofFn_get _)))
  rw [Nat.le_div_iff_mul_le (by omega), one_mul]
  exact hT

/-- **Weak relative error, brickwork on a grid, lower bound**, for every `q ≥ 2`. -/
theorem exists_grid_lower {D : ℕ} {η ε : ℝ} (hq : 2 ≤ q) (hD : 1 ≤ D) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) : ∃ L₀ : ℕ, ∀ L T k : ℕ, L₀ ≤ L → 2 ≤ k →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε →
        (1 - η) * (Real.log ((L : ℝ) ^ D) / Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T := by
  have hlam := lam_pos hq
  obtain ⟨N₁, hN₁⟩ := exists_rho_le (q := q) hq hε
  obtain ⟨N₂, hN₂⟩ := exists_le_log (Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) hη
  obtain ⟨N₃, hN₃⟩ := exists_le_log
    (gateConst q (1 / 2) + 2 * D * (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) one_pos
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun L T k hL hk h => ?_⟩
  have hL2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLn : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have h1 := hN₁ (L ^ D) ((((le_max_left _ _).trans (le_max_left _ _)).trans hL).trans hLn)
  have h2 := hN₂ (L ^ D) ((((le_max_right _ _).trans (le_max_left _ _)).trans hL).trans hLn)
  have h3 := hN₃ (L ^ D) ((((le_max_left _ _).trans (le_max_right _ _)).trans hL).trans hLn)
  have hn2 : 2 ≤ L ^ D := StrongDesign.GridD.two_le_pow hD hL2
  have hn0 : (0 : ℝ) < ((L ^ D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L ^ D)
  -- the depth is at least one period
  have hpar : ParErrLe (randLaw q (RandomSchedule.fixed (brickwork L D T σ))) 2 0 (1 / 2) := by
    refine ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) ?_ 2 le_rfl
    rw [ApproxDesign.scheduleLaw_fixed_list]
    have h4 := ((h.of_le hk).mono hε1).isWeakDesign
    exact h4
  have h5 := layers_of_parErrLe hq (by omega) (RandomSchedule.fixed (brickwork L D T σ)) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ _ => layered_brickwork L D T σ) hpar
  have hT : 2 * D ≤ T := by
    have h6 : (2 * D : ℝ) ≤ T := by
      refine le_trans ?_ h5
      rw [le_div_iff₀ (by linarith only [hlam])]
      linarith only [h3]
    exact_mod_cast h6
  -- the bound for relative error
  have h7 := relativeDepthLowerCircuit (L ^ D) q k _ T (brickwork L D T σ).get ε hq (by omega) hk
    (everyTouched_brickwork hL2 hD hσ hT) (layered_brickwork L D T σ) hε1 h1 h
  have h8 : Real.log ((L ^ D : ℕ) : ℝ) ≤ Real.log (((L ^ D : ℕ) : ℝ) / ε) :=
    Real.log_le_log hn0 (le_div_self hn0.le hε hε1)
  have e : ((L ^ D : ℕ) : ℝ) = (L : ℝ) ^ D := Nat.cast_pow L D
  rw [← e]
  refine le_trans ?_ h7
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h2, h8]) hlam.le

/-- The two rates of the grid are close for large `q`. -/
theorem lam_le_two_ell {κ : ℝ} (hκ : 0 < κ) (hq : 2 ≤ q) (h : (2 + κ) * Real.log 2 ≤ κ * Real.log q) :
    Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ (1 + κ / 2) * (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have h1 : Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ 2 * Real.log q := by
    have h2 := Real.log_le_log (show 0 < ((q : ℝ) ^ 2 + 1) / 2 by positivity)
      (show ((q : ℝ) ^ 2 + 1) / 2 ≤ (q : ℝ) ^ 2 by nlinarith only [hq'])
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h3 : Real.log q - Real.log 2 ≤ Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
    rw [← Real.log_div hq0.ne' two_ne_zero]
    refine Real.log_le_log (half_pos hq0) ?_
    rw [div_le_div_iff₀ two_pos (mul_pos two_pos hq0)]
    nlinarith only [hq']
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + κ / 2) * 2 by linarith only [hκ])
  linarith only [h, h1, h4]

/-- The condition on the side of the grid in `GridWeakRel` holds for large `L`. -/
theorem exists_side (D : ℕ) {ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 1000 * D * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨y₀, hy₀⟩ := exists_log_le_real (1000 * D * (2 * D)) (1000 * D * (1 - Real.log ε)) one_pos
  obtain ⟨N, hN⟩ := exists_nat_ge (max y₀ 1 ^ 2)
  refine ⟨max N 1, fun L hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_right N 1).trans hL
  have hL0 : (0 : ℝ) < L := by linarith only [hL1]
  have hNL : (N : ℝ) ≤ L := by exact_mod_cast (le_max_left N 1).trans hL
  have h1 : max y₀ 1 ≤ Real.sqrt L := (Real.le_sqrt' (one_pos.trans_le (le_max_right y₀ 1))).2 (hN.trans hNL)
  have h2 := hy₀ (Real.sqrt L) ((le_max_left y₀ 1).trans h1)
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs1 : 1 ≤ Real.sqrt L := (le_max_right y₀ 1).trans h1
  have hlog : Real.log ((L : ℝ) ^ D / ε) = 2 * D * Real.log (Real.sqrt L) - Real.log ε := by
    rw [Real.log_div (pow_pos hL0 D).ne' hε.ne', Real.log_pow]
    have h3 : Real.log (L : ℝ) = 2 * Real.log (Real.sqrt L) := by
      have h4 := Real.log_pow (Real.sqrt L) 2
      rwa [hsq, Nat.cast_ofNat] at h4
    rw [h3]
    ring
  rw [hlog]
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hls : 0 ≤ Real.log (Real.sqrt L) := Real.log_nonneg hs1
  obtain ⟨z, hz⟩ : ∃ z, z = 1 + (2 * D * Real.log (Real.sqrt L) - Real.log ε) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    have h3 : 0 ≤ 2 * D * Real.log (Real.sqrt L) := mul_nonneg (by positivity) hls
    linarith only [hz, h3, hle]
  rw [← hz]
  have h3 : 1000 * D * z ≤ Real.sqrt L := by
    have e : 1000 * D * z = 1000 * D * (2 * D) * Real.log (Real.sqrt L) + 1000 * D * (1 - Real.log ε) := by
      rw [hz]
      ring
    linarith only [h2, e]
  have h4 : (1000 * D * z) ^ 2 ≤ Real.sqrt L ^ 2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hz0) h3 2
  rw [hsq] at h4
  refine le_trans ?_ h4
  have h5 : (1000 * D * z) ^ 2 = 1000 * D * (1000 * D * z ^ 2) := by ring
  rw [h5]
  have h6 : z ^ 2 ≤ 1000 * D * z ^ 2 := le_mul_of_one_le_left (sq_nonneg z) (by linarith only [hD'])
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

end ConstantsTable

open ConstantsTable

/-! ## Proofs: weak additive error -/

theorem weakAdditiveGatesLower : WeakAdditiveGatesLower := fun _ _ _ _ X _ hq hn hk hδ hL h =>
  gates_of_parErrLe hq hn X (by linarith only [hδ]) hL (parErrLe_two_of_diamondLe (by omega) hk h)

theorem weakAdditiveLayersLower : WeakAdditiveLayersLower := fun _ _ _ _ X _ hq hn hk hδ hT h =>
  layers_of_parErrLe hq hn X (by linarith only [hδ]) hT (parErrLe_two_of_diamondLe (by omega) hk h)

/-- **`0.55 log n` layers for qubits**: necessary for every circuit, enough for random perfect matchings. -/
theorem weakAdditiveLayersSharp : WeakAdditiveLayersSharp := by
  intro q η δ hq hη hδ hδ2
  obtain ⟨N₁, h1⟩ := exists_layers (ε := δ / 2) hq hη (by linarith only [hδ2])
  obtain ⟨N₂, h2⟩ := weakDesignMatchingsSharp q η (δ / 2) hq hη (half_pos hδ)
  refine ⟨max N₁ N₂, fun n k T X hn hk hT h => ?_, fun n T hn hne hT => ⟨fun ω => isLayered_matchSched ω, ?_⟩⟩
  · exact h1 n T X ((le_max_left _ _).trans hn) hT (parErrLe_two_of_diamondLe (by omega) hk h)
  · exact diamondLe_of_isWeakDesign_half (by omega) (h2 n T ((le_max_right _ _).trans hn) hne hT)

/-- **`0.27 n log n` gates for qubits**: necessary for every circuit, enough for random perfect matchings. -/
theorem weakAdditiveGatesSharp : WeakAdditiveGatesSharp := by
  intro q η δ hq hη hδ hδ2
  have hlam := lam_pos hq
  obtain ⟨N₁, h1⟩ := exists_gates (ε := δ / 2) hq hη (by linarith only [hδ2])
  obtain ⟨N₂, h2⟩ := weakDesignMatchingsSharp q (η / 2) (δ / 2) hq (half_pos hη) (half_pos hδ)
  obtain ⟨N₃, h3⟩ := exists_le_log (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) (half_pos hη)
  refine ⟨max N₁ (max N₂ N₃), fun n k L X hn hk hL h => ?_, fun n hn hne => ?_⟩
  · exact h1 n L X ((le_max_left _ _).trans hn) hL (parErrLe_two_of_diamondLe (by omega) hk h)
  have hN2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have h4 := h3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg hlog (by linarith only [hlam])
  have hx1 : 1 ≤ η / 2 * x := by
    rw [hx, ← mul_div_assoc, le_div_iff₀ (by linarith only [hlam]), one_mul]
    exact h4
  have hηx : 0 ≤ (1 + η / 2) * x := mul_nonneg (by linarith only [hη]) hx0
  refine ⟨⌈(1 + η / 2) * x⌉₊, fun ω => length_matchSched_le ω ?_, ?_⟩
  · have h5 := (Nat.ceil_lt_add_one hηx).le
    have h6 : ((⌈(1 + η / 2) * x⌉₊ : ℕ) : ℝ) ≤ (1 + η) * x := by linarith only [h5, hx1]
    have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ n / 2 by positivity)
    have e : (1 + η) * x * (n / 2) = (1 + η) * (n * Real.log n / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) := by
      rw [hx]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [e] at h7
    linarith only [h7]
  · refine diamondLe_of_isWeakDesign_half (by omega) (h2 n _ hN2 hne ?_)
    rw [← hx]
    exact Nat.le_ceil _

theorem gridWeakAdditiveLowerAnyOrder : GridWeakAdditiveLowerAnyOrder := by
  intro q η δ hq hη hδ
  obtain ⟨N, h1⟩ := exists_layers (ε := δ / 2) hq hη (by linarith only [hδ])
  refine ⟨N, fun L D T k σ hn hk h => ?_⟩
  rw [← ApproxDesign.scheduleLaw_fixed_list] at h
  have h2 := h1 (L ^ D) T (RandomSchedule.fixed (brickwork L D T σ)) hn (fun _ _ => layered_brickwork L D T σ)
    (parErrLe_two_of_diamondLe (by omega) hk h)
  rwa [Nat.cast_pow] at h2

/-- **`0.42 n log n` gates for qubits**: necessary for all distributions of the random pair, enough for the uniform one. -/
theorem randomGatesWeakAdditiveSharp : RandomGatesWeakAdditiveSharp := by
  intro q η δ hq hη hδ hδ2
  obtain ⟨N₁, h1⟩ := exists_randomEdges (ε := δ / 2) hq hη (by linarith only [hδ2])
  obtain ⟨N₂, h2⟩ := weakDesignPairsSharp q η (δ / 2) hq hη (half_pos hδ)
  refine ⟨max N₁ (max N₂ 2), fun n k T w hn hk hw hw1 h => ?_, fun n T hn hT => ?_⟩
  · rw [← scheduleLaw_randomEdges hw hw1 T] at h
    exact h1 n T w hw hw1 ((le_max_left _ _).trans hn) (parErrLe_two_of_diamondLe (by omega) hk h)
  · have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have h3 := h2 n T (ApproxDesign.unifW_nonneg hn2) (sum_unifW hn2)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn) hT
    rw [scheduleLaw_randomEdges] at h3
    exact diamondLe_of_isWeakDesign_half (by omega) h3

theorem fastestGraphWeakAdditive : FastestGraphWeakAdditive := by
  intro q η δ hq hη hδ hδ2
  obtain ⟨N, h1, h2⟩ := randomGatesWeakAdditiveSharp q η δ hq hη hδ hδ2
  refine ⟨max N 2, fun n k T G _ hn hk hE h => ?_, fun n T hn hT => ?_⟩
  · exact h1 n k T (reW G) ((le_max_left _ _).trans hn) hk (fun e => reW_nonneg G e) (sum_reW hE) h
  · rw [me_reW_top ((le_max_right _ _).trans hn)]
    exact h2 n T ((le_max_left _ _).trans hn) hT

/-! ## Proofs: weak relative error -/

theorem brickworkWeakRelLower : BrickworkWeakRelLower := by
  intro n q k s T ε hq hk hε h
  have hell := ell_pos hq
  have hw := weakErrLe_of_isRelativeDesign (by omega) ((h.of_le hk).mono hε)
  have h1 := brickworkWeakDepth_of_weakErrLe n q 2 s (T / 2 + 1) (1 / 2) hq le_rfl (by norm_num) hw
  have e : (112 : ℝ) / (1 - 1 / 2) = 224 := by norm_num
  rw [e, div_le_iff₀ (by linarith only [hell])] at h1
  have h2 : ((T / 2 : ℕ) : ℝ) ≤ T / 2 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := T) (n := 2)
  rw [Nat.cast_add, Nat.cast_one] at h1
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) by linarith only [hell])
  rw [sub_le_iff_le_add, div_le_iff₀ hell]
  linarith only [h1, h3]

/-- **`4.48 log n` layers for qubits**, from both sides, for every `k ≥ 2`. -/
theorem brickworkWeakRelConstant : BrickworkWeakRelConstant := by
  intro q k η ε hq hk hη hε hε1
  have hell := ell_pos hq
  obtain ⟨ell, hl⟩ : ∃ ell, ell = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  rw [← hl] at hell
  obtain ⟨N₁, h1⟩ := exists_loglog_le (A := 160) (-Real.log ε / ell + 10 ^ 9 * (k * Real.log (2 * k) * Real.log q) ^ 2)
    (by norm_num) (div_pos hη hell) hε hε1
  obtain ⟨N₂, h2⟩ := exists_le_log (Real.log 224 + 2 * ell) hη
  refine ⟨max N₁ (max N₂ 2), fun n s T hn => ⟨fun h => ?_, fun hT => ?_⟩⟩
  · have h3 := brickworkWeakRelLower n q k s T ε hq hk hε1 h
    have h4 := h2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [← hl, sub_le_iff_le_add, div_le_iff₀ hell] at h3
    rw [← hl, ← mul_div_assoc, div_le_iff₀ hell]
    linarith only [h3, h4]
  · have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3 := h1 n ((le_max_left _ _).trans hn)
    refine brickworkWeakRelSharp n q k s T ε hq hn2 (by omega) hε hε1 (le_trans ?_ hT)
    rw [← hl]
    have e1 : Real.log (n / ε) / ell = Real.log n / ell + -Real.log ε / ell := by
      rw [Real.log_div hn0.ne' hε.ne', ← add_div, sub_eq_add_neg]
    have e2 : η / ell * Real.log n = η * (Real.log n / ell) := by ring
    rw [e2] at h3
    rw [e1]
    linarith only [h3]

theorem gridWeakRelLargeQ : GridWeakRelLargeQ := by
  intro κ hκ
  obtain ⟨N, hN⟩ := exists_le_log ((2 + κ) * Real.log 2) hκ
  refine ⟨max N 2, fun q D σ ε hqN hD hσ hpair hε hε1 => ?_⟩
  have hq : 2 ≤ q := (le_max_right N 2).trans hqN
  have hlam := lam_pos hq
  have hell := ell_pos hq
  have hrate := lam_le_two_ell hκ hq (hN q ((le_max_left N 2).trans hqN))
  obtain ⟨L₁, h1⟩ := exists_grid_lower hq (by omega) hκ hε hε1 hσ
  obtain ⟨L₂, h2⟩ := exists_side D (by omega) hε hε1
  obtain ⟨L₃, h3⟩ := exists_loglog_le (A := 500 * (D : ℝ) ^ 3) (10 * D * Real.log (1 / ε) + 500 * (D : ℝ) ^ 3)
    (by positivity) (div_pos (half_pos hκ) hlam) hε hε1
  refine ⟨max L₁ (max L₂ (max L₃ 1)), fun L T hL => ⟨fun k hk h => ?_, fun hT => ?_⟩⟩
  · exact h1 L T k ((le_max_left _ _).trans hL) hk h
  have hL' := (le_max_right _ _).trans hL
  have hL'' := (le_max_right _ _).trans hL'
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL''
  have h4 := h3 (L ^ D) (((le_max_left _ _).trans hL'').trans (Nat.le_self_pow (by omega) L))
  rw [Nat.cast_pow] at h4
  refine StrongDesign.GridWeak.gridWeakRel q D L T σ ε hq hD hε hε1 hσ hpair (h2 L ((le_max_left _ _).trans hL'))
    (le_trans ?_ hT)
  have hx : 0 ≤ Real.log ((L : ℝ) ^ D) := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hL1))
  generalize Real.log ((L : ℝ) ^ D) = x at h4 hx ⊢
  generalize Real.log (((q : ℝ) ^ 2 + 1) / 2) = lam at hlam hrate h4 ⊢
  generalize Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) = ell at hell hrate ⊢
  have h5 : x / (2 * ell) ≤ (1 + κ / 2) * (x / lam) := by
    rw [div_le_iff₀ (by linarith only [hell])]
    have h6 := mul_le_mul_of_nonneg_left hrate (div_nonneg hx hlam.le)
    rw [div_mul_cancel₀ _ hlam.ne'] at h6
    linarith only [h6]
  have e : κ / 2 / lam * x = κ / 2 * (x / lam) := by ring
  rw [e] at h4
  linarith only [h4, h5]

/-! ## Proofs: strong error -/

/-- **`0.76 n²` gates for qubits**: necessary for every circuit, enough for random perfect matchings. -/
theorem strongRelGatesSharp : StrongRelGatesSharp := by
  intro q η ε hq hη hε hε1
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlam := lam_pos hq
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hq'])
  obtain ⟨lam, hl⟩ : ∃ lam, lam = Real.log (((q : ℝ) ^ 2 + 1) / 2) := ⟨_, rfl⟩
  rw [← hl] at hlam ⊢
  obtain ⟨x, hxdef⟩ : ∃ x, x = Real.log q / lam := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hxdef]
    exact div_pos hlq hlam
  have hxl : x * lam = Real.log q := by
    rw [hxdef]
    exact div_mul_cancel₀ _ hlam.ne'
  -- the rate of the upper bound
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-(lam / (1 + η / 4))) := ⟨_, rfl⟩
  have hη4 : 0 < 1 + η / 4 := by linarith only [hη]
  have hlr : Real.log (1 / r) = lam / (1 + η / 4) := by
    rw [hr, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hr1 : r < 1 := by
    rw [hr]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hlam hη4))
  have hr2 : 2 / ((q : ℝ) ^ 2 + 1) < r := by
    have h1 : 2 / ((q : ℝ) ^ 2 + 1) = Real.exp (-lam) := by
      rw [Real.exp_neg, hl, Real.exp_log (by positivity), inv_div]
    rw [h1, hr]
    refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
    rw [div_lt_iff₀ hη4]
    have h2 := mul_pos hlam hη
    linarith only [h2]
  obtain ⟨N₁, h1⟩ := matchingRelDesign q r hq hr2 hr1
  obtain ⟨N₂, h2⟩ := exists_log_le 1 (Real.log 2 + 2 * Real.log q) (mul_pos (mul_pos two_pos hη) hlq)
  obtain ⟨N₃, h3⟩ := exists_log_le (10 ^ 7 * Real.log q * Real.log 4)
    ((1 + η / 4) * (Real.log (1 / ε) / lam) + 10 ^ 7 * Real.log q * (2 * Real.log 4)) (mul_pos (half_pos hη) hx0)
  obtain ⟨N₄, h4⟩ := exists_log_le 0 1 (mul_pos hη hx0)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) 1), fun n k X hn hk h => ?_, fun n hn => ?_⟩
  · have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h5 := mean_gates_lower hq hn1 hk hε.le hε1 X h
    rw [← hl] at h5
    have h6 := h2 n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
    have h7 : 2 * (1 - η) * (n * Real.log q) ≤ 2 * ((n : ℝ) - 1) * Real.log q - (Real.log 2 + Real.log n) := by
      linarith only [h6]
    have h8 := (mul_le_mul_of_nonneg_left h7 hn0.le).trans h5
    rw [← mul_div_assoc, div_le_iff₀ hlam]
    have e : (n : ℝ) * (2 * (1 - η) * (n * Real.log q)) = 2 * ((1 - η) * ((n : ℝ) ^ 2 * Real.log q)) := by ring
    rw [e] at h8
    linarith only [h8]
  · have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h5 := h3 n ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn)
    have h6 := h4 n ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn)
    have hy0 : 0 ≤ (1 + η / 2) * (2 * n * x) :=
      mul_nonneg (by linarith only [hη]) (mul_nonneg (by positivity) hx0.le)
    refine ⟨⌈(1 + η / 2) * (2 * n * x)⌉₊, fun ω => length_matchSched_le ω ?_,
      h1 n 2 ε (((le_max_left _ _).trans (le_max_left _ _)).trans hn) (by norm_num) hε hε1 _ (le_trans ?_ (Nat.le_ceil _))⟩
    · have h7 := (Nat.ceil_lt_add_one hy0).le
      have h8 : ((⌈(1 + η / 2) * (2 * n * x)⌉₊ : ℕ) : ℝ) ≤ (1 + η) * (2 * n * x) := by linarith only [h7, h6]
      have h9 := mul_le_mul_of_nonneg_right h8 (show (0 : ℝ) ≤ n / 2 by positivity)
      have e : (1 + η) * (2 * n * x) * (n / 2) = (1 + η) * ((n : ℝ) ^ 2 * Real.log q / lam) := by
        rw [hxdef]
        ring
      rw [e] at h9
      linarith only [h9]
    · rw [relCount_one, hlr, Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num]
      have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
      have h7 : 2 * min (Real.log 4) (n : ℝ) ≤ 2 * Real.log 4 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 10 ^ 7 * Real.log (q : ℝ) from mul_nonneg (by norm_num) hlq.le)
      have e : (n * 2 * Real.log q + Real.log (1 / ε)) / (lam / (1 + η / 4)) =
          (1 + η / 4) * (2 * n * x) + (1 + η / 4) * (Real.log (1 / ε) / lam) := by
        rw [div_div_eq_mul_div, hxdef]
        ring
      rw [e]
      linarith only [h5, h8]

/-- **`0.27 n log n` gates for qubits**, against `1.34 n log n` for random perfect matchings. -/
theorem fewestGatesStrongAdditive : FewestGatesStrongAdditive := by
  intro q η ε hq hη hε hε1
  obtain ⟨D₁, h1⟩ := strongDesignFewGates q η ε hq hη hε
  obtain ⟨N, h2⟩ := exists_gates hq hη hε1
  obtain ⟨D₂, h3⟩ := exists_matching_gates hq hη hε1
  refine ⟨max D₁ (max N D₂), fun D hD => ⟨h1 D ((le_max_left _ _).trans hD), fun k L X hk hL h => ?_, fun k T hk h => ?_⟩⟩
  · have hN : N ≤ 2 ^ D := (((le_max_left _ _).trans (le_max_right _ _)).trans hD).trans Nat.lt_two_pow_self.le
    have h4 := h2 (2 ^ D) L X hN hL
      (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) h.isWeakDesign 2 hk)
    rwa [cast_two_pow] at h4
  · exact h3 D k T (((le_max_right _ _).trans (le_max_right _ _)).trans hD) hk h

theorem fewestGatesNotRelative : FewestGatesNotRelative := by
  intro q ε hq hε hε1
  have hlam := lam_pos hq
  obtain ⟨hm0, hm⟩ := growth_log_le hq
  obtain ⟨D₁, h1⟩ := strongDesignFewGates q (1 / 20) ε hq (by norm_num) hε
  obtain ⟨D₂, h2⟩ := exists_matching_gates (η := 1 / 20) hq (by norm_num) hε1
  obtain ⟨N, h3⟩ := exists_not_isRelativeDesign hq
  refine ⟨max D₁ (max D₂ N), fun D hD => ?_⟩
  obtain ⟨L, S, hL, hS⟩ := h1 D ((le_max_left _ _).trans hD)
  have hN : N ≤ 2 ^ D := (((le_max_right _ _).trans (le_max_right _ _)).trans hD).trans Nat.lt_two_pow_self.le
  have hrel : ∀ (k : ℕ) (ε' : ℝ), 2 ≤ k → ε' ≤ 1 / 4 → ¬ IsRelativeDesign (circuitLaw q S) k ε' := fun k ε' hk hε' h =>
    h3 (2 ^ D) k L S hN hk (by rw [cast_two_pow]; exact hL) (h.mono hε')
  refine ⟨L, S, hS, fun k T hk h => ?_, fun k ε' hk hε' => ⟨hrel k ε' hk hε', fun h => ?_⟩⟩
  · have h4 := h2 D k T (((le_max_left _ _).trans (le_max_right _ _)).trans hD) hk h
    have hY : 0 ≤ (2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) :=
      div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ (by norm_num)))) (by linarith only [hlam])
    generalize (2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) = Y at hL h4 hY
    have h5 : 26 / 10 ≤ 2 * Real.log (((q : ℝ) ^ 2 + 1) / 2) / Real.log (2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1)) := by
      rw [le_div_iff₀ hm0]
      exact hm
    have h6 : 342 / 100 * Y ≤ ((T * (2 ^ D / 2) : ℕ) : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hY) h4
      linarith only [h5]
    have h7 : (3 : ℝ) * L ≤ ((T * (2 ^ D / 2) : ℕ) : ℝ) := by linarith only [hL, h6, hY]
    exact_mod_cast h7
  · exact hrel k ε' hk hε' ⟨h.1, fun x _ o => h.2 x o⟩

theorem gridStrongAddLargeQ : GridStrongAddLargeQ := by
  intro D κ hD hκ
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith only [hD']
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * D / κ + 1)
  refine ⟨max N 2, fun q σ ε δ hqN hσ hε hδ => ?_⟩
  have hq : 2 ≤ q := (le_max_right N 2).trans hqN
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hNq : (N : ℝ) ≤ q := by exact_mod_cast (le_max_left N 2).trans hqN
  obtain ⟨v, w, -, -, hvw1, hvw2, H⟩ := StrongDesign.GridFront.gridStrongAddSharp q D σ hq hD hσ
  obtain ⟨L₁, h1⟩ := H (κ / 2) δ (half_pos hκ) hδ
  -- the speed
  have hQ : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
  have hs0 : 0 < wallSpeed q := by
    unfold wallSpeed
    exact div_pos hQ (by positivity)
  have hm0 : 0 < min v w := (div_pos hs0 hD0).trans_le hvw1
  have hlow : (D : ℝ) ≤ 1 / min v w := by
    rw [le_div_iff₀ hm0]
    have h2 : min v w ≤ 1 / D := ((min_le_left v w).trans (le_max_left v w)).trans hvw2
    rw [le_div_iff₀ hD0] at h2
    linarith only [h2]
  have hupp : 1 / min v w ≤ D + κ / 2 := by
    rw [div_le_iff₀ hm0]
    have h2 : 1 ≤ (D + κ / 2) * (wallSpeed q / D) := by
      unfold wallSpeed
      rw [div_div, ← mul_div_assoc, le_div_iff₀ (mul_pos (by positivity) hD0)]
      have h3 : 4 * D ≤ ((q : ℝ) ^ 2 - 1) * κ := by
        have h4 : 4 * D / κ ≤ (q : ℝ) ^ 2 - 1 := by nlinarith only [hN, hNq, hq']
        rwa [div_le_iff₀ hκ] at h4
      linarith only [h3]
    exact h2.trans (mul_le_mul_of_nonneg_left hvw1 (by linarith only [hD0, hκ]))
  -- the error
  have ha : 0 < 1 / ((D : ℝ) + 2) := by positivity
  have hlim : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / ((D : ℝ) + 2))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨L₂, h2⟩ := Filter.eventually_atTop.1 (hlim.eventually (Filter.eventually_ge_atTop (-Real.log ε)))
  refine ⟨max L₁ L₂, fun L T hL => ⟨fun hT => ?_, fun hT k hk => ?_⟩⟩
  · have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    refine ((h1 L T ((le_max_left _ _).trans hL)).1 (le_trans (mul_le_mul_of_nonneg_right ?_ hL0) hT)).mono ?_
    · linarith only [hupp]
    · have h3 : -Real.log ε ≤ (L : ℝ) ^ (1 / ((D : ℝ) + 2)) := h2 L ((le_max_right _ _).trans hL)
      calc Real.exp (-(L : ℝ) ^ (1 / ((D : ℝ) + 2))) ≤ Real.exp (Real.log ε) :=
            Real.exp_le_exp.2 (by linarith only [h3])
        _ = ε := Real.exp_log hε
  · have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    refine (h1 L T ((le_max_left _ _).trans hL)).2 (hT.trans (mul_le_mul_of_nonneg_right ?_ hL0)) k hk
    linarith only [hlow, hκ]

end StrongKDesign

end
