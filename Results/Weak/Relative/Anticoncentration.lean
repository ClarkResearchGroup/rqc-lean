import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Anticoncentration gives a weak 2-design with relative error

`meanCollision ν x` is the mean collision probability of the output distribution on the input `|x⟩`: the probability
that two measurements in the computational basis give the same outcome, averaged over `ν`. For Haar it is
`2/(q^n + 1)`, and a circuit *anticoncentrates* if it is of this order.

* `AnticoncentrationRelative`: let the mean collision probability of a circuit be at most `1 + M` times its Haar value,
  on one input. Follow or precede the circuit by `m` copies of a layout `W` whose gates connect all sites. If
  `m ≥ L₀ + log⁺ (M/ε) / log ((q² + 1)/(2q))`, the result is a weak 2-design with relative error `ε`. Here `L₀` depends
  on `q` only, not on the number of sites or on the geometry.
* `AnticoncentrationRelativeRandomEdges`: the same for independent uniformly random edges of a connected graph with `E`
  edges, where `C E (1 + log⁺ (M/ε))` further gates are enough and `C` depends on `q` only.

Every weak 2-design with relative error `ε` satisfies the condition on the collision probability with `M = ε`. So for a
layout with a fixed period the two depths differ by a number of periods that does not depend on the number of sites, and
for random edges the two numbers of gates differ by at most a constant times the number of edges.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign
open StrongKDesign (reE reW)

/-- The mean collision probability `E ∑_y |⟨y|U|x⟩|⁴` on the input `|x⟩`. -/
def meanCollision {n q : ℕ} (ν : Measure (UG (Reg n q))) (x : Reg n q) : ℝ :=
  ∫ U, ∑ y, ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4 ∂ν

/-- **Anticoncentration and the relative error, repeated layouts**, `k = 2`. The first edge of a list acts first. -/
def AnticoncentrationRelative : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ L₀ : ℕ, ∀ (n : ℕ) (S W : List (Edge n)) (x : Reg n q) (M ε : ℝ) (m : ℕ),
    2 ≤ n → IsWindow W → 0 ≤ M → 0 < ε → ε ≤ 1 →
    meanCollision (circuitLaw q S.get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    L₀ + Real.posLog (M / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ m →
      IsRelativeDesign (circuitLaw q (S ++ (List.replicate m W).flatten).get) 2 ε ∧
      IsRelativeDesign (circuitLaw q ((List.replicate m W).flatten ++ S).get) 2 ε

/-- **Anticoncentration and the relative error, random edges of a connected graph**, `k = 2`. -/
def AnticoncentrationRelativeRandomEdges : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Reg n q)
    (T T' : ℕ) (M ε : ℝ), 2 ≤ n → G.Connected → 0 ≤ M → 0 < ε → ε ≤ 1 →
    meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * reE G * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (randomEdgeLaw q (reW G) T') 2 ε

end ApproxDesign

end
