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
  on one computational basis input. Follow or precede the circuit by `m` copies of a layout `W` whose gates connect all
  sites. If `m ≥ L₀ + log⁺ (M/ε) / log ((q² + 1)/(2q))`, the result is a weak 2-design with relative error `ε`. Here
  `L₀` depends on `q` only, not on the number of sites or on the geometry.
* `AnticoncentrationRelativeRandomEdges`: the same for independent uniformly random edges of a connected graph with `E`
  edges, where `C E (1 + log⁺ (M/ε))` further gates are enough and `C` depends on `q` only. This is informative if `E`
  is small compared with the number of gates that anticoncentration needs, for example at bounded average degree.
* `CollisionOfRelativeDesign`: the converse. A weak 2-design with relative error `ε` satisfies the condition on the
  collision probability with `M = ε`, on every input.
* `MeanCollisionHaar`: the Haar value is `2/(q^n + 1)`.

So for a periodic layout whose period connects all sites, and for fixed `M` and `ε`, the smallest depth with collision
probability at most `1 + M` times the Haar value and the smallest depth with relative error `ε` differ by a number of
periods that depends on `q`, `M` and `ε` only. For random edges of a connected graph the two numbers of gates differ by
at most `E` times such a constant.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign
open StrongKDesign (reE reW)

/-- The mean collision probability `E ∑_y |⟨y|U|x⟩|⁴` on the input `|x⟩`. -/
def meanCollision {n q : ℕ} (ν : Measure (UG (Reg n q))) (x : Reg n q) : ℝ :=
  ∫ U, ∑ y, ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4 ∂ν

/-- The mean collision probability of a Haar random unitary is `2/(q^n + 1)`. -/
def MeanCollisionHaar : Prop :=
  ∀ (n q : ℕ) (x : Reg n q), meanCollision (haar (Reg n q)) x = 2 / ((q : ℝ) ^ n + 1)

/-- **Relative error bounds the collision probability**, `k = 2`. A weak 2-design with relative error `ε` has mean
collision probability at most `1 + ε` times the Haar value, on every computational basis input. -/
def CollisionOfRelativeDesign : Prop :=
  ∀ (n q : ℕ) (ν : Measure (UG (Reg n q))) (x : Reg n q) (ε : ℝ), IsRelativeDesign ν 2 ε →
    meanCollision ν x ≤ (1 + ε) * (2 / ((q : ℝ) ^ n + 1))

/-- **Anticoncentration and the relative error, repeated layouts**, `k = 2`. If a circuit has mean collision probability
at most `1 + M` times the Haar value on one computational basis input, then the circuit followed or preceded by `m`
copies of a layout that connects all sites is a weak 2-design with relative error `ε`, for
`m ≥ L₀(q) + log⁺ (M/ε) / log ((q² + 1)/(2q))`. The first edge of a list acts first. -/
def AnticoncentrationRelative : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ L₀ : ℕ, ∀ (n : ℕ) (S W : List (Edge n)) (x : Reg n q) (M ε : ℝ) (m : ℕ),
    2 ≤ n → IsWindow W → 0 ≤ M → 0 < ε →
    meanCollision (circuitLaw q S.get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    L₀ + Real.posLog (M / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ m →
      IsRelativeDesign (circuitLaw q (S ++ (List.replicate m W).flatten).get) 2 ε ∧
      IsRelativeDesign (circuitLaw q ((List.replicate m W).flatten ++ S).get) 2 ε

/-- **Anticoncentration and the relative error, random edges of a connected graph**, `k = 2`. If `T` uniformly random
edges have mean collision probability at most `1 + M` times the Haar value on one computational basis input, then
`C(q) E (1 + log⁺ (M/ε))` further random edges give a weak 2-design with relative error `ε`; `E` is the number of edges
of the graph. -/
def AnticoncentrationRelativeRandomEdges : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Reg n q)
    (T T' : ℕ) (M ε : ℝ), 2 ≤ n → G.Connected → 0 ≤ M → 0 < ε →
    meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * reE G * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (randomEdgeLaw q (reW G) T') 2 ε

end ApproxDesign

end
