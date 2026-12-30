import Designs.Model.GraphWeightStatement
import Designs.Model.MinCutDefsStatement
import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Anticoncentration gives a weak 2-design with relative error

`meanCollision ν x` is the mean collision probability of the output distribution on the input `|x⟩`: the probability
that two measurements in the computational basis give the same outcome, averaged over `ν`. For Haar it is
`2/(q^n + 1)`, and a circuit *anticoncentrates* if it is of this order.

* `AnticoncentrationRelative`: let the mean collision probability of a circuit be at most `1 + M` times its Haar value,
  on one computational basis input. Follow or precede the circuit by `m` layouts `W₁, …, W_m`, each of which has gates
  that connect all sites; they may all be different. If `m ≥ L₀ + log⁺ (M/ε) / log ((q² + 1)/(2q))`, the result is a weak
  2-design with relative error `ε`. Here `L₀` depends on `q` only, not on the number of sites or on the geometry.
* `AnticoncentrationRelativeLayers`: the same for a fixed sequence of layers of which every `ℓ` consecutive ones connect
  all sites. If the first `T` layers satisfy the condition on the collision probability, the first `T'` layers are a weak
  2-design with relative error `ε` for every `T' ≥ T + C ℓ (1 + log⁺ (M/ε))`, where `C` depends on `q` only.
* `AnticoncentrationRelativeRandomEdges`: the same for independent uniformly random edges of a connected graph with `E`
  edges, of which `c` are in a smallest cut. Here `C (E/c) (1 + log⁺ (M/ε))` further gates are enough, and `C` depends on
  `q` only. This is informative if `E/c` is small compared with the number of gates that anticoncentration needs.
* `CollisionOfRelativeDesign`: the converse. A weak 2-design with relative error `ε` satisfies the condition on the
  collision probability with `M = ε`, on every input.
* `MeanCollisionHaar`: the Haar value is `2/(q^n + 1)`.

So let `T_AC(ε)` be the smallest number of layers with collision probability at most `1 + ε` times the Haar value, and
`T_rel(ε)` the smallest number of layers with relative error `ε`. If every `ℓ` consecutive layers connect all sites, then
`T_AC(ε) ≤ T_rel(ε) ≤ T_AC(ε) + C ℓ` up to rounding, with `C` depending on `q` only. For random edges of a connected graph
the two numbers of gates differ by at most `C E/c`.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign
open StrongKDesign (reE reW IsMinCut)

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

/-- **Anticoncentration and the relative error, any fixed layouts**, `k = 2`. If a circuit has mean collision probability
at most `1 + M` times the Haar value on one computational basis input, then the circuit followed or preceded by at least
`L₀(q) + log⁺ (M/ε) / log ((q² + 1)/(2q))` layouts, each of which connects all sites, is a weak 2-design with relative
error `ε`. The layouts may all be different. The first edge of a list acts first. -/
def AnticoncentrationRelative : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ L₀ : ℕ, ∀ (n : ℕ) (S : List (Edge n)) (Ws : List (List (Edge n))) (x : Reg n q) (M ε : ℝ),
    2 ≤ n → (∀ W ∈ Ws, IsWindow W) → 0 ≤ M → 0 < ε →
    meanCollision (circuitLaw q S.get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    L₀ + Real.posLog (M / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ Ws.length →
      IsRelativeDesign (circuitLaw q (S ++ Ws.flatten).get) 2 ε ∧
      IsRelativeDesign (circuitLaw q (Ws.flatten ++ S).get) 2 ε

/-- The gates of the `T` layers `s, s + 1, …, s + T - 1`, in this order. -/
def layerGates {n : ℕ} (layer : ℕ → List (Edge n)) (s T : ℕ) : List (Edge n) :=
  ((List.range T).map fun t => layer (s + t)).flatten

/-- **Anticoncentration and the relative error, a fixed sequence of layers**, `k = 2`. Let every `ℓ` consecutive layers
connect all sites. If the first `T` layers have mean collision probability at most `1 + M` times the Haar value on one
computational basis input, then the first `T'` layers are a weak 2-design with relative error `ε`, for every
`T' ≥ T + C(q) ℓ (1 + log⁺ (M/ε))`. -/
def AnticoncentrationRelativeLayers : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ) (layer : ℕ → List (Edge n)) (x : Reg n q) (T T' : ℕ) (M ε : ℝ),
    2 ≤ n → (∀ s, IsWindow (layerGates layer s ℓ)) → 0 ≤ M → 0 < ε →
    meanCollision (circuitLaw q (layerGates layer 0 T).get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * ℓ * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (circuitLaw q (layerGates layer 0 T').get) 2 ε

/-- **Anticoncentration and the relative error, random edges of a connected graph**, `k = 2`. If `T` uniformly random
edges have mean collision probability at most `1 + M` times the Haar value on one computational basis input, then
`C(q) (E/c) (1 + log⁺ (M/ε))` further random edges give a weak 2-design with relative error `ε`; `E` is the number of
edges of the graph and `c` the number of edges in a smallest cut. -/
def AnticoncentrationRelativeRandomEdges : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) (x : Reg n q)
    (T T' : ℕ) (M ε : ℝ), 2 ≤ n → G.Connected → IsMinCut G c → 0 ≤ M → 0 < ε →
    meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * ((reE G : ℝ) / c) * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (randomEdgeLaw q (reW G) T') 2 ε

end ApproxDesign

end
