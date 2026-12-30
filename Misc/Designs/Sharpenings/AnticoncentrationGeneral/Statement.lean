import Designs.Model.MinCutDefsStatement
import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement
import Results.Weak.Relative.Anticoncentration

/-!
# Anticoncentration gives a weak 2-design with relative error: any fixed layout, and random edges by minimum cut

`k = 2` queries. The hypothesis is always that a circuit has mean collision probability at most `1 + M` times its Haar
value `2/(q^n + 1)` on one computational basis input (`meanCollision`). All constants depend on `q` only.

* `AnticoncentrationRelativeLayouts`: follow or precede the circuit by `m` layouts `W₁, …, W_m`, each of which connects
  all sites. They may all be different. If `m ≥ L₀ + log⁺ (M/ε) / log ((q² + 1)/(2q))`, the result is a weak 2-design
  with relative error `ε`.
* `AnticoncentrationRelativeLayers`: a fixed sequence of layers in which every `ℓ` consecutive layers connect all sites.
  If the first `T` layers have mean collision probability at most `1 + M` times the Haar value, then the first `T'`
  layers are a weak 2-design with relative error `ε` for `T' ≥ T + C ℓ (1 + log⁺ (M/ε))`. With `M = ε` this is
  `T_rel(ε) ≤ T_AC(ε) + C ℓ`.
* `AnticoncentrationRelativeMinCut`: independent uniformly random edges of a connected graph with `E` edges, `c` of them
  in a smallest cut. `C (E/c) (1 + log⁺ (M/ε))` further gates are enough.

`CollisionRelativeWords` and `CollisionRelativeMinCut` are the corresponding statements for the label chain.
-/

noncomputable section

namespace ApproxDesign

open StrongDesign
open StrongKDesign (reE reW IsMinCut)

/-- **Anticoncentration and the relative error, any fixed layouts.** The first edge of a list acts first. -/
def AnticoncentrationRelativeLayouts : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ L₀ : ℕ, ∀ (n : ℕ) (S : List (Edge n)) (Ws : List (List (Edge n))) (x : Reg n q) (M ε : ℝ),
    2 ≤ n → (∀ W ∈ Ws, IsWindow W) → 0 ≤ M → 0 < ε →
    meanCollision (circuitLaw q S.get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    L₀ + Real.posLog (M / ε) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ Ws.length →
      IsRelativeDesign (circuitLaw q (S ++ Ws.flatten).get) 2 ε ∧
      IsRelativeDesign (circuitLaw q (Ws.flatten ++ S).get) 2 ε

/-- The gates of the `T` layers `s, s + 1, …, s + T - 1`, in this order. -/
def layerGates {n : ℕ} (layer : ℕ → List (Edge n)) (s T : ℕ) : List (Edge n) :=
  ((List.range T).map fun t => layer (s + t)).flatten

/-- **Anticoncentration and the relative error, a fixed sequence of layers** of which every `ℓ` consecutive ones connect
all sites. -/
def AnticoncentrationRelativeLayers : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ) (layer : ℕ → List (Edge n)) (x : Reg n q) (T T' : ℕ) (M ε : ℝ),
    2 ≤ n → (∀ s, IsWindow (layerGates layer s ℓ)) → 0 ≤ M → 0 < ε →
    meanCollision (circuitLaw q (layerGates layer 0 T).get) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * ℓ * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (circuitLaw q (layerGates layer 0 T').get) 2 ε

/-- **Anticoncentration and the relative error, random edges of a connected graph** with `E` edges, of which `c` are in
a smallest cut. -/
def AnticoncentrationRelativeMinCut : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) (x : Reg n q)
    (T T' : ℕ) (M ε : ℝ), 2 ≤ n → G.Connected → IsMinCut G c → 0 ≤ M → 0 < ε →
    meanCollision (randomEdgeLaw q (reW G) T) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1)) →
    T + C * ((reE G : ℝ) / c) * (1 + Real.posLog (M / ε)) ≤ T' →
      IsRelativeDesign (randomEdgeLaw q (reW G) T') 2 ε

end ApproxDesign

namespace BlockEquilibration

open StrongDesign StrongKDesign

/-- **Anticoncentration controls the relative error**, any connected words, label chain. -/
def CollisionRelativeWords : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ (L₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (n m : ℕ) (Ws : List (List (Gate n))) (S : List (Gate n)), 2 ≤ n →
    (∀ W ∈ Ws, (gateGraph W).Connected) → Ws.length = L₀ + m → ∀ a b : Config n, parity a = parity b →
      |schedKernel q (S ++ Ws.flatten) a b / sectorWeight q b - 1| ≤
          C * (2 * q / (q ^ 2 + 1)) ^ m *
            (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1) ∧
      |schedKernel q (Ws.flatten ++ S) a b / sectorWeight q b - 1| ≤
          C * (2 * q / (q ^ 2 + 1)) ^ m *
            (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1)

/-- **Anticoncentration controls the relative error**, random edges of a `c`-edge-connected graph with `E` edges, label
chain. The `T` random edges act first, then the fixed circuit `S`. -/
def CollisionRelativeMinCut : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ (n T c : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : List (Gate n)),
    2 ≤ n → G.Connected → 1 ≤ c → G.IsEdgeConnected c → C * ((reE G : ℝ) / c) ≤ T →
    ∀ a b : Config n, parity a = parity b →
      |(∑ γ : Fin T → Edge n, schedWeight (reW G) γ *
            schedKernel q (((List.ofFn γ).map fun e => (⟨e.1.1, e.1.2, e.2⟩ : Gate n)) ++ S) a b) /
          sectorWeight q b - 1| ≤
        C * Real.exp (-(T / (C * ((reE G : ℝ) / c)))) *
          (schedKernel q S (fun _ => true) (fun _ => true) / sectorWeight q (fun _ : Fin n => true) - 1)

end BlockEquilibration

end
