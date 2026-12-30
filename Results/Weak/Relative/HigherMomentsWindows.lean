import Designs.Graphs.GridDStatement
import Designs.Model.WindowSequenceStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws

/-!
# Weak `k`-designs with relative error from consecutive windows, without the factor `log k`

A circuit is a sequence of windows. Each window connects all sites, and `C (k + log n + log (1/ε))` windows are enough
for a weak `k`-design with relative error `ε`. The constant `C` does not depend on `n`, `k` or `ε`, and there is no
condition on `k` compared with `n`. For all `k` and `n` the general theorem `RelKDesign`
(`Results/Weak/Relative/HigherMoments.lean`) has the count `k min(L, n) + L log n + log (1/ε)`, `L = log (2k)`.

* `RelGraphWindows`: every window contains all edges of a fixed connected graph and has at most `χ` layers. The order
  of the gates is arbitrary and may change from window to window. `C` depends on `q` and `χ`.
* `RelPeriodicLayout`: the case of one list of at most `χ` layers that connects all sites and is repeated.
* `RelGridBrickworkLinear`: the case of brickwork on a grid in `D` dimensions with any order of the layers. This is
  `RelGridBrickwork` (`Results/Weak/Relative/HigherMomentsBoundary.lean`) without the condition `k⁸ ≤ q^n` and without
  the factor `(log 2k)^(1/D)`.
* `RelStarSweeps`: every window consists of gates that contain one fixed site and touches all other sites, in any order.
  The depth of such a window is at least `n - 1`. `C` depends on `q` only.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Windows on a connected graph.** For every `q ≥ 2` and `χ` there is a constant `C > 0` with the following property.
Let `G` be a connected graph on `n ≥ 2` sites. Let every window of the circuit use only edges of `G`, contain every edge
of `G` at least once, and have at most `χ` layers; the windows may be different. Then `C (k + log n + log (1/ε))`
windows form a weak `k`-design with relative error `ε`, for all `k ≥ 1` and `0 < ε ≤ 1`. -/
def RelGraphWindows : Prop :=
  ∀ q χ : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (Ws : List (List (Edge n))) (ε : ℝ),
    2 ≤ n → 1 ≤ k → G.Connected → (∀ B ∈ Ws, IsGraphWindow G χ B) → 0 < ε → ε ≤ 1 →
    C * (k + Real.log n + Real.log (1 / ε)) ≤ Ws.length →
    IsRelativeDesign (circuitLaw q Ws.flatten.get) k ε

/-- **Repeated layouts.** For every `q ≥ 2` and `χ` there is a constant `C > 0` with the following property. Let `B`
be a list of gates on `n ≥ 2` sites that has at most `χ` layers and connects all sites. Then
`R ≥ C (k + log n + log (1/ε))` repetitions of `B` form a weak `k`-design with relative error `ε`. -/
def RelPeriodicLayout : Prop :=
  ∀ q χ : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k R : ℕ) (B : List (Edge n)) (ε : ℝ),
    2 ≤ n → 1 ≤ k → IsWindow B → HasLayers χ B → 0 < ε → ε ≤ 1 →
    C * (k + Real.log n + Real.log (1 / ε)) ≤ R →
    IsRelativeDesign (circuitLaw q (List.replicate R B).flatten.get) k ε

/-- **Brickwork on a grid in `D` dimensions.** For every `q ≥ 2` and `D ≥ 1` there is a constant `C > 0` such that for
the `L × ⋯ × L` grid, `L ≥ 2`, with `n = L^D` sites, and for every order of the `2D` layers of a period,
`s ≥ C (k + log n + log (1/ε))` periods form a weak `k`-design with relative error `ε`. -/
def RelGridBrickworkLinear : Prop :=
  ∀ q D : ℕ, 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (L k s : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2),
    2 ≤ L → 1 ≤ k → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
    C * (k + Real.log ((L ^ D : ℕ) : ℝ) + Real.log (1 / ε)) ≤ s →
    IsRelativeDesign (circuitLaw q (brickwork L D (2 * D * s) σ).get) k ε

/-- **Sweeps of a star, in any order.** For every `q ≥ 2` there is a constant `C > 0` with the following property. Let
`c` be one of `n ≥ 2` sites. Let every window of the circuit consist of gates that contain `c`, at least one for each
other site; the order of the gates is arbitrary and may change from window to window. Then `C (k + log n + log (1/ε))`
windows form a weak `k`-design with relative error `ε`, for all `k ≥ 1` and `0 < ε ≤ 1`. -/
def RelStarSweeps : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (c : Fin n) (Ws : List (List (Edge n))) (ε : ℝ),
    2 ≤ n → 1 ≤ k → (∀ B ∈ Ws, IsStarSweep c B) → 0 < ε → ε ≤ 1 →
    C * (k + Real.log n + Real.log (1 / ε)) ≤ Ws.length →
    IsRelativeDesign (circuitLaw q Ws.flatten.get) k ε

end StrongKDesign

end
