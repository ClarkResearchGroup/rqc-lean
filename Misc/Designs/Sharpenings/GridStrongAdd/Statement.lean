import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, strong additive error of order two: the sharp depth (statement)

This file imports only Mathlib (through the Statement files it imports).

`GridStrongAddSharp`: on the open grid of side `L` the error of brickwork as a strong 2-design falls from almost `1` to
almost `0` around the depth `L / min v w`. The numbers `v` and `w` are the speeds, along the diagonal of the grid, at
which the support of a one-site operator spreads when it is conjugated by the circuit and by its inverse.

* `gridReach` is the distance that a set has reached in all `D` directions at once, and `frontMean` its mean for the
  support of a one-site operator after `n` layers, on a grid so large that the sides do not matter.
* `IsFrontSpeed` says that `frontMean / n` tends to the given number.
* No closed form of the speeds is known for `D ≥ 2`. Proved here is `(q² - 1)/(q² + 1) / D ≤ v, w ≤ 1/D`. For qubits
  in two dimensions simulations give a depth of about `2.54 L`; this is not part of the theorem.
-/

open Filter Topology

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign circuitLaw)

/-- How far the set `A` of sites of the grid reaches beyond the site `u` in all `D` directions at once: the largest
value over `x ∈ A` of `min_i (x_i - u_i)`, where `x_i = x / L ^ i % L` are the coordinates. -/
def gridReach {L D : ℕ} (u : Fin (L ^ D)) (A : Finset (Fin (L ^ D))) : ℝ :=
  ⨆ x : {x // x ∈ A}, ⨅ i : Fin D, (((x.1.1 / L ^ i.1 % L : ℕ) : ℝ) - ((u.1 / L ^ i.1 % L : ℕ) : ℝ))

/-- The centre of the grid of side `2 n + 1`. -/
def gridCentre (D n : ℕ) : Fin ((2 * n + 1) ^ D) := finFunctionFinEquiv fun _ => ⟨n, by omega⟩

/-- The mean of `gridReach` for the support of a Pauli operator that starts at the centre of the grid of side `2 n + 1`
and is conjugated by the circuit `S`. The support follows the Markov chain `suppKernel`
(`Designs/Model/TwoQueries/Statement.lean`): a gate that meets the support replaces it on its two sites by both sites
with probability `(q² - 1)/(q² + 1)` and by either single site with probability `1/(q² + 1)`; the last gate of the list
acts first. -/
def frontMean (q D n : ℕ) (S : List (Edge ((2 * n + 1) ^ D))) : ℝ :=
  ∑ A, suppKernel q S.get {gridCentre D n} A * gridReach (gridCentre D n) A

/-- `v` is the speed per layer at which the support spreads along the diagonal of the grid, for the circuits `S n` of
`n` layers. -/
def IsFrontSpeed (q D : ℕ) (S : ∀ n : ℕ, List (Edge ((2 * n + 1) ^ D))) (v : ℝ) : Prop :=
  Tendsto (fun n : ℕ => frontMean q D n (S n) / n) atTop (𝓝 v)

/-- **The sharp depth of strong 2-designs from grid brickwork**, side `L`, any dimension `D ≥ 1`, any periodic order `σ`
of the `2 D` layers. Let `v` and `w` be the speeds of the circuit and of the reversed circuit. Depth
`(1 / min v w + η) L` gives a strong 2-design with error `exp (-L^(1/(D+2)))`. At depth `(1 / min v w - η) L` the circuit
is not a strong `k`-design with error `1 - δ`, for any `k ≥ 2`. Both hold for all `η, δ > 0` once `L` is large. How large
`L` must be is not explicit, and the values of `v` and `w` are not computed. -/
def GridStrongAddSharp : Prop :=
  ∀ (q D : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 1 ≤ D → IsBrickOrder D σ →
    ∃ v w : ℝ, IsFrontSpeed q D (fun n => brickwork (2 * n + 1) D n σ) v ∧
      IsFrontSpeed q D (fun n => (brickwork (2 * n + 1) D n σ).reverse) w ∧
      wallSpeed q / D ≤ min v w ∧ max v w ≤ 1 / D ∧
      ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L →
        ((1 / min v w + η) * L ≤ T →
          IsStrongDesign (circuitLaw q (brickwork L D T σ).get) 2 (Real.exp (-(L : ℝ) ^ (1 / ((D : ℝ) + 2))))) ∧
        ((T : ℝ) ≤ (1 / min v w - η) * L → ∀ k : ℕ, 2 ≤ k →
          ¬ IsStrongDesign (circuitLaw q (brickwork L D T σ).get) k (1 - δ))

end StrongDesign

end
