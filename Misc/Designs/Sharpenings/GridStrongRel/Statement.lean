import Designs.Graphs.GridDStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, strong relative error of order two: the sharp depth (statement)

This file imports only Mathlib (through the Statement files it imports).

`GridStrongRelSharp`: on the open grid with `n = L ^ D` sites, `D ≥ 2`, the depth at which brickwork becomes a strong
2-design with relative error `ε` is `2 D (2 n log q + log (1/ε)) / log (1/lam)`, up to a factor `1 + o(1)`, from above
and from below. The number `lam` is the decay rate of an elementary probability: a Pauli matrix on one site is conjugated
by `t` periods of the circuit and again acts on one site only.

* `siteProb` is this probability for the best starting site, and `IsSiteRate` says that `lam` is its decay rate.
* `lam` is measured on grids whose side is larger than the time. The depth of the design is of order `n`, much larger
  than the side.
* `D = 1` is excluded: there a large interval has only one or two boundary edges, and large sets are not expensive.
* The value of `lam` is not computed here. In two dimensions numerical work gives a depth of about `2.19 n` for qubits
  and `2.07 n` for `q = 3`.
-/

noncomputable section

namespace StrongKDesign

open Real Filter Topology
open StrongDesign (brickwork IsBrickOrder suppKernel)
open ApproxDesign (IsStrongRelativeDesign circuitLaw)

/-- The probability that a Pauli matrix on one site `x` of the grid of side `L`, after conjugation by `t` periods
(`2 D t` layers) of brickwork, again acts on one site only; the largest value over `x`. The support follows the Markov
chain `suppKernel`: a gate that meets the support replaces it on its two sites by both sites with probability
`(q² − 1)/(q² + 1)` and by either single site with probability `1/(q² + 1)`. `suppKernel` applies the last gate of a
list first, so the reversed list means that the gates act in the order in which they fire. -/
def siteProb (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (L t : ℕ) : ℝ :=
  ⨆ x : Fin (L ^ D), ∑ y, suppKernel q (brickwork L D (2 * D * t) σ).reverse.get {x} {y}

/-- `lam` is the decay rate per period of `siteProb` on grids so large that no site sees two opposite walls within the
given time. `b` is the parity of the side. -/
def IsSiteRate (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (b : ℕ) (lam : ℝ) : Prop :=
  Tendsto (fun t : ℕ => siteProb q D σ (4 * D * (t + 1) + b) t ^ ((t : ℝ)⁻¹)) atTop (𝓝 lam)

/-- **The sharp depth of strong relative-error 2-designs from grid brickwork**, `n = L ^ D` sites, `D ≥ 2`, any periodic
order `σ` of the `2 D` layers. For each parity `b` of the side there is one constant `lam`, the rate `IsSiteRate`, such
that depth `(1 + δ) 2 D (2 n log q + log (1/ε)) / log (1/lam)` suffices for `k = 2`, and depth
`(1 - δ) 2 D (2 n log q + log (1/ε)) / log (1/lam)` is necessary for every `k ≥ 2`, once `L` is large. The lower bound
holds for `ε ≥ exp (-K n)` with any fixed `K`; for smaller `ε` it holds with `K n` in place of `log (1/ε)`. `lam` may
depend on `b`, because the corners of the grid can see different orders of the layers. How large `L` must be is not
explicit, and the value of `lam` is not computed. -/
def GridStrongRelSharp : Prop :=
  ∀ (q D b : ℕ) (σ : ℕ → Fin D × Fin 2), 2 ≤ q → 2 ≤ D → b < 2 → IsBrickOrder D σ →
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsSiteRate q D σ b lam ∧
      ∀ δ K : ℝ, 0 < δ → 0 < K → ∃ L₀ : ℕ, ∀ L T : ℕ, L₀ ≤ L → L % 2 = b →
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (1 + δ) * (2 * D * (2 * (L : ℝ) ^ D * log q + log (1 / ε)) / log (1 / lam)) ≤ T →
            IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε) ∧
        (∀ (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1 →
          IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) k ε →
            (1 - δ) * (2 * D * (2 * (L : ℝ) ^ D * log q + min (log (1 / ε)) (K * (L : ℝ) ^ D)) / log (1 / lam)) ≤ T)

end StrongKDesign

end
