import Designs.Weak.Relative.SecondMoments.SignChain.Statement

/-!
# Relative error when edges are sampled i.i.d.: statements

Theorem R of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`. Imports only Mathlib (through
`Designs.Weak.Relative.SecondMoments.SignChain.Statement`). The proofs are in
`Misc/Designs/BlockEquilibration/RandomEdge/`.

Model: `w : Gate n → ℝ` is a probability vector on ordered pairs of distinct sites; each step of the sign chain applies
`P_e` for an independent `e ∼ w`, so the `T`-step kernel is `P̄^T`, `P̄ = ∑_e w_e P_e` (`avgKernel`). `cG` is any
nonnegative lower bound for the cut weights `w(∂A)` of the nonempty proper subsets `A`.

This is the sign chain only, not the circuit. The circuit-level theorem on the main line is `RelativeDesignEdges`
(`Designs/Weak/Relative/SecondMoments/ArchitecturesStatement.lean`), with `log (16 q n²/ε)` where the bounds here have
`log (n/ε)`.

## Main statements

* `TheoremR`: for all `T` and `σ, τ` of equal parity,
  `1 − (n−1)(1−κ)^T ≤ P̄^T(σ,τ)/π_s(τ) ≤ 1 + A_q (e^δ − 1)`, with `κ = p' c_G/2`,
  `p' = ((q−1)/(q+1))²`, `δ = (n−1)((q+1)/(q−1))(1−κ)^T` and `A_q = 2q²(1+q^{−n})/(q²−1)`.
* `TheoremRDepth`: `T ≥ (2/(p' c_G)) log(1.72 A_q (q+1) n/((q−1) ε))` gives relative error `≤ ε`.
* `TheoremRQubit`: `q = 2`, `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error `≤ ε`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- `P̄ = ∑_e w_e P_e`, one step with an edge drawn from `w`. -/
def avgKernel (q : ℝ) (w : Gate n → ℝ) : Matrix (Config n) (Config n) ℝ :=
  ∑ e, w e • gateKernel q e

/-- `κ = p' c_G / 2`. -/
def kappaR (q cG : ℝ) : ℝ := pPrime q * cG / 2

/-- `δ = (n−1)((q+1)/(q−1))(1−κ)^T`. -/
def deltaR (n : ℕ) (q cG : ℝ) (T : ℕ) : ℝ :=
  ((n : ℝ) - 1) * ((q + 1) / (q - 1)) * (1 - kappaR q cG) ^ T

/-- **Theorem R**: two-sided relative-error bound for the i.i.d.-edge sign chain. -/
def TheoremR : Prop :=
  ∀ (n : ℕ) (q : ℝ) (w : Gate n → ℝ) (cG : ℝ), 2 ≤ n → 1 < q → IsCutBound w cG →
    ∀ (T : ℕ) (σ τ : Config n), parity σ = parity τ →
      1 - ((n : ℝ) - 1) * (1 - kappaR q cG) ^ T ≤ (avgKernel q w ^ T) σ τ / sectorWeight q τ ∧
      (avgKernel q w ^ T) σ τ / sectorWeight q τ ≤
        1 + constA n q * (Real.exp (deltaR n q cG T) - 1)

/-- Theorem R, depth form: `T ≥ (2/(p' c_G)) log(1.72 A_q (q+1) n/((q−1) ε))` gives relative
error at most `ε`. -/
def TheoremRDepth : Prop :=
  ∀ (n : ℕ) (q : ℝ) (w : Gate n → ℝ) (cG ε : ℝ), 2 ≤ n → 1 < q → IsCutBound w cG → 0 < cG →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    2 / (pPrime q * cG) * Real.log (1.72 * constA n q * (q + 1) * n / ((q - 1) * ε)) ≤ T →
    ∀ σ τ : Config n, parity σ = parity τ →
      |(avgKernel q w ^ T) σ τ / sectorWeight q τ - 1| ≤ ε

/-- Theorem R for qubits: `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error at most `ε` (uniform
sampling of the edges of `G`: `c_G = mincut/|E|`). -/
def TheoremRQubit : Prop :=
  ∀ (n : ℕ) (w : Gate n → ℝ) (cG ε : ℝ), 2 ≤ n → IsCutBound w cG → 0 < cG →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, 18 / cG * Real.log (17.2 * n / ε) ≤ T →
    ∀ σ τ : Config n, parity σ = parity τ →
      |(avgKernel 2 w ^ T) σ τ / sectorWeight 2 τ - 1| ≤ ε

end BlockEquilibration
