import Results.LowerBounds.ChainDepth
import Results.SpectralGap

/-!
# The spectral gap of nearest-neighbour circuits on an open chain, for `k` copies: statements

This file has definitions only. It imports Mathlib and files of `Results/`, and is an audit surface; the proofs are in
`WindowBound.lean` and `Extremal.lean`.

Take a list of gates on an open chain of `n ≥ 2` sites of dimension `q`, where every gate acts on two neighbouring
sites and every one of the `n - 1` pairs of neighbours occurs. The order of the gates and the number of repetitions
are arbitrary. Let `M` be the average of `(U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)†` over the circuit `U` with independent Haar
gates, and let `E` be the same average for a Haar random unitary on all sites. Then

  `‖M X - E X‖ ≤ 2q/(q² + 1) · cos(π/n) ‖X‖` for every `X`,

with the Hilbert–Schmidt norm, for `q ≥ 3` and every number `k` of copies, and for `q = 2` and `k ≤ 3`. One period of
brickwork attains this constant for `k ≥ 2`. So among all these lists of gates brickwork has the
smallest spectral gap.

For two copies the same constant holds for every graph (`TwoCopyWindowGap` in `Results/SpectralGap.lean`). For `q = 2`
and `k ≥ 4` the bound fails at `n = 3`, where one period of brickwork has the norm `1/2`, larger than `2/5`
(`PathGap.Qubit.qubitBrickworkTheorem`).

* `ChainWindowGap`: the bound for one list of gates.
* `ChainWindowProductGap`: a circuit with `T` disjoint blocks of this kind has the factor
  `(2q/(q² + 1) · cos(π/n))^T`.
* `BrickworkExtremalChain`: every bound `‖M X - E X‖ ≤ c ‖X‖` that holds for one period of brickwork holds for every
  such list of gates.

A list of gates on the chain in which every pair of neighbours occurs is a list with `OnChain` (every gate acts on two
neighbouring sites) and `IsWindow` (the graph of the gates is connected).
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw)

/-- **The spectral gap of nearest-neighbour circuits on an open chain.** Let `S` be a list of gates on `n ≥ 2` sites
of dimension `q`. Every gate acts on two neighbouring sites of the open chain, and the gates connect all sites, so
every pair of neighbours occurs. The order and the repetitions are arbitrary. Let `q ≥ 3`, or `q = 2` and `k ≤ 3`. On
`k` copies, the average over the circuit `S` with independent Haar gates differs from the average over a Haar random
unitary on all sites by at most `2q/(q² + 1) · cos(π/n)` in the operator norm for the Hilbert–Schmidt inner product,
for every reference system `R`. For `k ≥ 2` the constant is the best possible, because one period of brickwork attains
it (`twoCopyRate_le_of_sqNorm` in `Designs/Weak/Relative/SecondMoments/BrickworkExtremal.lean`). -/
def ChainWindowGap : Prop :=
  ∀ (q n k L : ℕ) (S : Fin L → Edge n), (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → 2 ≤ n →
    OnChain (List.ofFn S) → IsWindow (List.ofFn S) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n)) ^ 2 * sqNorm X

/-- **The gap of a product of different blocks.** Let the circuit `S` contain `T` disjoint blocks of consecutive gates,
each of which satisfies the conditions of `ChainWindowGap`. Then the factor in `ChainWindowGap` is
`(2q/(q² + 1) · cos(π/n))^(2T)`. The blocks may be different, and the gates between them are arbitrary: they may act on
sites that are not neighbours. -/
def ChainWindowProductGap : Prop :=
  ∀ (q n k L T : ℕ) (S : Fin L → Edge n), (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → 2 ≤ n →
    HasWindows S T (fun B => OnChain B ∧ IsWindow B) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n)) ^ (2 * T) * sqNorm X

/-- **Brickwork is extremal on an open chain, for `k` copies.** Let `q ≥ 3` and `k ≥ 2`, or `q = 2` and
`k ∈ {2, 3}`, and let `c ≥ 0`. If `‖M X - E X‖ ≤ c ‖X‖` holds on `k` copies for one period of brickwork on an open chain
of `n ≥ 2` sites, with either parity `s` of the first layer, then it holds for every list of gates on neighbouring
sites that connects all sites, in any order, and for every reference system `R`. -/
def BrickworkExtremalChain : Prop :=
  ∀ (q n k s : ℕ) (c : ℝ), (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → 2 ≤ k → 2 ≤ n → 0 ≤ c →
    (∀ X : Matrix ((Fin k → Reg n q) × Unit) ((Fin k → Reg n q) × Unit) ℂ,
      sqNorm (moment (circuitLaw q (chainBrickwork n s 2).get) k X - moment (haar (Reg n q)) k X) ≤ c ^ 2 * sqNorm X) →
    ∀ (L : ℕ) (S : Fin L → Edge n), OnChain (List.ofFn S) → IsWindow (List.ofFn S) →
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
        sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ c ^ 2 * sqNorm X

end StrongKDesign

end
