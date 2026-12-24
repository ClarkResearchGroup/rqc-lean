import StrongKDesign.Hyp
import StrongKDesign.LadderStatement

/-!
# Strong `k`-designs on arbitrary architectures: statements

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Theorem 9, in the interval layout of plan
`Notes/plans/ANALYSIS.md` §2.1 (E1) and §4(b). This file imports only Mathlib (through `StrongKDesign/Hyp.lean`,
`StrongKDesign/LadderStatement.lean`, `StrongKDesign/Defs.lean` and the Statement files of `StrongDesign`). The
proofs are in `StrongKDesign/ArbProof.lean` and `StrongKDesign/NoOS.lean`.

The circuit is cut into the interval layout `L₀ M₁ L₂ … L_{2k−4}` in firing order (`StrongKDesign/Interval.lean`):
`k − 1` blocks `L` and `k − 2` blocks `M`. TEX Theorem 9 uses `2k − 3` lightcone-sized blocks; the interval layout
needs only the `k − 1` blocks `L` to be strong 2-designs, and each block `M` is a stack of `g`-sweeps
(`IsGSweep`, `StrongKDesign/Hyp.lean`: a connected gate list in which each gate meets at most `g` earlier and `g`
later gates).

## Constants

As in `StrongKDesign/LadderStatement.lean`: the ladder `ε_{r−1} = ε_r² / κ` (`κ ≥ 136`) gives
`ε_2 = kEpsTwo κ ε k = κ (ε/κ)^(2^(k−2))`, the middle target `θ = kTheta κ ε k = κ (ε/κ)^(2^(k−3)) / 2`, and
`ε_L = kEpsL κ ε k η = min(ε_2, η θ)`. All errors are in the half norm.

## Main definitions

* `K2Windows n q P R₂`: the `k = 2` input of an architecture, as a guarantee per block: every schedule containing
  `R ≥ R₂ ε'` disjoint consecutive windows satisfying `P` has strong 2-error `≤ ε'` and `m ≤ ε'`. The rows of TEX
  Corollary 10 prove it from the `k = 2` results of `StrongDesign` (`StrongKDesign/Rows/`).

## Main statements


Both are conditional on `MiddleGSweep n q k g N η` (TEX Theorem 7), a hypothesis of the statements. TEX
Proposition 6 (`OneSidedSandwich n q j`), which the proofs use at the levels `3 ≤ j ≤ k`, is proved for all
`n, q, j` (`oneSidedSandwich`, `StrongKDesign/Sandwich/Assembly3.lean`) and is not a hypothesis.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The `k = 2` input of an architecture: every schedule with at least `R₂ ε'` disjoint consecutive windows
satisfying `P` (extra gates allowed before, between and after them) has strong 2-error `≤ ε'` and `m ≤ ε'`, for
every `0 < ε' ≤ 1`. -/
def K2Windows (n q : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 → ∀ (R M : ℕ) (S : Fin M → Edge n), HasWindows S R P → R₂ ε' ≤ R →
    SErrLe (lawAvg (q := q) S) 2 ε' ∧ MErrLe (q := q) S ε'

end StrongKDesign
