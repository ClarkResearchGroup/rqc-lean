import Results.Definitions.ScheduleLaw
import Results.LowerBounds.ChainDepth
import Results.SpectralGap

/-!
# Two copies control `k` copies: statements

This file has definitions only. It imports Mathlib and files of `Results/`, and is an audit surface; the proofs are in
`AnyGraph.lean` and `Line.lean`.

Take any random circuit of two-site Haar gates on `n ≥ 2` sites of dimension `q`: the list of the pairs of sites is
drawn from any distribution with finitely many values (`RandomSchedule`), and the gates are independent. A fixed circuit
is the case of one value. Let `M` be the average of `(U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)†` over the circuit `U`, let `E` be the
same average for a Haar random unitary on all sites, and let `‖M - E‖_k` be the operator norm for the Hilbert–Schmidt
inner product. The theorems bound `‖M - E‖_k` by `‖M - E‖_2`, the norm of the same circuit on two copies. Nothing else
about the circuit enters.

* `GapOfTwoCopies`: `‖M - E‖_k ≤ ‖M - E‖_2^(1/2)` for `q ≥ 3` and every `k`, and for `q = 2` and `k ≤ 3`.
* `GapOfTwoCopiesQubit`: `‖M - E‖_k ≤ ‖M - E‖_2^0.42` for qubits and every `k`.
* `ChainGapEqTwoCopies`: if all gates act on neighbouring sites of an open chain, then `‖M - E‖_k = ‖M - E‖_2` for
  `k ≥ 2`, in the range of `GapOfTwoCopies`.

If a circuit is repeated `T` times, then `M^T - E = (M - E)^T`. So the time after which `‖M^T - E‖` is small is, up to
the factor `2` (or `1/0.42 < 2.4` for qubits and `k ≥ 4`), the same for all `k ≥ 2`, and on a chain it is the same
without a factor.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment scheduleLaw)

/-- **Two copies control `k` copies, for every random circuit on every graph.** Let `S` be a random list of gates on
`n ≥ 2` sites of dimension `q`, with any distribution. Let `q ≥ 3`, or `q = 2` and `k ≤ 3`. If on two copies the average
over the circuit differs from the average over a Haar random unitary on all sites by at most `δ` in the operator norm
for the Hilbert–Schmidt inner product, then on `k` copies it differs by at most `√δ`, for every reference system `R`. On
two copies a reference system with one state is enough. -/
def GapOfTwoCopies : Prop :=
  ∀ (q n k : ℕ) (S : RandomSchedule n) (δ : ℝ), (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → 2 ≤ n → 0 ≤ δ →
    (∀ Z : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (scheduleLaw q S) 2 Z - moment (haar (Reg n q)) 2 Z) ≤ δ ^ 2 * sqNorm Z) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (scheduleLaw q S) k X - moment (haar (Reg n q)) k X) ≤ δ * sqNorm X

/-- **Two copies control `k` copies, for qubits and every `k`.** As `GapOfTwoCopies`, for `q = 2` and every number `k`
of copies, with `δ^0.42` in place of `√δ`. The statement is for squared norms, so the exponent is `21/25 = 2 · 0.42`. -/
def GapOfTwoCopiesQubit : Prop :=
  ∀ (n k : ℕ) (S : RandomSchedule n) (δ : ℝ), 2 ≤ n → 0 ≤ δ →
    (∀ Z : Matrix ((Fin 2 → Reg n 2) × Unit) ((Fin 2 → Reg n 2) × Unit) ℂ,
      sqNorm (moment (scheduleLaw 2 S) 2 Z - moment (haar (Reg n 2)) 2 Z) ≤ δ ^ 2 * sqNorm Z) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n 2) × R) ((Fin k → Reg n 2) × R) ℂ),
      sqNorm (moment (scheduleLaw 2 S) k X - moment (haar (Reg n 2)) k X) ≤ δ ^ (21 / 25 : ℝ) * sqNorm X

/-- **On an open chain `k` copies and two copies have the same norm.** Let `S` be a random list of gates on `n ≥ 2`
sites of dimension `q`, with any distribution, and let every gate act on two neighbouring sites of the open chain. Let
`k ≥ 2`, and let `q ≥ 3`, or `q = 2` and `k ≤ 3`. For every `δ ≥ 0` the average over the circuit differs from the
average over a Haar random unitary by at most `δ` in the operator norm on two copies if and only if it does so on `k`
copies with every reference system `R`. -/
def ChainGapEqTwoCopies : Prop :=
  ∀ (q n k : ℕ) (S : RandomSchedule n) (δ : ℝ), (3 ≤ q ∨ q = 2 ∧ k ≤ 3) → 2 ≤ k → 2 ≤ n → 0 ≤ δ →
    (∀ ω, OnChain (S.sched ω)) →
    ((∀ Z : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (scheduleLaw q S) 2 Z - moment (haar (Reg n q)) 2 Z) ≤ δ ^ 2 * sqNorm Z) ↔
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (scheduleLaw q S) k X - moment (haar (Reg n q)) k X) ≤ δ ^ 2 * sqNorm X)

end StrongKDesign

end
