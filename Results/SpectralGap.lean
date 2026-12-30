import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Equivalence
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# The spectral gap of every circuit that connects all sites

Take any list of two-site gates that connects all `n ≥ 2` sites, with independent Haar random gates. Such a list is
called a window. Its `k`-copy average `M` maps a matrix `X` to the mean of `(U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)†` over the
circuit `U`. Let `E` be the same average for a Haar random unitary on all sites. Then

  `‖M X - E X‖² ≤ 2q/(q² + 1) ‖X‖²` for every `X`,

with the Hilbert–Schmidt norm `‖X‖² = tr(X† X)`. For qubits the factor is `4/5`, and it is smaller for larger `q`. So
`M - E` has operator norm at most `√(4/5) < 0.895`. The constant does not depend on `n` or `k`, on the graph, on the
order or the depth of the circuit, or on how often a pair of sites occurs.

If a circuit is repeated periodically, `T` periods have the average `M^T`, and `M^T - E = (M - E)^T`. So one period of
every periodic circuit has a spectral gap bounded below by an absolute constant.

* `WindowGap`: the bound for one window.
* `WindowProductGap`: a circuit that contains `T` disjoint windows, which may all be different, has the factor
  `(2q/(q² + 1))^T`. The gates between the windows are arbitrary.

For two copies, `k = 2`, the best constant for each `n` and `q` is known, and one-dimensional brickwork attains it. Put
`μ = 2q/(q² + 1) · cos(π/n)`.

* `TwoCopyWindowGap`: for every window on `n` sites, `‖M X - E X‖² ≤ μ² ‖X‖²` for every `X` on two copies.
* `TwoCopyWindowProductGap`: with `T` disjoint windows the factor is `μ^(2T)`.
* `BrickworkTwoCopyNorm`: for one period of brickwork on an open chain of `n` sites, `μ` is the smallest possible
  constant: it is the operator norm of `M - E`.
* `BrickworkExtremalTwoCopies`: every bound `‖M X - E X‖ ≤ c ‖X‖` that holds for one period of this brickwork holds for
  every window on the same number of sites. So among all circuits that connect `n` sites, brickwork on an open chain has
  the largest subleading singular value.

These are bounds in the Hilbert–Schmidt norm. They do not say after how many windows the circuit is a `k`-design; for
that see `RelKDesign` in `Results/Weak/Relative/HigherMoments.lean`.

The brickwork is `chainBrickwork n s 2` (`Results/Strong/Relative.lean`): the edges `(i, i + 1)` with `i` of one parity,
then those with `i` of the other parity; `s` decides which parity comes first.

The average is `ApproxDesign.moment` (`Results/Definitions/Equivalence.lean`). It includes a reference system `R` of any
finite size, on which the circuit does not act. For a reference with one state, `X` is a matrix on the `k` copies alone.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw)

/-- The squared Hilbert–Schmidt norm `tr(X† X)`, the sum of the squared absolute values of all entries. -/
def sqNorm {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ := (Xᴴ * X).trace.re

/-- **The spectral gap of every circuit that connects all sites.** Let `S` be a list of gates on `n ≥ 2` sites of
dimension `q ≥ 2` whose graph is connected. The average of `(U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)†` over the circuit `S` with
independent Haar gates differs from the average over a Haar random unitary on all sites by a matrix of squared
Hilbert–Schmidt norm at most `2q/(q² + 1)` times that of `X`, for every number `k` of copies, every reference system `R`
and every matrix `X`. -/
def WindowGap : Prop :=
  ∀ (q n k L : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → IsWindow (List.ofFn S) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * sqNorm X

/-- **The gap of a product of different windows.** If the circuit `S` contains `T` disjoint windows, blocks of
consecutive gates each of which connects all `n ≥ 2` sites, then the factor in `WindowGap` is `(2q/(q² + 1))^T`. The
windows may be different, and the gates between them are arbitrary. -/
def WindowProductGap : Prop :=
  ∀ (q n k L T : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → HasWindows S T IsWindow →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T * sqNorm X

/-- **The spectral gap for two copies, for every circuit that connects all sites.** Let `S` be a list of gates on
`n ≥ 2` sites of dimension `q ≥ 2` whose graph is connected. On two copies, the average over the circuit `S` with
independent Haar gates differs from the average over a Haar random unitary on all sites by at most
`2q/(q² + 1) · cos(π/n)` in the operator norm for the Hilbert–Schmidt inner product, for every reference system `R`. By
`BrickworkTwoCopyNorm` this constant is the best possible for each `n` and `q`. -/
def TwoCopyWindowGap : Prop :=
  ∀ (q n L : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → IsWindow (List.ofFn S) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin 2 → Reg n q) × R) ((Fin 2 → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) 2 X - moment (haar (Reg n q)) 2 X) ≤
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n)) ^ 2 * sqNorm X

/-- **The gap for two copies of a product of different windows.** If the circuit `S` contains `T` disjoint windows, then
the factor in `TwoCopyWindowGap` is `(2q/(q² + 1) · cos(π/n))^(2T)`. The windows may be different, and the gates between
them are arbitrary. -/
def TwoCopyWindowProductGap : Prop :=
  ∀ (q n L T : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → HasWindows S T IsWindow →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin 2 → Reg n q) × R) ((Fin 2 → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) 2 X - moment (haar (Reg n q)) 2 X) ≤
        (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n)) ^ (2 * T) * sqNorm X

/-- **The norm for one period of brickwork on two copies.** For one period of brickwork on an open chain of `n ≥ 2`
sites of dimension `q ≥ 2`, with either parity `s` of the first layer, the smallest `c ≥ 0` with
`‖M X - E X‖ ≤ c ‖X‖` for every `X` on two copies is `2q/(q² + 1) · cos(π/n)`. A reference system with one state is
enough. -/
def BrickworkTwoCopyNorm : Prop :=
  ∀ (q n s : ℕ), 2 ≤ q → 2 ≤ n →
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ X : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (circuitLaw q (chainBrickwork n s 2).get) 2 X - moment (haar (Reg n q)) 2 X) ≤ c ^ 2 * sqNorm X}
      (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / n))

/-- **One-dimensional brickwork is extremal for two copies.** Let `c ≥ 0`. If `‖M X - E X‖ ≤ c ‖X‖` holds on two copies
for one period of brickwork on an open chain of `n ≥ 2` sites, then it holds for every circuit whose gates connect the
`n` sites, on any graph and in any order, and for every reference system `R`. -/
def BrickworkExtremalTwoCopies : Prop :=
  ∀ (q n s : ℕ) (c : ℝ), 2 ≤ q → 2 ≤ n → 0 ≤ c →
    (∀ X : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (circuitLaw q (chainBrickwork n s 2).get) 2 X - moment (haar (Reg n q)) 2 X) ≤ c ^ 2 * sqNorm X) →
    ∀ (L : ℕ) (S : Fin L → Edge n), IsWindow (List.ofFn S) →
      ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin 2 → Reg n q) × R) ((Fin 2 → Reg n q) × R) ℂ),
        sqNorm (moment (circuitLaw q S) 2 X - moment (haar (Reg n q)) 2 X) ≤ c ^ 2 * sqNorm X

end StrongKDesign

end
