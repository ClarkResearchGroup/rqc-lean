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

Now let each gate act on a random pair of sites, drawn with the probabilities `w`. Let `c` be the smallest probability
that a gate crosses a cut, that is, has exactly one end in a given nonempty proper set of sites. Then the spectral gap of
one random gate is `c` up to a constant factor that depends only on `q`, for every number `k ≥ 2` of copies and every
graph.

* `RandomGateGap`: the gap is at least `c (q − 1)² / (2 (q² + 1))` for every `k`; for qubits this is `c/10`.
* `RandomGateGapUpper`: the gap is at most `c`, already for two copies.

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
open ApproxDesign (moment circuitLaw randomEdgeLaw)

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

/-- **The spectral gap of random gates with any distribution of the pairs.** Each gate acts on a pair of the `n ≥ 2`
sites drawn independently from the probability distribution `w`. If for every nonempty proper set of sites a gate has
exactly one end in the set with probability at least `c`, then the average over `T` gates differs from the average over
a Haar random unitary on all sites by at most `(1 − c (q − 1)² / (2 (q² + 1)))^T` in the operator norm for the
Hilbert–Schmidt inner product, for every number `k` of copies and every reference system `R`. For qubits the factor is
`1 − c/10`. For uniformly random edges of a connected graph with `E` edges and edge connectivity `m`, `c = m/E`. -/
def RandomGateGap : Prop :=
  ∀ (q n k T : ℕ) (w : Edge n → ℝ) (c : ℝ), 2 ≤ q → 2 ≤ n → IsCutBoundE w c →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (randomEdgeLaw q w T) k X - moment (haar (Reg n q)) k X) ≤
        ((1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)))) ^ T) ^ 2 * sqNorm X

/-- **The gap of random gates is at most the smallest cut.** Let `w` be a probability distribution on the pairs of
sites, and let `0 ≤ c ≤ 1`. If the average over one random gate on two copies differs from the average over a Haar
random unitary by at most `1 − c` in the operator norm for the Hilbert–Schmidt inner product, then every cut is crossed
with probability at least `c`. A reference system with one state is enough. The norm does not decrease with the number
of copies, so this bounds the gap for every `k ≥ 2`. -/
def RandomGateGapUpper : Prop :=
  ∀ (q n : ℕ) (w : Edge n → ℝ) (c : ℝ), 2 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 ≤ c → c ≤ 1 →
    (∀ X : Matrix ((Fin 2 → Reg n q) × Unit) ((Fin 2 → Reg n q) × Unit) ℂ,
      sqNorm (moment (randomEdgeLaw q w 1) 2 X - moment (haar (Reg n q)) 2 X) ≤ (1 - c) ^ 2 * sqNorm X) →
    IsCutBoundE w c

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
