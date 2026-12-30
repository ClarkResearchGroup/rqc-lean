import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Equivalence
import Results.Definitions.Laws

/-!
# The spectral gap of every circuit that connects all sites

Take any list of two-site gates that connects all `n ≥ 2` sites, with independent Haar random gates. Such a list is
called a window. Its `k`-copy average `M` maps a matrix `X` to the mean of `(U^{⊗k} ⊗ 1) X (U^{⊗k} ⊗ 1)†` over the
circuit `U`. Let `E` be the same average for a Haar random unitary on all sites. Then

  `‖M X - E X‖² ≤ (28/29) ‖X‖²` for every `X`,

with the Hilbert–Schmidt norm `‖X‖² = tr(X† X)`. So `M - E` has operator norm at most `√(28/29) < 0.983`. The constant
does not depend on the local dimension `q ≥ 2`, on `n` or `k`, on the graph, on the order or the depth of the circuit,
or on how often a pair of sites occurs.

If a circuit is repeated periodically, `T` periods have the average `M^T`, and `M^T - E = (M - E)^T`. So one period of
every periodic circuit has a spectral gap bounded below by an absolute constant.

* `WindowGap`: the bound for one window.
* `WindowProductGap`: a circuit that contains `T` disjoint windows, which may all be different, has the factor
  `(28/29)^T`. The gates between the windows are arbitrary.

This is a bound in the Hilbert–Schmidt norm. It does not say after how many windows the circuit is a `k`-design; for
that see `RelKDesign` in `Results/Weak/Relative/HigherMoments.lean`.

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
Hilbert–Schmidt norm at most `28/29` times that of `X`, for every number `k` of copies, every reference system `R` and
every matrix `X`. -/
def WindowGap : Prop :=
  ∀ (q n k L : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → IsWindow (List.ofFn S) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ 28 / 29 * sqNorm X

/-- **The gap of a product of different windows.** If the circuit `S` contains `T` disjoint windows, blocks of
consecutive gates each of which connects all `n ≥ 2` sites, then the factor in `WindowGap` is `(28/29)^T`. The windows
may be different, and the gates between them are arbitrary. -/
def WindowProductGap : Prop :=
  ∀ (q n k L T : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → HasWindows S T IsWindow →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ (28 / 29) ^ T * sqNorm X

end StrongKDesign

end
