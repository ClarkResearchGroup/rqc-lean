import Designs.Model.ErrorStatement
import Designs.Model.MiddleStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Designs.Model.WindowsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs: criteria for arbitrary circuits

* `CascadeLift`: joins two halves of a fixed circuit. The first half and the inverse of the second are compared with
  Haar only for experiments that make all their queries in parallel, to `U` and `Ū`; the joined circuit is compared
  for adaptive experiments with queries to `U`, `Uᵀ`, `U†`, `Ū`. The theorems on strong `k`-designs with additive
  error use it for fixed schedules, and its version for arbitrary laws (`sErrLe_of_measure`) for random ones. It is
  stated with the error functionals of the proofs (`AFwdLe`, `SErrLe`), not with `IsStrongDesign`.
* `WindowsKDesign`: a fixed schedule with enough disjoint windows is a strong `k`-design, if windows of this type give
  2-designs. The constants are explicit.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Joining two halves.** `S` fires first, then `T`. An experiment is parallel if it applies `p` copies of `U` and
`p'` copies of `Ū` at once. Suppose that every parallel experiment with `p + p' ≤ k` tells the circuit `S` from Haar
with total variation distance at most `η₁`, and the inverse of the circuit `T` with distance at most `η₂`. Then every
adaptive experiment with at most `k` queries to `U, Uᵀ, U†, Ū` tells the joined circuit `cat S T` from Haar with
distance at most `(2k + 1)(√(2η₁) + √(2η₂))`. -/
def CascadeLift : Prop :=
  ∀ (n q k a b : ℕ) (S : Fin a → Edge n) (T : Fin b → Edge n) (η₁ η₂ : ℝ),
    AFwdLe (lawAvg (q := q) S) k η₁ → AFwdLe (lawInvAvg (q := q) T) k η₂ →
    SErrLe (lawAvg (q := q) (cat S T)) k ((2 * k + 1) * (√(2 * η₁) + √(2 * η₂)))

/-- **Strong `k`-designs for general fixed circuits.** Let `P` be a type of window with two properties.

* Every window of type `P` connects all sites, and each of its gates shares a site with at most `g` later and at most
  `g` earlier gates of the window (`IsGSweep`).
* Every schedule with `R₂ ε'` disjoint windows of type `P` is a strong 2-design with error `ε'`, for all `0 < ε' ≤ 1`
  (`K2Windows`).

Then a schedule with `R ≥ 2 ⌈R₂ (etaArbP n q k θ)⌉ + 2 NarbP n q k g ((q − 1)² / (q² + 1)) θ` disjoint windows of type
`P` is a strong `ε`-approximate `k`-design, where `θ = ε² / (8 (2k+1)²)`. The windows may be sweeps of different
graphs, and any gates may fire before, between and after them. For fixed `q, k, g, ε` the second term grows like
`(log n)²`; for consecutive sweeps of one graph `SweepSharpDesign` has a single `log n`. -/
def WindowsKDesign : Prop :=
  ∀ (n q k g : ℕ) (P : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 2 ≤ k → 0 < ε → ε ≤ 1 →
    K2Windows n q P R₂ → (∀ B, P B → IsGSweep g B) → HasWindows S R P →
    2 * ⌈R₂ (etaArbP n q k (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)))⌉₊ +
        2 * NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))
          (ε ^ 2 / (8 * (2 * (k : ℝ) + 1) ^ 2)) ≤ R →
    IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign

end
