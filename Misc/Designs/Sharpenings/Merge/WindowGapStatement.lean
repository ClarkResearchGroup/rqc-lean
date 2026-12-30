import Misc.Designs.Sharpenings.Merge.Statement
import Results.SpectralGap

/-!
# The spectral gap of every circuit that connects all sites, for large local dimension: statements

`WindowGap` (`Results/SpectralGap.lean`) bounds `‖M X - E X‖²` by `(28/29) ‖X‖²`, where `M` is the `k`-copy average of a
circuit that connects all sites, and `E` that of a Haar random unitary. Here the factor depends on the local dimension
`q` and tends to `0` for `q → ∞`. With the weight `f = mergeLoss q` of a failed merge it is

  `gapFactor q = √(4 f (1 - f))`,

so the operator norm of `M - E` satisfies `‖M - E‖⁴ ≤ 4 f (1 - f)`. For `q ≥ 3` this is `8 (q² - 1) / (q² + 1)²`, and
`gapFactor q` is at most `4/5` and at most `3/q`. For qubits `gapFactor 2 = √0.99`, which is worse than `28/29`.

* `WindowGapLargeQ`: the bound for one window.
* `WindowProductGapLargeQ`: the factor `(gapFactor q)^T` for a circuit that contains `T` disjoint windows.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment circuitLaw)

/-- The factor `√(4 f (1 - f))` with `f = mergeLoss q`. For `q ≥ 3` it is `√(8 (q² - 1)) / (q² + 1)`. -/
def gapFactor (q : ℕ) : ℝ := √(4 * mergeLoss q * (1 - mergeLoss q))

/-- **The spectral gap of every circuit that connects all sites, with a factor that depends on `q`.** The statement is
that of `WindowGap` with `gapFactor q` in place of `28/29`. It is better for every `q ≥ 3`. -/
def WindowGapLargeQ : Prop :=
  ∀ (q n k L : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → IsWindow (List.ofFn S) →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ gapFactor q * sqNorm X

/-- **The gap of a product of different windows, with a factor that depends on `q`.** The statement is that of
`WindowProductGap` with `gapFactor q` in place of `28/29`. -/
def WindowProductGapLargeQ : Prop :=
  ∀ (q n k L T : ℕ) (S : Fin L → Edge n), 2 ≤ q → 2 ≤ n → HasWindows S T IsWindow →
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin k → Reg n q) × R) ((Fin k → Reg n q) × R) ℂ),
      sqNorm (moment (circuitLaw q S) k X - moment (haar (Reg n q)) k X) ≤ gapFactor q ^ T * sqNorm X

end StrongKDesign

end
