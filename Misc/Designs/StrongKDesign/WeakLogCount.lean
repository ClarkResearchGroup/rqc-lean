import Designs.Model.WeakStatement
import Designs.Model.RandomEdgeStatement
import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog
import Designs.KCopies.Step2GatesToRegion.PathGapBasic

/-!
# Weak additive-error `k`-designs in depth `O(log(n/ε))`: the sweep counts

Arithmetic shared by the weak-design proofs with one logarithm (`Misc/Designs/Architectures/Brickwork/WeakLogProof.lean`,
`Misc/Designs/StrongKDesign/WeakLogRouteProof.lean`, `Misc/Designs/StrongKDesign/WeakLogProof.lean`): with the index bound
`x_0 ≤ 2 k n log q` and the target `2ε²`, the logarithm of the relaxation recursion is `log(k n log q / ε²)`, and it
is positive for `n ≥ 2`, `q ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1/2`.

## Main results

* `weakLog_arg_eq`, `weakLog_log_pos`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

section Counts

variable {n q k g L D : ℕ} {Δ ε : ℝ}

/-- The logarithm of the recursion at the target `τ = 2ε²` is the logarithm of the sweep counts. -/
theorem weakLog_arg_eq (X ε : ℝ) : 2 * (k : ℝ) * X * Real.log q / (2 * ε ^ 2) = (k : ℝ) * X * Real.log q / ε ^ 2 := by
  rw [show 2 * (k : ℝ) * X * Real.log q = 2 * ((k : ℝ) * X * Real.log q) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

/-- `log(k X log q / ε²) > 0` for `X ≥ 2`, `q ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1/2`. -/
theorem weakLog_log_pos (hq : 2 ≤ q) (hk : 1 ≤ k) {X : ℝ} (hX : 2 ≤ X) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < Real.log ((k : ℝ) * X * Real.log q / ε ^ 2) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (pow_pos hε 2)]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := half_le_log_q hq
  have h1 : 2 ≤ (k : ℝ) * X := by nlinarith
  have h2 : 1 ≤ (k : ℝ) * X * Real.log q := by nlinarith
  have h3 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  linarith

end Counts

end StrongKDesign
