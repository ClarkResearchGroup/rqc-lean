import EntropyRates.Coefficient.Deriv3
import RqcLean.Spectral.PowerSums

/-!
# Rate note 2, §6 group (D): the bulk labels (l. 616–627)

`d = k + 3`, `τ = κt` (`tau3`), `ξ = τ/d`, `z_m = e^{−τ(m−1)/d}` (`Covariance.zB`), `Θ₂ = e^{τ(d−3)/d²}`,
`Θ₁₁ = e^{−τ(d+3)/d²}` (`ExactT2.Theta2B`, `Theta11B`):
* `GD2 = Σ_{m=3}^d c^{(2)′}_m ((Ψ^{(2)}_m)^t − z_mΘ₂)`, `GD11 = Σ_{m=4}^d c^{(11)′}_m ((Ψ^{(11)}_m)^t − z_mΘ₁₁)`,
  used by `BrownianComparison.T2_split` and by rate note 3's bulk regrouping (`FirstOrderTerm/Regroup.lean`).

The `O(q + ε²)` bounds `w2_le`, `w11_le`, `zeta_pow_sub_le`, `abs_GD2_le`, `abs_GD11_le` (the
superseded second-order route of `Main.main_coeff`) were left sorried and have been removed.
-/

open MeasureTheory Matrix Finset Real

noncomputable section

namespace Coefficient

section defs

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- `τ = κt` for the step matrix, `d = k + 3` -/
abbrev tau3 (t : ℕ) : ℝ := Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * t

/-- group (D), `μ = (2)` -/
def GD2 (t : ℕ) : ℝ :=
  ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m
    * (Psi2 B m ^ t - Covariance.zB (k + 3) (tau3 B t) m * Theta2B (k + 3) (tau3 B t))

/-- group (D), `μ = (1,1)` -/
def GD11 (t : ℕ) : ℝ :=
  ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m
    * (Psi11 B m ^ t - Covariance.zB (k + 3) (tau3 B t) m * Theta11B (k + 3) (tau3 B t))

end defs

end Coefficient
