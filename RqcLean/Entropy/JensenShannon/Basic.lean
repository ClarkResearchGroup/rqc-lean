import RqcLean.Entropy.Chi2

/-!
# The quantum Jensen–Shannon divergence

`qjs ρ σ = ½ D(ρ‖m) + ½ D(σ‖m)` with `m = ½(ρ + σ)` and `D = Drel` (`RqcLean/Entropy/Klein.lean`), for matrices
`Matrix ι ι ℂ` over any finite index type. For positive definite `ρ, σ` it equals
`½ tr η(ρ) + ½ tr η(σ) − tr η(m)` with `η(x) = x log x`, with no condition on the traces.

`sdiv A B = log det ½(A + B) − ½ log det A − ½ log det B` is the S-divergence (log-det Jensen divergence) of
Sra (arXiv 1110.1773); Virosztek (arXiv 1910.10447) writes `qjs A B = ∫₀^∞ sdiv (A + t) (B + t) dt`.

## Main results

* `qjs_comm : qjs ρ σ = qjs σ ρ`, `sdiv_comm : sdiv A B = sdiv B A`.
-/

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quantum Jensen–Shannon divergence `½ D(ρ‖m) + ½ D(σ‖m)`, `m = ½(ρ + σ)`. -/
noncomputable def qjs (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (Drel ρ ((1 / 2 : ℂ) • (ρ + σ)) + Drel σ ((1 / 2 : ℂ) • (ρ + σ))) / 2

theorem qjs_comm (ρ σ : Matrix ι ι ℂ) : qjs ρ σ = qjs σ ρ := by
  unfold qjs
  rw [add_comm ρ σ, add_comm (Drel σ _)]

/-- The S-divergence `log det ½(A + B) − ½ log det A − ½ log det B` (meaningful for positive definite `A, B`). -/
noncomputable def sdiv (A B : Matrix ι ι ℂ) : ℝ :=
  Real.log ((1 / 2 : ℂ) • (A + B)).det.re - (Real.log A.det.re + Real.log B.det.re) / 2

theorem sdiv_comm (A B : Matrix ι ι ℂ) : sdiv A B = sdiv B A := by
  unfold sdiv
  rw [add_comm A B, add_comm (Real.log A.det.re)]

end Rqc
