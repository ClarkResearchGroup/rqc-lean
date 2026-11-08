import EntropyRates.Covariance.PivotMoments
import EntropyRates.Coefficient.Defs
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note 2, §5: sizes of the degree-three moments (l. 465–466)

The degree-three Haar moments of `C̃ = U diag(c) U†` in the notation of `Coefficient.Defs` (`E_h3`, `E_k3`, `E_g3`, `E_l3`, `E_uw`,
`E_offdiag`, `E_f3`, `E_k111`, `E_det3`, `det3`) and the constants `h3 … k111`, `omg` are in
`RqcLean/Haar/DiagMoments.lean` (namespace `Rqc.DiagMoments`). This file keeps the sizes
`|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`, `|k₃| ≤ 2qκ/(d²(d+2))`, `|l₃| ≤ 2qκ/(d(d+2)(d−2))`,
`|k₁₁₁| ≤ 4qκ/(d²(d+2)(d−2))` (`d ≥ 3`, `p₂ > 0`; `κ = dp₂/(d²−1)`, `q = qq c`), which are stated with the rate-note
constant `qq`.
-/

open Rqc.DiagMoments (g3 h3 k111 k3 l3)
open MeasureTheory Matrix Rqc

noncomputable section

namespace Coefficient

variable {d : ℕ} {c : Fin d → ℝ}

/-! ## Sizes (l. 465–466; used in Lemmas 5.1–5.3 and §6) -/

/-- `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`, `|k₃| ≤ 2qκ/(d²(d+2))`,
`|l₃| ≤ 2qκ/(d(d+2)(d−2))`, `|k₁₁₁| ≤ 4qκ/(d²(d+2)(d−2))` (`d ≥ 3`, `p₂ > 0`; `κ = dp₂/(d²−1)`):
`Rqc.DiagMoments.abs_deg3_le` with the rate-note constant `q = qq c`. -/
theorem abs_deg3_le (hd : 3 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |g3 d c| ≤ qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      ∧ |h3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |k3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |l3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      ∧ |k111 d c| ≤ 4 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2)) :=
  Rqc.DiagMoments.abs_deg3_le hd hp2

end Coefficient
