import ExactEntropy.Rate.OneStep2
import ExactEntropy.Rate2.Defs
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments

/-!
# Rate note 2, §5: sizes of the degree-three moments (l. 465–466)

The degree-three Haar moments of `C̃ = U diag(c) U†` in the notation of `Rate2.Defs` (`E_h3`, `E_k3`, `E_g3`, `E_l3`, `E_uw`,
`E_offdiag`, `E_f3`, `E_k111`, `E_det3`, `det3`) and the constants `h3 … k111`, `omg` are in
`RqcLean/Haar/DiagMoments.lean` (namespace `Rqc.DiagMoments`). This file keeps the sizes
`|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`, `|k₃| ≤ 2qκ/(d²(d+2))`, `|l₃| ≤ 2qκ/(d(d+2)(d−2))`,
`|k₁₁₁| ≤ 4qκ/(d²(d+2)(d−2))` (`d ≥ 3`, `p₂ > 0`; `κ = dp₂/(d²−1)`, `q = qq c`), which are stated with the rate-note
constant `qq`.
-/

open Rqc.DiagMoments (g3 h3 k111 k3 l3)
open MeasureTheory Matrix Rqc

noncomputable section

namespace Rate2

variable {d : ℕ} {c : Fin d → ℝ}

/-! ## Sizes (l. 465–466; used in Lemmas 5.1–5.3 and §6) -/

/-- `|g₃| ≤ qκ/(d(d+2))`, `|h₃| ≤ 2qκ(d−1)/(d²(d+2))`, `|k₃| ≤ 2qκ/(d²(d+2))`,
`|l₃| ≤ 2qκ/(d(d+2)(d−2))`, `|k₁₁₁| ≤ 4qκ/(d²(d+2)(d−2))` (`d ≥ 3`, `p₂ > 0`; `κ = dp₂/(d²−1)`) -/
theorem abs_deg3_le (hd : 3 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    |g3 d c| ≤ qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      ∧ |h3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |k3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      ∧ |l3 d c| ≤ 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      ∧ |k111 d c| ≤ 4 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2)) := by
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hD1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hD1'pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hD2pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hD2'pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hDsqpos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hκ : Rqc.PowerSums.κ d c = (d : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := rfl
  have hp2ne : (Rqc.PowerSums.p c 2) ≠ 0 := ne_of_gt hp2
  have hDne : (d : ℝ) ≠ 0 := ne_of_gt hDpos
  have hD1ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hD1pos
  have hD1'ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hD1'pos
  have hD2ne : (d : ℝ) + 2 ≠ 0 := ne_of_gt hD2pos
  have hD2'ne : (d : ℝ) - 2 ≠ 0 := ne_of_gt hD2'pos
  have hDsqne : (d : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hDsqpos
  have heqG : qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2))
      = |Rqc.PowerSums.p c 3| / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2)) := by
    unfold qq; rw [hκ]; field_simp
  have heqH : 2 * qq c * Rqc.PowerSums.κ d c * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      = 2 * |Rqc.PowerSums.p c 3| / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
    unfold qq; rw [hκ]; field_simp; ring
  have heqK : 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2))
      = 2 * |Rqc.PowerSums.p c 3| / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1)) := by
    unfold qq; rw [hκ]; field_simp; ring
  have heqL : 2 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      = 2 * |Rqc.PowerSums.p c 3| / (((d : ℝ) ^ 2 - 1) * ((d : ℝ) + 2) * ((d : ℝ) - 2)) := by
    unfold qq; rw [hκ]; field_simp
  have heqK111 : 4 * qq c * Rqc.PowerSums.κ d c / ((d : ℝ) ^ 2 * ((d : ℝ) + 2) * ((d : ℝ) - 2))
      = 4 * |Rqc.PowerSums.p c 3|
        / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
    unfold qq; rw [hκ]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold g3
    rw [abs_div, abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)^2-1)*((d:ℝ)+2)), heqG]
  · unfold h3
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqH]
  · unfold k3 h3
    rw [abs_neg, abs_div, abs_of_pos hD1pos, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqK, div_div]
  · unfold l3 g3
    rw [abs_neg, abs_div, abs_of_pos hD2'pos, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div,
      abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)^2-1)*((d:ℝ)+2)), heqL, ← mul_div_assoc, div_div]
  · unfold k111 h3
    rw [abs_div, abs_of_pos (by nlinarith : (0:ℝ) < ((d:ℝ)-1)*((d:ℝ)-2)),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by nlinarith : (0:ℝ) < (d:ℝ)*((d:ℝ)+1)*((d:ℝ)+2)), heqK111,
      ← mul_div_assoc, div_div]
    exact le_of_eq (by ring)

end Rate2
