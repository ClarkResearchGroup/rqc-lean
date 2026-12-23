import PathGap.Chain
import PathGap.Sharp

/-!
# The value of the path gap

If the three-site bound holds for all orders `1 ≤ t ≤ k`, and `k ≥ 2`, then `pathGap q k = (q − 1)² / (q² + 1)`.
The hypothesis is proved for `q ≥ 3` in `PathGap/Main.lean` (`threeSiteTheorem`).

## Main results

* `PathGapAt.mono`: a smaller constant also satisfies the gap inequality;
* `one_sub_two_overlap`: `1 − 2 overlap(q) = (q − 1)² / (q² + 1)`;
* **`pathGapValue`**: the value of the path gap, given the three-site bound.

The lower bound is `chainTheorem` with `cos (π / n) ≤ 1`. The upper bound is `sharpTheorem` for two copies in the limit
`n → ∞`, where `cos (π / n) → 1`.
-/

open Matrix Rqc Filter

noncomputable section

namespace PathGap

/-- The gap inequality for `Δ` implies the one for every `Δ' ≤ Δ`, since `re tr (Xᴴ (X − G X)) ≥ 0`. -/
theorem PathGapAt.mono {q t n : ℕ} {Δ Δ' : ℝ} (h : PathGapAt q t n Δ) (hle : Δ' ≤ Δ) : PathGapAt q t n Δ' := by
  intro X
  have h0 : 0 ≤ hsRe X (X - globalTwirl q t n X) := by
    rw [← globalTwirlL_apply, hsRe_sub_proj (isHSProjection_globalTwirlL q t n)]
    exact hsRe_self_nonneg _
  exact (mul_le_mul_of_nonneg_right hle h0).trans (h X)

/-- `1 − 2 q / (q² + 1) = (q − 1)² / (q² + 1)`. -/
theorem one_sub_two_overlap (q : ℕ) : 1 - 2 * overlap q = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
  have h : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [overlap]
  field_simp
  ring

/-- A constant that works for two copies at every length is at most `1 − 2 overlap(q)`. -/
theorem le_one_sub_two_overlap {q : ℕ} (hq : 2 ≤ q) {Δ : ℝ} (h : ∀ n, 2 ≤ n → PathGapAt q 2 n Δ) :
    Δ ≤ 1 - 2 * overlap q := by
  have hcos : Tendsto (fun n : ℕ => Real.cos (Real.pi / n)) atTop (nhds 1) := by
    have h0 := (Real.continuous_cos.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
    rwa [Real.cos_zero] at h0
  have hlim := (hcos.const_mul (2 * overlap q)).const_sub 1
  rw [mul_one] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop 2).mono fun n hn => sharpTheorem q 2 n hq le_rfl hn Δ (h n hn))

/-- **The value of the path gap**, `(q − 1)² / (q² + 1)` at every order `k ≥ 2`, given the three-site bound. -/
theorem pathGapValue : PathGapValue := by
  intro q k hq hk h3
  rw [← one_sub_two_overlap]
  refine IsGreatest.csSup_eq ⟨fun t ht htk n hn => ?_, fun Δ hΔ => ?_⟩
  · refine (chainTheorem q t hq (h3 t ht htk) n hn).mono ?_
    have hr : 0 ≤ 2 * overlap q := by
      rw [overlap]
      positivity
    linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / n)) hr]
  · exact le_one_sub_two_overlap hq fun n hn => hΔ 2 one_le_two hk n hn

end PathGap

end
