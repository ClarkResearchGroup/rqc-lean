import RqcLean.Matrix.Functions.NegativePart

/-!
# A Powers–Størmer inequality tested on effects

For positive semidefinite `S₁`, `S₂` the Hilbert–Schmidt distance is controlled by the squares:
`‖S₁ − S₂‖₂² ≤ ‖S₁² − S₂²‖₁`. Here the trace norm on the right is replaced by the largest value of
`|re tr M (S₁² − S₂²)|` over effects `0 ⪯ M ⪯ 1`, at the price of a factor `2`.

## Main results

* `trace_sq_sub_le_of_effect`: if `|re tr M (S₁² − S₂²)| ≤ δ` for every effect `M`, then
  `re tr (S₁ − S₂)² ≤ 2 δ`. With `S = S₁ − S₂`, `R = S₁ + S₂` and `P` the spectral projection of `S` onto its negative
  eigenspace, `re tr (1 − 2P)(S₁² − S₂²) = re tr |S| R ≥ re tr S²`; the hypothesis is applied to `P` and `1 − P`.
* `negSpecProj_mul`, `mul_negSpecProj`: `P S = S P = −S₋`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P₋ X = −X₋` for the spectral projection `P₋` onto the negative eigenspace of `X`. -/
theorem negSpecProj_mul {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : negSpecProj hX * X = -matNegPart hX := by
  have h : negSpecProj hX * X = negSpecProj hX * conjDiag (hX.eigenvectorUnitary : Matrix ι ι ℂ) hX.eigenvalues :=
    congrArg (negSpecProj hX * ·) (spec_eq hX)
  rw [h, negSpecProj, conjDiag_mul_conjDiag hX.eigenvectorUnitary.2, matNegPart, eq_neg_iff_add_eq_zero]
  have e : (fun i => (if hX.eigenvalues i < 0 then (1 : ℝ) else 0) * hX.eigenvalues i) =
      fun i => 0 - max (-hX.eigenvalues i) 0 := by
    funext i
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith [not_lt.mp h])]; ring
  rw [e, ← conjDiag_sub]
  simp [conjDiag]

/-- `X P₋ = −X₋` for the spectral projection `P₋` onto the negative eigenspace of `X`. -/
theorem mul_negSpecProj {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : X * negSpecProj hX = -matNegPart hX := by
  have h := congrArg Matrix.conjTranspose (negSpecProj_mul hX)
  rwa [conjTranspose_mul, conjTranspose_neg, (posSemidef_negSpecProj hX).isHermitian.eq,
    (posSemidef_matNegPart hX).isHermitian.eq, hX.eq] at h

/-- **Powers–Størmer, tested on effects.** For `S₁, S₂ ⪰ 0`, if `|re tr M (S₁² − S₂²)| ≤ δ` for every `0 ⪯ M ⪯ 1`,
then `re tr (S₁ − S₂)² ≤ 2 δ`. -/
theorem trace_sq_sub_le_of_effect {S₁ S₂ : Matrix ι ι ℂ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {δ : ℝ}
    (h : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (1 - M).PosSemidef → |(M * (S₁ * S₁ - S₂ * S₂)).trace.re| ≤ δ) :
    ((S₁ - S₂) * (S₁ - S₂)).trace.re ≤ 2 * δ := by
  have hS : (S₁ - S₂).IsHermitian := h₁.isHermitian.sub h₂.isHermitian
  set S := S₁ - S₂ with hSdef
  set Q := negSpecProj hS
  set N := matNegPart hS
  set P := matPosPart hS
  have hQS : Q * S = -N := negSpecProj_mul hS
  have hSQ : S * Q = -N := mul_negSpecProj hS
  have hPN : P = S + N := (add_matNegPart hS).symm
  have hP := re_trace_mul_nonneg (posSemidef_matPosPart hS) h₂
  have hN := re_trace_mul_nonneg (posSemidef_matNegPart hS) h₁
  change 0 ≤ (P * S₂).trace.re at hP
  change 0 ≤ (N * S₁).trace.re at hN
  rw [hPN, Matrix.add_mul, trace_add, Complex.add_re] at hP
  have hQ1 : (1 - Q).PosSemidef := posSemidef_one_sub_negSpecProj hS
  have a := (abs_le.mp (h Q (posSemidef_negSpecProj hS) hQ1)).1
  have b := (abs_le.mp (h (1 - Q) hQ1 (by rw [sub_sub_cancel]; exact posSemidef_negSpecProj hS))).2
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at b
  -- `S₁² − S₂² = S S₁ + S₂ S`
  have hD : S₁ * S₁ - S₂ * S₂ = S * S₁ + S₂ * S := by rw [hSdef]; noncomm_ring
  have hQD : (Q * (S₁ * S₁ - S₂ * S₂)).trace.re = -(N * S₁).trace.re - (N * S₂).trace.re := by
    rw [hD, Matrix.mul_add, ← Matrix.mul_assoc, hQS, trace_add, trace_mul_comm Q (S₂ * S), Matrix.mul_assoc, hSQ,
      trace_mul_comm S₂]
    simp only [Matrix.neg_mul, trace_neg, Complex.add_re, Complex.neg_re]
    ring
  have hD' : (S₁ * S₁ - S₂ * S₂).trace.re = (S * S₁).trace.re + (S * S₂).trace.re := by
    rw [hD, trace_add, trace_mul_comm S₂, Complex.add_re]
  have hSS : (S * S).trace.re = (S * S₁).trace.re - (S * S₂).trace.re := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  rw [hQD] at a b
  rw [hD'] at b
  rw [hSS]
  linarith

end Rqc

end
