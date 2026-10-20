import ExactEntropy.Noisy.ProofP

/-!
# NoisyA/ExactPurity: Lemma 4 of `moment_theorem.tex` (exact one-step formula for `n = 2`)

For the effect chain of `ExactEntropy/Noisy/Statement.lean`, `X ↦ Φ*(U† X U) = ∑ᵢ Kᵢ† (U† X U) Kᵢ`
(`NoisyStatement.effStep`), which is the forward chain of the tex's map with Kraus operators `Kᵢ†`
(and `U` replaced by `U†`, which has the same law), Lemma 4 reads: for every `X` with `tr X = 1`,
`E_U [d tr X'²] = m̃₂ − 2γ′(m̃₂ − 1) + v (1 − m̃₂/d²)`, where `m̃₂ = d tr X²`, `C = Φ*(1) − 1 = Lst K − 1`,
`v = d tr C²/(d²−1)`, `p = d⁻² ∑ᵢⱼ |tr Kᵢ†Kⱼ|²` and `γ′ = d²/(d²−1) · (1 − p)/2`.
It is the second row of Theorem P's one-step identity (`NoisyStatement.integral_trace_effStep_sq'`) rewritten
in these variables; only `tr Φ*(1) = d` is used.
-/

open Matrix MeasureTheory Rqc

noncomputable section

namespace NoisyA

open NoisyStatement

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- `v = d tr C² / (d² − 1)`, `C = Φ*(1) − 1` (complex form) -/
def vRate (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  d * ((Lst K - 1) * (Lst K - 1)).trace / ((d : ℂ) ^ 2 - 1)

/-- `γ′ = d²/(d²−1) · (1 − p)/2`, `p = d⁻² ∑ᵢⱼ |tr Kᵢ†Kⱼ|²` (complex form) -/
def gammaP (K : ι → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (d : ℂ) ^ 2 / ((d : ℂ) ^ 2 - 1) * ((1 - rK K / (d : ℂ) ^ 2) / 2)

theorem trace_C_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (htr : (Lst K).trace = d) :
    ((Lst K - 1) * (Lst K - 1)).trace = wK K - d := by
  unfold wK
  have e : (Lst K - 1) * (Lst K - 1) = Lst K * Lst K - Lst K - Lst K + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]; abel
  rw [e, trace_add, trace_sub, trace_sub, htr, trace_one, Fintype.card_fin]
  ring

/-- **Lemma 4** (exact formula for `n = 2`), effect-chain form. -/
theorem lemma4 (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (htr : (Lst K).trace = d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.trace = 1) :
    ∫ u : UG d, (d : ℂ) * (effStep K u X * effStep K u X).trace ∂haarU
      = d * (X * X).trace - 2 * gammaP K * (d * (X * X).trace - 1)
        + vRate K * (1 - d * (X * X).trace / (d : ℂ) ^ 2) := by
  rw [integral_const_mul, integral_trace_effStep_sq' K X hd]
  unfold vRate gammaP xW yW
  rw [trace_C_sq K htr, hX]
  have hd0 := natCast_ne_zero_of_two_le hd
  have hd1 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-- **Lemma 4**, real form for a density matrix (`tr X = 1`, real parts). -/
theorem lemma4_re (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (htr : (Lst K).trace = d)
    (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.trace = 1) :
    ∫ u : UG d, (d : ℝ) * (effStep K u X * effStep K u X).trace.re ∂haarU
      = (d * (X * X).trace - 2 * gammaP K * (d * (X * X).trace - 1)
        + vRate K * (1 - d * (X * X).trace / (d : ℂ) ^ 2)).re := by
  rw [← lemma4 K hd htr X hX]
  have hint : Integrable (fun u : UG d => (d : ℂ) * (effStep K u X * effStep K u X).trace) haarU :=
    integrable_haarU_of_continuous _ (continuous_const.mul
      ((continuous_effStep K X).matrix_mul (continuous_effStep K X)).matrix_trace)
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  congr 1
  ext u
  simp

end NoisyA

#print axioms NoisyA.lemma4
#print axioms NoisyA.lemma4_re
