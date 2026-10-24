import Noisy.ExactMomentsProof
import RqcLean.Channel.HaarStep

/-!
# Theorem P for a single Kraus operator recovers `Rqc.HaarStep.Ex_trace_sq`

For `ι = Unit`, `K = fun _ => B`: `Ek K = Rqc.HaarStep.Ex B` (`Ek_unit`), the transfer matrix is
`[[α, β], [β, α]]` with `α ± β = ζ±` (`Rqc.HaarStep.zetaP`, `zetaM` of `A = BB†`), and Theorem P gives back the closed
form of `Rqc.HaarStep.Ex_trace_sq` (`Ex_trace_sq_of_P`, proved here from `Ek_moments` alone; the core
`RqcLean/Channel/HaarStep.lean` proves the same formula directly).

Headline label: `NoisyStatement.Ex_trace_sq_of_P` (the file-to-label table is in `Noisy/Proof.lean`).
-/

open Matrix MeasureTheory Rqc HaarStep

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ}

theorem effStep_unit (B : Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    effStep (fun _ : Unit => B) u X = HaarStep.step B u X :=
  (HaarStep.step_eq_krausAdj B u X).symm

theorem Ek_unit (B : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ),
      Ek (fun _ : Unit => B) t f X = HaarStep.Ex B t f X := by
  intro t
  induction t with
  | zero => intro f X; rfl
  | succ t ih =>
    intro f X
    rw [Ek_succ, HaarStep.Ex_succ]
    simp_rw [effStep_unit, ih]

/-- the `2×2` symmetric matrix `[[α, β], [β, α]]` has `t`-th power `½[[P^t+Q^t, P^t−Q^t], [P^t−Q^t, P^t+Q^t]]`,
`P = α + β`, `Q = α − β` -/
theorem pow_sym2 (M : Matrix (Fin 2) (Fin 2) ℂ) (h01 : M 0 1 = M 1 0) (h11 : M 1 1 = M 0 0) (t : ℕ) :
    (M ^ t) 0 0 = ((M 0 0 + M 0 1) ^ t + (M 0 0 - M 0 1) ^ t) / 2
      ∧ (M ^ t) 0 1 = ((M 0 0 + M 0 1) ^ t - (M 0 0 - M 0 1) ^ t) / 2
      ∧ (M ^ t) 1 0 = ((M 0 0 + M 0 1) ^ t - (M 0 0 - M 0 1) ^ t) / 2
      ∧ (M ^ t) 1 1 = ((M 0 0 + M 0 1) ^ t + (M 0 0 - M 0 1) ^ t) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨a, b, c, e⟩ := ih
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, e, h11, ← h01]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem Ex_trace_sq_of_P (B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ),
      Ex B t (fun Y => Y.trace ^ 2) X
          = (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * (X * X).trace
      ∧ Ex B t (fun Y => (Y * Y).trace) X
          = (zetaP (B * star B) ^ t - zetaM (B * star B) ^ t) / 2 * X.trace ^ 2
            + (zetaP (B * star B) ^ t + zetaM (B * star B) ^ t) / 2 * (X * X).trace := by
  intro t X
  set K : Unit → Matrix (Fin d) (Fin d) ℂ := fun _ => B
  set A := B * star B with hA
  have hd0 := natCast_ne_zero_of_two_le hd
  have hd1 := natCast_sq_sub_one_ne_zero hd
  have hdp : (d : ℂ) + 1 ≠ 0 := by
    intro h; have : ((d : ℝ) + 1 : ℝ) = 0 := by exact_mod_cast h
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hdm : (d : ℂ) - 1 ≠ 0 := by
    intro h; apply hd1; rw [show (d : ℂ) ^ 2 - 1 = (d + 1) * (d - 1) by ring, h, mul_zero]
  -- the scalars of `K`
  have hLst : Lst K = Bᴴ * B := by simp [Lst, K]
  have hLfw : Lfw K = A := by simp [Lfw, K, hA, Matrix.star_eq_conjTranspose]
  have htr : (Bᴴ * B).trace = A.trace := by rw [hA, Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm]
  have hsq : (Bᴴ * B * (Bᴴ * B)).trace = (A * A).trace := by
    rw [hA, Matrix.star_eq_conjTranspose,
      show Bᴴ * B * (Bᴴ * B) = Bᴴ * (B * Bᴴ * B) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hreal : ((A.trace.re : ℝ) : ℂ) = A.trace :=
    (trace_eq_ofReal (by
      rw [hA, Matrix.star_eq_conjTranspose]; exact isHermitian_mul_conjTranspose_self B)).symm
  have hu : uK K = A.trace ^ 2 := by rw [uK, hLst, htr]
  have hw : wK K = (A * A).trace := by rw [wK, hLst, hsq]
  have hw' : w'K K = (A * A).trace := by rw [w'K, hLfw]
  have hr : rK K = A.trace ^ 2 := by
    simp only [rK, K, Fintype.sum_unique]
    rw [htr, ← hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    push_cast; ring
  obtain ⟨h00, h01, h10, h11⟩ := transferM_apply K
  have e01 : transferM K 0 1 = transferM K 1 0 := by rw [h01, h10, hw, hw', hu, hr]
  have e11 : transferM K 1 1 = transferM K 0 0 := by rw [h11, h00, hw, hw', hu, hr]
  have hP : transferM K 0 0 + transferM K 0 1 = zetaP A := by
    rw [h00, h01, hu, hw']; unfold zetaP; field_simp; ring
  have hQ : transferM K 0 0 - transferM K 0 1 = zetaM A := by
    rw [h00, h01, hu, hw']; unfold zetaM; field_simp; ring
  obtain ⟨p00, p01, p10, p11⟩ := pow_sym2 (transferM K) e01 e11 t
  rw [hP, hQ] at p00 p01 p10 p11
  obtain ⟨m1, m2⟩ := Ek_moments K hd t X
  rw [Ek_unit] at m1 m2
  rw [m1, m2, p00, p01, p10, p11]
  exact ⟨rfl, rfl⟩

end NoisyStatement
