import ExactEntropy.HaarTwirl
import ExactEntropy.Noisy.Statement

/-!
# Theorem P: exact second moments of the effect chain for a finite Kraus family

Proof of `NoisyStatement.TheoremP` (`ExactEntropy/Noisy/Statement.lean`), following the section "What Lean needs"
of `exact_purity.tex`:

* L1 `integral_trace_AVBV` (polarisation of `HaarTwirl.integral_trace_conj_AVAV`):
  `E tr(A V B V) = x(X) tr(AB) + y(X) tr A tr B`, `V = U† X U`;
* L2 Kraus algebra `trace_effStep`, `trace_effStep_sq`, `sum_trace_KK`, `sum_trace_mul_trace`;
* one-step integrals `integral_trace_effStep_sq`, `integral_trace_effStep_sq'`;
* L3 the induction `Ek_moments` (as `HaarTwirl.Ex_trace_sq`), first moment `Ek_trace`.
* single Kraus operator: `Ek_unit` (`Ek` is `HaarTwirl.Ex`) and `Ex_trace_sq_of_P` (`HaarTwirl.Ex_trace_sq`
  rederived from Theorem P).
-/

open Matrix MeasureTheory HaarTwirl

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem haar_eq' : (haar : Measure (U d)) = HaarTwirl.haarU (d := d) := rfl

/-- Weingarten coefficients `x(X) = (d (tr X)² − tr X²)/(d(d²−1))` -/
def xW (X : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1))

/-- `y(X) = (d tr X² − (tr X)²)/(d(d²−1))` -/
def yW (X : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1))

theorem natCast_ne_zero' (hd : 2 ≤ d) : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)

theorem sq_sub_one_ne_zero (hd : 2 ≤ d) : (d : ℂ) ^ 2 - 1 ≠ 0 := by
  intro h0
  have : ((d : ℝ) ^ 2 - 1 : ℝ) = 0 := by exact_mod_cast h0
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-! ## L1: polarisation -/

theorem continuous_trace_AVBV (A B X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
      * B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
  (((continuous_const.matrix_mul (continuous_V X)).matrix_mul continuous_const).matrix_mul
    (continuous_V X)).matrix_trace

/-- the polarisation identity, for an arbitrary matrix `V` -/
theorem trace_AVBV_polar (A B V : Matrix (Fin d) (Fin d) ℂ) :
    (A * V * B * V).trace
      = ((A + B) * V * (A + B) * V).trace / 2 - (A * V * A * V).trace / 2 - (B * V * B * V).trace / 2 := by
  have hsym : (B * V * A * V).trace = (A * V * B * V).trace := by
    rw [show B * V * A * V = (B * V) * (A * V) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hexp : ((A + B) * V * (A + B) * V).trace
      = (A * V * A * V).trace + (B * V * A * V).trace + (A * V * B * V).trace + (B * V * B * V).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    ring
  rw [hexp, hsym]
  ring

/-- **L1.** `E tr(A V B V) = x(X) tr(AB) + y(X) tr A tr B`, `V = U† X U`. -/
theorem integral_trace_AVBV (A B X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
      * B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = xW X * (A * B).trace + yW X * (A.trace * B.trace) := by
  have hAB := integrable_of_continuous _ (continuous_trace_AVBV (A + B) (A + B) X)
  have hA := integrable_of_continuous _ (continuous_trace_AVBV A A X)
  have hB := integrable_of_continuous _ (continuous_trace_AVBV B B X)
  simp_rw [trace_AVBV_polar A B]
  rw [integral_sub, integral_sub, integral_div, integral_div, integral_div,
    integral_trace_conj_AVAV _ _ hd, integral_trace_conj_AVAV _ _ hd, integral_trace_conj_AVAV _ _ hd]
  rotate_left
  · exact hAB.div_const 2
  · exact hA.div_const 2
  · exact (hAB.div_const 2).sub (hA.div_const 2)
  · exact hB.div_const 2
  have htr : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm _ _
  have hsq : ((A + B) * (A + B)).trace = (A * A).trace + 2 * (A * B).trace + (B * B).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, htr]
    ring
  rw [hsq, Matrix.trace_add]
  unfold xW yW
  ring

/-! ## L2: Kraus algebra -/

theorem trace_Lfw (K : ι → Matrix (Fin d) (Fin d) ℂ) : (Lfw K).trace = (Lst K).trace := by
  unfold Lfw Lst
  rw [Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_comm _ _

/-- `tr Φ*(V) = tr(L' V)` for an arbitrary matrix `V` -/
theorem trace_kraus (K : ι → Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, (K i)ᴴ * V * K i).trace = (Lfw K * V).trace := by
  unfold Lfw
  rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_cycle]

theorem trace_effStep (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (effStep K u X).trace
      = (Lfw K * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))).trace :=
  trace_kraus K _

/-- `tr Φ*(V)² = ∑ᵢⱼ tr((Kⱼ Kᵢ†) V (Kᵢ Kⱼ†) V)` for an arbitrary matrix `V` -/
theorem trace_kraus_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ) :
    ((∑ i, (K i)ᴴ * V * K i) * (∑ i, (K i)ᴴ * V * K i)).trace
      = ∑ i, ∑ j, ((K j * (K i)ᴴ) * V * (K i * (K j)ᴴ) * V).trace := by
  rw [Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (K i)ᴴ * V * K i * ((K j)ᴴ * V * K j) = ((K i)ᴴ * V * K i * (K j)ᴴ * V) * K j by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem trace_effStep_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (effStep K u X * effStep K u X).trace
      = ∑ i, ∑ j, ((K j * (K i)ᴴ) * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))
          * (K i * (K j)ᴴ) * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))).trace :=
  trace_kraus_sq K _

theorem sum_trace_KK (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, ((K j * (K i)ᴴ) * (K i * (K j)ᴴ)).trace = wK K := by
  unfold wK Lst
  rw [Finset.sum_mul_sum, Matrix.trace_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show K j * (K i)ᴴ * (K i * (K j)ᴴ) = (K j * ((K i)ᴴ * K i)) * (K j)ᴴ by
      simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem sum_trace_mul_trace (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, (K j * (K i)ᴴ).trace * (K i * (K j)ᴴ).trace = rK K := by
  unfold rK
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (K j * (K i)ᴴ).trace = ((K i)ᴴ * K j).trace := Matrix.trace_mul_comm _ _
  have h2 : (K i * (K j)ᴴ).trace = (starRingEnd ℂ) ((K i)ᴴ * K j).trace := by
    rw [Matrix.trace_mul_comm, show (K j)ᴴ * K i = ((K i)ᴴ * K j)ᴴ by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], Matrix.trace_conjTranspose]
    rfl
  rw [h1, h2, Complex.mul_conj']
  push_cast
  ring

/-! ## One-step integrals -/

theorem continuous_trace_mulV (A X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d =>
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
  (continuous_const.matrix_mul (continuous_V X)).matrix_trace

/-- `E (tr X')² = x u + y w'` -/
theorem integral_trace_effStep_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ)
    (hd : 2 ≤ d) :
    ∫ u : UG d, (effStep K u X).trace ^ 2 ∂haarU = xW X * uK K + yW X * w'K K := by
  simp_rw [trace_effStep]
  rw [integral_trace_conj_sq _ _ hd, trace_Lfw]
  unfold xW yW uK w'K
  ring

/-- `E tr X'² = x w + y r` -/
theorem integral_trace_effStep_sq' (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ)
    (hd : 2 ≤ d) :
    ∫ u : UG d, (effStep K u X * effStep K u X).trace ∂haarU = xW X * wK K + yW X * rK K := by
  simp_rw [trace_effStep_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_of_continuous _ (continuous_trace_AVBV _ _ X)]
  simp_rw [integral_finsetSum _ fun j _ => integrable_of_continuous _ (continuous_trace_AVBV _ _ X)]
  simp_rw [integral_trace_AVBV _ _ X hd]
  rw [← sum_trace_KK K, ← sum_trace_mul_trace K, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-! ## L3: the induction -/

theorem Ek_zero (K : ι → Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ek K 0 f X = f X := rfl

theorem Ek_succ (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ek K (t + 1) f X = ∫ u : UG d, Ek K t f (effStep K u X) ∂haarU := rfl

theorem continuous_effStep (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun u : UG d => effStep K u X := by
  unfold effStep
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_const.matrix_mul
    ((continuous_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_coe)).matrix_mul
    continuous_const

theorem transferM_apply (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    transferM K 0 0 = (uK K - w'K K / d) / ((d : ℂ) ^ 2 - 1)
      ∧ transferM K 0 1 = (w'K K - uK K / d) / ((d : ℂ) ^ 2 - 1)
      ∧ transferM K 1 0 = (wK K - rK K / d) / ((d : ℂ) ^ 2 - 1)
      ∧ transferM K 1 1 = (rK K - wK K / d) / ((d : ℂ) ^ 2 - 1) := by
  unfold transferM
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- one step: `(x u + y w', x w + y r) = M ((tr X)², tr X²)` -/
theorem onestep_M (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    xW X * uK K + yW X * w'K K = transferM K 0 0 * X.trace ^ 2 + transferM K 0 1 * (X * X).trace
      ∧ xW X * wK K + yW X * rK K = transferM K 1 0 * X.trace ^ 2 + transferM K 1 1 * (X * X).trace := by
  obtain ⟨h00, h01, h10, h11⟩ := transferM_apply K
  have hd0 := natCast_ne_zero' hd
  have hd1 := sq_sub_one_ne_zero hd
  rw [h00, h01, h10, h11]
  unfold xW yW
  constructor <;> (field_simp; ring)

/-- **L3 (Theorem P, componentwise).** -/
theorem Ek_moments (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ),
      Ek K t (fun Y => Y.trace ^ 2) X
          = (transferM K ^ t) 0 0 * X.trace ^ 2 + (transferM K ^ t) 0 1 * (X * X).trace
      ∧ Ek K t (fun Y => (Y * Y).trace) X
          = (transferM K ^ t) 1 0 * X.trace ^ 2 + (transferM K ^ t) 1 1 * (X * X).trace := by
  intro t
  induction t with
  | zero =>
    intro X
    simp [Ek_zero]
  | succ t ih =>
    intro X
    have ih1 : ∀ Y, Ek K t (fun Y => Y.trace ^ 2) Y = _ := fun Y => (ih Y).1
    have ih2 : ∀ Y, Ek K t (fun Y => (Y * Y).trace) Y = _ := fun Y => (ih Y).2
    have hint1 : Integrable (fun u : UG d => (effStep K u X).trace ^ 2) haarU :=
      integrable_of_continuous _ ((continuous_effStep K X).matrix_trace.pow 2)
    have hint2 : Integrable (fun u : UG d => (effStep K u X * effStep K u X).trace) haarU :=
      integrable_of_continuous _ ((continuous_effStep K X).matrix_mul (continuous_effStep K X)).matrix_trace
    obtain ⟨o1, o2⟩ := onestep_M K X hd
    have hpow : transferM K ^ (t + 1) = transferM K ^ t * transferM K := pow_succ _ _
    constructor
    · rw [Ek_succ]
      simp_rw [ih1]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        integral_trace_effStep_sq K X hd, integral_trace_effStep_sq' K X hd, o1, o2, hpow]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · rw [Ek_succ]
      simp_rw [ih2]
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul,
        integral_trace_effStep_sq K X hd, integral_trace_effStep_sq' K X hd, o1, o2, hpow]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- first moment `E tr X_t = (tr L / d)^t tr X` -/
theorem Ek_trace (K : ι → Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ),
      Ek K t (fun Y => Y.trace) X = ((Lst K).trace / d) ^ t * X.trace := by
  intro t
  induction t with
  | zero => intro X; simp [Ek_zero]
  | succ t ih =>
    intro X
    rw [Ek_succ]
    simp_rw [ih, trace_effStep]
    rw [integral_const_mul, integral_trace_conj _ _ (by omega), trace_Lfw, pow_succ]
    ring

end NoisyStatement

namespace NoisyStatement

/-- **Theorem P.** -/
theorem theoremP : TheoremP := by
  intro d hd ι _ K t X
  refine ⟨?_, Ek_trace K hd t X⟩
  obtain ⟨h1, h2⟩ := Ek_moments K hd t X
  ext i
  fin_cases i
  · simp [h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [h2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end NoisyStatement

#print axioms NoisyStatement.theoremP
