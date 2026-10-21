import ExactEntropy.HaarStep
import ExactEntropy.Noisy.Statement
import RqcLean.Channel.EffectChain

/-!
# Theorem P: exact second moments of the effect chain for a finite Kraus family

Proof of `NoisyStatement.TheoremP` (`ExactEntropy/Noisy/Statement.lean`), following the section "What Lean needs"
of `exact_purity.tex`:

* L1 `integral_trace_AVBV` (the case `(A,B,X,X)` of `Rqc.integral_trace_XPYQ`):
  `E tr(A V B V) = x(X) tr(AB) + y(X) tr A tr B`, `V = U† X U`;
* bridges to the core: `effStep K u X = Rqc.krausAdj K (u† X u)`, `Lst K = Rqc.krausAdj K 1`,
  `Lfw K = Rqc.krausMap K 1`, `purity K = Rqc.choiPurity K`, `chain K t X = Rqc.Chain.chain (effStep K) X t`,
  `Ek K t = Rqc.Chain.kernelPow haar (effStep K) t`;
* L2 Kraus algebra `trace_effStep`, `trace_effStep_sq`, `sum_trace_KK`, `sum_trace_mul_trace`;
* one-step integrals `integral_trace_effStep_sq`, `integral_trace_effStep_sq'`;
* L3 the induction `Ek_moments` (as `HaarTwirl.Ex_trace_sq`), first moment `Ek_trace`.
* single Kraus operator: `Ek_unit` (`Ek` is `HaarTwirl.Ex`) and `Ex_trace_sq_of_P` (`HaarTwirl.Ex_trace_sq`
  rederived from Theorem P).
-/

open Matrix MeasureTheory Rqc

noncomputable section

namespace NoisyStatement

open ExactEntropyStatement (U haar pathMeasure)

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem haar_eq' : (haar : Measure (U d)) = Rqc.haarU (d := d) := rfl

/-! ## Bridges to the core -/

/-- the effect step is `Φ*(U† X U)` for the Kraus map `Φ*` of `RqcLean.Channel.Kraus` -/
theorem effStep_eq_krausAdj (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    effStep K u X
      = krausAdj K ((u : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (u : Matrix (Fin d) (Fin d) ℂ)) := rfl

theorem Lst_eq_krausAdj (K : ι → Matrix (Fin d) (Fin d) ℂ) : Lst K = krausAdj K 1 :=
  (krausAdj_one K).symm

theorem Lfw_eq_krausMap (K : ι → Matrix (Fin d) (Fin d) ℂ) : Lfw K = krausMap K 1 :=
  (krausMap_one K).symm

theorem re_trace_Lst (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    (Lst K).trace.re = ∑ i, ((K i)ᴴ * K i).trace.re := by
  rw [Lst_eq_krausAdj]
  exact re_trace_krausAdj_one K

theorem purity_eq_choiPurity (K : ι → Matrix (Fin d) (Fin d) ℂ) : purity K = choiPurity K := rfl

theorem effStep_smul (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    effStep K u (c • X) = c • effStep K u X :=
  krausAdj_conj_smul K _ c X

theorem continuous_effStep_comp (K : ι → Matrix (Fin d) (Fin d) ℂ) {Y : Type*} [TopologicalSpace Y]
    {g : Y → UG d} {h : Y → Matrix (Fin d) (Fin d) ℂ} (hg : Continuous g) (hh : Continuous h) :
    Continuous fun y => effStep K (g y) (h y) :=
  Continuous.krausAdj_conj K (continuous_coe.comp hg) hh

theorem continuous_effStep (K : ι → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun u : UG d => effStep K u X :=
  continuous_effStep_comp K continuous_id continuous_const

theorem continuous_effStep_pair (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun p : UG d × Matrix (Fin d) (Fin d) ℂ => effStep K p.1 p.2 :=
  continuous_effStep_comp K continuous_fst continuous_snd

/-- the chain of the statement file is the core chain of the effect step -/
theorem chain_eq_chain (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) (V : Fin t → UG d),
      chain K t X V = Chain.chain (effStep K) X t V
  | 0, _, _ => rfl
  | t + 1, _, _ => chain_eq_chain K t _ _

/-- `Ek` is the iterated Markov operator of the effect step (first step outermost) -/
theorem Ek_eq_kernelPow (K : ι → Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    ∀ (t : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), Ek K t f X = Chain.kernelPow haarU (effStep K) t f X
  | 0, _ => rfl
  | t + 1, X => by
    rw [Chain.kernelPow_succ']
    exact integral_congr_ae (ae_of_all _ fun u => Ek_eq_kernelPow K f t _)

/-- Weingarten coefficients `x(X) = (d (tr X)² − tr X²)/(d(d²−1))` -/
def xW (X : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1))

/-- `y(X) = (d tr X² − (tr X)²)/(d(d²−1))` -/
def yW (X : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1))

/-! ## L1: polarisation -/

theorem continuous_trace_AVBV (A B X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
      * B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
  (((continuous_const.matrix_mul (continuous_V X)).matrix_mul continuous_const).matrix_mul
    (continuous_V X)).matrix_trace

/-- **L1.** `E tr(A V B V) = x(X) tr(AB) + y(X) tr A tr B`, `V = U† X U`: the case
`(X, Y, P, Q) = (A, B, X, X)` of `Rqc.integral_trace_XPYQ`. -/
theorem integral_trace_AVBV (A B X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
      * B * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = xW X * (A * B).trace + yW X * (A.trace * B.trace) := by
  rw [integral_trace_XPYQ A B X X hd]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  unfold xW yW
  field_simp
  ring

/-! ## L2: Kraus algebra -/

theorem trace_Lfw (K : ι → Matrix (Fin d) (Fin d) ℂ) : (Lfw K).trace = (Lst K).trace := by
  rw [Lfw_eq_krausMap, Lst_eq_krausAdj]
  exact trace_krausMap_one K

theorem trace_effStep (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (effStep K u X).trace
      = (Lfw K * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))).trace := by
  rw [Lfw_eq_krausMap]
  exact trace_krausAdj K _

theorem trace_effStep_sq (K : ι → Matrix (Fin d) (Fin d) ℂ) (u : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (effStep K u X * effStep K u X).trace
      = ∑ i, ∑ j, ((K j * (K i)ᴴ) * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))
          * (K i * (K j)ᴴ) * (star (u : Matrix (Fin d) (Fin d) ℂ) * X * (u : Matrix (Fin d) (Fin d) ℂ))).trace :=
  trace_krausAdj_mul_self K _

theorem sum_trace_KK (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, ((K j * (K i)ᴴ) * (K i * (K j)ᴴ)).trace = wK K := by
  unfold wK
  rw [Lst_eq_krausAdj]
  exact sum_trace_krausMap_one_sq K

theorem sum_trace_mul_trace (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, (K j * (K i)ᴴ).trace * (K i * (K j)ᴴ).trace = rK K :=
  sum_trace_mul_trace_gram K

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
    integrable_haarU_of_continuous _ (continuous_trace_AVBV _ _ X)]
  simp_rw [integral_finsetSum _ fun j _ => integrable_haarU_of_continuous _ (continuous_trace_AVBV _ _ X)]
  simp_rw [integral_trace_AVBV _ _ X hd]
  rw [← sum_trace_KK K, ← sum_trace_mul_trace K, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-! ## L3: the induction -/

theorem Ek_zero (K : ι → Matrix (Fin d) (Fin d) ℂ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ek K 0 f X = f X := rfl

theorem Ek_succ (K : ι → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) (f : Matrix (Fin d) (Fin d) ℂ → ℂ) (X) :
    Ek K (t + 1) f X = ∫ u : UG d, Ek K t f (effStep K u X) ∂haarU := rfl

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
  have hd0 := natCast_ne_zero_of_two_le hd
  have hd1 := natCast_sq_sub_one_ne_zero hd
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
      integrable_haarU_of_continuous _ ((continuous_effStep K X).matrix_trace.pow 2)
    have hint2 : Integrable (fun u : UG d => (effStep K u X * effStep K u X).trace) haarU :=
      integrable_haarU_of_continuous _ ((continuous_effStep K X).matrix_mul (continuous_effStep K X)).matrix_trace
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
