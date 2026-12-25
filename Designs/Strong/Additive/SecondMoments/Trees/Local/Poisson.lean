import Designs.TwoCopies.Criteria.HittingRate
import Designs.Strong.Additive.SecondMoments.Trees.Local.Semigroup

/-!
# The continuous-time voter chain as a Poisson average

`semi q w univ Λ` is the average of `annVoter q w ^ N` over a Poisson number `N` of gates with mean `Λ`
(`hasSum_semi_pois`). `PoissonFixed.lean` passes from this average to a fixed number of gates.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ} {w : Edge n → ℝ}

/-! ## The Poisson series -/

/-- The mean of one voter gate on a random edge, as an operator on functions of the active set. -/
def stepOp (q : ℕ) (w : Edge n → ℝ) : Fn n →L[ℝ] Fn n :=
  LinearMap.toContinuousLinearMap (∑ e, w e • gateOp q e)

theorem stepOp_apply (f : Fn n) (V : Finset (Fin n)) : stepOp q w f V = ∑ D, annVoter q w V D * f D := by
  rw [annVoter_apply_sum]
  simp only [stepOp, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  change coefP q * f (Coins.step V e true) + (1 - coefP q) * f (Coins.step V e false) = _
  unfold Coins.step
  simp only [↓reduceIte, Bool.false_eq_true]
  split_ifs <;> ring

theorem stepOp_pow_apply (k : ℕ) (f : Fn n) (V : Finset (Fin n)) :
    (stepOp q w ^ k) f V = ∑ D, (annVoter q w ^ k) V D * f D := by
  induction k generalizing f V with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [annVoter_pow_add_apply_sum q w k 1 V f, pow_succ]
    change (stepOp q w ^ k) (stepOp q w f) V = _
    rw [ih]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [stepOp_apply, pow_one]

theorem gen_univ_eq (hw1 : ∑ e, w e = 1) : gen q w univ = stepOp q w - 1 := by
  refine ContinuousLinearMap.ext fun f => funext fun V => ?_
  rw [gen_apply]
  change _ = stepOp q w f V - f V
  have h : stepOp q w f V = ∑ e, w e * gateOp q e f V := by
    simp only [stepOp, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : f V = ∑ e, w e * f V := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [h]
  conv_rhs => arg 2; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [edgeGen, mem_univ, and_self, ↓reduceIte, LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply]
  ring

/-- The probability that a Poisson variable with mean `Λ` equals `k`. -/
def pois (Λ : ℝ) (k : ℕ) : ℝ := Real.exp (-Λ) * Λ ^ k / k.factorial

theorem pois_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (k : ℕ) : 0 ≤ pois Λ k := by
  unfold pois
  positivity

theorem hasSum_pois (Λ : ℝ) : HasSum (pois Λ) 1 := by
  have h : HasSum (fun k : ℕ => Λ ^ k / k.factorial) (Real.exp Λ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp Λ
  have h2 := h.mul_left (Real.exp (-Λ))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have e : pois Λ = fun k : ℕ => Real.exp (-Λ) * (Λ ^ k / k.factorial) := by
    funext k
    unfold pois
    ring
  rw [e]
  exact h2

/-- The mean of a Poisson variable. -/
theorem hasSum_pois_mul (Λ : ℝ) : HasSum (fun k : ℕ => pois Λ k * k) Λ := by
  have h := (hasSum_pois Λ).mul_left Λ
  rw [mul_one] at h
  have e : (fun k : ℕ => pois Λ (k + 1) * ((k + 1 : ℕ) : ℝ)) = fun k => Λ * pois Λ k := by
    funext k
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold pois
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [← e] at h
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => pois Λ k * k) 1).1 h
  simpa using h3

/-- Markov's inequality: at most `2Λ ≤ T` gates happen with probability at least `1/2`. -/
theorem half_le_sum_pois {Λ : ℝ} (hΛ : 0 ≤ Λ) {T : ℕ} (hT : 2 * Λ ≤ T) :
    1 / 2 ≤ ∑ k ∈ Finset.range (T + 1), pois Λ k := by
  have hT1 : (0 : ℝ) < T + 1 := by positivity
  have h1 := (hasSum_nat_add_iff' (f := pois Λ) (T + 1)).2 (hasSum_pois Λ)
  have h2 := (hasSum_nat_add_iff' (f := fun k : ℕ => pois Λ k * k) (T + 1)).2 (hasSum_pois_mul Λ)
  have h3 : ((T : ℝ) + 1) * (1 - ∑ k ∈ Finset.range (T + 1), pois Λ k) ≤
      Λ - ∑ k ∈ Finset.range (T + 1), pois Λ k * k := by
    refine hasSum_le (fun k => ?_) (h1.mul_left ((T : ℝ) + 1)) h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pois_nonneg hΛ _)
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h4 : 0 ≤ ∑ k ∈ Finset.range (T + 1), pois Λ k * k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pois_nonneg hΛ _) (Nat.cast_nonneg _)
  by_contra hcon
  have h5 := mul_lt_mul_of_pos_left (show (1 : ℝ) / 2 < 1 - ∑ k ∈ Finset.range (T + 1), pois Λ k by
    linarith) hT1
  linarith

/-- The continuous-time chain is the Poisson mixture of the discrete one. -/
theorem hasSum_semi_univ (hw1 : ∑ e, w e = 1) (Λ : ℝ) (f : Fn n) (V : Finset (Fin n)) :
    HasSum (fun k : ℕ => Real.exp (-Λ) * Λ ^ k / k.factorial * ∑ D, (annVoter q w ^ k) V D * f D)
      (semi q w univ Λ f V) := by
  let : NormedAlgebra ℚ (Fn n →L[ℝ] Fn n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hsemi : semi q w univ Λ = Real.exp (-Λ) • NormedSpace.exp (Λ • stepOp q w) := by
    have h1 : Λ • gen q w univ = algebraMap ℝ (Fn n →L[ℝ] Fn n) (-Λ) + Λ • stepOp q w := by
      rw [gen_univ_eq hw1, Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul]
      abel
    rw [semi, h1, NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm,
      ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Λ • stepOp q w)
  have h2 := (h.mapL (ContinuousLinearMap.apply ℝ (Fn n) f)).mapL
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) V)
  have h3 := h2.mul_left (Real.exp (-Λ))
  rw [hsemi]
  refine (h3.congr_fun fun k => ?_)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply, smul_pow,
    _root_.smul_apply, Pi.smul_apply, smul_eq_mul, stepOp_pow_apply]
  ring

theorem hasSum_semi_pois (hw1 : ∑ e, w e = 1) (Λ : ℝ) (f : Fn n) (V : Finset (Fin n)) :
    HasSum (fun k : ℕ => pois Λ k * ∑ D, (annVoter q w ^ k) V D * f D) (semi q w univ Λ f V) :=
  hasSum_semi_univ hw1 Λ f V

end StrongDesign.Local

end
