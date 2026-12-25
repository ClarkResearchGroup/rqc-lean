import Mathlib.Analysis.CStarAlgebra.Matrix
import RqcLean.Haar.Index
import Designs.KCopies.HilbertSchmidt.TraceMoments
import Designs.Model.TwoQueries.CircuitMeasure
import Results.Strong.Relative

/-!
# Moments of the trace of a Haar unitary

`∫ |tr U|^k dU` over the unitary group of a finite index type with `d` elements.

## Main results

* **`integral_norm_trace_sq`**: `∫ |tr U|² = 1`;
* `integral_norm_trace_pow_mono`: the moments increase in `k` from `k = 1` on, and those with `k ≥ 2` are at least the one
  for `k = 0`;
* `one_le_integral_norm_trace_pow`: they are at least `1` for `k ≥ 2`;
* **`integral_norm_trace_pow_le_card`**: `∫ |tr U|^k ≤ d^(k − 2)` for `k ≥ 2`;
* **`integral_norm_trace_pow_le_factorial`**: `∫ |tr U|^k ≤ √(⌊k/2⌋! ⌈k/2⌉!)`, for every `d`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign

open StrongDesign (UG haar)

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem continuous_norm_trace_pow (k : ℕ) : Continuous fun U : UG ι => ‖(U : Matrix ι ι ℂ).trace‖ ^ k :=
  (continuous_subtype_val.matrix_trace.norm).pow k

theorem integrable_norm_trace_pow (k : ℕ) :
    Integrable (fun U : UG ι => ‖(U : Matrix ι ι ℂ).trace‖ ^ k) (haar ι) :=
  Rqc.integrable_of_continuous _ (continuous_norm_trace_pow ι k)

/-- `∫ |tr U|² = 1`. -/
theorem integral_norm_trace_sq [Nonempty ι] : ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ 2 ∂haar ι = 1 := by
  have h1 : ∀ U : UG ι, ((‖(U : Matrix ι ι ℂ).trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, Rqc.cjι U (Matrix.single i j (1 : ℂ)) i j := fun U => by
    have e : ∀ i j, Rqc.cjι U (Matrix.single i j (1 : ℂ)) i j = (U : Matrix ι ι ℂ) i i * star ((U : Matrix ι ι ℂ) j j) :=
      fun i j => by
        show ((U : Matrix ι ι ℂ) * Matrix.single i j (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ : Matrix ι ι ℂ) i j = _
        rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => by
          rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]) (fun h => absurd (mem_univ j) h),
          Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    simp only [e]
    rw [← Finset.sum_mul_sum, ← star_sum]
    show _ = (U : Matrix ι ι ℂ).trace * star (U : Matrix ι ι ℂ).trace
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hint : ∀ i j, Integrable (fun U : UG ι => Rqc.cjι U (Matrix.single i j (1 : ℂ)) i j) (haar ι) := fun i j =>
    Rqc.integrable_of_continuous _ ((Rqc.continuous_cjι _).matrix_elem i j)
  have h2 : ((∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ 2 ∂haar ι : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    have h3 : ∀ i, ∫ U : UG ι, (∑ j, Rqc.cjι U (Matrix.single i j (1 : ℂ)) i j) ∂haar ι = (Fintype.card ι : ℂ)⁻¹ := fun i => by
      rw [integral_finsetSum _ fun j _ => hint i j]
      have h4 : ∀ j, ∫ U : UG ι, Rqc.cjι U (Matrix.single i j (1 : ℂ)) i j ∂haar ι =
          if i = j then (Fintype.card ι : ℂ)⁻¹ else 0 := fun j => by
        have h5 := congrFun (congrFun (Rqc.twirlι_eq (Matrix.single i j (1 : ℂ))) i) j
        refine (show _ = Rqc.twirlι ι (Matrix.single i j (1 : ℂ)) i j from rfl).trans (h5.trans ?_)
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      simp only [h4, sum_ite_eq, mem_univ, ite_true]
    simp only [h3, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact_mod_cast h2

/-- The moments increase from `k = 1` on. -/
theorem integral_norm_trace_pow_le_succ [Nonempty ι] {k : ℕ} (hk : 1 ≤ k) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι ≤ ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ (k + 1) ∂haar ι := by
  -- `x^(k + 1) − x^k ≥ (x² − 1) / 2` for `x ≥ 0`, and the integral of the right-hand side is zero
  have key : ∀ x : ℝ, 0 ≤ x → x ^ k + (x ^ 2 - 1) / 2 ≤ x ^ (k + 1) := fun x hx => by
    have e : x ^ (k + 1) - x ^ k - (x ^ 2 - 1) / 2 = (x - 1) * (x ^ k - (x + 1) / 2) := by ring
    have h1 : 0 ≤ (x - 1) * (x ^ k - (x + 1) / 2) := by
      rcases le_total 1 x with h | h
      · have h2 : x ≤ x ^ k := le_self_pow₀ h (by omega)
        exact mul_nonneg (by linarith only [h]) (by linarith only [h, h2])
      · have h2 : x ^ k ≤ x := pow_le_of_le_one hx h (by omega)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (by linarith only [h, h2])
    linarith only [e, h1]
  have hi := integrable_norm_trace_pow ι
  have i2 : Integrable (fun U : UG ι => (‖(U : Matrix ι ι ℂ).trace‖ ^ 2 - 1) / 2) (haar ι) :=
    ((hi 2).sub (integrable_const 1)).div_const 2
  have h1 : ∫ U : UG ι, (‖(U : Matrix ι ι ℂ).trace‖ ^ k + (‖(U : Matrix ι ι ℂ).trace‖ ^ 2 - 1) / 2) ∂haar ι ≤
      ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ (k + 1) ∂haar ι :=
    integral_mono ((hi k).add i2) (hi (k + 1)) fun U => key _ (norm_nonneg _)
  have h2 : ∫ U : UG ι, (‖(U : Matrix ι ι ℂ).trace‖ ^ k + (‖(U : Matrix ι ι ℂ).trace‖ ^ 2 - 1) / 2) ∂haar ι =
      ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι := by
    rw [integral_add (hi k) i2, integral_div, integral_sub (hi 2) (integrable_const 1), integral_norm_trace_sq]
    simp
  exact h2.symm.le.trans h1

/-- For `k ≥ 2` the moment is at least every lower one. -/
theorem integral_norm_trace_pow_mono [Nonempty ι] {j k : ℕ} (hjk : j ≤ k) (hk : 2 ≤ k) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ j ∂haar ι ≤ ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι := by
  have h : ∀ a b, 1 ≤ a → a ≤ b → ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ a ∂haar ι ≤
      ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ b ∂haar ι := fun a b ha hab => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact ih.trans (integral_norm_trace_pow_le_succ ι (ha.trans hab))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine le_trans (le_of_eq ?_) (h 2 k one_le_two hk)
    rw [integral_norm_trace_sq]
    simp
  · exact h j k hj hjk

theorem one_le_integral_norm_trace_pow [Nonempty ι] {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι := by
  rw [← integral_norm_trace_sq ι]
  exact integral_norm_trace_pow_mono ι hk hk

theorem norm_trace_le_card (U : UG ι) : ‖(U : Matrix ι ι ℂ).trace‖ ≤ Fintype.card ι := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2 i i).trans (le_of_eq ?_))
  simp

/-- `∫ |tr U|^k ≤ d^(k − 2)` for `k ≥ 2`. -/
theorem integral_norm_trace_pow_le_card [Nonempty ι] {k : ℕ} (hk : 2 ≤ k) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι ≤ (Fintype.card ι : ℝ) ^ (k - 2) := by
  have h1 := integral_mono (μ := haar ι) (integrable_norm_trace_pow ι k)
    ((integrable_norm_trace_pow ι 2).const_mul ((Fintype.card ι : ℝ) ^ (k - 2))) fun U => by
      show ‖(U : Matrix ι ι ℂ).trace‖ ^ k ≤ (Fintype.card ι : ℝ) ^ (k - 2) * ‖(U : Matrix ι ι ℂ).trace‖ ^ 2
      calc ‖(U : Matrix ι ι ℂ).trace‖ ^ k = ‖(U : Matrix ι ι ℂ).trace‖ ^ (k - 2) * ‖(U : Matrix ι ι ℂ).trace‖ ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel hk]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_trace_le_card ι U) _) (sq_nonneg _)
  rwa [integral_const_mul, integral_norm_trace_sq, mul_one] at h1

/-- `∫ |tr U|^k ≤ √(⌊k/2⌋! ⌈k/2⌉!)`, by Cauchy–Schwarz from the even moments `∫ |tr U|^(2 a) ≤ a!`. -/
theorem integral_norm_trace_pow_le_factorial (k : ℕ) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ).trace‖ ^ k ∂haar ι ≤ √((k / 2).factorial * ((k + 1) / 2).factorial) := by
  obtain ⟨a, ha⟩ : ∃ a, a = k / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (k + 1) / 2 := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have hab : k = a + b := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = √(a.factorial : ℝ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √(b.factorial : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ Real.sqrt_pos.2 (by exact_mod_cast a.factorial_pos)
  have hy0 : 0 < y := hy ▸ Real.sqrt_pos.2 (by exact_mod_cast b.factorial_pos)
  have hx2 : (a.factorial : ℝ) = x ^ 2 := by rw [hx, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hy2 : (b.factorial : ℝ) = y ^ 2 := by rw [hy, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← hx, ← hy]
  have hi := integrable_norm_trace_pow ι
  have h1 := integral_mono (μ := haar ι) (hi k) (((hi (2 * a)).const_mul (y / (2 * x))).add
    ((hi (2 * b)).const_mul (x / (2 * y)))) fun U => by
      show ‖(U : Matrix ι ι ℂ).trace‖ ^ k ≤ y / (2 * x) * ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * a) +
        x / (2 * y) * ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * b)
      obtain ⟨z, hz⟩ : ∃ z, z = ‖(U : Matrix ι ι ℂ).trace‖ := ⟨_, rfl⟩
      rw [← hz, hab, pow_add, pow_mul', pow_mul']
      have e : y / (2 * x) * (z ^ a) ^ 2 + x / (2 * y) * (z ^ b) ^ 2 - z ^ a * z ^ b =
          (y * z ^ a - x * z ^ b) ^ 2 / (2 * x * y) := by
        field_simp
        ring
      have h2 : 0 ≤ (y * z ^ a - x * z ^ b) ^ 2 / (2 * x * y) := by positivity
      linarith only [e, h2]
  refine h1.trans ?_
  have h2 : ∫ U : UG ι, (y / (2 * x) * ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * a) +
      x / (2 * y) * ‖(U : Matrix ι ι ℂ).trace‖ ^ (2 * b)) ∂haar ι ≤ y / (2 * x) * x ^ 2 + x / (2 * y) * y ^ 2 := by
    rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul, integral_const_mul, ← hx2, ← hy2]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (OrderLower.integral_norm_trace_pow_le ι a) (by positivity))
      (mul_le_mul_of_nonneg_left (OrderLower.integral_norm_trace_pow_le ι b) (by positivity))
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

/-! ## The moment of a two-site gate -/

/-- `m_2 = 1`. -/
theorem gateTraceMoment_two {q : ℕ} (hq : 1 ≤ q) : gateTraceMoment q 2 = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  exact integral_norm_trace_sq (Fin q × Fin q)

/-- `m_k ≤ q^(2 (k − 2))` for `k ≥ 2`. -/
theorem gateTraceMoment_le_pow {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    gateTraceMoment q k ≤ (q : ℝ) ^ (2 * (k - 2)) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine (integral_norm_trace_pow_le_card (Fin q × Fin q) hk).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq, ← pow_mul]

/-- `m_k ≤ √(⌊k/2⌋! ⌈k/2⌉!)`, for every `q`. -/
theorem gateTraceMoment_le_factorial (q k : ℕ) :
    gateTraceMoment q k ≤ √((k / 2).factorial * ((k + 1) / 2).factorial) :=
  integral_norm_trace_pow_le_factorial (Fin q × Fin q) k

/-- `m_k ≥ 1` for `k ≥ 2`. -/
theorem one_le_gateTraceMoment {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) : 1 ≤ gateTraceMoment q k := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  exact one_le_integral_norm_trace_pow (Fin q × Fin q) hk

/-- The count of `MatchingRelDesign` per site: `k log q + (1/2) log m_k ≤ 2 (k − 1) log q` for `k ≥ 2`. -/
theorem moment_count_le {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) :
    k * Real.log q + 1 / 2 * Real.log (gateTraceMoment q k) ≤ 2 * ((k : ℝ) - 1) * Real.log q := by
  have h := Real.log_le_log (one_pos.trans_le (one_le_gateTraceMoment hq hk)) (gateTraceMoment_le_pow hq hk)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hk] at h
  push_cast at h
  linarith only [h]

end StrongKDesign

end
