import Designs.Strong.Relative.MatchingDesign

/-!
# Random matchings on a small system

One uniform matching layer contracts the averaged Hilbert–Schmidt distance to the global twirl by the factor
`(q + 1)² / (2 (q² + 1)) ≤ 9/10` (`matchLayer_norm`, `Designs/Strong/Relative/MatchingNorm.lean`). So `C (k n + log(1/θ))`
layers are a strong `k`-design with relative error `θ` (`matchingRelDesign_all`), and relative error bounds the additive error.
This is the part of the middle theorem used when `n` is small.

## Main results

* `hsN_matchOut_sub_haarCE_le`: `T` layers contract by `(9/10)^T`;
* **`aFwdLe_matchLaw_small`**: `AFwdLe (matchLaw n q T) k θ` for all `T ≥ N₀`, `N₀ ≤ C (k n + log(1/θ))`. Since the
  layers are independent, this covers any number of further layers before or after.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `(q + 1)² / (2 (q² + 1)) ≤ 9/10` for `q ≥ 2`. -/
theorem matchRate_le (hq : 2 ≤ q) : ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) ≤ 9 / 10 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hq']

/-- **Contraction of `T` matching layers**: `‖(Φ_T − E) X‖ ≤ (9/10)^T ‖X‖`. -/
theorem hsN_matchOut_sub_haarCE_le (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) (hn : 2 ≤ n)
    (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (matchOut p p' α n T X - haarCE p p' α X) ≤ ((9 / 10 : ℝ) ^ T) ^ 2 * hsN X :=
  (hsN_matchOut_sub_haarCE_le_rate p p' α hq hn T X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (matchRate_le hq) T) 2) (hsN_nonneg X))

/-- **The forward errors of random matchings on a small system.** For all `q ≥ 2` there is `C > 0` such that
for all `k ≥ 2`, `n ≥ 2`, `0 < θ ≤ 1` there is `N₀ ≤ C (k n + log(1/θ))` with `AFwdLe (matchLaw n q T) k θ` for all
`T ≥ N₀`. -/
theorem aFwdLe_matchLaw_small (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * (k * n + Real.log (1 / θ)) ∧ ∀ T, N₀ ≤ T → AFwdLe (matchLaw n q T) k θ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.log (10 / 9) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.log_pos (by norm_num)
  -- the rate of a layer
  have hrate : r ≤ Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) := by
    rw [hr]
    refine Real.log_le_log (by norm_num) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.2 hq') (by linarith only [hq'] : (0 : ℝ) ≤ 2 * q - 1)]
  refine ⟨(2 * Real.log q + 1) / r + 1, by positivity, fun k n θ hk hn hθ hθ1 => ?_⟩
  have hE : 0 ≤ Real.log (1 / θ) := Real.log_nonneg ((one_le_div hθ).2 hθ1)
  have hkn : (0 : ℝ) ≤ k * n := by positivity
  have hkn1 : (1 : ℝ) ≤ k * n := by
    have h1 : 1 ≤ k * n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast h1
  have hA : 0 ≤ 2 * n * k * Real.log q + Real.log (1 / θ) := add_nonneg (mul_nonneg (by positivity) hlq.le) hE
  refine ⟨⌈(2 * n * k * Real.log q + Real.log (1 / θ)) / r⌉₊, ?_, fun T hT => ?_⟩
  · refine (Nat.ceil_lt_add_one (div_nonneg hA hr0.le)).le.trans ?_
    have h1 : (2 * n * k * Real.log q + Real.log (1 / θ)) / r ≤ (2 * Real.log q + 1) * (k * n + Real.log (1 / θ)) / r := by
      refine div_le_div_of_nonneg_right ?_ hr0.le
      linarith only [mul_nonneg hlq.le hE, hkn]
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    linarith only [h1, hkn1, hE]
  · have := nonempty_reg (n := n) (show 1 ≤ q by omega)
    have h := matchingRelDesign_all q k n θ hq hn hθ T
      ((div_le_div_of_nonneg_left hA hr0 hrate).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hT)))
    exact aFwdLe_of_sErrLe ((ApproxDesign.isStrongDesign_matchingSchedule_iff T k θ).1
      (h.isStrongDesign.mono (half_le_self hθ.le)))

end StrongKDesign

end
