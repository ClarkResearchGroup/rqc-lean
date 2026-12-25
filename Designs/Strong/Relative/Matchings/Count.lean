import Designs.Strong.Relative.Matchings.Conversion
import Designs.Strong.Relative.Matchings.LayerNorm

/-!
# The number of random matching layers

For `r > 2 / (q² + 1)`, `k ≥ 2`, `ε ≤ 1` and all `n ≥ n₀(q, r)`,
`T ≥ (n (k log q + (1/2) log m_k) + log (1/ε)) / log (1/r)` random matching layers form a strong `k`-design with relative
error `ε`. Here `m_k = ∫ |tr u|^k du` over the two-site gates.

## Proof

Take `κ` between `2 / (q² + 1)` and `r`. For many sites one layer contracts by `κ` (`exists_layerAvg_norm`), so the relative
error is at most `κ^(T − 2) q^(nk) q^k m_k^(n/2)` (`matchOut_sandwich_two`, `layerBound_le`). The factors `κ^(−2)` and `q^k`
do not grow with `n`; the difference between `κ` and `r` pays for them, because `T` is at least of order `n k`.

## Main results

* `layerFactor_pow_mul_le_moment`: the count;
* **`exists_matchingRelDesign_moment`**: the design.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- **The count.** For `n` large in terms of `q`, `κ` and `r`, the bound on `T` gives `T ≥ 2` and
`κ^(T − 2) q^(nk) q^k b^(n/2) ≤ ε`. -/
theorem layerFactor_pow_mul_le_moment {q k n T : ℕ} {ε κ r b : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : 0 < κ) (hκr : κ < r) (hr1 : r < 1) (hb : 1 ≤ b) (hn1 : Real.log (1 / r) ≤ n * Real.log q)
    (hn2 : Real.log q + 2 * Real.log (1 / κ) ≤
      (Real.log (1 / κ) - Real.log (1 / r)) / Real.log (1 / r) * (n * Real.log q))
    (hT : (n * (k * Real.log q + 1 / 2 * Real.log b) + Real.log (1 / ε)) / Real.log (1 / r) ≤ T) :
    2 ≤ T ∧ κ ^ (T - 2) * ((q : ℝ) ^ (k * n) * ((q : ℝ) ^ k * b ^ (n / 2))) ≤ ε := by
  have hr0 : 0 < r := hκ.trans hκr
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb0 : 0 < b := one_pos.trans_le hb
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hμ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hν : Real.log (1 / r) < Real.log (1 / κ) :=
    Real.log_lt_log (one_div_pos.2 hr0) (one_div_lt_one_div_of_lt hκ hκr)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hB : 0 ≤ Real.log b := Real.log_nonneg hb
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hlκ : Real.log (1 / κ) = -Real.log κ := by rw [one_div, Real.log_inv]
  have hlε : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = Real.log (1 / r) := ⟨_, rfl⟩
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = Real.log (1 / κ) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = Real.log q := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = Real.log b := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = Real.log (1 / ε) := ⟨_, rfl⟩
  rw [← hμd] at hμ hν hn1 hn2 hT
  rw [← hνd] at hν hn2 hlκ
  rw [← hQd] at hQ hn1 hn2 hT
  rw [← hBd] at hB hT
  rw [← hEd] at hE hT hlε
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg hn0 hB
  have hnQ : 0 ≤ (n : ℝ) * Q := mul_nonneg hn0 hQ.le
  have hT' : n * (k * Q + 1 / 2 * B) + E ≤ T * μ := (div_le_iff₀ hμ).1 hT
  have hk1 : 2 * ((n : ℝ) * Q) ≤ k * ((n : ℝ) * Q) := mul_le_mul_of_nonneg_right hk2 hnQ
  have h2T : (2 : ℝ) ≤ T := by
    refine le_of_mul_le_mul_right ?_ hμ
    linarith only [hT', hnB, hE, hk1, hn1]
  have h2T' : 2 ≤ T := by exact_mod_cast h2T
  refine ⟨h2T', ?_⟩
  have hc : 0 < κ ^ (T - 2) := pow_pos hκ _
  have h1 : (0 : ℝ) < (q : ℝ) ^ (k * n) := pow_pos hq0 _
  have h2 : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq0 _
  have h3 : (0 : ℝ) < b ^ (n / 2) := pow_pos hb0 _
  refine (Real.log_le_log_iff (mul_pos hc (mul_pos h1 (mul_pos h2 h3))) hε).1 ?_
  rw [Real.log_mul hc.ne' (mul_pos h1 (mul_pos h2 h3)).ne', Real.log_mul h1.ne' (mul_pos h2 h3).ne',
    Real.log_mul h2.ne' h3.ne', Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, ← hQd, ← hBd,
    Nat.cast_sub h2T', Nat.cast_mul]
  have h4 : ((n / 2 : ℕ) : ℝ) * B ≤ n / 2 * B := by
    have := @Nat.cast_div_le ℝ _ _ _ n 2
    push_cast at this
    exact mul_le_mul_of_nonneg_right this hB
  -- the difference of the two rates pays for the constant factors
  obtain ⟨d, hd⟩ : ∃ d, d = (ν - μ) / μ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ div_nonneg (by linarith only [hν]) hμ.le
  have hdμ : d * μ = ν - μ := by rw [hd, div_mul_cancel₀ _ hμ.ne']
  rw [← hd] at hn2
  have h5 : T * ν = T * μ + d * (T * μ) := by linear_combination (-(T : ℝ)) * hdμ
  have h6 : d * (k * (n * Q)) ≤ d * (T * μ) := mul_le_mul_of_nonneg_left (by linarith only [hT', hnB, hE]) hd0
  have h7 : k * (Q + 2 * ν) ≤ k * (d * (n * Q)) := mul_le_mul_of_nonneg_left hn2 (by linarith only [hk2])
  have h8 : 2 * ν ≤ k * (2 * ν) := by
    have : 0 ≤ ((k : ℝ) - 1) * (2 * ν) := mul_nonneg (by linarith only [hk2]) (by linarith only [hν, hμ])
    linarith only [this]
  have h9 : Real.log κ = -ν := by linarith only [hlκ]
  have h10 : Real.log ε = -E := by linarith only [hlε]
  rw [h9, h10]
  push_cast
  linarith only [hT', h4, h5, h6, h7, h8]

/-- **Strong relative-error `k`-designs from random matchings, for many sites.** -/
theorem exists_matchingRelDesign_moment {q : ℕ} {r : ℝ} (hq : 2 ≤ q)
    (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) (hr1 : r < 1) :
    ∃ n₀ : ℕ, ∀ (n k : ℕ) (ε : ℝ), n₀ ≤ n → 2 ≤ k → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (n * (k * Real.log q + 1 / 2 * Real.log (∫ u : UG (Fin q × Fin q),
          ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k ∂haar (Fin q × Fin q))) + Real.log (1 / ε)) /
            Real.log (1 / r) ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨κ, hκ, hκr⟩ := exists_between hr
  have hκ0 : 0 < κ := lt_of_le_of_lt (by positivity) hκ
  have hr0 : 0 < r := hκ0.trans hκr
  have hμ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hν : Real.log (1 / r) < Real.log (1 / κ) :=
    Real.log_lt_log (one_div_pos.2 hr0) (one_div_lt_one_div_of_lt hκ0 hκr)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hd : 0 < (Real.log (1 / κ) - Real.log (1 / r)) / Real.log (1 / r) := div_pos (sub_pos.2 hν) hμ
  obtain ⟨n₁, h1⟩ := exists_layerAvg_norm hq hκ
  obtain ⟨n₂, h2⟩ := exists_nat_ge (Real.log (1 / r) / Real.log q)
  obtain ⟨n₃, h3⟩ := exists_nat_ge ((Real.log q + 2 * Real.log (1 / κ)) /
    ((Real.log (1 / κ) - Real.log (1 / r)) / Real.log (1 / r) * Real.log q))
  refine ⟨max n₁ (max n₂ n₃), fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : (n₂ : ℝ) ≤ n := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : (n₃ : ℝ) ≤ n := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have a2 : Real.log (1 / r) ≤ n * Real.log q := (div_le_iff₀ hQ).1 (h2.trans hn2)
  have a3 : Real.log q + 2 * Real.log (1 / κ) ≤
      (Real.log (1 / κ) - Real.log (1 / r)) / Real.log (1 / r) * (n * Real.log q) := by
    have := (div_le_iff₀ (mul_pos hd hQ)).1 (h3.trans hn3)
    linarith only [this]
  obtain ⟨h2T, hle⟩ := layerFactor_pow_mul_le_moment hq hk hε hε1 hκ0 hκr hr1
    (one_le_integral_norm_trace_pow (Fin q × Fin q) hk) a2 a3 hT
  have hT2 : T = 1 + (T - 2) + 1 := by omega
  refine (isStrongRelativeDesign_matchingSchedule_iff (by omega) T k ε).2
    ((strongRelLe_matchLaw_iff n q T k ε).2 fun p p' hpk => ?_)
  have hΩ := posSemidef_bellOmega (PReg n q p p')
  have hδ : (0 : ℝ) ≤ κ ^ (T - 2) := (pow_pos hκ0 _).le
  have hC : (0 : ℝ) ≤ (q : ℝ) ^ (k * n) * ((q : ℝ) ^ k * (∫ u : UG (Fin q × Fin q),
      ‖(u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).trace‖ ^ k ∂haar (Fin q × Fin q)) ^ (n / 2)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (pow_nonneg (integral_nonneg fun u => pow_nonneg (norm_nonneg _) _) _))
  have hs := matchOut_sandwich_two p p' (PReg n q p p') (T := T - 2) hδ hC
    (hsN_matchOut_sub_haarCE_le_of_layer (h1 n hn1 p p' _) (T - 2)) (fun Y hY σ => by
      rw [matchLayer_eq_ofFn]
      refine (hsN_chanList_ofFn_le_haarCE p p' _ (matchGate σ) (fun i j hij => not_touches_matchGate σ hij) hY).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (layerBound_le (by omega) hpk hk (matchGate σ) fun i j hij => not_touches_matchGate σ hij) (hsN_nonneg _)) hΩ
  rw [← hT2] at hs
  rw [secChoi_matchAvgC, secChoi_haarAvgC]
  exact relBound_mono (posSemidef_haarCE p p' (PReg n q p p') hΩ) hle hs

end StrongKDesign

end
