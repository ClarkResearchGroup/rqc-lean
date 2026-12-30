import Designs.Strong.Additive.HigherMoments.Matchings.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCount
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Statement
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Half
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Instances
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Statement

/-!
# Strong `k`-designs with a leading term in `n` that does not depend on `k`

* `Circuit.Good.two_halves`: both halves of the circuit have the required parallel error, for every circuit with the properties
  `Circuit.Good` and `n ≥ exp (A (k + log(1/ε)))`;
* **`matchingStrongAddSharp : MatchingStrongAddSharp`**: random perfect matchings;
* **`pairsStrongAddSharp : PairsStrongAddSharp`**: random pairs of sites.

For smaller `n`, `log n` is at most of order `k + log(1/ε)`, and the theorems with `k log(2k) log(2nk/ε)` give the result.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign MatchWeak MatchAdd

namespace UnifAdd

/-- The error of the two-block lift for the error `ε²/(8 c²)` of the two halves. -/
theorem lift_error {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    c * (√(2 * (ε ^ 2 / (8 * c ^ 2))) + √(2 * (ε ^ 2 / (8 * c ^ 2)))) = ε := by
  have h1 : 2 * (ε ^ 2 / (8 * c ^ 2)) = (ε / (2 * c)) ^ 2 := by ring
  have h2 : ε / (2 * c) + ε / (2 * c) = ε / c := by ring
  rw [h1, Real.sqrt_sq (by positivity), h2]
  field_simp

theorem one_le_log_two_mul {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Real.log (2 * k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith only [h1, h2, Real.log_two_gt_d9]

/-- **Both halves of the circuit.** -/
theorem Circuit.Good.two_halves {q : ℕ} (hq : 2 ≤ q) {C : ℝ} (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n : ℕ) (𝒞 : Circuit n) (u t₁ t₂ β z a : ℝ), 𝒞.Good q u t₁ t₂ C β z a → ∀ (k : ℕ) (ε : ℝ), 2 ≤ k → 0 < ε → ε ≤ 1 →
      Real.exp (A * (k + Real.log (1 / ε))) ≤ n → ∀ T : ℕ,
        2 * (t₁ + t₂) + A * u * (k * Real.log (2 * k) * (k + Real.log (1 / ε))) ≤ T →
          0 < T / 2 ∧ AFwdLe (𝒞.law q (T / 2)) k (ε ^ 2 / (8 * (2 * k + 1) ^ 2)) ∧
            AFwdLe (𝒞.law q (T - T / 2)) k (ε ^ 2 / (8 * (2 * k + 1) ^ 2)) := by
  obtain ⟨A, hA, h⟩ := Circuit.Good.aFwdLe hq hC
  refine ⟨14 * A + 2, by linarith only [hA], ?_⟩
  intro n 𝒞 u t₁ t₂ β z a G k ε hk hε hε1 hn T hT
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 * k + 1 := by linarith only [hk2]
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ε ^ 2 / (8 * (2 * k + 1) ^ 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    have h1 := pow_le_one₀ (n := 2) hε.le hε1
    have h2 : 1 ≤ (2 * (k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith only [hk2])
    linarith only [h1, h2]
  obtain ⟨S, hS⟩ : ∃ S, S = k + Real.log (1 / ε) := ⟨_, rfl⟩
  have hS2 : 2 ≤ S := by linarith only [hS, hk2, hlε]
  have hlθ : k + Real.log (1 / θ) ≤ 7 * S := by
    have h1 : 1 / θ = 2 ^ 3 * (2 * k + 1) ^ 2 * (1 / ε) ^ 2 := by
      rw [hθ]
      field_simp
      norm_num
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos h2k
    push_cast
    linarith only [h2, hS, hk2, hlε, Real.log_two_lt_d9]
  rw [← hS] at hn hT
  obtain ⟨R, hR⟩ : ∃ R, R = k * Real.log (2 * k) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) (one_le_log_two_mul hk)
  rw [← hR] at hT
  have hU : 1 ≤ u * (R * S) :=
    one_le_mul_of_one_le_of_one_le G.one_le_u (one_le_mul_of_one_le_of_one_le hR1 (by linarith only [hS2]))
  have hn' : Real.exp (A * (k + Real.log (1 / θ))) ≤ n := by
    refine le_trans (Real.exp_le_exp.2 ?_) hn
    have h1 := mul_le_mul_of_nonneg_left hlθ (show 0 ≤ A by linarith only [hA])
    have h2 : 0 ≤ (7 * A + 2) * S := mul_nonneg (by linarith only [hA]) (by linarith only [hS2])
    linarith only [h1, h2]
  have hu : 0 ≤ A * u * R := mul_nonneg (mul_nonneg (by linarith only [hA]) (by linarith only [G.one_le_u]))
    (by linarith only [hR1])
  have h7 := mul_le_mul_of_nonneg_left hlθ hu
  have hdiv : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
  have hhalf : t₁ + t₂ + A * u * (k * Real.log (2 * k) * (k + Real.log (1 / θ))) ≤ ((T / 2 : ℕ) : ℝ) := by
    rw [← hR]
    linarith only [h7, hdiv, hT, hU]
  have hhalf' := hhalf.trans (show ((T / 2 : ℕ) : ℝ) ≤ ((T - T / 2 : ℕ) : ℝ) by
    exact_mod_cast (by omega : T / 2 ≤ T - T / 2))
  have hpos : 0 < T / 2 := by
    have h1 : 0 ≤ A * (u * (R * S)) := mul_nonneg (by linarith only [hA]) (by linarith only [hU])
    exact Nat.cast_pos (α := ℝ).1 (by linarith only [h1, hdiv, hT, hU, G.t₁_nonneg, G.t₂_nonneg])
  rw [← hθ]
  exact ⟨hpos, h n 𝒞 u t₁ t₂ β z a G k θ hk hθ0 hθ1 hn' _ hhalf, h n 𝒞 u t₁ t₂ β z a G k θ hk hθ0 hθ1 hn' _ hhalf'⟩

/-- The logarithm in the earlier theorems, for few sites. -/
theorem log_le_of_few {k n n₀ : ℕ} {ε A : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A)
    (h : n < n₀ ∨ (n : ℝ) < Real.exp (A * (k + Real.log (1 / ε)))) :
    Real.log (2 * n * k / ε) ≤ (2 + Real.log (n₀ + 1) + A) * (k + Real.log (1 / ε)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  obtain ⟨S, hS⟩ : ∃ S, S = k + Real.log (1 / ε) := ⟨_, rfl⟩
  have hS2 : 2 ≤ S := by linarith only [hS, hk2, hlε]
  have hl0 : 0 ≤ Real.log ((n₀ : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
  have hAS : 0 ≤ A * S := mul_nonneg (by linarith only [hA]) (by linarith only [hS2])
  rw [← hS] at h ⊢
  have h1 : Real.log n ≤ Real.log (n₀ + 1) + A * S := by
    rcases h with h | h
    · have h2 : (n : ℝ) ≤ n₀ + 1 := by exact_mod_cast (by omega : n ≤ n₀ + 1)
      linarith only [Real.log_le_log hn0 h2, hAS]
    · linarith only [(Real.log_le_iff_le_exp hn0).2 h.le, hl0]
  have h2 : 2 * (n : ℝ) * k / ε = 2 * (n * (k * (1 / ε))) := by ring
  rw [h2, Real.log_mul two_ne_zero (by positivity), Real.log_mul hn0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by linarith only [hk2])
  have h4 : Real.log ((n₀ : ℝ) + 1) ≤ Real.log (n₀ + 1) * S := le_mul_of_one_le_right hl0 (by linarith only [hS2])
  linarith only [h1, h3, h4, hS, hS2, Real.log_two_lt_d9]

end UnifAdd

open UnifAdd

/-- **Coherent `k`-designs from random perfect matchings, with a coefficient of `log n` that does not depend on `k`.** -/
theorem matchingStrongAddSharp : MatchingStrongAddSharp := by
  intro q η hq hη
  obtain ⟨C, C₂, β, z, a, n₀, hC, hC₂, hgood⟩ := exists_good_matchCircuit hq hη
  obtain ⟨A, hA, hhalf⟩ := Circuit.Good.two_halves hq hC
  obtain ⟨C₀, hC₀, hold⟩ := matchingDesign q hq
  have hl0 : 0 ≤ Real.log ((n₀ : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
  have hB : 0 ≤ C₀ * (2 + Real.log (n₀ + 1) + A) := mul_nonneg hC₀.le (by linarith only [hl0, hA])
  refine ⟨A + 2 * C₂ + C₀ * (2 + Real.log (n₀ + 1) + A), by linarith only [hA, hC₂, hB], ?_⟩
  intro k n T ε hk hn he hε hε1 hT
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨S, hS⟩ : ∃ S, S = k + Real.log (1 / ε) := ⟨_, rfl⟩
  have hR1 : 1 ≤ k * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) (one_le_log_two_mul hk)
  have hRS : 1 ≤ k * Real.log (2 * k) * S := one_le_mul_of_one_le_of_one_le hR1 (by linarith only [hS, hk2, hlε])
  have hlg : 0 < Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := log_two_sub_pos hq
  have hlu : 0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) := log_half_pos hq
  have hru : 1 / rateU q = ((q : ℝ) ^ 2 + 1) / 2 := one_div_div _ _
  have hlead : 0 ≤ (1 + η) * ((2 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) :=
    mul_nonneg (by linarith only [hη]) (mul_nonneg (by positivity) hlogn)
  rw [← hS] at hT
  by_cases hbig : n₀ ≤ n ∧ Real.exp (A * (k + Real.log (1 / ε))) ≤ n
  · have G := hgood n hbig.1 hn he
    obtain ⟨hpos, h1, h2⟩ := hhalf n _ _ _ _ _ _ _ G k ε hk hε hε1 hbig.2 T (by
      rw [← hS, mul_one, hru]
      have h3 : 0 ≤ (2 * C₂ + C₀ * (2 + Real.log (n₀ + 1) + A)) * (k * Real.log (2 * k) * S - 1) :=
        mul_nonneg (by linarith only [hC₂, hB]) (by linarith only [hRS])
      have h4 : 0 ≤ η * (2 * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)))) := by positivity
      have h5 : (1 + η) * ((2 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) =
          2 * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1))) +
            2 * ((1 + η) * (Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)))) +
              η * (2 * (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)))) := by
        field_simp
        ring
      linarith only [hT, h3, h4, h5, hB])
    have h := isCoherentDesign_match_of_law hn hpos h1 h2
    rwa [show T / 2 + (T - T / 2) = T by omega, lift_error hε (by positivity)] at h
  · refine hold k n ε hk hn hε hε1 T (le_trans ?_ hT)
    have h1 := log_le_of_few (n₀ := n₀) hk hn hε hε1 hA (by
      by_contra hcon
      push_neg at hcon
      exact hbig hcon)
    rw [← hS] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₀ * (k * Real.log (2 * k)) from mul_nonneg hC₀.le (by linarith only [hR1]))
    have h3 : 0 ≤ (A + 2 * C₂) * (k * Real.log (2 * k) * S) :=
      mul_nonneg (by linarith only [hA, hC₂]) (by linarith only [hRS])
    linarith only [h2, h3, hlead]

/-- **Coherent `k`-designs from random pairs of sites, with a coefficient of `n log n` that does not depend on `k`.** -/
theorem pairsStrongAddSharp : PairsStrongAddSharp := by
  intro q η hq hη
  obtain ⟨C, C₂, β, z, a, n₀, hC, hC₂, hgood⟩ := exists_good_pairCircuit hq hη
  obtain ⟨A, hA, hhalf⟩ := Circuit.Good.two_halves hq hC
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 2 * randomEdgePolyC q := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by
    rw [hC₀def]
    unfold randomEdgePolyC
    positivity
  have hl0 : 0 ≤ Real.log ((n₀ : ℝ) + 1) := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
  have hB : 0 ≤ C₀ * (2 + Real.log (n₀ + 1) + A) := mul_nonneg hC₀ (by linarith only [hl0, hA])
  refine ⟨A + 2 * C₂ + C₀ * (2 + Real.log (n₀ + 1) + A), by linarith only [hA, hC₂, hB], ?_⟩
  intro k n T ε hk hn hε hε1 hT
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hnl : 0 ≤ n * Real.log n := mul_nonneg hn0.le (Real.log_natCast_nonneg n)
  obtain ⟨S, hS⟩ : ∃ S, S = k + Real.log (1 / ε) := ⟨_, rfl⟩
  have hR1 : 1 ≤ k * Real.log (2 * k) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) (one_le_log_two_mul hk)
  have hRS : 1 ≤ k * Real.log (2 * k) * S := one_le_mul_of_one_le_of_one_le hR1 (by linarith only [hS, hk2, hlε])
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - rateU q := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith only [hρ, rateU_le hq]
  have hρ' : 1 - 2 / ((q : ℝ) ^ 2 + 1) = ρ := hρ.symm
  rw [← hS, hρ'] at hT
  have hlead : 0 ≤ (1 + η) * (3 / (2 * ρ) * (n * Real.log n)) :=
    mul_nonneg (by linarith only [hη]) (mul_nonneg (by positivity) hnl)
  by_cases hbig : n₀ ≤ n ∧ Real.exp (A * (k + Real.log (1 / ε))) ≤ n
  · have G := hgood n hn hbig.1
    obtain ⟨hpos, h1, h2⟩ := hhalf n _ _ _ _ _ _ _ G k ε hk hε hε1 hbig.2 T (by
      rw [← hS, ← hρ]
      have h3 : 0 ≤ (2 * C₂ + C₀ * (2 + Real.log (n₀ + 1) + A)) * n * (k * Real.log (2 * k) * S - 1) :=
        mul_nonneg (mul_nonneg (by linarith only [hC₂, hB]) hn0.le) (by linarith only [hRS])
      have h4 : 0 ≤ η * (n * Real.log n / (2 * ρ)) := by positivity
      have h5 : (1 + η) * (3 / (2 * ρ) * (n * Real.log n)) = 2 * ((1 + η) * (n * Real.log n / (2 * ρ))) +
          2 * (n * Real.log n / (4 * ρ)) + η * (n * Real.log n / (2 * ρ)) := by
        field_simp
        ring
      have h6 := mul_nonneg hB hn0.le
      linarith only [hT, h3, h4, h5, h6])
    have h := isCoherentDesign_pairs_of_law hq hn hpos h1 h2
    rwa [show T / 2 + (T - T / 2) = T by omega, lift_error hε (by positivity)] at h
  · refine randomEdgeAllToAllConstCasc q k hq hk n ε T hn hε hε1 (le_trans ?_ hT)
    have h1 := log_le_of_few (n₀ := n₀) hk hn hε hε1 hA (by
      by_contra hcon
      push_neg at hcon
      exact hbig hcon)
    rw [← hS] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₀ * (n * (k * Real.log (2 * k))) from
      mul_nonneg hC₀ (mul_nonneg hn0.le (by linarith only [hR1])))
    have h3 : 0 ≤ (A + 2 * C₂) * (n * (k * Real.log (2 * k) * S)) :=
      mul_nonneg (by linarith only [hA, hC₂]) (mul_nonneg hn0.le (by linarith only [hRS]))
    rw [← hC₀def]
    unfold rowA
    linarith only [h2, h3, hlead]

end StrongKDesign

end
