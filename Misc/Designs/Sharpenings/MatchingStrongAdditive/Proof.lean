import Designs.Strong.Additive.HigherMoments.Matchings.Design
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Harmonic
import Misc.Designs.Sharpenings.MatchingStrongAdditive.OneSided
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Reassemble
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Statement

/-!
# Strong `k`-designs from random perfect matchings, fixed `k`: the leading term in `n`

## Main results

* `exists_aFwdLe`: `(1 + η) (1/log (2 - u) + 1/(2 log (1/u))) log n` layers, `u = 2/(q² + 1)`, have a small parallel error in
  all sectors with at most `k` copies;
* **`matchingStrongAddSharp : MatchingStrongAddSharp`**: two such halves, by the two-block lift
  (`isCoherentDesign_matching_of_aFwdLe`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign MatchAdd

namespace MatchAdd

theorem leadCoef_pos {q : ℕ} (hq : 2 ≤ q) : 0 < leadCoef q := by
  have h1 := log_two_sub_pos hq
  have h2 := log_half_pos hq
  exact add_pos (one_div_pos.2 h1) (one_div_pos.2 (mul_pos two_pos h2))

/-- The error of the two-block lift for the error `ε²/(8 c²)` of the two halves. -/
theorem lift_error {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    c * (√(2 * (ε ^ 2 / (8 * c ^ 2))) + √(2 * (ε ^ 2 / (8 * c ^ 2)))) = ε := by
  have h1 : 2 * (ε ^ 2 / (8 * c ^ 2)) = (ε / (2 * c)) ^ 2 := by ring
  have h2 : ε / (2 * c) + ε / (2 * c) = ε / c := by ring
  rw [h1, Real.sqrt_sq (by positivity), h2]
  field_simp

/-- **All harmonic sectors** with at most `k` copies. -/
theorem exists_traceNorm_sector {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) : ∃ n₀ : ℕ,
    ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (leadCoef q * Real.log n) ≤ T → ∀ a b : ℕ, a + b ≤ k →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q a b α), ρ ∈ Rqc.stateSet (PReg n q a b × α) →
        harmProj n q a b α * ρ = ρ → ApproxDesign.traceNorm (matchOut a b α n T ρ - haarCE a b α ρ) ≤ τ := by
  have hle : ∀ n : ℕ, (1 + η) * (1 / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) ≤
      (1 + η) * (leadCoef q * Real.log n) := fun n => by
    have h1 : 0 ≤ 1 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := (one_div_pos.2 (log_two_sub_pos hq)).le
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg n)) (by linarith only [hη])
    unfold leadCoef
    linarith only [h1]
  have h : ∀ a b : ℕ, ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (leadCoef q * Real.log n) ≤ T →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : SecOp n q a b α), ρ ∈ Rqc.stateSet (PReg n q a b × α) →
        harmProj n q a b α * ρ = ρ → ApproxDesign.traceNorm (matchOut a b α n T ρ - haarCE a b α ρ) ≤ τ := by
    intro a b
    rcases a with _ | a
    · obtain ⟨n₀, h0⟩ := exists_traceNorm_oneSided hq b hη hτ
      exact ⟨n₀, fun n T hn he hT α _ _ ρ hρ _ => (h0 n T hn he ((hle n).trans hT) α).2 ρ hρ⟩
    rcases b with _ | b
    · obtain ⟨n₀, h0⟩ := exists_traceNorm_oneSided hq (a + 1) hη hτ
      exact ⟨n₀, fun n T hn he hT α _ _ ρ hρ _ => (h0 n T hn he ((hle n).trans hT) α).1 ρ hρ⟩
    · exact exists_traceNorm_harmonic hq a b hη hτ
  choose N hN using h
  refine ⟨(Finset.range (k + 1) ×ˢ Finset.range (k + 1)).sup fun x => N x.1 x.2, fun n T hn he hT a b hab => ?_⟩
  refine hN a b n T (le_trans ?_ hn) he hT
  exact Finset.le_sup (f := fun x : ℕ × ℕ => N x.1 x.2) (b := (a, b))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)

/-- **One half of the circuit**: a small parallel error in all sectors with at most `k` copies. -/
theorem exists_aFwdLe {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) : ∃ n₀ : ℕ,
    ∀ n T : ℕ, n₀ ≤ n → Even n → (1 + η) * (leadCoef q * Real.log n) ≤ T → AFwdLe (matchLaw n q T) k θ := by
  have hL := leadCoef_pos hq
  obtain ⟨n₁, h1⟩ := exists_traceNorm_sector hq k (half_pos hη) (show 0 < θ ^ 2 / 4 by positivity)
  obtain ⟨n₂, hn₂, h2⟩ := exists_le_mul_log (c := η / 2 * leadCoef q) (by positivity) (mmN2 k θ : ℝ)
  refine ⟨max n₁ n₂, fun n T hn he hT => ?_⟩
  intro p p' hpk
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans hn
  have hM := h2 n hn2
  have h0 : 0 ≤ leadCoef q * Real.log n := mul_nonneg hL.le (Real.log_natCast_nonneg n)
  have hTM : (mmN2 k θ : ℝ) + (1 + η / 2) * (leadCoef q * Real.log n) ≤ T := by
    have e : (1 + η) * (leadCoef q * Real.log n) =
        η / 2 * leadCoef q * Real.log n + (1 + η / 2) * (leadCoef q * Real.log n) := by ring
    linarith only [hM, hT, e]
  have hle : mmN2 k θ ≤ T := by
    have h3 : 0 ≤ (1 + η / 2) * (leadCoef q * Real.log n) := mul_nonneg (by linarith only [hη]) h0
    exact_mod_cast (show (mmN2 k θ : ℝ) ≤ T by linarith only [hTM, h3])
  obtain ⟨A, rfl⟩ : ∃ A, T = A + mmN2 k θ := ⟨T - mmN2 k θ, by omega⟩
  have hA : (1 + η / 2) * (leadCoef q * Real.log n) ≤ A := by
    push_cast at hTM
    linarith only [hTM]
  refine parErrLe_matchLaw_of_traceNorm hq (hn₂.trans hn2) hθ hpk (mmN2_contr hk hθ le_rfl) fun j a b ha hb => ?_
  exact h1 n A hn1 he hA a b (by omega)

end MatchAdd

/-- **Coherent `k`-designs from random perfect matchings, with the leading term in `n`.** -/
theorem matchingStrongAddSharp : MatchingStrongAddSharp := by
  intro q k η ε hq hk hη hε
  have hL := leadCoef_pos hq
  have h2k : (0 : ℝ) < 2 * k + 1 := by positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = ε ^ 2 / (8 * (2 * k + 1) ^ 2) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨n₁, h1⟩ := exists_aFwdLe hq (show 1 ≤ k by omega) (half_pos hη) hθ
  obtain ⟨n₂, hn₂, h2⟩ := exists_le_mul_log (c := η / 2 * leadCoef q) (by positivity) 1
  refine ⟨max n₁ n₂, fun n T hn he hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans hn
  have hM := h2 n hn2
  have h0 : 0 ≤ leadCoef q * Real.log n := mul_nonneg hL.le (Real.log_natCast_nonneg n)
  have hcoef : 2 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / Real.log (((q : ℝ) ^ 2 + 1) / 2) = 2 * leadCoef q := by
    have h3 : ∀ x y : ℝ, 2 / x + 1 / y = 2 * (1 / x + 1 / (2 * y)) := fun x y => by ring
    exact h3 _ _
  rw [hcoef] at hT
  -- both halves have enough layers
  have hdiv : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
  have hhalf : (1 + η / 2) * (leadCoef q * Real.log n) ≤ ((T / 2 : ℕ) : ℝ) := by
    have e : (1 + η) * (2 * leadCoef q * Real.log n) =
        2 * (η / 2 * leadCoef q * Real.log n) + 2 * ((1 + η / 2) * (leadCoef q * Real.log n)) := by ring
    linarith only [hdiv, hT, hM, e]
  have hhalf' : (1 + η / 2) * (leadCoef q * Real.log n) ≤ ((T - T / 2 : ℕ) : ℝ) :=
    hhalf.trans (by exact_mod_cast (by omega : T / 2 ≤ T - T / 2))
  have hpos : 0 < T / 2 := by
    have h3 : 1 ≤ (1 + η / 2) * (leadCoef q * Real.log n) := by
      have e : (1 + η / 2) * (leadCoef q * Real.log n) =
          leadCoef q * Real.log n + η / 2 * leadCoef q * Real.log n := by ring
      linarith only [hM, h0, e]
    exact_mod_cast (show (0 : ℝ) < ((T / 2 : ℕ) : ℝ) by linarith only [h3, hhalf])
  have h := isCoherentDesign_matching_of_aFwdLe (hn₂.trans hn2) hpos (h1 n (T / 2) hn1 he hhalf)
    (h1 n (T - T / 2) hn1 he hhalf')
  have hsum : T / 2 + (T - T / 2) = T := by omega
  have herr : (2 * (k : ℝ) + 1) * (√(2 * θ) + √(2 * θ)) = ε := by
    rw [hθdef]
    exact lift_error hε h2k
  rwa [hsum, herr] at h

end StrongKDesign

end
