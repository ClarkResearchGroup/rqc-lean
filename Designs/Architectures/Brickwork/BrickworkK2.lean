import StrongKDesign.Bridge2
import Architectures.TwoDesign

/-!
# Strong `k`-designs from brickwork: the case `k = 2`

## Main results

* `StrongKDesign.brickworkDepth_k2`: brickwork on the `D`-dimensional grid of depth `156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` has
  `s_2 ≤ ε` and `m ≤ ε`, from `twoDesignBrickwork` (`Architectures/TwoDesign.lean`, whose depth is smaller) by
  `measErrLe_of_advantage` (`StrongDesign/ProofMeasurable.lean`), `sErrLe_two_of_measErrLe` and `mErrLe_of_measErrLe`
  (`StrongKDesign/Bridge2.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `D`-dimensional brickwork of depth `156 D³ L + 194 D log(L^(2D)/ε) + 1022 D` has `s_2 ≤ ε` and `m ≤ ε`. -/
theorem brickworkDepth_k2 (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ)
    (hD : 1 ≤ D) (hL : 2 ≤ L) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ : IsBrickOrder D σ)
    (hS : List.ofFn S = brickwork L D T σ)
    (hT : 156 * (D : ℝ) ^ 3 * L + 194 * D * Real.log ((L : ℝ) ^ (2 * D) / ε) + 1022 * D ≤ T) :
    SErrLe (lawAvg (q := q) S) 2 ε ∧ MErrLe (q := q) S ε := by
  have h : MeasErrLe (q := q) S ε := by
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hn : (2 : ℝ) ≤ (L : ℝ) ^ D := hL'.trans (le_self_pow₀ (by linarith) (by omega))
    have h1 : 2 * (L : ℝ) ^ D / ε ≤ (L : ℝ) ^ (2 * D) / ε := by
      have : (L : ℝ) ^ (2 * D) = (L : ℝ) ^ D * (L : ℝ) ^ D := by rw [two_mul, pow_add]
      rw [this]; gcongr
    have h2 : Real.log (2 * (L : ℝ) ^ D / ε) ≤ Real.log ((L : ℝ) ^ (2 * D) / ε) :=
      Real.log_le_log (by positivity) h1
    have h3 : 0 ≤ Real.log ((L : ℝ) ^ (2 * D) / ε) :=
      Real.log_nonneg (le_trans (by rw [le_div_iff₀ hε]; linarith) h1)
    have h4 : (D : ℝ) * Real.log (2 * (L : ℝ) ^ D / ε) ≤ D * Real.log ((L : ℝ) ^ (2 * D) / ε) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : 0 ≤ (D : ℝ) * Real.log ((L : ℝ) ^ (2 * D) / ε) := mul_nonneg (by linarith) h3
    have h6 : 0 ≤ (D : ℝ) ^ 3 * L := by positivity
    refine measErrLe_of_advantage ?_
    intros
    refine twoDesignBrickwork L D q T M σ S ε hD hL hq hε hε1 hσ hS ?_ _ _ _ _
    have h7 : 2 * (D : ℝ) * (67 * (D : ℝ) ^ 2 * L + 26 * Real.log (2 * (L : ℝ) ^ D / ε) + 1)
        = 134 * ((D : ℝ) ^ 3 * L) + 52 * (D * Real.log (2 * (L : ℝ) ^ D / ε)) + 2 * D := by ring
    rw [h7]; linarith
  exact ⟨sErrLe_two_of_measErrLe h, mErrLe_of_measErrLe h⟩

end StrongKDesign
