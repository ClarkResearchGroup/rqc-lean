import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.TwoCopies.ConflictCounts.WindowTools

/-!
# Proofs of the statements of `Designs/Model/TwoQueries/DesignStatement.lean`

`sameTypeWindows` (`Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge.lean`) is `theorem1Same` with the
relative-error bound of `BlockEquilibration.designCorollary`. `strongDesignBoundedDegree` goes through the core
criteria: `connectivityWindows` for two queries in the same direction, and `influenceUpper` for a mixed pair, where the
potential of Theorem W bounds the expected number of inactive sites (`WProof.ex_inactive_windows`).
`strongDesignUniversal` is `wallBlocks` with the wall function `f = 1`: a connected window meets at least one conflict
from every non-absorbed set
(`wallCost_pos`).
-/

namespace StrongDesign

/-- Strong 2-design for any architecture, from the block criterion. -/
theorem strongDesignUniversal : StrongDesignUniversal := by
  intro n q _ L R S ε hn hq hε hε1 hW hR Q₁ Q₂ α _ _ x
  have hf : AdmissibleF n fun _ => (1 : ℝ) := ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩
  have hsig : sigmaF n (fun _ => (1 : ℝ)) = ((n / 2 : ℕ) : ℝ) := by
    simp [sigmaF]
  refine FixedSchedule.advantage_le_of_windows hq hn S _ hf hε hε1
    (hasWindows_mono (fun B hB A hA => ?_) hW) (by rw [hsig]; exact hR) Q₁ Q₂ x
  exact_mod_cast wallCost_pos hB hA

/-- `sameTypeCount` windows are enough for `connectivityWindows`. -/
theorem same_windows_tail {n q R : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : sameTypeCount n q ε ≤ R) : ((n : ℝ) - 1) * (4 * q / ((q : ℝ) + 1) ^ 2) ^ R ≤ ε := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 < ((q : ℝ) + 1) ^ 2 / (4 * q) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hq']
  have hL := Real.log_pos hX
  have hs : Real.log n + Real.log (1 / ε) = Real.log ((n : ℝ) / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity), mul_one_div]
  have h0 : 0 ≤ Real.log ((n : ℝ) / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hn', hε1])
  unfold sameTypeCount at h
  rw [hs, div_mul_eq_mul_div, div_le_iff₀ hL] at h
  have hθ : 4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2 = Real.exp (-Real.log (((q : ℝ) + 1) ^ 2 / (4 * q))) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hpow : (4 * (q : ℝ) / ((q : ℝ) + 1) ^ 2) ^ R ≤ ε / n := by
    have e : ε / n = Real.exp (-Real.log ((n : ℝ) / ε)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hθ, ← Real.exp_nat_mul, e, Real.exp_le_exp]
    linarith only [h, h0]
  calc ((n : ℝ) - 1) * (4 * q / ((q : ℝ) + 1) ^ 2) ^ R ≤ n * (ε / n) :=
        mul_le_mul (by linarith only) hpow (by positivity) (by positivity)
    _ = ε := by field_simp

/-- Strong 2-design on graphs of bounded degree, through the core criteria and the potential of Theorem W. -/
theorem strongDesignBoundedDegree : StrongDesignBoundedDegree := by
  intro n q _ G _ Δ lam ε L R S hq hn hG hdeg hl hlt hlq hε hε1 hSadj hW hR hcnt Q₁ Q₂ α _ _ x
  by_cases hQ : Q₁.forward = Q₂.forward
  · exact (FixedSchedule.advantage_same_le_of_windows hq hn S
      (hasWindows_mono (fun _ => isWindow_of_coversG hG) hW) Q₁ Q₂ hQ x).trans
      (same_windows_tail hq hn hε hε1 hcnt)
  · have hl0 : 0 < lam := by linarith only [hl]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set Ω := omegaDeg lam Δ
    have hΩ : ∀ o, volW G lam o ≤ Ω := fun o => omegaDegree n G Δ lam o hG hdeg hlt hl
    have hΩ1 : 1 ≤ Ω := (one_le_volW G hl0 ⟨0, by omega⟩).trans (hΩ _)
    have hΩ0 : 0 < Ω := by linarith only [hΩ1]
    have hΔ := WProof.one_le_Δ hn hG hdeg
    have hρ0 : 0 < rhoW q lam Δ Ω := by
      have := cU_pos q lam hlq
      have := m0U_pos q lam hlq
      have : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      unfold rhoW
      positivity
    refine (FixedSchedule.advantage_mixed_le_inactive hq hn S Q₁ Q₂ hQ x).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ =>
      WProof.ex_inactive_windows S {y} hq hn hG hdeg hl hlq hΩ hSadj hW).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact tail_le hn0 hΩ0 hl0 G.diam hρ0 (WProof.rhoW_le_one hl hlq hΩ1 hΔ) hε R (by
      rwa [div_le_iff₀ hρ0, mul_comm (R : ℝ)] at hR)

end StrongDesign
