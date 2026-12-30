import Designs.ApproxDesign.Equivalence
import Misc.Designs.Sharpenings.HubCircuit.ActiveLineDecay
import Misc.Designs.Sharpenings.HubCircuit.Assembly
import Misc.Designs.Sharpenings.HubCircuit.LabelMiddle
import Misc.Designs.Sharpenings.HubCircuitSmall.Circuit
import Misc.Designs.Sharpenings.HubCircuitSmall.Numbers
import Misc.Designs.Sharpenings.HubCircuitSmall.RandomLaw

/-!
# The hub circuit with `n / log n` hub sites is a strong 2-design with the smallest number of gates

## Main results

* **`hubCircuitDesign`**: the statement `HubCircuitDesign`.
* `strongDesignFewGates_of_hubCircuit`: the statement `StrongDesignFewGates`, which only asserts that some circuit exists.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit (activeChain labelChain midTheorem lineDecay activeScrambler labelScrambler activeChain_rho_sq
  labelChain_rho_sq hubErr)
open HubCircuit.Assembly (logRate kap_le_half rho_lt_kap const_mul_le_cast hubErr_le midMixes_mono)
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **The hub circuit.** -/
theorem hubCircuitDesign : HubCircuitDesign := by
  intro q η ε₀ hq hη hη1 hε₀
  have hq0 : NeZero q := ⟨by omega⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = ε₀ / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by linarith only [hεd, hε₀]
  have hεε : ε ≤ ε₀ := by linarith only [hεd, hε₀]
  -- the constants
  have hκ := kap_le_half hq hη hη1
  obtain ⟨Λ₁, y₁, hΛ₁, hy₁, H₁⟩ :=
    midTheorem _ (lineDecay (activeChain q hq)) (HubCircuit.Assembly.kap q η) (rho_lt_kap hq hη (activeChain_rho_sq hq)) hκ
  obtain ⟨Λ₂, y₂, hΛ₂, hy₂, H₂⟩ :=
    midTheorem _ (lineDecay (labelChain q hq)) (HubCircuit.Assembly.kap q η) (rho_lt_kap hq hη (labelChain_rho_sq hq)) hκ
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = min y₁ y₂ := ⟨_, rfl⟩
  have hy : 0 < y := by
    rw [hyd]
    exact lt_min hy₁ hy₂
  have hyl : y ≤ y₁ := by
    rw [hyd]
    exact min_le_left _ _
  have hyr : y ≤ y₂ := by
    rw [hyd]
    exact min_le_right _ _
  obtain ⟨z₁, hzd⟩ : ∃ z₁ : ℝ, z₁ = min (ε / 32) (y / 4) := ⟨_, rfl⟩
  have hz₁ : 0 < z₁ := by
    rw [hzd]
    exact lt_min (by linarith only [hε]) (by linarith only [hy])
  have hzε : z₁ ≤ ε / 32 := by
    rw [hzd]
    exact min_le_left _ _
  have hzy : z₁ ≤ y / 4 := by
    rw [hzd]
    exact min_le_right _ _
  have hz₂ : 0 < ε / 32 := by linarith only [hε]
  obtain ⟨c₁, _, hc₁⟩ := activeScrambler q hq z₁ hz₁
  obtain ⟨c₂, _, hc₂⟩ := labelScrambler q hq z₁ hz₁
  obtain ⟨c₃, hc₃⟩ := exists_matchings q hq hz₂ hε
  obtain ⟨c₄, hc₄⟩ := exists_nat_ge (max c₁ c₂)
  obtain ⟨c, hcd⟩ : ∃ c : ℕ, c = max 1 (max c₃ c₄) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hcd]
    exact le_max_left _ _
  have hc3 : c₃ ≤ c := by
    rw [hcd]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hc4 : (c₄ : ℝ) ≤ c := by
    rw [hcd]
    exact Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right _ _))
  have hC₁ : c₁ ≤ c := ((le_max_left c₁ c₂).trans hc₄).trans hc4
  have hC₂ : c₂ ≤ c := ((le_max_right c₁ c₂).trans hc₄).trans hc4
  have ht0 : 0 < min (ε / 28) (y / 16) := lt_min (by linarith only [hε]) (by linarith only [hy])
  have hδ0 : 0 < ε / 8 := by linarith only [hε]
  have hΛ0 : 0 < max Λ₁ Λ₂ := hΛ₁.trans_le (le_max_left _ _)
  obtain ⟨D₀, hD₀⟩ := exists_small_params hq hη hη1 c hΛ0 hδ0 ht0
  refine ⟨c, D₀, hc1, fun D hD => ?_⟩
  obtain ⟨hT, hh, hroom, hmid, htail, hgate⟩ := hD₀ D hD
  have hD1 : 1 ≤ D := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, midLayers q η D + m + 3 * hubBits D = D :=
    ⟨D - midLayers q η D - 3 * hubBits D, by omega⟩
  -- the sizes
  have ha : 2 ^ (2 * hubBits D) ≤ 2 ^ (3 * hubBits D) := Nat.pow_le_pow_right two_pos (by omega)
  have hN : 2 ^ (3 * hubBits D) - 2 ^ (2 * hubBits D) + 2 ^ (2 * hubBits D) = 2 ^ (3 * hubBits D) := Nat.sub_add_cancel ha
  have hN' : 2 ^ (3 * hubBits D) - 2 ^ (2 * hubBits D) ≤ 2 ^ (3 * hubBits D) := Nat.sub_le _ _
  have hd₁ : 1 ≤ 3 * hubBits D := by omega
  have hd₂ : 1 ≤ D - hubBits D := by omega
  -- the errors
  have ht₁ := (htail m hm).trans (min_le_left _ _)
  have ht₂ := (htail m hm).trans (min_le_right _ _)
  have ht₃ : (1 / 2 : ℝ) ^ 2 ^ (2 * hubBits D) ≤
      (2 : ℝ) ^ (midLayers q η D + m) * (1 / 2) ^ 2 ^ (2 * hubBits D) :=
    le_mul_of_one_le_left (pow_nonneg (by norm_num) _) (one_le_pow₀ one_le_two)
  have ht₄ := ht₃.trans ht₂
  have hz : 2 * (z₁ + 4 * (1 / 2) ^ 2 ^ (2 * hubBits D)) ≤ y := by linarith only [hzy, ht₄]
  -- most matchings are good
  obtain ⟨B, hB, hgood⟩ := hc₃ (D - hubBits D) (c * D) hd₂ (Nat.mul_le_mul hc3 (Nat.sub_le _ _))
  have hdes : ∀ σ : Matchings c D, σ ∉ B → IsStrongDesign (circuitLaw q (hubCircuit q η c D σ).get) 2 ε := by
    intro σ hσ
    exact good_circuit hq hm hT hN rfl σ
      (hc₁ (3 * hubBits D) (c * (3 * hubBits D)) hd₁ (const_mul_le_cast hC₁ _)).1
      (hc₂ (3 * hubBits D) (c * (3 * hubBits D)) hd₁ (const_mul_le_cast hC₂ _)).1
      (hgood σ hσ) hz
      (fun ds M hds hM => midMixes_mono (H₁ _ m _ _ ds M hds hM) hyl
        (hmid m _ Λ₁ hm hN' hΛ₁.le (le_max_left _ _)))
      (fun ds M hds hM => midMixes_mono (H₂ _ m _ _ ds M hds hM) hyr
        (hmid m _ Λ₂ hm hN' hΛ₂.le (le_max_right _ _)))
      (hubErr_le hzε ht₁)
  have hcard : (0 : ℝ) < Fintype.card (Matchings c D) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨hub_card hD1, fun σ => ?_, ⟨B, ?_, fun σ hσ => (hdes σ hσ).mono hεε⟩, ?_⟩
  · -- the number of gates
    have h1 : ((2 * (hubCircuit q η c D σ).length : ℕ) : ℝ) ≤
        2 * ((1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q))) :=
      le_trans (Nat.cast_le.2 (two_mul_length_hubGates_le D (hubBits D) (midLayers q η D) (c * (3 * hubBits D)) σ)) hgate
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    exact le_of_mul_le_mul_left h1 two_pos
  · exact hB.trans (mul_le_mul_of_nonneg_right hεε hcard.le)
  · -- the random matchings
    have hsum : ∑ σ ∈ B, (Fintype.card (Matchings c D) : ℝ)⁻¹ ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hcard]
      exact hB
    have h2 := isStrongDesign_scheduleLaw_of_most (q := q) (hubSchedule q η c D) B hε.le hsum hdes
    exact h2.mono (by linarith only [hεd])

/-- The hub circuit proves `StrongDesignFewGates`. -/
theorem strongDesignFewGates_of_hubCircuit (H : HubCircuitDesign) : StrongDesignFewGates := by
  intro q η ε hq hη hε
  have hη0 : 0 < min η 1 := lt_min hη one_pos
  have hε0 : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  obtain ⟨c, D₀, _, h⟩ := H q (min η 1) (min ε (1 / 2)) hq hη0 (min_le_right _ _) hε0
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨_, hlen, ⟨B, hB, hdes⟩, _⟩ := h D hD
  have hcard : (0 : ℝ) < Fintype.card (Matchings c D) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ B := by
    by_contra hno
    push Not at hno
    have h1 : B = Finset.univ := Finset.eq_univ_iff_forall.2 hno
    rw [h1, Finset.card_univ] at hB
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 2)) hcard.le
    linarith only [hB, h2, hcard]
  refine ⟨(hubCircuit q (min η 1) c D σ).length, (hubCircuit q (min η 1) c D σ).get, (hlen σ).trans ?_,
    (hdes σ hσ).mono (min_le_left _ _)⟩
  refine mul_le_mul_of_nonneg_right (by linarith only [min_le_left η 1]) ?_
  exact div_nonneg (mul_nonneg (pow_nonneg two_pos.le D) (Real.log_nonneg (one_le_pow₀ one_le_two)))
    (mul_nonneg (by norm_num) (HubCircuit.Assembly.logRate_pos hq).le)

end HubCircuitSmall

end StrongDesign

end
