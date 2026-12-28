import Misc.Designs.Sharpenings.HubCircuit.AssemblyCircuit
import Misc.Designs.Sharpenings.HubCircuit.AssemblyNumbers

/-!
# A strong 2-design with few gates: the proof from its parts

Proof plan: `Misc/Designs/Sharpenings/HubCircuit/BLUEPRINT.md`, Section 6. The hypotheses are the interface statements of
`Defs.lean`, for both chains.

## Main result

* `strongDesignFewGates_of`: `StrongDesignFewGates` follows from `MidTheorem`, the scramblers, the reductions and the hub
  theorems.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Assembly

/-- The number of repetitions `C d` suffices for a scrambler with constant `c ≤ C`. -/
theorem const_mul_le_cast {c : ℝ} {C : ℕ} (h : c ≤ C) (d : ℕ) : c * (d : ℝ) ≤ ((C * d : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d)

/-- The total error. -/
theorem hubErr_le {T m a : ℕ} {z₁ ε : ℝ} (hz : z₁ ≤ ε / 32) (ht : (2 : ℝ) ^ (T + m) * (1 / 2) ^ a ≤ ε / 28) :
    hubErr T m a z₁ (ε / 32) (ε / 8) ≤ ε := by
  have h : ∀ X : ℝ, X ≤ ε / 28 → 2 * (2 * z₁ + 2 * (ε / 32) + ε / 8 + 7 * X) ≤ ε :=
    fun X hX => by linarith only [hz, hX]
  unfold hubErr
  rw [mul_assoc (7 : ℝ)]
  exact h _ ht

end Assembly

open Assembly

/-- **Few gates, from the parts of the proof.** -/
theorem strongDesignFewGates_of
    (hm₁ : ∀ q (hq : 2 ≤ q), MidTheorem (activeChain q hq)) (hm₂ : ∀ q (hq : 2 ≤ q), MidTheorem (labelChain q hq))
    (hs₁ : ∀ q (hq : 2 ≤ q), ActiveScrambler q hq) (hs₂ : ∀ q (hq : 2 ≤ q), LabelScrambler q hq)
    (hr₁ : ∀ q (hq : 2 ≤ q), ActiveReduction q hq) (hr₂ : ∀ q (hq : 2 ≤ q), LabelReduction q hq)
    (hh₁ : ∀ q (hq : 2 ≤ q), ActiveHub q hq) (hh₂ : ∀ q (hq : 2 ≤ q), LabelHub q hq) : StrongDesignFewGates := by
  intro q η ε hq hη hε
  have hq0 : NeZero q := ⟨by omega⟩
  -- the constants
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, η₀ = min η 1 := ⟨_, rfl⟩
  have hη0 : 0 < η₀ := by
    rw [hη₀]
    exact lt_min hη one_pos
  have hη1 : η₀ ≤ 1 := by
    rw [hη₀]
    exact min_le_right _ _
  have hηη : η₀ ≤ η := by
    rw [hη₀]
    exact min_le_left _ _
  have hκ := kap_le_half hq hη0 hη1
  obtain ⟨Λ₁, y₁, hΛ₁, hy₁, H₁⟩ := hm₁ q hq (Assembly.kap q η₀) (rho_lt_kap hq hη0 (activeChain_rho_sq hq)) hκ
  obtain ⟨Λ₂, y₂, hΛ₂, hy₂, H₂⟩ := hm₂ q hq (Assembly.kap q η₀) (rho_lt_kap hq hη0 (labelChain_rho_sq hq)) hκ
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
  obtain ⟨c₁, _, hc₁⟩ := hs₁ q hq z₁ hz₁
  obtain ⟨c₂, _, hc₂⟩ := hs₁ q hq (ε / 32) hz₂
  obtain ⟨c₃, _, hc₃⟩ := hs₂ q hq z₁ hz₁
  obtain ⟨c₄, _, hc₄⟩ := hs₂ q hq (ε / 32) hz₂
  obtain ⟨C, hC⟩ := exists_nat_ge (max (max c₁ c₂) (max c₃ c₄))
  have hC₁ : c₁ ≤ C := ((le_max_left c₁ c₂).trans (le_max_left _ _)).trans hC
  have hC₂ : c₂ ≤ C := ((le_max_right c₁ c₂).trans (le_max_left _ _)).trans hC
  have hC₃ : c₃ ≤ C := ((le_max_left c₃ c₄).trans (le_max_right _ _)).trans hC
  have hC₄ : c₄ ≤ C := ((le_max_right c₃ c₄).trans (le_max_right _ _)).trans hC
  have ht0 : 0 < min (ε / 28) (y / 16) := lt_min (by linarith only [hε]) (by linarith only [hy])
  have hδ0 : 0 < ε / 8 := by linarith only [hε]
  have hΛ0 : 0 < max Λ₁ Λ₂ := hΛ₁.trans_le (le_max_left _ _)
  obtain ⟨D₀, hD₀⟩ := exists_params hq hη0 hη1 C hΛ0 hδ0 ht0
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨T, m, ℓ, hT, hℓ, hsum, hmid, htail, hgate⟩ := hD₀ D hD
  -- the sizes
  have ha : 2 ^ ℓ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right two_pos (by omega)
  have hcell : 2 ^ (2 * ℓ) - 2 ^ ℓ + 2 ^ ℓ = 2 ^ (2 * ℓ) := Nat.sub_add_cancel ha
  have hN : 2 ^ (2 * ℓ) - 2 ^ ℓ ≤ 2 ^ (2 * ℓ) := Nat.sub_le _ _
  have hhub : 2 ^ (T + m) * 2 ^ ℓ = 2 ^ (T + m + ℓ) := (pow_add 2 (T + m) ℓ).symm
  have hd₁ : 1 ≤ 2 * ℓ := by omega
  have hd₂ : 1 ≤ T + m + ℓ := by omega
  -- the errors
  have ht₁ := htail.trans (min_le_left _ _)
  have ht₂ := htail.trans (min_le_right _ _)
  have ht₃ : (1 / 2 : ℝ) ^ 2 ^ ℓ ≤ (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ ℓ :=
    le_mul_of_one_le_left (pow_nonneg (by norm_num) _) (one_le_pow₀ one_le_two)
  have hz : 2 * (z₁ + 4 * (1 / 2) ^ 2 ^ ℓ) ≤ y := by linarith only [hzy, ht₂, ht₃]
  obtain ⟨S, hlen, hdes⟩ := exists_schedule hq (hr₁ q hq) (hr₂ q hq) (hh₁ q hq) (hh₂ q hq) (δ := ε / 8) hT
    (Nat.one_le_two_pow (n := ℓ)) hcell hhub hsum
    (hc₁ (2 * ℓ) (C * (2 * ℓ)) hd₁ (const_mul_le_cast hC₁ _)).1
    (hc₂ (T + m + ℓ) (C * (T + m + ℓ)) hd₂ (const_mul_le_cast hC₂ _)).1
    (hc₂ (T + m + ℓ) (C * (T + m + ℓ)) hd₂ (const_mul_le_cast hC₂ _)).2
    (hc₃ (2 * ℓ) (C * (2 * ℓ)) hd₁ (const_mul_le_cast hC₃ _)).1
    (hc₄ (T + m + ℓ) (C * (T + m + ℓ)) hd₂ (const_mul_le_cast hC₄ _)).1
    (hc₄ (T + m + ℓ) (C * (T + m + ℓ)) hd₂ (const_mul_le_cast hC₄ _)).2
    hz
    (fun ds M hds hM => midMixes_mono (H₁ T m _ _ ds M hds hM) hyl
      (hmid _ Λ₁ hN hΛ₁.le (le_max_left _ _)))
    (fun ds M hds hM => midMixes_mono (H₂ T m _ _ ds M hds hM) hyr
      (hmid _ Λ₂ hN hΛ₂.le (le_max_right _ _)))
    (hubErr_le hzε ht₁)
  refine ⟨S.length, S.get, ?_, hdes⟩
  -- the number of gates
  change (S.length : ℝ) ≤ (1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q))
  have hX : 0 ≤ (2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q) :=
    div_nonneg (mul_nonneg (pow_nonneg two_pos.le D) (Real.log_nonneg (one_le_pow₀ one_le_two)))
      (mul_nonneg (by norm_num) (logRate_pos hq).le)
  have h1 : ((2 * S.length : ℕ) : ℝ) ≤
      2 * ((1 + η₀) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q))) :=
    le_trans (Nat.cast_le.2 hlen) hgate
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : 1 + η₀ ≤ 1 + η := by linarith only [hηη]
  exact (le_of_mul_le_mul_left h1 two_pos).trans (mul_le_mul_of_nonneg_right h2 hX)

end HubCircuit

end StrongDesign

end
