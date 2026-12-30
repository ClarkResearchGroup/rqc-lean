import Misc.Designs.Sharpenings.GridWeakAdditive.FaceOne
import Misc.Designs.Sharpenings.GridWeakAdditive.FaceUniform
import Misc.Designs.Sharpenings.GridWeakAdditive.FaceUpper
import Misc.Designs.Sharpenings.GridWeakAdditive.OpenRelLower
import Misc.Designs.Sharpenings.GridWeakAdditive.Proof
import Misc.Designs.Sharpenings.GridWeakAdditive.StripFold

/-!
# The sharp depth of brickwork on the open grid in `D ≥ 2` dimensions, two copies

* **`faceBound_sharp`**: `FaceBound` with `β = 2/(q² + 1)`. With one direction without a side this is `face_small_one`,
  with at least two it is `face_small_fold`.
* **`openAdditive_upper_sharp`**, **`openRelative_upper_sharp`**: the upper bounds with the decay rate of the infinite
  grid, which is at least `2/(q² + 1)`.
* **`gridWeakAdditiveSharp`**, **`gridWeakRelativeSharp`**: with the lower bounds.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive

open TorusWeak (Paired decayRate decayRate_lt_one isDecayRate_decayRate two_div_le_decayRate)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-- **The weight near sides falls at the rate `2/(q² + 1)`.** -/
theorem Side.faceBound_sharp (hq : 2 ≤ q) (hD : 2 ≤ D) : Side.FaceBound q D (2 / ((q : ℝ) ^ 2 + 1)) := by
  intro σ hσ J hJ hJD
  have hu : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  by_cases h : J.card + 1 = D
  · obtain ⟨C₂, h2⟩ := Side.face_small_one hq hσ hJ h
    have e : 2 * (D - J.card) = 2 := by omega
    rw [e]
    exact Side.exists_uniform hq hD hσ J (pow_pos hu 2) h2
  · obtain ⟨C₂, h2⟩ := Strip.face_small_fold hq hσ hJ (by omega)
    exact Side.exists_uniform hq hD hσ J (pow_pos hu _) h2

/-- A bound with a smaller rate is stronger. -/
theorem Side.FaceBound.mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (hF : Side.FaceBound q D β) :
    Side.FaceBound q D β' := by
  intro σ hσ J hJ hJD
  obtain ⟨C, hC, h1⟩ := hF σ hσ J hJ hJD
  refine ⟨C, hC, fun P A hA => (h1 P A hA).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact pow_le_pow_left₀ (pow_nonneg hβ _) (pow_le_pow_left₀ hβ h _) P

private theorem faceBound_of_decayRate (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (β : ℝ) (h : decayRate q σ < β) :
    Side.FaceBound q D β :=
  (Side.faceBound_sharp hq hD).mono (by positivity) ((two_div_le_decayRate hq hD hσ).trans h.le)

/-- **Weak additive error on the open grid**, with the decay rate of the infinite grid. -/
theorem openAdditive_upper_sharp (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ D) / (2 * Real.log (1 / decayRate q σ))) ≤ T →
      IsWeakDesign (circuitLaw q (brickwork L D T σ).get) 2 ε :=
  openAdditive_upper_of_face hq hD hσ le_rfl (decayRate_lt_one hq hD hσ) (faceBound_of_decayRate hq hD hσ) hη

/-- **Weak relative error on the open grid**, with the decay rate of the infinite grid. -/
theorem openRelative_upper_sharp (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) (ε : ℝ), L₀ ≤ L → 0 < ε → ε ≤ 1 → Real.log (1 / ε) ≤ δ * Real.log L →
      (1 + η) * (Real.log ((L : ℝ) ^ D) / Real.log (1 / decayRate q σ)) ≤ T →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε :=
  openRelative_upper_of_face hq hD hσ le_rfl (decayRate_lt_one hq hD hσ) (faceBound_of_decayRate hq hD hσ) hη

/-- **The sharp depth of weak additive-error 2-designs on the open grid.** -/
theorem gridWeakAdditiveSharp : StrongKDesign.GridWeakAdditiveSharp := by
  intro q D σ hq hD hσ hpair
  have h : Paired D σ := ⟨hσ, hpair⟩
  exact ⟨decayRate q σ, isDecayRate_decayRate hq hD h, two_div_le_decayRate hq hD h, decayRate_lt_one hq hD h,
    fun _ hη => openAdditive_upper_sharp hq hD h hη, fun _ _ hη hε => openAdditive_lower hq hD h hη hε⟩

/-- **The sharp depth of weak relative-error 2-designs on the open grid.** -/
theorem gridWeakRelativeSharp : StrongKDesign.GridWeakRelativeSharp := by
  intro q D σ hq hD hσ hpair
  have h : Paired D σ := ⟨hσ, hpair⟩
  refine ⟨decayRate q σ, isDecayRate_decayRate hq hD h, two_div_le_decayRate hq hD h, decayRate_lt_one hq hD h,
    fun _ hη => openRelative_upper_sharp hq hD h hη, fun η hη => ?_⟩
  obtain ⟨L₀, h1⟩ := openRelative_lower hq hD h hη
  exact ⟨L₀, fun L T k ε hL hk hε hε1 hlog hdes => h1 L T ε hL hε hε1 hlog (hdes.of_le hk)⟩

end StrongDesign.GridAdditive

end
