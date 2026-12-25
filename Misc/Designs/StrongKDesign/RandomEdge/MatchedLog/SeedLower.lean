import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountUpper
import Designs.CutBounds.LightCone
import Designs.Model.RandomEdgeErrors
import Designs.CutBounds.OneCut
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountDefs
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessWeight

/-!
# Random edges: the bounded-degree seed, amplification, and lower bounds on the 2-design count: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/BoundedDegree.lean` that the main line does not use.

## Main declarations

* `mc_amplify`
-/

noncomputable section

namespace StrongKDesign

open StrongDesign MeasureTheory

variable {n q k E : ℕ} {Δ θ : ℝ}

/-! ## Amplification -/

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Amplification: from error `θ₁ ≤ 1/4` at `T₁` gates to error `θ ≤ θ₁` at `3 T₁ log (1/θ)/log (1/θ₁)` gates. -/
theorem mc_amplify {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ₁ : ℝ} (hθ1 : 0 < θ₁)
    (hθ14 : θ₁ ≤ 1 / 4) (hθ : 0 < θ) (hle : θ ≤ θ₁) {T₁ : ℕ} (h : AFwdLe (iidLawW n q w T₁) k θ₁) :
    ∃ T : ℕ, (T : ℝ) ≤ 3 * (Real.log (1 / θ) / Real.log (1 / θ₁)) * T₁ ∧ AFwdLe (iidLawW n q w T) k θ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / θ₁) with hℓ
  set L := Real.log (1 / θ) with hL
  have h4 : 2 * Real.log 2 ≤ ℓ := by
    have : Real.log (2 ^ 2) ≤ ℓ := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hθ1]; linarith)
    rwa [Real.log_pow] at this
  have hLℓ : ℓ ≤ L := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hθ hle)
  have hℓ0 : 0 < ℓ := by linarith
  have hr : 1 ≤ L / ℓ := by rwa [le_div_iff₀ hℓ0, one_mul]
  have hj1 : 2 * (L / ℓ) ≤ (⌈2 * (L / ℓ)⌉₊ : ℝ) := Nat.le_ceil _
  have hj2 : (⌈2 * (L / ℓ)⌉₊ : ℝ) ≤ 3 * (L / ℓ) := (mc_ceil_le le_rfl (by linarith)).trans (by linarith)
  set j := ⌈2 * (L / ℓ)⌉₊ with hj
  have hj0 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  refine ⟨j * T₁, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right hj2 (Nat.cast_nonneg _)
  · have hit := aFwdLe_iidLawW_iterate hw0 hw1 h hj0 le_rfl
    refine fun p p' hp => parErrLe_mono (hit p p' hp) ?_
    have hpos : 0 < (2 * θ₁) ^ j / 2 := by positivity
    rw [← Real.log_le_log_iff hpos hθ, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_mul (by norm_num) hθ1.ne']
    have e1 : Real.log θ₁ = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
    have e2 : Real.log θ = -L := by rw [hL, one_div, Real.log_inv, neg_neg]
    rw [e1, e2]
    have h5 : L ≤ j * (ℓ - Real.log 2) := by
      calc L = 2 * (L / ℓ) * (ℓ / 2) := by field_simp
        _ ≤ j * (ℓ - Real.log 2) := mul_le_mul hj1 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith

end Graph

end StrongKDesign

end
