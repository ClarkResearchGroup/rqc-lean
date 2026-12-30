import RqcLean.Haar.Weingarten.RotationMoments

/-!
# Growth of the Casimir operator of a region under a random rotation

Let a unitary group act on the register `α × (δ₁ × δ₂)`. The region `α × δ₁` does not contain the factor `δ₂`. A
random rotation `h` of `δ₁ × δ₂` raises the normalised Casimir operator of this region almost to the value `w` that it
has for the whole register, up to a power of the size of the rotation. In `GateAverage.lean` the rotation is Haar
random and the constant depends on the dimensions. Here the dimensions enter only in the condition that `w` is large.

## Main result

* **`exists_integral_rotation_le`**: if the moments of the law of `h` are at most `m |δ₂|^(1/4)` and `x` is an
  eigenvector of the normalised Casimir operator of the register with eigenvalue `w ≥ (|δ₁ × δ₂| m)^C₀`, then the mean
  of `⟨x, h† (1 + V)^(-1/1024) h x⟩` is at most `(C m⁸ / w)^(1/1024) ‖x‖²`, where `V` belongs to the region `α × δ₁`.

**Proof idea.** `h† V h` is a quadratic form with bounded coefficients in operators with small commutators. These have
a common approximate eigenvector that almost maximises the mean of the negative power
(`exists_near_joint_eigenvector_split`), and there the mean is a scalar moment, `RotationMoments`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc.Weingarten

theorem exists_integral_rotation_le : ∃ C C₀ : ℝ, 1 ≤ C ∧ 16 ≤ C₀ ∧ ∀ {α δ₁ δ₂ H : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (δ₁ × δ₂)) H)
    {ν : Measure (UGι (δ₁ × δ₂))} [IsProbabilityMeasure ν] {m w : ℝ} {x : H},
    2 ≤ Fintype.card δ₁ → 2 ≤ Fintype.card δ₂ → 1 ≤ m →
    RotationMoments δ₁ δ₂ ν (m * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) →
    ((Fintype.card (δ₁ × δ₂) : ℝ) * m) ^ C₀ ≤ w →
    ((((Fintype.card (α × (δ₁ × δ₂)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) x = (w : ℂ) • x →
    ∫ h, (⟪x, (star (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H) *
        shiftRpow 1 (P.V (Equiv.prodAssoc α δ₁ δ₂).symm) (-(1 / 1024)) *
        (P.R (embSndU (Equiv.refl (α × (δ₁ × δ₂))) h) : H →L[ℂ] H)) x⟫_ℂ).re ∂ν ≤
      (C * m ^ 8 / w) ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
  sorry

end Rqc.Weingarten

end
