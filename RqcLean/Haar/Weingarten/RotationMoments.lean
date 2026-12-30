import RqcLean.Haar.Weingarten.GateAverage

/-!
# Negative moments for two sites of different dimensions, and small rotations

For a unitary `g` on `δ₁ × δ₂` and a traceless Hermitian `ω` with `tr ω² = 1`, `siteXi (siteEmb δ₂ ∘ e) ω g` is the
squared norm of the part of `g† ω g` that acts on the first factor only. `SiteMomentBound.lean` bounds a negative
moment of this function for a Haar random `g` if the two dimensions are equal. Here the dimensions are arbitrary, and
`g` may also be close to the identity.

## Main definitions and results

* `IsSmallRotation θ h`: `h` is a product of four unitaries `exp (i φ p)` with projections `p` and `0 ≤ φ ≤ θ`.
* `RotationMoments δ₁ δ₂ ν m`: the moment of order `-1/8` is at most `m` for `h` and for `h†`, uniformly in `ω`.
* **`lintegral_siteXi_rpow_neg_quarter_le`**: for Haar random unitaries the moment of order `-1/4` is at most
  `(9 |δ₂|²)^(1/4)`.
* **`exists_smallRotation_moments`**: there is a law on small rotations with moment at most `C θ⁻² |δ₂|^(1/4)`.

**Proof idea.** The first bound is the integration by parts of `SiteMoment.lean` for two dimensions. For the second
one, every unitary of determinant one is a product of four reflections `1 - 2 p`. Replace the angle `π` of each
reflection by a uniform random angle in `[0, θ]`. As a function of one angle, `siteXi` is a trigonometric polynomial
of degree at most two, so its negative moment over the angle is at most `C θ^(-1/2)` times its value at the angle `π`.
-/

open Matrix MeasureTheory

noncomputable section

namespace Rqc.Weingarten

/-- `h` is a product of four unitaries `1 + (e^(i φ) - 1) p = exp (i φ p)` with projections `p` and angles
`φ ∈ [0, θ]`. -/
def IsSmallRotation {δ : Type*} [Fintype δ] [DecidableEq δ] (θ : ℝ) (h : UGι δ) : Prop :=
  ∃ (p : Fin 4 → Matrix δ δ ℂ) (φ : Fin 4 → ℝ),
    (∀ j, (p j)ᴴ = p j ∧ p j * p j = p j ∧ 0 ≤ φ j ∧ φ j ≤ θ) ∧
    (h : Matrix δ δ ℂ) = (List.ofFn fun j => 1 + (Complex.exp (φ j * Complex.I) - 1) • p j).prod

/-- The moment of order `-1/8` of the part on the first factor is at most `m`, for `h` and for its inverse. -/
def RotationMoments (δ₁ δ₂ : Type) [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
    (ν : Measure (UGι (δ₁ × δ₂))) (m : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (e : W → Matrix δ₁ δ₁ ℂ), IsTracelessBasis e →
    ∀ ω : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ, ω.IsHermitian → ω.trace = 0 → (ω * ω).trace = 1 →
      ∫⁻ h, ENNReal.ofReal (siteXi (fun a => siteEmb δ₂ (e a)) ω h) ^ (-(1 / 8) : ℝ) ∂ν ≤ ENNReal.ofReal m ∧
      ∫⁻ h, ENNReal.ofReal (siteXi (fun a => siteEmb δ₂ (e a)) ω h⁻¹) ^ (-(1 / 8) : ℝ) ∂ν ≤ ENNReal.ofReal m

/-- **The moment of order `-1/4` for a Haar random unitary**, for factors of any dimensions at least two. -/
theorem lintegral_siteXi_rpow_neg_quarter_le {δ₁ δ₂ W : Type} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂]
    [DecidableEq δ₂] [Fintype W] [DecidableEq W] (h₁ : 2 ≤ Fintype.card δ₁) (h₂ : 2 ≤ Fintype.card δ₂)
    {e : W → Matrix δ₁ δ₁ ℂ} (he : IsTracelessBasis e) {ω : Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ} (hω : ω.IsHermitian)
    (hω0 : ω.trace = 0) (hω1 : (ω * ω).trace = 1) :
    ∫⁻ g, ENNReal.ofReal (siteXi (fun a => siteEmb δ₂ (e a)) ω g) ^ (-(1 / 4) : ℝ) ∂haarι (δ₁ × δ₂) ≤
      ENNReal.ofReal ((9 * (Fintype.card δ₂ : ℝ) ^ 2) ^ (1 / 4 : ℝ)) := by
  sorry

/-- **Small rotations.** There is a constant `C` such that for every `θ ∈ (0, 1]` and all dimensions at least two
there is a law on the rotations by at most `θ` with moments at most `C θ⁻² |δ₂|^(1/4)`. -/
theorem exists_smallRotation_moments : ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ₁ δ₂ : Type} [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂]
    [DecidableEq δ₂], 2 ≤ Fintype.card δ₁ → 2 ≤ Fintype.card δ₂ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∃ ν : Measure (UGι (δ₁ × δ₂)), IsProbabilityMeasure ν ∧ (∀ᵐ h ∂ν, IsSmallRotation θ h) ∧
        RotationMoments δ₁ δ₂ ν (C * θ⁻¹ ^ 2 * (Fintype.card δ₂ : ℝ) ^ (1 / 4 : ℝ)) := by
  sorry

end Rqc.Weingarten

end
