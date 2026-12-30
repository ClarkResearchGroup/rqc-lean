import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.LargeOverlap
import RqcLean.Haar.Weingarten.RegionGrowth

/-!
# Low degree on two overlapping regions gives low degree on the union

Part D of the plan, Lemma 5. Let `R` and `S` have a common site. If the Casimir operators of `R` and of `S` are at
most `τ` and `v`, then that of `R ∪ S` is at most of order `(1 + τ) (1 + v)^C₃`, up to a part whose norm decays with a
power of the excess.

* `norm_smallRotation_sub_le`: a rotation by a small angle inside `S` moves an operator of degree at most `d` on `S`
  by at most `4 d θ`.
* `exists_integral_smallRotation_region_le`: `exists_integral_rotation_le` for a region `R`, a site of `R` and a set
  of sites outside `R`.
* **`exists_norm_overlap_le`**: the overlap lemma.

**Proof idea.** Add the sites of `S \ R` to `R` in a bounded number of portions of dimension about `v'^c`, where `v'`
is the value on `R ∪ S`. In each step a small rotation of the new portion and a common site of `R` and `S` almost
fixes the operator, because its degree on `S` is small, but raises the Casimir operator of the region almost to the
value on the larger region. So the value on the larger region cannot be much larger. After a bounded number of steps
the common part is so large that `exists_regionV_union_le` applies.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM shiftRpow)

/-- A small rotation inside `S` moves an operator of degree at most `d` on `S` by at most `4 d θ` times its norm. -/
theorem norm_smallRotation_sub_le {n q t d : ℕ} (α : Type) [Fintype α] [DecidableEq α] (hq : 1 ≤ q)
    {A S : Finset (Fin n)} (hAS : A ⊆ S) {θ : ℝ} (hθ : 0 ≤ θ) {h : UG (A → Fin q)} (hh : IsSmallRotation θ h)
    {x : OpSpace n q t α} (hx : hsCLM (regionLow d t S α) x = x) :
    ‖((refAction n q t α).R (regionRep A h) : OpSpace n q t α →L[ℂ] OpSpace n q t α) x - x‖ ≤ 4 * d * θ * ‖x‖ := by
  sorry

/-- **Growth of a region under a small rotation.** Let `R` be a region, `a ∈ R` a site and `A` a nonempty set of sites
outside `R`. For every `θ ∈ (0, 1]` there is a law of small rotations of `{a} ∪ A` such that on every eigenvector of
`regionV (R ∪ A)` with eigenvalue `w ≥ (q^(|A|+1) / θ)^C₀` the mean of `(1 + regionV R)^(-1/1024)` after the rotation
is at most `(C θ⁻¹⁶ / w)^(1/1024)`. -/
theorem exists_integral_smallRotation_region_le : ∃ C C₀ : ℝ, 1 ≤ C ∧ 16 ≤ C₀ ∧ ∀ {n q : ℕ} {R A : Finset (Fin n)}
    {a : Fin n}, 2 ≤ q → a ∈ R → A.Nonempty → Disjoint R A → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∃ ν : Measure (UG ((insert a A : Finset (Fin n)) → Fin q)), IsProbabilityMeasure ν ∧
        (∀ᵐ h ∂ν, IsSmallRotation θ h) ∧ ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (w : ℝ)
          (x : OpSpace n q t α), ((q : ℝ) ^ (A.card + 1) / θ) ^ C₀ ≤ w → regionV q t α (R ∪ A) x = (w : ℂ) • x →
            ∫ h, (⟪((refAction n q t α).R (regionRep (insert a A) h) : OpSpace n q t α →L[ℂ] OpSpace n q t α) x,
                shiftRpow 1 (regionV q t α R) (-(1 / 1024))
                  (((refAction n q t α).R (regionRep (insert a A) h) : OpSpace n q t α →L[ℂ] OpSpace n q t α) x)⟫_ℂ).re
                ∂ν ≤ (C * θ⁻¹ ^ 16 / w) ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
  sorry

/-- **The overlap lemma.** The exponents `C₃` and `c` are absolute, `C` depends on `q` only. -/
theorem exists_norm_overlap_le : ∃ C₃ c : ℝ, 0 ≤ C₃ ∧ 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ} (α : Type)
    [Fintype α] [DecidableEq α] {R S : Finset (Fin n)}, (R ∩ S).Nonempty → ∀ τ v w : ℝ, 0 ≤ τ → 0 ≤ v → 0 ≤ w →
      ‖regionVLow q t α R τ * regionVLow q t α S v * (1 - regionVLow q t α (R ∪ S) w)‖ ^ 2 ≤
        C * ((1 + τ) * (1 + v) ^ C₃ / (1 + w)) ^ c := by
  sorry

end StrongKDesign

end
