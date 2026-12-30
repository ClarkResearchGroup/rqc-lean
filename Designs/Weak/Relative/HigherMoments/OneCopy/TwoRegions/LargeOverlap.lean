import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir

/-!
# Two regions with a large common part

Part D of the plan, Lemma 4. Let `R` and `S` be sets of sites whose common part has a dimension that is large compared
with the square of the degree `d`. On operators of degree at most `d` on `R ∪ S`, the Casimir operators of `R` and `S`
almost commute, and that of `R ∪ S` is at most their sum, up to small errors.

* `exists_regionV_union_le`, `exists_norm_commutator_regionV_le`: the two bounds, with errors `C d³ / q^|R ∩ S|` and
  `C d⁴ / q^|R ∩ S|`.

**Proof idea.** By `regionCas_eq` (`RqcLean/Haar/Weingarten/CasimirRows.lean`) the normalised Casimir operator is
`2 d` minus twice the sum of the projections to maximally entangled states of a row index and a column index, up to a
small error. For different pairs of copies the products of these projections are small, for the same pair the
projections of `R` and of `S` have the projection of `R ∪ S` as their product. So the sums over the column index are
almost commuting projections, and `(1 - a)(1 - b) ≥ 0` for two commuting projections gives the first bound.
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (hsCLM)

theorem exists_regionV_union_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q t d : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (R S : Finset (Fin n)), 2 ≤ q → 1 ≤ d → d ^ 2 ≤ q ^ (R ∩ S).card → ∀ x : OpSpace n q t α,
      hsCLM (regionLow d t (R ∪ S) α) x = x →
      (⟪x, regionV q t α (R ∪ S) x⟫_ℂ).re ≤ (⟪x, regionV q t α R x⟫_ℂ).re + (⟪x, regionV q t α S x⟫_ℂ).re +
        C * (d : ℝ) ^ 3 / (q : ℝ) ^ (R ∩ S).card * ‖x‖ ^ 2 := by
  sorry

theorem exists_norm_commutator_regionV_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n q t d : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (R S : Finset (Fin n)), 2 ≤ q → 1 ≤ d → d ^ 2 ≤ q ^ (R ∩ S).card →
      ‖(regionV q t α R * regionV q t α S - regionV q t α S * regionV q t α R) *
        hsCLM (regionLow d t (R ∪ S) α)‖ ≤ C * (d : ℝ) ^ 4 / (q : ℝ) ^ (R ∩ S).card := by
  sorry

end StrongKDesign

end
