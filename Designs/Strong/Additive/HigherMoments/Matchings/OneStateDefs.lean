import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.KCopies.Averages.Independent

/-!
# The static quantity `y` of a state on a uniform set of sites

For a state `ρ` on `n` sites and a block length `B`, `staticY p p' α B ρ = (n / B) · avg_A D(ρ ‖ F_A ρ)`, where `A` is
a uniform set of `3 B` sites and `F_A = latIndepCE p p' α A` is the independent twirl. `staticYH` is the same with the
Haar twirl `E_A = regionCE p p' α A`, used in the ordinary sectors.

The sets have `3 B` sites because the overlapping-block chain (`Drel_haarCE_le_two_mul_blocks`) has blocks of `2 B`
sites except the last one, which has fewer than `3 B`; every block is padded to `3 B` sites.

The value after `s` layers, averaged over the history, is
`matchAvg n s fun l => staticY p p' α B (chanList p p' α l ρ)`.

## Main definitions

* `setAvg n m f`: the average of `f` over the sets of `m` sites;
* `staticY`, `staticYH`, `staticZ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The average of `f` over the sets of `m` of the `n` sites. -/
def setAvg (n m : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).powersetCard m).card : ℝ)⁻¹ *
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f A

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `y = (n / B) · avg_{|A| = 3B} D(ρ ‖ F_A ρ)` with the independent twirl `F_A`. -/
def staticY (B : ℕ) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  (n : ℝ) / B * setAvg n (3 * B) fun A => Rqc.Drel ρ (latIndepCE p p' α A ρ)

/-- `(n / B) · avg_{|A| = 3B} D(ρ ‖ E_A ρ)` with the Haar twirl `E_A`. -/
def staticYH (B : ℕ) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  (n : ℝ) / B * setAvg n (3 * B) fun A => Rqc.Drel ρ (regionCE p p' α A ρ)

/-- `(n / B) · avg_{|A| = 3B} D(E_A ρ ‖ F_A ρ)`, the part of `staticY` that is not controlled by the gates. -/
def staticZ (B : ℕ) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : ℝ :=
  (n : ℝ) / B * setAvg n (3 * B) fun A => Rqc.Drel (regionCE p p' α A ρ) (latIndepCE p p' α A ρ)

end StrongKDesign

end
