import Designs.KCopies.Pairs.IndependentPairs
import Designs.KCopies.Pairs.NoPair
import Designs.KCopies.Step3RegionsToAll.IndependentBisection
import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Pairs.PairProjection
import RqcLean.Haar.Twirl1

/-!
# The independent twirl of a cell: composition, single-copy twirl and prior bounds: superseded part

Companion of `Designs/KCopies/Pairs/IndependentPairs.lean`,
which holds the declarations that the main line uses.
Notation as there: `F_B = latIndepCE B`, `Q_B = latQ B`, `z_B = 1 − Q_B`, `D_B = q^{|B|}`, `P_r = (r + 1)(r' + 1)`.

## Main declarations

* **`latIndepCE_latQ_mul_comm`**: `Q_B` commutes with the range of `F_L` for `B ⊆ L`.
* `latIndepCE_localPairProj_mul_eq`: `F_L(z_B X) = F_L(F_B(z_B) X)` for `B ⊆ L` and `X` fixed by `F_B`.
* **`latIndepCE_localPairProj_mul_ge`**, **`latIndepCE_localPairProj_mul_le`** (M3(c)): for `B ⊆ L` and `X ⪰ 0`
  fixed by `F_B`, `D_B^{−2} F_L(X) ≤ F_L(z_B X) ≤ (2 P_r / D_B²) F_L(X)` (the upper bound for `2(r + r' + 2) ≤ D_B`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Composition of the twirls of nested and of disjoint regions -/

section Composition

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **`Q_B` commutes with `Fix F_L`** for `B ⊆ L`. -/
theorem latIndepCE_latQ_mul_comm (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latQ p p' α B * latIndepCE p p' α L X = latIndepCE p p' α L X * latQ p p' α B := by
  have := latQ_mul_latIndepCE p p' α B (latIndepCE p p' α L X)
  rwa [latIndepCE_latIndepCE_of_subset p p' α hq h X] at this

/-- For `B ⊆ L` and `X` fixed by `F_B`, `F_L(z_B X) = F_L(F_B(z_B) X)`. -/
theorem latIndepCE_localPairProj_mul_eq (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hXB : latIndepCE p p' α B X = X) :
    latIndepCE p p' α L (localPairProj B p p' α * X) =
      latIndepCE p p' α L (latIndepCE p p' α B (localPairProj B p p' α) * X) := by
  rw [← latIndepCE_comp_of_subset p p' α hq h (localPairProj B p p' α * X),
    latIndepCE_localPairProj_mul_fix p p' α hXB]

end Composition

/-! ## The single-copy twirl and the prior bounds -/

section SingleCopy

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- For `B ⊆ L` and `X` fixed by `F_B`: `F_L(z_B X) ⪰ q^{−2|B|} F_L(X)` (**conditional prior lower bound,
M3(c)**). -/
theorem latIndepCE_localPairProj_mul_ge (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hX : X.PosSemidef)
    (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    (latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X) -
      ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) • latIndepCE (r + 1) (r' + 1) α L X).PosSemidef := by
  have hY := latIndepCE_localPairProj_ge (α := α) (r := r) (r' := r') hq B
  have hc := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hXB
  have hYc : Commute (latIndepCE (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α) -
      ((((q : ℝ) ^ B.card) ^ 2)⁻¹ : ℂ) • 1) X := hc.sub_left ((Commute.one_left X).smul_left _)
  have hP := (isCondExp_latIndepCE (r + 1) (r' + 1) α L).posSemidef _ (posSemidef_mul_of_commute hY hX hYc)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
    ← latIndepCE_localPairProj_mul_eq (r + 1) (r' + 1) α hq h hXB] at hP
  exact hP

/-- For `B ⊆ L`, `2(r + r' + 2) ≤ q^{|B|}` and `X ⪰ 0` fixed by `F_B`:
`F_L(z_B X) ⪯ (2 P_r / q^{2|B|}) F_L(X)` (**conditional prior upper bound, M3(c)**). -/
theorem latIndepCE_localPairProj_mul_le (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card)
    {X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hX : X.PosSemidef)
    (hXB : latIndepCE (r + 1) (r' + 1) α B X = X) :
    ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℂ) •
        latIndepCE (r + 1) (r' + 1) α L X -
      latIndepCE (r + 1) (r' + 1) α L (localPairProj B (r + 1) (r' + 1) α * X)).PosSemidef := by
  have hY := latIndepCE_localPairProj_le (α := α) (r := r) (r' := r') hq B hα
  have hc := commute_latIndepCE_localPairProj (r + 1) (r' + 1) α hXB
  have hYc : Commute ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℂ) •
      (1 : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) -
      latIndepCE (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α)) X :=
    ((Commute.one_left X).smul_left _).sub_left hc
  have hP := (isCondExp_latIndepCE (r + 1) (r' + 1) α L).posSemidef _ (posSemidef_mul_of_commute hY hX hYc)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,
    ← latIndepCE_localPairProj_mul_eq (r + 1) (r' + 1) α hq h hXB] at hP
  exact hP

end SingleCopy

end StrongKDesign

end
