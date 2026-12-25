import StrongKDesign.Witness.K1
import Misc.RqcLean.Entropy.BlockCE
import StrongKDesign.Witness.Commutant
import StrongKDesign.Middle.IndepGlue
import Misc.Designs.StrongKDesign.Witness.Commutant
import Misc.Designs.StrongKDesign.Witness.Support

/-!
# The witness lemma K1: superseded part

Companion of `Designs/Lift/StrongKDesign/Witness/K1.lean`,
which holds the declarations that the main line uses.

Notation as there: `E_B = regionCE B`, `F_B = latIndepCE B`, `Q_J = latQ J`. The witness lemma says that, for disjoint
regions `L`, `J`, the block of a state on which the witness region `J` carries no pair is as close to its independent
twirl on `L` as the whole state is to its mixed twirl on `L ∪ J`:
`D(Q_J ρ Q_J ‖ F_L(Q_J ρ Q_J)) ≤ D(ρ ‖ E_{L∪J} ρ)`.

It is the lattice instance of the generic lemma `Rqc.Drel_compress_le` (`Misc/RqcLean/Entropy/BlockCE.lean`) with
`E = E_{L∪J}`, `F = F_L`, `Q = Q_J`. Its three hypotheses are:
(a) `F_L Q_J = Q_J` (operators on disjoint regions commute);
(b) `Q_J` commutes with the range of `E_{L∪J}` (`E_J E_{L∪J} = E_{L∪J}` and `Q_J` is central in the range of `E_J`);
(c) `F_L` fixes `Q_J · E_{L∪J} X`: the range of `E_{L∪J}` is spanned by walled-Brauer diagrams of `L ∪ J` times
operators on the spectator (`StrongKDesign/Witness/Commutant.lean`); `Q_J` kills the diagrams that cross the wall, and
the wall-preserving diagrams commute with the forward and the conjugate unitaries of `L`.

## Main declarations

* `latQ_isProj`: `Q_B` is an orthogonal projection.
* `regionCE_latQ_of_disjoint`, `latFwdCE_latQ_of_disjoint`, `latConjCE_latQ_of_disjoint`,
  `latIndepCE_latQ_of_disjoint`: the twirls of a region fix `Q_J` for `J` disjoint from the region.
* `regionCE_pinch_latQ`, `pinch_latQ_regionCE_of_subset`: for `J ⊆ S` the pinching by `Q_J` is absorbed by `E_S` and
  fixes its range.
* `latIndepCE_latQ_mul_mul_specOp`: `F_L` fixes `Q_J · W · Z` when `W` commutes with the forward and the conjugate
  unitaries of `L`, `Z` is an operator on the spectator of `S ⊇ L` and `J` is disjoint from `L`.
* `latIndepCE_latQ_mul_regionCE_union`: hypothesis (c), `F_L(Q_J · E_{L∪J} X) = Q_J · E_{L∪J} X`.
* **`Drel_witness_le`**: the witness lemma K1.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The projector `Q_J` and the twirls of a disjoint region -/

section Disjoint

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `Q_B` is an orthogonal projection. -/
theorem latQ_isProj (B : Finset (Fin n)) :
    (latQ (q := q) p p' α B)ᴴ = latQ p p' α B ∧ latQ (q := q) p p' α B * latQ p p' α B = latQ p p' α B :=
  ⟨conjTranspose_latQ p p' α B, latQ_mul_self p p' α B⟩

/-- The mixed twirl of `B` fixes `Q_J` for `J` disjoint from `B`. -/
theorem regionCE_latQ_of_disjoint {B J : Finset (Fin n)} (hd : Disjoint B J) :
    regionCE p p' α B (latQ (q := q) p p' α J) = latQ p p' α J := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  exact (commute_latQ_of_disjoint hd (actsOn_parRepA_regionRep p p' α B u)).eq

/-- The forward twirl of `L` fixes `Q_J` for `J` disjoint from `L`. -/
theorem latFwdCE_latQ_of_disjoint {L J : Finset (Fin n)} (hd : Disjoint L J) :
    latFwdCE p p' α L (latQ (q := q) p p' α J) = latQ p p' α J := by
  rw [latFwdCE_eq_groupTwirl]
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  exact (commute_latQ_of_disjoint hd (actsOn_latFwdRep p p' α L u)).eq

/-- The conjugate twirl of `L` fixes `Q_J` for `J` disjoint from `L`. -/
theorem latConjCE_latQ_of_disjoint {L J : Finset (Fin n)} (hd : Disjoint L J) :
    latConjCE p p' α L (latQ (q := q) p p' α J) = latQ p p' α J := by
  rw [latConjCE_eq_groupTwirl]
  refine Rqc.groupTwirl_of_inRepCommutant _ fun v => ?_
  exact (commute_latQ_of_disjoint hd (actsOn_latConjRep p p' α L v)).eq

/-- The independent twirl of `L` fixes `Q_J` for `J` disjoint from `L`. -/
theorem latIndepCE_latQ_of_disjoint {L J : Finset (Fin n)} (hd : Disjoint L J) :
    latIndepCE p p' α L (latQ (q := q) p p' α J) = latQ p p' α J := by
  show latConjCE p p' α L (latFwdCE p p' α L (latQ (q := q) p p' α J)) = latQ p p' α J
  rw [latFwdCE_latQ_of_disjoint p p' α hd, latConjCE_latQ_of_disjoint p p' α hd]

end Disjoint

/-! ## `Q_J` and the mixed twirl of a region that contains `J` -/

section Subset

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- For `J ⊆ S` the mixed twirl of `S` absorbs the pinching by `Q_J`. -/
theorem regionCE_pinch_latQ (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α S (pinch (latQ p p' α J) X) = regionCE p p' α S X :=
  (isCondExp_pinch (conjTranspose_latQ p p' α J) (latQ_mul_self p p' α J)).comp_eq_of_comp_eq
    (isCondExp_regionCE p p' α S) (pinch_latQ_regionCE p p' α hq h) X

/-- For `J ⊆ S` the pinching by `Q_J` fixes the range of the mixed twirl of `S` and is absorbed by it. -/
theorem pinch_latQ_regionCE_of_subset (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pinch (latQ p p' α J) (regionCE p p' α S X) = regionCE p p' α S X ∧
      regionCE p p' α S (pinch (latQ p p' α J) X) = regionCE p p' α S X :=
  ⟨pinch_latQ_regionCE p p' α hq h X, regionCE_pinch_latQ p p' α hq h X⟩

end Subset

/-! ## Products `Q_J · W · Z` fixed by the independent twirl of `L` -/

section Fixed

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The forward twirl of `L` fixes `Q_J · W · Z` when `J` is disjoint from `L`, `W` commutes with the forward
unitaries of `L` and `Z` is an operator on the spectator of a region `S ⊇ L`. -/
theorem latFwdCE_latQ_mul_mul_specOp {L J S : Finset (Fin n)} (hLJ : Disjoint L J) (hLS : L ⊆ S)
    {W : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hW : ∀ u : UG (↥L → Fin q),
      Commute (latFwdRep p p' α L u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) W)
    (Z : Matrix (RegionSpec q S p p' α) (RegionSpec q S p p' α) ℂ) :
    latFwdCE p p' α L (latQ p p' α J * (W * specOp p p' α S Z)) = latQ p p' α J * (W * specOp p p' α S Z) := by
  rw [latFwdCE_eq_groupTwirl]
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have hU := actsOn_latFwdRep p p' α L u
  exact ((commute_latQ_of_disjoint hLJ hU).mul_right
    ((hW u).mul_right (hU.commute ((fixesOn_specOp p p' α S Z).mono hLS)))).eq

/-- The conjugate twirl of `L` fixes `Q_J · W · Z` when `J` is disjoint from `L`, `W` commutes with the conjugate
unitaries of `L` and `Z` is an operator on the spectator of a region `S ⊇ L`. -/
theorem latConjCE_latQ_mul_mul_specOp {L J S : Finset (Fin n)} (hLJ : Disjoint L J) (hLS : L ⊆ S)
    {W : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hW : ∀ v : UG (↥L → Fin q),
      Commute (latConjRep p p' α L v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) W)
    (Z : Matrix (RegionSpec q S p p' α) (RegionSpec q S p p' α) ℂ) :
    latConjCE p p' α L (latQ p p' α J * (W * specOp p p' α S Z)) = latQ p p' α J * (W * specOp p p' α S Z) := by
  rw [latConjCE_eq_groupTwirl]
  refine Rqc.groupTwirl_of_inRepCommutant _ fun v => ?_
  have hV := actsOn_latConjRep p p' α L v
  exact ((commute_latQ_of_disjoint hLJ hV).mul_right
    ((hW v).mul_right (hV.commute ((fixesOn_specOp p p' α S Z).mono hLS)))).eq

/-- The independent twirl of `L` fixes `Q_J · W · Z` when `J` is disjoint from `L`, `W` commutes with the forward
and the conjugate unitaries of `L` and `Z` is an operator on the spectator of a region `S ⊇ L`. -/
theorem latIndepCE_latQ_mul_mul_specOp {L J S : Finset (Fin n)} (hLJ : Disjoint L J) (hLS : L ⊆ S)
    {W : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hWf : ∀ u : UG (↥L → Fin q),
      Commute (latFwdRep p p' α L u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) W)
    (hWc : ∀ v : UG (↥L → Fin q),
      Commute (latConjRep p p' α L v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) W)
    (Z : Matrix (RegionSpec q S p p' α) (RegionSpec q S p p' α) ℂ) :
    latIndepCE p p' α L (latQ p p' α J * (W * specOp p p' α S Z)) = latQ p p' α J * (W * specOp p p' α S Z) := by
  show latConjCE p p' α L (latFwdCE p p' α L (latQ p p' α J * (W * specOp p p' α S Z))) =
    latQ p p' α J * (W * specOp p p' α S Z)
  rw [latFwdCE_latQ_mul_mul_specOp p p' α hLJ hLS hWf Z, latConjCE_latQ_mul_mul_specOp p p' α hLJ hLS hWc Z]

end Fixed

/-! ## The witness lemma -/

section Witness

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Hypothesis (c) of the witness lemma**: for disjoint `L`, `J` the independent twirl of `L` fixes
`Q_J · E_{L∪J} X`. -/
theorem latIndepCE_latQ_mul_regionCE_union (hq : 1 ≤ q) {L J : Finset (Fin n)} (hLJ : Disjoint L J)
    (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) :
    latIndepCE (r + 1) (r' + 1) α L (latQ (r + 1) (r' + 1) α J * regionCE (r + 1) (r' + 1) α (L ∪ J) X) =
      latQ (r + 1) (r' + 1) α J * regionCE (r + 1) (r' + 1) α (L ∪ J) X := by
  obtain ⟨C, hC⟩ := regionCE_eq_sum_locOp_mul_specOp (r + 1) (r' + 1) α (L ∪ J) X
  rw [hC, Matrix.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases latQ_mul_locOp_mixedPermOp_eq_zero_or_commute (α := α) hq hLJ σ with h0 | ⟨hf, hc⟩
  · rw [← Matrix.mul_assoc, h0, Matrix.zero_mul, map_zero]
  · exact latIndepCE_latQ_mul_mul_specOp (r + 1) (r' + 1) α hLJ Finset.subset_union_left hf hc (C σ)

/-- **The witness lemma K1.** For disjoint regions `L`, `J` and a positive definite state `ρ`:
`D(Q_J ρ Q_J ‖ F_L(Q_J ρ Q_J)) ≤ D(ρ ‖ E_{L∪J} ρ)`, with `Q_J` the projector onto "no pair on `J`", `F_L` the
independent twirl of `L` and `E_{L∪J}` the mixed twirl of `L ∪ J`. -/
theorem Drel_witness_le (hq : 1 ≤ q) {L J : Finset (Fin n)} (hLJ : Disjoint L J)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Drel (latQ (r + 1) (r' + 1) α J * ρ * latQ (r + 1) (r' + 1) α J)
        (latIndepCE (r + 1) (r' + 1) α L (latQ (r + 1) (r' + 1) α J * ρ * latQ (r + 1) (r' + 1) α J)) ≤
      Drel ρ (regionCE (r + 1) (r' + 1) α (L ∪ J) ρ) :=
  Drel_compress_le (isCondExp_regionCE (r + 1) (r' + 1) α (L ∪ J)) (isCondExp_latIndepCE (r + 1) (r' + 1) α L)
    (conjTranspose_latQ (r + 1) (r' + 1) α J) (latQ_mul_self (r + 1) (r' + 1) α J)
    (latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α hLJ)
    (latQ_mul_regionCE_of_subset (r + 1) (r' + 1) α hq Finset.subset_union_right)
    (latIndepCE_latQ_mul_regionCE_union hq hLJ) hρ htr

end Witness

end StrongKDesign

end
