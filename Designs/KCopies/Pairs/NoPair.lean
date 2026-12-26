import RqcLean.Entropy.Pinching.BlockCE
import Designs.KCopies.Pairs.Diagrams
import Designs.KCopies.Averages.Independent

/-!
# The projector `Q_J` and the twirls of a region

On the register `PReg n q p p' × α`, `E_B = regionCE B` is the mixed twirl of the sites `B`,
`F_B = latIndepCE B = F⁻_B ∘ F⁺_B` the independent twirl (independent Haar unitaries on the forward and on the conjugate
copies of `B`) and `Q_J = latQ J` the projector onto "no pair on `J`".

## Main results

* `conjTranspose_latQ`, `latQ_mul_self`: `Q_B` is an orthogonal projection.
* `latQ_mul_regionCE_of_subset`: `Q_J` commutes with the range of `E_S` for `J ⊆ S`.

The pinching by `Q_J` is in `Misc/Designs/StrongKDesign/PairLevels/SectorLemmas.lean`, the witness lemma K1
(`Drel_witness_le`) in `Misc/Designs/StrongKDesign/Witness/K1.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The projector `Q_J` -/

section Projector

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `Q_B` is Hermitian. -/
theorem conjTranspose_latQ (B : Finset (Fin n)) : (latQ (q := q) p p' α B)ᴴ = latQ p p' α B :=
  conjTranspose_regionPairKerProj p p' α _

/-- `Q_B` is idempotent. -/
theorem latQ_mul_self (B : Finset (Fin n)) : latQ (q := q) p p' α B * latQ p p' α B = latQ p p' α B := by
  show regionPairKerProj (regionMixedEquiv (q := q) B p p' α) * regionPairKerProj (regionMixedEquiv B p p' α) =
    regionPairKerProj (regionMixedEquiv B p p' α)
  rw [regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA_mul_self]

end Projector

/-! ## `Q_J` and the mixed twirl of a region that contains `J` -/

section Subset

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `Q_J` commutes with the range of the mixed twirl of every region `S ⊇ J`. -/
theorem latQ_mul_regionCE_of_subset (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latQ p p' α J * regionCE p p' α S X = regionCE p p' α S X * latQ p p' α J := by
  have h1 := regionCE_mul_localPairProj J p p' α (regionCE p p' α S X)
  rw [regionCE_regionCE_of_subset p p' α hq h X, localPairProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul] at h1
  exact (sub_right_inj.1 h1).symm

end Subset

end StrongKDesign

end
