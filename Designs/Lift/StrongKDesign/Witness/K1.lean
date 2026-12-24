import RqcLean.Entropy.BlockCE
import StrongKDesign.Witness.Commutant
import StrongKDesign.Middle.IndepGlue

/-!
# The witness lemma K1

For the single-log strong `k`-design theorem with random all-to-all gates (section 3 of the plan). On the register
`PReg n q p p' × α`, `E_B = regionCE B` is the mixed twirl of the sites `B`, `F_B = latIndepCE B = F⁻_B ∘ F⁺_B`
the independent twirl (independent Haar unitaries on the forward and on the conjugate copies of `B`) and
`Q_J = latQ J` the projector onto "no pair on `J`". The witness lemma says that, for disjoint regions `L`, `J`,
the block of a state on which the witness region `J` carries no pair is as close to its independent twirl on `L` as
the whole state is to its mixed twirl on `L ∪ J`:
`D(Q_J ρ Q_J ‖ F_L(Q_J ρ Q_J)) ≤ D(ρ ‖ E_{L∪J} ρ)`.

It is the lattice instance of the generic lemma `Rqc.Drel_compress_le` (`RqcLean/Entropy/BlockCE.lean`) with
`E = E_{L∪J}`, `F = F_L`, `Q = Q_J`. Its three hypotheses are:
(a) `F_L Q_J = Q_J` (operators on disjoint regions commute);
(b) `Q_J` commutes with the range of `E_{L∪J}` (`E_J E_{L∪J} = E_{L∪J}` and `Q_J` is central in the range of `E_J`);
(c) `F_L` fixes `Q_J · E_{L∪J} X`: the range of `E_{L∪J}` is spanned by walled-Brauer diagrams of `L ∪ J` times
operators on the spectator (`Witness/Commutant.lean`); `Q_J` kills the diagrams that cross the wall, and the
wall-preserving diagrams commute with the forward and the conjugate unitaries of `L`.

## Main results

* `conjTranspose_latQ`, `latQ_mul_self` (together: `latQ_isProj`): `Q_B` is an orthogonal projection.
* `commute_latQ_of_disjoint`: an operator on `B` commutes with `Q_J` for `J` disjoint from `B`.
* `latQ_mul_regionCE_of_subset`: `Q_J` commutes with the range of `E_S` for `J ⊆ S`.
* `pinch_latQ_regionCE`, `regionCE_pinch_latQ` (together: `pinch_latQ_regionCE_of_subset`): for `J ⊆ S` the
  pinching by `Q_J` fixes the range of `E_S` and is absorbed by `E_S`.
* `posSemidef_smul_latIndepCE_sub`: the index bound `X ⪯ q^{2(p+p')|L|} F_L X` for `X ⪰ 0`.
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

/-- `Q_B` is Hermitian. -/
theorem conjTranspose_latQ (B : Finset (Fin n)) : (latQ (q := q) p p' α B)ᴴ = latQ p p' α B :=
  conjTranspose_regionPairKerProj p p' α _

/-- `Q_B` is idempotent. -/
theorem latQ_mul_self (B : Finset (Fin n)) : latQ (q := q) p p' α B * latQ p p' α B = latQ p p' α B := by
  show regionPairKerProj (regionMixedEquiv (q := q) B p p' α) * regionPairKerProj (regionMixedEquiv B p p' α) =
    regionPairKerProj (regionMixedEquiv B p p' α)
  rw [regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA_mul_self]

variable {p p' α} in
/-- An operator on `B` commutes with `Q_J` for `J` disjoint from `B`. -/
theorem commute_latQ_of_disjoint {B J : Finset (Fin n)} (hd : Disjoint B J)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ActsOn p p' α B X) :
    Commute X (latQ p p' α J) :=
  hX.commute_of_disjoint hd (actsOn_latQ p p' α J)

end Disjoint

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

/-- For `J ⊆ S` the pinching by `Q_J` fixes the range of the mixed twirl of `S`. -/
theorem pinch_latQ_regionCE (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pinch (latQ p p' α J) (regionCE p p' α S X) = regionCE p p' α S X := by
  have hQQ := latQ_mul_self (q := q) p p' α J
  have hc := latQ_mul_regionCE_of_subset p p' α hq h X
  have hc' : (1 - latQ p p' α J) * regionCE p p' α S X = regionCE p p' α S X * (1 - latQ p p' α J) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc]
  have e1 : latQ p p' α J * regionCE p p' α S X * latQ p p' α J = regionCE p p' α S X * latQ p p' α J := by
    rw [hc, Matrix.mul_assoc, hQQ]
  have e2 : (1 - latQ p p' α J) * regionCE p p' α S X * (1 - latQ p p' α J) =
      regionCE p p' α S X * (1 - latQ p p' α J) := by
    rw [hc', Matrix.mul_assoc, compl_mul_compl hQQ]
  rw [pinch_apply, e1, e2, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

end Subset

/-! ## The index bound of the independent twirl -/

section Index

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Index bound of the independent twirl on the lattice**: `X ⪯ q^{2(p+p')|L|} F_L X` for `X ⪰ 0`. -/
theorem posSemidef_smul_latIndepCE_sub (L : Finset (Fin n))
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    ((((q ^ L.card : ℕ) : ℝ) ^ (2 * (p + p'))) • latIndepCE p p' α L X - X).PosSemidef := by
  have hb : regionIndepCE (regionMixedEquiv (q := q) L p p' α) = latIndepCE p p' α L :=
    indepBridge_regionMixedEquiv L p p' α
  have h1 := (posSemidef_smul_indepCE_sub (d := q ^ L.card) (p := p) (p' := p')
    (hX.submatrix (regionMixedEquiv (q := q) L p p' α).symm)).submatrix (regionMixedEquiv (q := q) L p p' α)
  rw [← hb, regionIndepCE, pullMap_apply]
  convert h1 using 1
  ext z w
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Equiv.symm_apply_apply]

end Index

end StrongKDesign

end
