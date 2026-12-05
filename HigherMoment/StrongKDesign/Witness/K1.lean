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
* `regionCE_latQ_of_disjoint`, `latFwdCE_latQ_of_disjoint`, `latConjCE_latQ_of_disjoint`,
  `latIndepCE_latQ_of_disjoint`: the twirls of a region fix `Q_J` for `J` disjoint from the region.
* `latQ_mul_regionCE_of_subset`: `Q_J` commutes with the range of `E_S` for `J ⊆ S`.
* `pinch_latQ_regionCE`, `regionCE_pinch_latQ` (together: `pinch_latQ_regionCE_of_subset`): for `J ⊆ S` the
  pinching by `Q_J` fixes the range of `E_S` and is absorbed by `E_S`.
* `latIndepCE_latQ_mul_mul_specOp`: `F_L` fixes `Q_J · W · Z` when `W` commutes with the forward and the conjugate
  unitaries of `L`, `Z` is an operator on the spectator of `S ⊇ L` and `J` is disjoint from `L`.
* `latIndepCE_latQ_mul_regionCE_union`: hypothesis (c), `F_L(Q_J · E_{L∪J} X) = Q_J · E_{L∪J} X`.
* **`Drel_witness_le`**: the witness lemma K1.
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

/-- `Q_B` is an orthogonal projection. -/
theorem latQ_isProj (B : Finset (Fin n)) :
    (latQ (q := q) p p' α B)ᴴ = latQ p p' α B ∧ latQ (q := q) p p' α B * latQ p p' α B = latQ p p' α B :=
  ⟨conjTranspose_latQ p p' α B, latQ_mul_self p p' α B⟩

variable {p p' α} in
/-- An operator on `B` commutes with `Q_J` for `J` disjoint from `B`. -/
theorem commute_latQ_of_disjoint {B J : Finset (Fin n)} (hd : Disjoint B J)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ActsOn p p' α B X) :
    Commute X (latQ p p' α J) :=
  hX.commute_of_disjoint hd (actsOn_latQ p p' α J)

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
