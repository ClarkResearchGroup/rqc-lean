import Designs.KCopies.Averages.Support
import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Step3RegionsToAll.Bisection

/-!
# Operators on a region of the parallel lattice register: supports and products: superseded part

Companion of `Designs/KCopies/Averages/Support.lean`,
which holds the declarations that the main line uses.

## Main declarations

* `AgreeOnP.transfer`: agreement on a region is transported along a change of the pair of configurations.
* `FixesOn.mono`: an operator that fixes `S` fixes every subregion of `S`.
* `locOp_add`, `locOp_sub`, `locOp_neg`, `locOp_smul`: `locOp` is linear.
* `specOp_mul_locOp`: the product of an operator on the spectator of `B` and one on `B`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Agreement of configurations of the parallel register -/

section Agree

variable (p p' : ℕ) (α : Type*)

variable {p p' α}

theorem AgreeOffP.trans {B : Finset (Fin n)} {z w u : PReg n q p p' × α} (h : AgreeOffP p p' α B z w)
    (h' : AgreeOffP p p' α B w u) : AgreeOffP p p' α B z u :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun j => (h.2.1 j).trans (h'.2.1 j), h.2.2.trans h'.2.2⟩

theorem AgreeOffP.mono {B S : Finset (Fin n)} {z w : PReg n q p p' × α} (h : AgreeOffP p p' α B z w)
    (hBS : B ⊆ S) : AgreeOffP p p' α S z w :=
  ⟨fun i t ht => h.1 i t fun hb => ht (hBS hb), fun j t ht => h.2.1 j t fun hb => ht (hBS hb), h.2.2⟩

theorem AgreeOnP.trans {B : Finset (Fin n)} {z w u : PReg n q p p' × α} (h : AgreeOnP p p' α B z w)
    (h' : AgreeOnP p p' α B w u) : AgreeOnP p p' α B z u :=
  ⟨fun i t ht => (h.1 i t ht).trans (h'.1 i t ht), fun j t ht => (h.2 j t ht).trans (h'.2 j t ht)⟩

theorem AgreeOnP.mono {B S : Finset (Fin n)} {z w : PReg n q p p' × α} (h : AgreeOnP p p' α S z w)
    (hBS : B ⊆ S) : AgreeOnP p p' α B z w :=
  ⟨fun i t ht => h.1 i t (hBS ht), fun j t ht => h.2 j t (hBS ht)⟩

/-- Agreement on `S` is transported along a change of the pair that keeps the parts off `B` and ends in a pair
that agrees on `B`. -/
theorem AgreeOnP.transfer {B S : Finset (Fin n)} {w z' w₁ z₁' : PReg n q p p' × α}
    (ha : AgreeOnP p p' α S w z') (h₁ : AgreeOnP p p' α B w₁ z₁') (hw : AgreeOffP p p' α B w w₁)
    (hz : AgreeOffP p p' α B z' z₁') : AgreeOnP p p' α S w₁ z₁' :=
  ⟨fun i t ht => eq_of_agreeOff_of_eq (h₁.1 i) (hw.1 i) (hz.1 i) (ha.1 i t ht),
    fun j t ht => eq_of_agreeOff_of_eq (h₁.2 j) (hw.2.1 j) (hz.2.1 j) (ha.2 j t ht)⟩

end Agree

/-! ## Operators that act on a region, operators that fix a region -/

section Supp

variable (p p' : ℕ) (α : Type*)

variable {p p' α}

/-- An operator that fixes `S` fixes every subregion of `S`. -/
theorem FixesOn.mono {B S : Finset (Fin n)} (hBS : B ⊆ S)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : FixesOn p p' α S Y) :
    FixesOn p p' α B Y where
  supp w z' h := (hY.supp w z' h).mono hBS
  dep w z' w₁ z₁' h h₁ hw hz := by
    by_cases ha : AgreeOnP p p' α S w z'
    · exact hY.dep w z' w₁ z₁' ha (ha.transfer h₁ hw hz) (hw.mono hBS) (hz.mono hBS)
    · have ha₁ : ¬AgreeOnP p p' α S w₁ z₁' := fun h' => ha (h'.transfer h hw.symm hz.symm)
      rw [hY.eq_zero ha, hY.eq_zero ha₁]

end Supp

/-! ## Operators on the copies of a region -/

section LocOp

variable (p p' : ℕ) (α : Type*) [DecidableEq α]

theorem locOp_add (B : Finset (Fin n))
    (A A' : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (A + A') = locOp p p' α B A + locOp p p' α B A' := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.add_apply, add_mul]

theorem locOp_sub (B : Finset (Fin n))
    (A A' : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (A - A') = locOp p p' α B A - locOp p p' α B A' := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.sub_apply, sub_mul]

theorem locOp_neg (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (-A) = -locOp p p' α B A := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.neg_apply, neg_mul]

theorem locOp_smul (B : Finset (Fin n)) (c : ℂ)
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (c • A) = c • locOp p p' α B A := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]

variable {p p' α}

end LocOp

/-! ## Products of region operators; the existing operators of a region as `locOp` -/

section LocOpMul

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem specOp_mul_locOp (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ)
    (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ) :
    specOp p p' α B Z * locOp p p' α B A =
      (A ⊗ₖ Z).submatrix (regionMixedEquiv B p p' α) (regionMixedEquiv B p p' α) := by
  unfold locOp specOp
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end LocOpMul

end StrongKDesign

end
