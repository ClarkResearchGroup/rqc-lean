import Designs.Model.ChoiStatement
import Designs.KCopies.Averages.Circuit

/-!
# Choi matrices as values of the twirl channels

The Choi matrices `lawChoi t S` and `haarChoi t` of `Designs/Model/ChoiStatement.lean` are principal submatrices of
one positive semidefinite matrix after the gate twirls of `S`, respectively after the global Haar twirl. Inequalities in
PSD order between the two channels at this matrix therefore give the same inequalities between the Choi matrices.

## Main definitions

* `choiVec t`: the unnormalized maximally entangled vector between the `t` copies of the register and a reference
  `Fin t → Reg n q`; `choiOmega t` is the matrix `|v⟩⟨v|` of this vector.
* `choiIdx t`: the index pairs of `U^{⊗t}` as indices of register and reference.

## Main results

* `posSemidef_choiOmega`: `choiOmega t` is positive semidefinite.
* `lawChoi_eq_submatrix`: `lawChoi t S` is a submatrix of `chanList (List.ofFn S) (choiOmega t)`.
* `haarChoi_eq_submatrix`: `haarChoi t` is a submatrix of `haarCE (choiOmega t)`.

Proof: `U^{⊗t} ⊗ 1` maps the entangled vector to the vector of the entries of `U^{⊗t}` (`choiVec_mulVec`), so
conjugation of `choiOmega t` gives the integrand of the Choi matrix (`choiOmega_conj_apply`). It remains to integrate
over `U`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ)

/-- The unnormalized maximally entangled vector between the `t` copies of the register and the reference. -/
def choiVec (x : PReg n q t 0 × (Fin t → Reg n q)) : ℂ := if x.1.1 = x.2 then 1 else 0

/-- The unnormalized maximally entangled state `|v⟩⟨v|`, `v = choiVec t`. -/
def choiOmega : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ :=
  Matrix.vecMulVec (choiVec t) (star (choiVec t))

/-- The index pair (row, column) of `U^{⊗t}` as an index of register and reference. -/
def choiIdx (s : TIdx n q t) : PReg n q t 0 × (Fin t → Reg n q) := ((s.1, Fin.elim0), s.2)

/-- The entangled state is positive semidefinite. -/
theorem posSemidef_choiOmega : (choiOmega (n := n) (q := q) t).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- `U^{⊗t} ⊗ 1` maps the entangled vector to the vector of the entries of `U^{⊗t}`. -/
theorem choiVec_mulVec (U : Matrix (Reg n q) (Reg n q) ℂ) (s : TIdx n q t) :
    ((parRep t 0 U ⊗ₖ (1 : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)) *ᵥ choiVec t) (choiIdx t s) =
      vecT t U s := by
  have h0 : ∀ y : Fin 0 → Reg n q, y = Fin.elim0 := fun y => Subsingleton.elim _ _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, choiIdx, choiVec, parRep,
    Matrix.of_apply, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]
  simp [vecT]

/-- Conjugation of the entangled state by `U^{⊗t} ⊗ 1` has the entries `(U^{⊗t})_s conj (U^{⊗t})_{s'}`. -/
theorem choiOmega_conj_apply (U : Matrix (Reg n q) (Reg n q) ℂ) (s s' : TIdx n q t) :
    ((parRep t 0 U ⊗ₖ (1 : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)) * choiOmega t *
      (parRep t 0 U ⊗ₖ (1 : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ))ᴴ :
        Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ) (choiIdx t s) (choiIdx t s') =
      vecT t U s * star (vecT t U s') := by
  rw [choiOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, choiVec_mulVec, choiVec_mulVec]

/-- The Choi matrix of a circuit is a submatrix of the image of the entangled state under the gate twirls. -/
theorem lawChoi_eq_submatrix {L : ℕ} (S : Fin L → Edge n) :
    lawChoi (q := q) t S =
      (chanList t 0 (Fin t → Reg n q) (List.ofFn S) (choiOmega t)).submatrix (choiIdx t) (choiIdx t) := by
  rw [← circChan_eq_chanList]
  ext s s'
  simp only [lawChoi, choiT, circChan, Matrix.of_apply, Matrix.submatrix_apply, choiOmega_conj_apply]

/-- The Choi matrix of Haar is a submatrix of the image of the entangled state under the global twirl. -/
theorem haarChoi_eq_submatrix :
    haarChoi (n := n) (q := q) t =
      (haarCE t 0 (Fin t → Reg n q) (choiOmega t)).submatrix (choiIdx t) (choiIdx t) := by
  ext s s'
  rw [haarCE, Rqc.groupTwirl_apply]
  simp only [haarChoi, choiT, Rqc.mint, Matrix.of_apply, Matrix.submatrix_apply, coe_parRepA, choiOmega_conj_apply]

end StrongKDesign

end
