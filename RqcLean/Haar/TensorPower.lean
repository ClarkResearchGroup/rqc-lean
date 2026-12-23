import RqcLean.Haar.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Tensor powers of matrices over any index type

`tpowι k A` is the `k`-fold tensor power `A^{⊗k}` of a matrix `A` over an arbitrary index type `ι`, as a matrix indexed
by `Fin k → ι`. For `ι = Fin d` this is `tpow k A` of `RqcLean.Haar.Weingarten.Basic`
(`Rqc.Weingarten.tpow_eq_tpowι`).

## Main results

* `tpowι_apply`, `tpowι_mul`, `tpowι_one`, `conjTranspose_tpowι`: entries, multiplicativity, adjoint;
* `tpowι_mem_unitaryGroup`, `continuous_tpowι`: tensor powers of unitaries are unitary and depend continuously on them;
* `tpowRepι k ι`: the continuous unitary representation `U ↦ U^{⊗k}` of `U(ι)`.
-/

open Matrix

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-fold tensor power `(A^{⊗k})_{i j} = ∏ m, A (i m) (j m)`. -/
def tpowι (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun i j => ∏ m, A (i m) (j m)

omit [Fintype ι] [DecidableEq ι] in
theorem tpowι_apply (k : ℕ) (A : Matrix ι ι ℂ) (i j : Fin k → ι) : tpowι k A i j = ∏ m, A (i m) (j m) := rfl

omit [DecidableEq ι] in
theorem tpowι_mul (k : ℕ) (A B : Matrix ι ι ℂ) : tpowι k (A * B) = tpowι k A * tpowι k B := by
  ext i j
  simp only [tpowι, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Finset.prod_mul_distrib

omit [Fintype ι] in
theorem tpowι_one (k : ℕ) : tpowι k (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  simp only [tpowι, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

omit [Fintype ι] [DecidableEq ι] in
theorem conjTranspose_tpowι (k : ℕ) (A : Matrix ι ι ℂ) : (tpowι k A)ᴴ = tpowι k Aᴴ := by
  ext i j
  simp only [tpowι, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem tpowι_mem_unitaryGroup (k : ℕ) (U : UGι ι) :
    tpowι k (U : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup (Fin k → ι) ℂ := by
  rw [mem_unitaryGroup_iff_conjTranspose_mul, conjTranspose_tpowι, ← tpowι_mul,
    conjTranspose_mul_self_of_mem_unitaryGroup U.2, tpowι_one]

theorem continuous_tpowι (k : ℕ) : Continuous fun U : UGι ι => tpowι k (U : Matrix ι ι ℂ) :=
  continuous_matrix fun i j =>
    continuous_finsetProd (s := Finset.univ) (f := fun m (U : UGι ι) => (U : Matrix ι ι ℂ) (i m) (j m))
      fun m _ => continuous_subtype_val.matrix_elem (i m) (j m)

/-- `U ↦ U^{⊗k}` as a continuous unitary representation of `U(ι)`. -/
def tpowRepι (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : UGι ι →ₜ* Matrix.unitaryGroup (Fin k → ι) ℂ where
  toFun U := ⟨tpowι k (U : Matrix ι ι ℂ), tpowι_mem_unitaryGroup k U⟩
  map_one' := Subtype.ext (tpowι_one (ι := ι) k)
  map_mul' U V := Subtype.ext (tpowι_mul k (U : Matrix ι ι ℂ) V)
  continuous_toFun := (continuous_tpowι (ι := ι) k).subtype_mk _

@[simp] theorem coe_tpowRepι (k : ℕ) (U : UGι ι) :
    (tpowRepι k ι U : Matrix (Fin k → ι) (Fin k → ι) ℂ) = tpowι k (U : Matrix ι ι ℂ) := rfl

end Rqc

end
