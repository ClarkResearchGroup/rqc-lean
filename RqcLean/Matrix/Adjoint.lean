import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# The adjoint of a matrix is spelled `ᴴ`

Convention of the library: the adjoint of a *matrix* is `Mᴴ` (`Matrix.conjTranspose`) in every statement, definition
and proof; `star` is used for scalars (`star z`, entries `star (U i j)`), for vectors (`star v`, the `Pi` instance)
and for elements of the unitary group as such (`star U : unitaryGroup n ℂ`). `star M` and `Mᴴ` are definitionally
equal for a matrix (`Matrix.star_eq_conjTranspose` is `rfl`, and it is not a `simp` lemma), so Mathlib's
`star`-spelled unitary API applies by `exact`, but `rw` and `simp` need the syntactic form. This module restates
the facts about the unitary group that the library uses with `ᴴ`:

* `Rqc.mem_unitaryGroup_iff_mul_conjTranspose`, `Rqc.mem_unitaryGroup_iff_conjTranspose_mul`:
  `V ∈ unitaryGroup n ℂ ↔ V * Vᴴ = 1` and `↔ Vᴴ * V = 1` (Mathlib: `Matrix.mem_unitaryGroup_iff` and
  `Matrix.mem_unitaryGroup_iff'`, stated with `star`);
* `Rqc.mem_unitary_iff_conjTranspose`: `V ∈ unitary (Matrix n n ℂ) ↔ Vᴴ * V = 1 ∧ V * Vᴴ = 1` (Mathlib: `Unitary.mem_iff`);
* `Rqc.mul_conjTranspose_self_of_mem_unitaryGroup`, `Rqc.conjTranspose_mul_self_of_mem_unitaryGroup`: their
  forward directions (Mathlib: `Unitary.mul_star_self_of_mem`, `Unitary.star_mul_self_of_mem`);
* `Rqc.conjTranspose_mem_unitaryGroup`: `V ∈ unitaryGroup n ℂ → Vᴴ ∈ unitaryGroup n ℂ` (Mathlib: `Unitary.star_mem`);
* `Rqc.coe_star_unitaryGroup`, `Rqc.coe_inv_unitaryGroup`: `↑(star U) = (↑U)ᴴ` and `↑U⁻¹ = (↑U)ᴴ` for
  `U : unitaryGroup n ℂ` (Mathlib: `Unitary.coe_star`, `Matrix.UnitaryGroup.inv_val`).
-/

open Matrix

namespace Rqc

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mem_unitaryGroup_iff_mul_conjTranspose {V : Matrix n n ℂ} :
    V ∈ Matrix.unitaryGroup n ℂ ↔ V * Vᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff

theorem mem_unitaryGroup_iff_conjTranspose_mul {V : Matrix n n ℂ} :
    V ∈ Matrix.unitaryGroup n ℂ ↔ Vᴴ * V = 1 :=
  Matrix.mem_unitaryGroup_iff'

theorem mul_conjTranspose_self_of_mem_unitaryGroup {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : V * Vᴴ = 1 :=
  mem_unitaryGroup_iff_mul_conjTranspose.mp hV

theorem conjTranspose_mul_self_of_mem_unitaryGroup {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : Vᴴ * V = 1 :=
  mem_unitaryGroup_iff_conjTranspose_mul.mp hV

theorem mem_unitary_iff_conjTranspose {V : Matrix n n ℂ} :
    V ∈ unitary (Matrix n n ℂ) ↔ Vᴴ * V = 1 ∧ V * Vᴴ = 1 :=
  Unitary.mem_iff

theorem conjTranspose_mem_unitaryGroup {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    Vᴴ ∈ Matrix.unitaryGroup n ℂ :=
  Unitary.star_mem hV

theorem coe_star_unitaryGroup (U : Matrix.unitaryGroup n ℂ) :
    ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ :=
  rfl

theorem coe_inv_unitaryGroup (U : Matrix.unitaryGroup n ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ :=
  rfl

end Rqc
