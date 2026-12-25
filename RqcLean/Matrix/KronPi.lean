import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Kronecker products over a family of slots

`kronPi W = ⊗_j W_j` for a family `W : κ → Matrix ι ι ℂ`, as a matrix on `κ → ι`; it is multiplicative (`kronPi_mul`).
-/

open Matrix

noncomputable section

namespace Rqc

variable {ι κ : Type*} [Fintype κ]

/-- `⊗_j W_j` on `κ → ι`. -/
def kronPi (W : κ → Matrix ι ι ℂ) : Matrix (κ → ι) (κ → ι) ℂ := Matrix.of fun x y => ∏ j, W j (x j) (y j)

@[simp] theorem kronPi_apply (W : κ → Matrix ι ι ℂ) (x y : κ → ι) : kronPi W x y = ∏ j, W j (x j) (y j) := rfl

theorem kronPi_mul [Fintype ι] [DecidableEq κ] (A B : κ → Matrix ι ι ℂ) : kronPi A * kronPi B = kronPi fun j => A j * B j := by
  ext x y
  simp only [Matrix.mul_apply, kronPi_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j (c : ι) => A j (x j) c * B j c (y j)).symm

end Rqc
