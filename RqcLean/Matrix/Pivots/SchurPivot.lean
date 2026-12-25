import RqcLean.Haar.Conj
import RqcLean.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RqcLean.Haar.Basic

/-!
# Pivots of a matrix: top-left blocks, the column above the diagonal, the Schur pivot

For `M : Matrix (Fin d) (Fin d) ℂ` and `k < d`:

* `topLeft k hk M` is the top-left `k × k` block `M_[k]`, `colAbove k hk M` the part `b = (M_ik)_{i<k}` of column `k`
  above the diagonal;
* `schurPivot k hk M = M_kk − b† (M_[k])⁻¹ b` is the `(k+1)`-th Cholesky pivot (0-indexed `k`), `= Δ_{k+1}/Δ_k` for `M ≻ 0`
  (`RqcLean.Matrix.Pivots.Cholesky`); `schurPivot_zero : π₀(M) = Re M₀₀`.

Generic algebra used by every pivot computation:

* `topLeft_one_add`, `colAbove_one_add`: the blocks of `1 + M`;
* extension by zero from the top-left block (`extendByZero`), sums over `castLE`, compressions of quadratic forms
  (`topLeft_mulVec`, `topLeft_quad`, `colAbove_eq_mulVec_single`);
* unitary matrices preserve norms (`sum_norm_sq_unitary_mulVec`, `sum_norm_sq_unitary_conjTranspose_mulVec`);
* continuity of `U ↦ π_k(U D U†)` (`continuous_schurPivot_cj`).
-/

open Matrix MeasureTheory

namespace Rqc

noncomputable section

/-- top-left `k × k` block `M_[k]` -/
def topLeft {d : ℕ} (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => M (Fin.castLE hk i) (Fin.castLE hk j)

/-- the part of column `k` above the diagonal, `b = (M_ik)_{i<k}` -/
def colAbove {d : ℕ} (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) : Fin k → ℂ :=
  fun i => M (Fin.castLE hk.le i) ⟨k, hk⟩

/-- the `(k+1)`-th Cholesky pivot (0-indexed `k`): `M_kk − b† (M_[k])⁻¹ b` (`= Δ_{k+1}/Δ_k` for `M ≻ 0`) -/
noncomputable def schurPivot {d : ℕ} (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (M ⟨k, hk⟩ ⟨k, hk⟩ - star (colAbove k hk M) ⬝ᵥ ((topLeft k hk.le M)⁻¹ *ᵥ colAbove k hk M)).re

/-- for `k = 0` the block above the diagonal is empty: `π₀(M) = Re M₀₀` -/
theorem schurPivot_zero {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    schurPivot 0 hd M = (M ⟨0, hd⟩ ⟨0, hd⟩).re := by
  simp [schurPivot, dotProduct]

/-! ## Compressions to the top-left `k × k` block -/

section compression

variable {d : ℕ}

/-- extension by zero of `v : Fin k → ℂ` to `Fin d` (the isometric inclusion `J`) -/
def extendByZero (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) : Fin d → ℂ := Function.extend (Fin.castLE hk) v 0

lemma extendByZero_castLE (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) (i : Fin k) :
    extendByZero k hk v (Fin.castLE hk i) = v i :=
  (Fin.castLE_injective hk).extend_apply v 0 i

lemma extendByZero_of_not_mem_range (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) (j : Fin d)
    (hj : j ∉ Set.range (Fin.castLE hk)) : extendByZero k hk v j = 0 := by
  unfold extendByZero
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hj ⟨a, ha⟩)]
  rfl

/-- a sum over `Fin d` of a function supported on the range of `castLE` -/
lemma sum_eq_sum_castLE {M : Type*} [AddCommMonoid M] (k : ℕ) (hk : k ≤ d) (h : Fin d → M)
    (h0 : ∀ j ∉ Set.range (Fin.castLE hk), h j = 0) :
    ∑ j, h j = ∑ i : Fin k, h (Fin.castLE hk i) :=
  (Fintype.sum_of_injective _ (Fin.castLE_injective hk) _ h h0 (fun _ => rfl)).symm

lemma sum_castLE_le (k : ℕ) (hk : k ≤ d) (g : Fin d → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ i : Fin k, g (Fin.castLE hk i) ≤ ∑ j, g j := by
  classical
  rw [Fintype.sum_of_injective _ (Fin.castLE_injective hk) _
    (fun j => if j ∈ Set.range (Fin.castLE hk) then g j else 0) (fun j hj => by rw [ite_eq_right_iff]; exact fun h => absurd h hj)
    (fun i => by simp)]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp [hg j]

lemma sum_norm_sq_extendByZero (k : ℕ) (hk : k ≤ d) (v : Fin k → ℂ) :
    ∑ j, ‖extendByZero k hk v j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [sum_eq_sum_castLE k hk _ (fun j hj => by simp [extendByZero_of_not_mem_range k hk v j hj])]
  simp only [extendByZero_castLE]

lemma topLeft_mulVec (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin k → ℂ)
    (i : Fin k) : (topLeft k hk M *ᵥ v) i = (M *ᵥ extendByZero k hk v) (Fin.castLE hk i) := by
  simp only [mulVec, dotProduct]
  rw [sum_eq_sum_castLE k hk _ (fun j hj => by simp [extendByZero_of_not_mem_range k hk v j hj])]
  simp only [extendByZero_castLE, topLeft]

lemma topLeft_quad (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) (u : Fin k → ℂ) :
    star u ⬝ᵥ topLeft k hk M *ᵥ u = star (extendByZero k hk u) ⬝ᵥ M *ᵥ extendByZero k hk u := by
  conv_rhs => rw [dotProduct, sum_eq_sum_castLE k hk _
    (fun j hj => by simp [Pi.star_apply, extendByZero_of_not_mem_range k hk u j hj])]
  simp only [dotProduct, Pi.star_apply, extendByZero_castLE, topLeft_mulVec]

lemma colAbove_eq_mulVec_single (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) (i : Fin k) :
    colAbove k hk M i = (M *ᵥ Pi.single ⟨k, hk⟩ 1) (Fin.castLE hk.le i) := by
  rw [mulVec_single_one]; rfl

lemma topLeft_one_add (k : ℕ) (hk : k ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) :
    topLeft k hk (1 + M) = 1 + topLeft k hk M := by
  ext i j
  simp only [topLeft, Matrix.add_apply, Matrix.one_apply, Fin.castLE_inj]

lemma colAbove_one_add (k : ℕ) (hk : k < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    colAbove k hk (1 + M) = colAbove k hk M := by
  ext i
  have hne : Fin.castLE hk.le i ≠ ⟨k, hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castLE] at this
    exact absurd this (Nat.ne_of_lt i.isLt)
  simp [colAbove, hne]

lemma sum_norm_sq_single (j : Fin d) : ∑ i, ‖(Pi.single j (1 : ℂ) : Fin d → ℂ) i‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma star_single_one (j : Fin d) : star (Pi.single j (1 : ℂ) : Fin d → ℂ) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end compression

/-! ## Unitary matrices preserve norms -/

section unitary

variable {d : ℕ} (U : Rqc.UG d)

lemma sum_norm_sq_unitary_mulVec (x : Fin d → ℂ) :
    ∑ i, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  sum_norm_sq_mulVec_of_isometry _ (conjTranspose_mul_self_of_mem_unitaryGroup U.2) x

lemma sum_norm_sq_unitary_conjTranspose_mulVec (x : Fin d → ℂ) :
    ∑ i, ‖((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  sum_norm_sq_mulVec_of_isometry _
    (by rw [conjTranspose_conjTranspose]; exact mul_conjTranspose_self_of_mem_unitaryGroup U.2) x

end unitary

/-! ## Continuity of the pivot -/

section continuity

variable {d : ℕ}

/-- continuity of `U ↦ π_k(U D U†)` whenever the top-left `k × k` block stays invertible -/
theorem continuous_schurPivot_cj (D : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (hk : k < d)
    (hdet : ∀ U : Rqc.UG d, (topLeft k hk.le (Rqc.cj U D)).det ≠ 0) :
    Continuous fun U : Rqc.UG d => schurPivot k hk (Rqc.cj U D) := by
  have hM : Continuous fun U : Rqc.UG d => Rqc.cj U D := Rqc.continuous_cj D
  have hT : Continuous fun U : Rqc.UG d => topLeft k hk.le (Rqc.cj U D) :=
    continuous_matrix fun i j => hM.matrix_elem _ _
  have hb : Continuous fun U : Rqc.UG d => colAbove k hk (Rqc.cj U D) :=
    continuous_pi fun i => hM.matrix_elem _ _
  have hI : Continuous fun U : Rqc.UG d => (topLeft k hk.le (Rqc.cj U D))⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro U
    exact ContinuousAt.comp (g := Inv.inv)
      (f := fun U : Rqc.UG d => topLeft k hk.le (Rqc.cj U D))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ (hdet U))))
      hT.continuousAt
  unfold schurPivot
  exact Complex.continuous_re.comp ((hM.matrix_elem _ _).sub (hb.star.dotProduct (hI.matrix_mulVec hb)))

end continuity

end

end Rqc
