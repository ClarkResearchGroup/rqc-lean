import RqcLean.Haar.GroupTwirl
import RqcLean.Haar.Index
import RqcLean.Haar.TensorPower
import RqcLean.Haar.Weingarten.Formula

/-!
# The Weingarten formula for any index type

The Weingarten formula of `Weingarten/Formula`, transferred from `Fin d` to an index type `ι` along an equivalence
`ι ≃ Fin d`. The twirl is `groupTwirl (haarι ι) (tpowRepι t ι)`, the average of `Z ↦ U^{⊗t} Z (U^{⊗t})ᴴ` over `U(ι)`.

## Main results

* `permOpι ι σ`: the operator of a permutation `σ` of the `t` copies of `ℂ^ι`; for `ι = Fin d` this is `permOp d σ`;
* `permOpι_mul_apply`, `mul_permOpι_apply`: multiplication by a permutation operator permutes rows or columns;
* `tpowι_mul_permOpι`: tensor powers commute with the permutation operators;
* **`groupTwirl_tpowRepι_eq_sum`**: the Weingarten formula for `ι ≃ Fin d` and `t ≤ d`;
* `eq_zero_of_sum_mul_permOpι`: for `t ≤ d` the permutation operators are linearly independent.
-/

open Matrix MeasureTheory

noncomputable section

namespace Rqc.Weingarten

variable {t : ℕ} {ι : Type*} [DecidableEq ι]

/-- The operator of the permutation `σ` of the `t` copies of `ℂ^ι`: its entry at `x, y` is `1` iff `y = x ∘ σ`. -/
def permOpι (ι : Type*) [DecidableEq ι] (σ : Equiv.Perm (Fin t)) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

theorem permOpι_apply (σ : Equiv.Perm (Fin t)) (x y : Fin t → ι) :
    permOpι ι σ x y = if y = x ∘ σ then 1 else 0 := rfl

variable [Fintype ι]

theorem permOpι_mul_apply (σ : Equiv.Perm (Fin t)) (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) (x y : Fin t → ι) :
    (permOpι ι σ * M) x y = M (x ∘ σ) y := by
  simp [Matrix.mul_apply, permOpι_apply]

theorem mul_permOpι_apply (σ : Equiv.Perm (Fin t)) (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) (x y : Fin t → ι) :
    (M * permOpι ι σ) x y = M x (y ∘ ⇑σ⁻¹) := by
  have h : ∀ z : Fin t → ι, y = z ∘ σ ↔ z = y ∘ ⇑σ⁻¹ := fun z =>
    ⟨fun h => by rw [h]; funext c; simp, fun h => by rw [h]; funext c; simp⟩
  simp [Matrix.mul_apply, permOpι_apply, h]

/-- Tensor powers commute with the permutation operators. -/
theorem tpowι_mul_permOpι (σ : Equiv.Perm (Fin t)) (V : Matrix ι ι ℂ) :
    tpowι t V * permOpι ι σ = permOpι ι σ * tpowι t V := by
  ext x y
  rw [permOpι_mul_apply, mul_permOpι_apply, tpowι_apply, tpowι_apply, ← Equiv.prod_comp σ]
  simp

/-- **Weingarten formula** for an index type `ι ≃ Fin d` with `t ≤ d`. -/
theorem groupTwirl_tpowRepι_eq_sum {d : ℕ} (e : ι ≃ Fin d) (ht : t ≤ d) (Z : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    groupTwirl (haarι ι) (tpowRepι t ι) Z =
      ∑ π, (∑ σ, Wg d t π σ * ((permOpι ι σ)ᴴ * Z).trace) • permOpι ι π := by
  let E : (Fin t → ι) ≃ Idx d t := Equiv.arrowCongr (Equiv.refl _) e
  have hE : ∀ x m, E x m = e (x m) := fun _ _ => rfl
  have hP : ∀ σ : Equiv.Perm (Fin t), (permOp d σ).submatrix E E = permOpι ι σ := fun σ => by
    ext x y
    have h : E y = E x ∘ σ ↔ y = x ∘ σ := by
      simp only [funext_iff, Function.comp_apply, hE, EmbeddingLike.apply_eq_iff_eq]
    simp only [Matrix.submatrix_apply, permOp_apply, permOpι_apply, h]
  let Z' : Matrix (Idx d t) (Idx d t) ℂ := Z.submatrix E.symm E.symm
  have hZ : Z'.submatrix E E = Z := by ext; simp [Z']
  have htr : ∀ σ : Equiv.Perm (Fin t), ((permOp d σ)ᴴ * Z').trace = ((permOpι ι σ)ᴴ * Z).trace := fun σ => by
    rw [← hP, ← hZ, conjTranspose_submatrix, submatrix_mul_equiv]
    exact (trace_reindex_equiv E.symm _).symm
  have key : groupTwirl (haarι ι) (tpowRepι t ι) Z = (twirlK t Z').submatrix E E := by
    ext x y
    rw [Matrix.submatrix_apply, twirlK_apply]
    refine Eq.trans ?_ (integral_reindexUG e _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hu : (tpow t ((reindexUG e u : UGι (Fin d)) : Matrix (Fin d) (Fin d) ℂ)).submatrix E E =
        tpowι t (u : Matrix ι ι ℂ) := by
      ext a b
      simp [tpow_apply, tpowι_apply, coe_reindexUG, hE]
    change (tpowι t (u : Matrix ι ι ℂ) * Z * (tpowι t (u : Matrix ι ι ℂ))ᴴ) x y = _
    rw [← hu, ← hZ, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    simp only [Matrix.submatrix_apply]
  rw [key, twirlK_eq_sum_Wg ht]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, htr, ← hP]

omit [Fintype ι] in
/-- If `t ≤ d`, the permutation operators over an index type `ι ≃ Fin d` are linearly independent. -/
theorem eq_zero_of_sum_mul_permOpι {d : ℕ} (e : ι ≃ Fin d) (ht : t ≤ d) {c : Equiv.Perm (Fin t) → ℂ}
    (h : ∀ x y, ∑ σ, c σ * permOpι ι σ x y = 0) (π : Equiv.Perm (Fin t)) : c π = 0 := by
  have hi : Function.Injective (e.symm ∘ Fin.castLE ht) := e.symm.injective.comp (Fin.castLE_injective ht)
  have h' := h (e.symm ∘ Fin.castLE ht) ((e.symm ∘ Fin.castLE ht) ∘ π)
  simpa [permOpι_apply, hi.comp_left.eq_iff] using h'

end Rqc.Weingarten

end
