import RqcLean.Haar.Weingarten.CasimirRows
import RqcLean.Matrix.HilbertSchmidt.Norm

/-!
# The quadratic form of a contraction

A contraction traces out a tensor factor `κ` between the row index and the column index of a matrix `Y` and puts back
the normalised identity. The factor may sit in different places of the row index and of the column index. The quadratic
form `⟨Y, contraction of Y⟩` is `1 / |κ|` times the squared norm of the traced matrix.

## Main results

* `hsRe_contraction`: this formula, for two decompositions `I ≃ κ × P`, one for the rows and one for the columns;
* `splitCopy e u`: a configuration of `t + 1` copies of `ι ≃ κ × σ` is a value of `κ` in copy `u`, a configuration of
  `t` copies, and a value of `σ`; the `t` copies are the last ones after the exchange of the copies `0` and `u`;
* **`hsRe_regionPairProj_eq`**: the quadratic form of the contraction of row copy `u` with column copy `v`.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

/-- **The quadratic form of a contraction.** -/
theorem hsRe_contraction {I κ P : Type*} [Fintype I] [Fintype κ] [DecidableEq κ] [Fintype P] (E E' : I ≃ κ × P)
    (Y Z : Matrix I I ℂ) (r : ℝ) (hZ : ∀ c p c' p', Z (E.symm (c, p)) (E'.symm (c', p')) =
      if c = c' then (r : ℂ) * ∑ d, Y (E.symm (d, p)) (E'.symm (d, p')) else 0) :
    hsRe Y Z = r * ∑ p : P, ∑ p' : P, ‖∑ c, Y (E.symm (c, p)) (E'.symm (c, p'))‖ ^ 2 := by
  have h1 : (Yᴴ * Z).trace = ∑ p : P, ∑ p' : P, ∑ c : κ, ∑ c' : κ,
      star (Y (E.symm (c, p)) (E'.symm (c', p'))) * Z (E.symm (c, p)) (E'.symm (c', p')) := by
    rw [trace_conjTranspose_mul_eq_sum, Fintype.sum_prod_type, ← E.symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc _ = ∑ c : κ, ∑ p' : P, ∑ c' : κ,
          star (Y (E.symm (c, p)) (E'.symm (c', p'))) * Z (E.symm (c, p)) (E'.symm (c', p')) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← E'.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      _ = _ := Finset.sum_comm
  have h2 : ∀ p p', ∑ c : κ, ∑ c' : κ,
      star (Y (E.symm (c, p)) (E'.symm (c', p'))) * Z (E.symm (c, p)) (E'.symm (c', p')) =
        ((r * ‖∑ c, Y (E.symm (c, p)) (E'.symm (c, p'))‖ ^ 2 : ℝ) : ℂ) := by
    intro p p'
    have h3 : ∀ c : κ, ∑ c' : κ, star (Y (E.symm (c, p)) (E'.symm (c', p'))) * Z (E.symm (c, p)) (E'.symm (c', p')) =
        star (Y (E.symm (c, p)) (E'.symm (c, p'))) * ((r : ℂ) * ∑ d, Y (E.symm (d, p)) (E'.symm (d, p'))) := by
      intro c
      simp only [hZ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [h3]
    rw [← Finset.sum_mul, ← star_sum, mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hsRe, h1]
  simp only [h2]
  rw [Finset.mul_sum]
  simp only [← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]

section Copies

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {t : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- **Splitting off a tensor factor of copy `u`** of `t + 1` copies: exchange the copies `0` and `u`, and split copy
`0`. -/
def splitCopy (e : ι ≃ κ × σ) (u : Fin (t + 1)) : (Fin (t + 1) → ι) ≃ κ × ((Fin t → ι) × σ) where
  toFun J := ((e (J u)).1, (fun j => J (Equiv.swap 0 u j.succ), (e (J u)).2))
  invFun y j := (Fin.cons (e.symm (y.1, y.2.2)) y.2.1 : Fin (t + 1) → ι) (Equiv.swap 0 u j)
  left_inv J := by
    have h : (Fin.cons (J u) (fun j : Fin t => J (Equiv.swap 0 u j.succ)) : Fin (t + 1) → ι) =
        fun j => J (Equiv.swap 0 u j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, Equiv.swap_apply_left]
      · rw [Fin.cons_succ]
    funext j
    change (Fin.cons (e.symm ((e (J u)).1, (e (J u)).2)) (fun j : Fin t => J (Equiv.swap 0 u j.succ)) :
      Fin (t + 1) → ι) (Equiv.swap 0 u j) = J j
    rw [Prod.mk.eta, Equiv.symm_apply_apply, h]
    exact congrArg J (Equiv.swap_apply_self 0 u j)
  right_inv y := by
    obtain ⟨c, J, w⟩ := y
    have h0 : (Fin.cons (e.symm (c, w)) J : Fin (t + 1) → ι) (Equiv.swap 0 u u) = e.symm (c, w) := by
      rw [Equiv.swap_apply_right, Fin.cons_zero]
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
    · change (e ((Fin.cons (e.symm (c, w)) J : Fin (t + 1) → ι) (Equiv.swap 0 u u))).1 = c
      rw [h0, Equiv.apply_symm_apply]
    · change (Fin.cons (e.symm (c, w)) J : Fin (t + 1) → ι) (Equiv.swap 0 u (Equiv.swap 0 u j.succ)) = J j
      rw [Equiv.swap_apply_self, Fin.cons_succ]
    · change (e ((Fin.cons (e.symm (c, w)) J : Fin (t + 1) → ι) (Equiv.swap 0 u u))).2 = w
      rw [h0, Equiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
theorem splitCopy_symm_apply (e : ι ≃ κ × σ) (u : Fin (t + 1)) (c : κ) (p : (Fin t → ι) × σ) (j : Fin (t + 1)) :
    (splitCopy e u).symm (c, p) j = (Fin.cons (e.symm (c, p.2)) p.1 : Fin (t + 1) → ι) (Equiv.swap 0 u j) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
theorem splitCopy_symm_apply_self (e : ι ≃ κ × σ) (u : Fin (t + 1)) (c : κ) (p : (Fin t → ι) × σ) :
    (splitCopy e u).symm (c, p) u = e.symm (c, p.2) := by
  rw [splitCopy_symm_apply, Equiv.swap_apply_right, Fin.cons_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- Changing the factor `κ` of copy `u`. -/
theorem setRegion_splitCopy_symm (e : ι ≃ κ × σ) (u : Fin (t + 1)) (c d : κ) (p : (Fin t → ι) × σ) :
    setRegion e ((splitCopy e u).symm (d, p)) u c = (splitCopy e u).symm (c, p) := by
  funext j
  rcases eq_or_ne j u with rfl | hj
  · rw [setRegion_self, splitCopy_symm_apply_self, splitCopy_symm_apply_self, Equiv.apply_symm_apply]
  · have hne : Equiv.swap 0 u j ≠ 0 := fun h => hj (by
      rw [← Equiv.swap_apply_self 0 u j, h, Equiv.swap_apply_left])
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 hne
    rw [setRegion, Function.update_of_ne hj, splitCopy_symm_apply, splitCopy_symm_apply, ← hi, Fin.cons_succ,
      Fin.cons_succ]

omit [DecidableEq ι] [DecidableEq σ] in
/-- **The quadratic form of the contraction of row copy `u` with column copy `v`.** -/
theorem hsRe_regionPairProj_eq (e : ι ≃ κ × σ) (u v : Fin (t + 1))
    (Y : Matrix (Fin (t + 1) → ι) (Fin (t + 1) → ι) ℂ) :
    hsRe Y (regionPairProj e u v Y) = (Fintype.card κ : ℝ)⁻¹ * ∑ p : (Fin t → ι) × σ, ∑ p' : (Fin t → ι) × σ,
      ‖∑ c, Y ((splitCopy e u).symm (c, p)) ((splitCopy e v).symm (c, p'))‖ ^ 2 := by
  refine hsRe_contraction (splitCopy e u) (splitCopy e v) Y _ _ fun c p c' p' => ?_
  rw [regionPairProj_apply, splitCopy_symm_apply_self, splitCopy_symm_apply_self, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [setRegion_splitCopy_symm, Complex.ofReal_inv, Complex.ofReal_natCast]

end Copies

end Rqc.Weingarten

end
