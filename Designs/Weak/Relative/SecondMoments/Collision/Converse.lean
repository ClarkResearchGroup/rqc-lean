import Designs.Operational.Relative
import Results.Weak.Relative.Anticoncentration
import RqcLean.Haar.Twirl2

/-!
# The collision probability of Haar and of relative-error designs

* `meanCollisionHaar`: the mean collision probability of a Haar random unitary is `2/(q^n + 1)`.
* `collisionOfRelativeDesign`: a weak 2-design with relative error `ε` has mean collision probability at most `1 + ε`
  times the Haar value, on every computational basis input.

## Proof

The mean collision probability is the sum over the outcomes `y` of `E |U_yx|⁴` (`meanCollision_eq_sum`).

* For Haar, `E |U_yx|⁴` is the entry at `(y, y)` of the degree-two twirl of `|x⟩⟨x|`, which is `2/(D(D + 1))` for
  `D = q^n ≥ 2` (`integral_haar_norm_pow_four`). If `D = 1`, then `|U_xx| = 1`.
* For any ensemble, `E |U_yx|⁴` is the quadratic form `formAvg` of the two-copy Choi matrix at a basis vector
  (`formAvg_basis`), and relative error bounds every such form by `1 + ε` times its Haar value.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign (Reg UG haar)
open StrongKDesign (PReg formAvg secForm)

variable {n q : ℕ}

theorem meanCollision_eq_sum (ν : Measure (UG (Reg n q))) [IsFiniteMeasure ν] (x : Reg n q) :
    ApproxDesign.meanCollision ν x =
      ∑ y, ∫ U : UG (Reg n q), ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4 ∂ν := by
  have hU : Continuous fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ) := continuous_subtype_val
  unfold ApproxDesign.meanCollision
  exact integral_finsetSum _ fun y _ => Rqc.integrable_of_continuous ν ((hU.matrix_elem y x).norm.pow 4)

/-! ## The Haar value -/

private theorem twirl_coeff {D : ℂ} (h0 : D ≠ 0) (h1 : D + 1 ≠ 0) (h2 : D - 1 ≠ 0) :
    (D * 1 ^ 2 - 1) / (D * (D ^ 2 - 1)) * 1 + (D * 1 - 1 ^ 2) / (D * (D ^ 2 - 1)) * 1 = 2 / (D * (D + 1)) := by
  have h3 : D ^ 2 - 1 = (D - 1) * (D + 1) := by ring
  have h : 2 / (D * (D + 1)) = 2 * (D - 1) / (D * (D ^ 2 - 1)) := by
    rw [h3, div_eq_div_iff (mul_ne_zero h0 h1) (mul_ne_zero h0 (mul_ne_zero h2 h1))]
    ring
  rw [h]
  generalize D * (D ^ 2 - 1) = T
  ring

/-- `E |U_yx|⁴ = 2/(D(D + 1))` for Haar in dimension `D ≥ 2`. -/
theorem integral_haar_norm_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι] (hD : 2 ≤ Fintype.card ι) (y x : ι) :
    ∫ U : UG ι, ‖(U : Matrix ι ι ℂ) y x‖ ^ 4 ∂haar ι =
      2 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  have hcj : ∀ U : UG ι, Rqc.cjι U (Matrix.single x x (1 : ℂ)) y y = ((‖(U : Matrix ι ι ℂ) y x‖ ^ 2 : ℝ) : ℂ) := by
    intro U
    show ((U : Matrix ι ι ℂ) * Matrix.single x x (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ) y y = _
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · intro j _ hj
      rw [Matrix.mul_single_apply_of_ne (1 : ℂ) x x y j hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hpt : ∀ U : UG ι, ((‖(U : Matrix ι ι ℂ) y x‖ ^ 4 : ℝ) : ℂ) =
      (Rqc.cjι U (Matrix.single x x (1 : ℂ)) ⊗ₖ Rqc.cjι U (Matrix.single x x (1 : ℂ))) (y, y) (y, y) := by
    intro U
    show _ = Rqc.cjι U (Matrix.single x x (1 : ℂ)) y y * Rqc.cjι U (Matrix.single x x (1 : ℂ)) y y
    rw [hcj, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by ring)
  have hint : ((∫ U : UG ι, ‖(U : Matrix ι ι ℂ) y x‖ ^ 4 ∂haar ι : ℝ) : ℂ) =
      Rqc.twirl2ι ι (Matrix.single x x (1 : ℂ)) (y, y) (y, y) := by
    rw [← integral_complex_ofReal]
    show _ = ∫ U : UG ι, (Rqc.cjι U (Matrix.single x x (1 : ℂ)) ⊗ₖ
      Rqc.cjι U (Matrix.single x x (1 : ℂ))) (y, y) (y, y) ∂haar ι
    exact integral_congr_ae (.of_forall hpt)
  have hs : (Rqc.swapOp : Matrix (ι × ι) (ι × ι) ℂ) (y, y) (y, y) = 1 := by
    simp [Rqc.swapOp]
  have hX : Matrix.single x x (1 : ℂ) * Matrix.single x x (1 : ℂ) = Matrix.single x x (1 : ℂ) := by
    rw [Matrix.single_mul_single_same, one_mul]
  have ht : (Matrix.single x x (1 : ℂ)).trace = 1 := Matrix.trace_single_eq_same x 1
  have h0 : (Fintype.card ι : ℂ) ≠ 0 := Rqc.natCast_ne_zero_of_two_le hD
  have h1 : (Fintype.card ι : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  have h2 : (Fintype.card ι : ℂ) - 1 ≠ 0 := by
    refine sub_ne_zero.2 ?_
    exact_mod_cast (by omega : Fintype.card ι ≠ 1)
  refine Complex.ofReal_injective ?_
  rw [hint, Rqc.twirl2ι_eq _ hD, hX, ht]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, hs, smul_eq_mul]
  refine (twirl_coeff h0 h1 h2).trans ?_
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat]

/-- **The Haar value of the mean collision probability** is `2/(q^n + 1)`. -/
theorem meanCollisionHaar : ApproxDesign.MeanCollisionHaar := by
  intro n q x
  have hc : (q : ℝ) ^ n = (Fintype.card (Reg n q) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hpos : 0 < Fintype.card (Reg n q) := Fintype.card_pos_iff.2 ⟨x⟩
  rw [hc, meanCollision_eq_sum]
  by_cases hD : 2 ≤ Fintype.card (Reg n q)
  · have h0 : (Fintype.card (Reg n q) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    rw [Finset.sum_congr rfl fun y _ => integral_haar_norm_pow_four hD y x, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_div_assoc, mul_div_mul_left _ _ h0]
  · have hsub : Subsingleton (Reg n q) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have h1 : ∀ U : UG (Reg n q), ‖(U : Matrix (Reg n q) (Reg n q) ℂ) x x‖ ^ 4 = 1 := by
      intro U
      have h := congrFun (congrFun (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup U.2) x) x
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ x, Matrix.one_apply_eq, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      have h' : ‖(U : Matrix (Reg n q) (Reg n q) ℂ) x x‖ ^ 2 = 1 :=
        Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h', one_pow]
    have hc1 : Fintype.card (Reg n q) = 1 := by omega
    rw [Fintype.sum_subsingleton _ x, hc1, Nat.cast_one]
    have h2 : ∫ U : UG (Reg n q), ‖(U : Matrix (Reg n q) (Reg n q) ℂ) x x‖ ^ 4 ∂haar (Reg n q) = 1 := by
      simp only [h1, integral_const, probReal_univ, one_smul]
    rw [h2]
    norm_num

/-! ## The converse -/

/-- The index of the entry `U_yx U_yx` of `U ⊗ U`, in the sector `(2, 0)`. -/
def twinIdx (y x : Reg n q) : PReg n q 2 0 × PReg n q 2 0 := ((fun _ => y, Fin.elim0), (fun _ => x, Fin.elim0))

theorem secForm_basis (y x : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    secForm (Pi.single (twinIdx y x) (1 : ℂ)) U = U y x * U y x := by
  unfold StrongKDesign.secForm
  rw [Finset.sum_eq_single (twinIdx y x)]
  · rw [Pi.single_eq_same, star_one, one_mul]
    show (∏ _i : Fin 2, U y x) * ∏ j : Fin 0, star (U (Fin.elim0 j) (Fin.elim0 j)) = U y x * U y x
    rw [Fin.prod_univ_two, Fin.prod_univ_zero, mul_one]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `E |U_yx|⁴` is the quadratic form of the two-copy Choi matrix at a basis vector. -/
theorem formAvg_basis (ν : Measure (UG (Reg n q))) (y x : Reg n q) :
    formAvg ν (Pi.single (twinIdx y x) (1 : ℂ)) =
      ∫ U : UG (Reg n q), ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4 ∂ν := by
  unfold StrongKDesign.formAvg
  refine integral_congr_ae (.of_forall fun U => ?_)
  show Complex.normSq (secForm (Pi.single (twinIdx y x) (1 : ℂ)) (U : Matrix (Reg n q) (Reg n q) ℂ)) =
    ‖(U : Matrix (Reg n q) (Reg n q) ℂ) y x‖ ^ 4
  rw [secForm_basis, Complex.normSq_mul, Complex.normSq_eq_norm_sq]
  ring

/-- **Relative error bounds the collision probability**: a weak 2-design with relative error `ε` has mean collision
probability at most `1 + ε` times the Haar value. -/
theorem collisionOfRelativeDesign : ApproxDesign.CollisionOfRelativeDesign := by
  intro n q ν x ε h
  have hν : IsProbabilityMeasure ν := h.1
  have hx : Nonempty (Reg n q) := ⟨x⟩
  have hH : ApproxDesign.meanCollision (haar (Reg n q)) x = 2 / ((q : ℝ) ^ n + 1) := meanCollisionHaar n q x
  rw [← hH, meanCollision_eq_sum ν x, meanCollision_eq_sum (haar (Reg n q)) x, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hy := (StrongKDesign.formAvg_bounds_of_isRelativeDesign (t := 2) h le_rfl
    (Pi.single (twinIdx y x) (1 : ℂ))).2
  rw [formAvg_basis ν, formAvg_basis (haar (Reg n q))] at hy
  exact hy

end BlockEquilibration.Collision

end
