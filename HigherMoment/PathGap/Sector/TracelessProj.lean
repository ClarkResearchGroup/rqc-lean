import PathGap.Sector.ActionDefs
import RqcLean.Haar.Weingarten.InvariantForm

/-!
# The projections onto the two traceless symmetry types

Let `F` be the swap of `ℂ^β ⊗ ℂ^β`, `n = |β|`, and `ε = ± 1`. `tracelessPart ε` is the orthogonal projection of the
matrices on `ℂ^β ⊗ ℂ^β` onto those with `F Z = Z F = ε Z` and vanishing partial trace (`Rqc.IsTracelessSym ε`).

* `isTracelessSym_tracelessPart`: the image of the projection has the stated symmetry;
* `trace_tracelessPart_mul`: `tr ((Π Z)ᴴ Y) = tr (Zᴴ Y)` for `Y` in the image;
* `sum_trace_tracelessPart`: `∑ tr ((Π e)ᴴ Π e) = n² (n − ε) (n + 3 ε) / 4` over the matrix units `e`, the dimension of
  the image.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The projection `(1 + ε F) / 2` of `ℂ^β ⊗ ℂ^β` onto the vectors of symmetry `ε`. -/
def signProj (β : Type*) [DecidableEq β] (ε : ℂ) : Matrix (β × β) (β × β) ℂ := (1 / 2 : ℂ) • (1 + ε • swapM β)

/-- the matrix `X ⊗ 1 + 1 ⊗ X` -/
def legSum (X : Matrix β β ℂ) : Matrix (β × β) (β × β) ℂ := X ⊗ₖ 1 + 1 ⊗ₖ X

/-- the matrix `X` in the definition of `tracelessPart`, in terms of `R` -/
def legCoeff (ε : ℂ) (R : Matrix β β ℂ) : Matrix β β ℂ :=
  ((Fintype.card β : ℂ) + 2 * ε)⁻¹ • ((2 : ℂ) • R - (((Fintype.card β : ℂ) + ε)⁻¹ * R.trace) • 1)

theorem tracelessPart_eq (ε : ℂ) (Z : Matrix (β × β) (β × β) ℂ) :
    tracelessPart ε Z = signProj β ε * Z * signProj β ε
      - signProj β ε * legSum (legCoeff ε (ptraceRight (signProj β ε * Z * signProj β ε))) * signProj β ε := rfl

omit [Fintype β] in
theorem swapM_eq : swapM β = swapOp := rfl

section Sign

variable {ε : ℂ} (hε : ε = 1 ∨ ε = -1)

include hε

theorem sign_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

theorem star_sign : star ε = ε := by rcases hε with rfl | rfl <;> simp

theorem swap_mul_signProj : swapOp * signProj β ε = ε • signProj β ε := by
  simp only [signProj, swapM_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, twirl2op_swapOp_mul_self, smul_add,
    smul_smul]
  rw [show ε * (1 / 2 * ε) = (1 / 2 : ℂ) by linear_combination (1 / 2 : ℂ) * sign_sq hε, add_comm, mul_comm ε]

theorem signProj_mul_swap : signProj β ε * swapOp = ε • signProj β ε := by
  simp only [signProj, swapM_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, twirl2op_swapOp_mul_self, smul_add,
    smul_smul]
  rw [show ε * (1 / 2 * ε) = (1 / 2 : ℂ) by linear_combination (1 / 2 : ℂ) * sign_sq hε, add_comm, mul_comm ε]

theorem signProj_mul_of_swap {Y : Matrix (β × β) (β × β) ℂ} (hY : swapOp * Y = ε • Y) : signProj β ε * Y = Y := by
  rw [signProj, swapM_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hY, smul_smul, sign_sq hε,
    one_smul, ← two_smul ℂ Y, smul_smul]
  norm_num

theorem mul_signProj_of_swap {Y : Matrix (β × β) (β × β) ℂ} (hY : Y * swapOp = ε • Y) : Y * signProj β ε = Y := by
  rw [signProj, swapM_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hY, smul_smul, sign_sq hε,
    one_smul, ← two_smul ℂ Y, smul_smul]
  norm_num

omit [Fintype β] in
theorem conjTranspose_signProj : (signProj β ε)ᴴ = signProj β ε := by
  simp only [signProj, swapM_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    conjTranspose_swapOp, star_sign hε]
  norm_num

end Sign

theorem swap_mul_legSum (X : Matrix β β ℂ) : swapOp * legSum X = legSum X * swapOp := by
  ext x y
  rw [twirl2op_swapOp_mul_apply, twirl2op_mul_swapOp_apply]
  simp only [legSum, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

theorem ptraceRight_legSum (X : Matrix β β ℂ) :
    ptraceRight (legSum X) = (Fintype.card β : ℂ) • X + X.trace • 1 := by
  rw [legSum, ptraceRight_add, ptraceRight_kronecker, ptraceRight_kronecker, Matrix.trace_one]

theorem ptraceRight_swap_mul_legSum (X : Matrix β β ℂ) : ptraceRight (swapOp * legSum X) = (2 : ℂ) • X := by
  ext i j
  simp only [ptraceRight_apply, twirl2op_swapOp_mul_apply, legSum, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- the compressed matrix `P (X ⊗ 1 + 1 ⊗ X) P` -/
theorem compress_legSum {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (X : Matrix β β ℂ) :
    signProj β ε * legSum X * signProj β ε = (1 / 2 : ℂ) • (legSum X + ε • (swapOp * legSum X)) := by
  have h1 : signProj β ε * legSum X = legSum X * signProj β ε := by
    simp only [signProj, swapM_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, swap_mul_legSum]
  rw [h1, Matrix.mul_assoc, signProj_mul_of_swap hε (swap_mul_signProj hε), ← h1, signProj, swapM_eq, Matrix.smul_mul,
    Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

variable {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (hn : 3 ≤ Fintype.card β)

include hε hn

omit [DecidableEq β] in
theorem card_add_ne : (Fintype.card β : ℂ) + ε ≠ 0 ∧ (Fintype.card β : ℂ) + 2 * ε ≠ 0 := by
  have h3 : (3 : ℝ) ≤ Fintype.card β := by exact_mod_cast hn
  rcases hε with rfl | rfl <;> constructor <;> intro h <;>
    · have := congrArg Complex.re h
      simp at this
      linarith

/-- The image of `tracelessPart ε` consists of matrices with `F Z = Z F = ε Z` and vanishing partial trace. -/
theorem isTracelessSym_tracelessPart (Z : Matrix (β × β) (β × β) ℂ) : IsTracelessSym ε (tracelessPart ε Z) := by
  obtain ⟨h1, h2⟩ := card_add_ne hε hn
  rw [tracelessPart_eq]
  set R := ptraceRight (signProj β ε * Z * signProj β ε)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mul_sub, ← Matrix.mul_assoc, swap_mul_signProj hε, Matrix.smul_mul, smul_sub]
  · simp only [Matrix.sub_mul, Matrix.mul_assoc, signProj_mul_swap hε, Matrix.mul_smul, smul_sub]
  · rw [ptraceRight_sub, compress_legSum hε, ptraceRight_smul, ptraceRight_add, ptraceRight_smul, ptraceRight_legSum,
      ptraceRight_swap_mul_legSum]
    have ht : (legCoeff ε R).trace = ((Fintype.card β : ℂ) + ε)⁻¹ * R.trace := by
      simp only [legCoeff, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul]
      field_simp
      ring
    rw [ht]
    change R - _ = 0
    ext i j
    simp only [legCoeff, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    field_simp
    ring

omit hn in
/-- `tr ((Π Z)ᴴ Y) = tr (Zᴴ Y)` for `Y` with `F Y = Y F = ε Y` and vanishing partial trace. -/
theorem trace_tracelessPart_mul (Z : Matrix (β × β) (β × β) ℂ) {Y : Matrix (β × β) (β × β) ℂ}
    (hY : IsTracelessSym ε Y) : ((tracelessPart ε Z)ᴴ * Y).trace = (Zᴴ * Y).trace := by
  have hP : ∀ M : Matrix (β × β) (β × β) ℂ, ((signProj β ε * M * signProj β ε)ᴴ * Y).trace = (Mᴴ * Y).trace := by
    intro M
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_signProj hε, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, mul_signProj_of_swap hε hY.2.1,
      signProj_mul_of_swap hε hY.1]
  have hX : ∀ X : Matrix β β ℂ, ((legSum X)ᴴ * Y).trace = 0 := by
    intro X
    have hl : ptraceLeft Y = 0 := by ext i j; exact hY.trace_left_left i j
    rw [legSum, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.add_mul, Matrix.trace_add, trace_kronecker_one_mul, trace_one_kronecker_mul,
      hY.2.2, hl, Matrix.mul_zero, Matrix.trace_zero, add_zero]
  rw [tracelessPart_eq, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, hP, hP, hX, sub_zero]

omit hn hε [Fintype β] in
/-- entries of `P` -/
theorem signProj_apply (a b c d : β) : signProj β ε (a, b) (c, d)
      = 1 / 2 * ((1 : Matrix β β ℂ) a c * (1 : Matrix β β ℂ) b d
        + ε * ((1 : Matrix β β ℂ) a d * (1 : Matrix β β ℂ) b c)) := by
  simp only [signProj, swapM, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]

/-- the dimension count: `∑ tr ((Π e)ᴴ Π e) = n² (n − ε) (n + 3 ε) / 4` over the matrix units `e` -/
theorem sum_trace_tracelessPart :
    ∑ x : β × β, ∑ y : β × β, ((tracelessPart ε (Matrix.single x y 1))ᴴ * tracelessPart ε (Matrix.single x y 1)).trace
      = (Fintype.card β : ℂ) ^ 2 * (Fintype.card β - ε) * (Fintype.card β + 3 * ε) / 4 := by
  obtain ⟨h1, h2⟩ := card_add_ne hε hn
  have e1 : ∀ x y : β × β,
      ((tracelessPart ε (Matrix.single x y 1))ᴴ * tracelessPart ε (Matrix.single x y 1)).trace
        = tracelessPart ε (Matrix.single x y 1) x y := fun x y => by
    rw [trace_tracelessPart_mul hε _ (isTracelessSym_tracelessPart hε hn _), Matrix.conjTranspose_single, star_one,
      Matrix.trace_single_mul, one_smul]
  have e2 : ∀ x y p q : β × β, (signProj β ε * Matrix.single x y 1 * signProj β ε : Matrix (β × β) (β × β) ℂ) p q
      = signProj β ε p x * signProj β ε y q := fun x y p q => by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  -- the partial trace `R` of `P e P` for the matrix unit `e = single (a, b) (c, d)`
  have e4 : ∀ a b c d i j : β,
      ptraceRight (signProj β ε * Matrix.single (a, b) (c, d) 1 * signProj β ε) i j
        = 1 / 4 * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) c j * (1 : Matrix β β ℂ) d b
          + ε * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) d j * (1 : Matrix β β ℂ) c b)
          + ε * ((1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) c j * (1 : Matrix β β ℂ) d a)
          + (1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) d j * (1 : Matrix β β ℂ) c a) := by
    intro a b c d i j
    have s1 : ∀ x y : β, ∑ k, (1 : Matrix β β ℂ) y k * (1 : Matrix β β ℂ) k x = (1 : Matrix β β ℂ) y x := fun x y => by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    simp only [ptraceRight_apply, e2, signProj_apply]
    calc _ = ∑ k, 1 / 4 * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) c j
              * ((1 : Matrix β β ℂ) d k * (1 : Matrix β β ℂ) k b)
          + ε * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) d j
              * ((1 : Matrix β β ℂ) c k * (1 : Matrix β β ℂ) k b))
          + ε * ((1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) c j
              * ((1 : Matrix β β ℂ) d k * (1 : Matrix β β ℂ) k a))
          + ε * ε * ((1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) d j
              * ((1 : Matrix β β ℂ) c k * (1 : Matrix β β ℂ) k a))) := Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib, s1, sign_sq hε, one_mul]
  have e5 : ∀ a b c d i j : β,
      legCoeff ε (ptraceRight (signProj β ε * Matrix.single (a, b) (c, d) 1 * signProj β ε)) i j
        = ((Fintype.card β : ℂ) + 2 * ε)⁻¹ * (1 / 2 * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) c j
              * (1 : Matrix β β ℂ) d b
          + ε * ((1 : Matrix β β ℂ) i a * (1 : Matrix β β ℂ) d j * (1 : Matrix β β ℂ) c b)
          + ε * ((1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) c j * (1 : Matrix β β ℂ) d a)
          + (1 : Matrix β β ℂ) i b * (1 : Matrix β β ℂ) d j * (1 : Matrix β β ℂ) c a)
          - ((Fintype.card β : ℂ) + ε)⁻¹ * (1 / 2 * ((1 : Matrix β β ℂ) c a * (1 : Matrix β β ℂ) d b
            + ε * ((1 : Matrix β β ℂ) d a * (1 : Matrix β β ℂ) c b))) * (1 : Matrix β β ℂ) i j) := by
    intro a b c d i j
    have ht : (ptraceRight (signProj β ε * Matrix.single (a, b) (c, d) 1 * signProj β ε)).trace
        = 1 / 2 * ((1 : Matrix β β ℂ) c a * (1 : Matrix β β ℂ) d b
          + ε * ((1 : Matrix β β ℂ) d a * (1 : Matrix β β ℂ) c b)) := by
      have s1 : ∀ x y : β, ∑ k, (1 : Matrix β β ℂ) k x * (1 : Matrix β β ℂ) y k = (1 : Matrix β β ℂ) y x :=
        fun x y => by
          rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, ← Matrix.mul_apply, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, e4]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, s1]
      ring
    simp only [legCoeff, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ht, e4]
    ring
  simp only [Fintype.sum_prod_type, e1]
  simp only [tracelessPart_eq, compress_legSum hε]
  simp only [Matrix.sub_apply, e2, Matrix.smul_apply, Matrix.add_apply, twirl2op_swapOp_mul_apply, legSum,
    Matrix.kroneckerMap_apply, e5, signProj_apply, smul_eq_mul]
  simp only [Matrix.one_apply, mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_irrel]
  field_simp
  rcases hε with rfl | rfl <;> ring

end PathGap

end
