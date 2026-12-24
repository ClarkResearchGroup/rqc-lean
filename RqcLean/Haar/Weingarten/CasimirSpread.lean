import RqcLean.Haar.Weingarten.CasimirBound

/-!
# A lower bound for a Casimir eigenvalue from one weight

The weight of an entry `(I, J)` of an operator on `t` copies is the number of occurrences of each basis index in `I`
minus the number of occurrences in `J`.

* `Rqc.Weingarten.le_casimir_of_weight`: if `casimir X = L X` and the entry `X I J` is not zero, then the weight `m` of
  `(I, J)` satisfies `∑ a, m a ^ 2 + ½ ∑ a, ∑ b, |m a - m b| ≤ L`.
-/

open Matrix

namespace Rqc.Weingarten

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- `‖e_ba Y‖² - ‖e_ab Y‖² = (lam a - lam b) ‖Y‖²` for an operator `Y` of weight `lam`. -/
theorem hsRe_genAct_sub {Y : Matrix (Fin t → ι) (Fin t → ι) ℂ} {lam : ι → ℤ}
    (hw : ∀ I J, Y I J ≠ 0 → ∀ a, weight I J a = lam a) (a b : ι) :
    hsRe (genAct b a Y) (genAct b a Y) - hsRe (genAct a b Y) (genAct a b Y) = ((lam a : ℝ) - lam b) * hsRe Y Y := by
  have h1 := genAct_genAct_sub a b b a Y
  rw [ite_eq_left rfl, ite_eq_left rfl, genAct_self_of_weight hw, genAct_self_of_weight hw] at h1
  have h2 : (Yᴴ * (genAct a b (genAct b a Y) - genAct b a (genAct a b Y))).trace =
      ((lam a : ℂ) - lam b) * (Yᴴ * Y).trace := by
    rw [h1, ← sub_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h3 := congrArg Complex.re h2
  rw [Matrix.mul_sub, Matrix.trace_sub, ← trace_genAct_conjTranspose_mul b a Y (genAct b a Y),
    ← trace_genAct_conjTranspose_mul a b Y (genAct a b Y), Complex.sub_re] at h3
  have h4 : ((lam a : ℂ) - lam b) = (((lam a : ℝ) - lam b : ℝ) : ℂ) := by push_cast; rfl
  rw [h4, Complex.re_ofReal_mul] at h3
  exact h3

/-- **Weight bound for the Casimir operator.** If `casimir X = L X` and `X I J ≠ 0`, then the weight `m` of the entry
`(I, J)` satisfies `∑ a, m a ^ 2 + ½ ∑ a, ∑ b, |m a - m b| ≤ L`. -/
theorem le_casimir_of_weight {X : Matrix (Fin t → ι) (Fin t → ι) ℂ} {L : ℝ} (hX : casimir X = (L : ℂ) • X)
    {I J : Fin t → ι} (h : X I J ≠ 0) :
    ∑ a, (weight I J a : ℝ) ^ 2 + (∑ a, ∑ b, |(weight I J a : ℝ) - weight I J b|) / 2 ≤ L := by
  set lam := weight I J with hlam
  set Y := weightPart lam X with hY
  have hw : ∀ I' J', Y I' J' ≠ 0 → ∀ a, weight I' J' a = lam a := fun I' J' h0 => by
    by_contra hne
    exact h0 (by simp [hY, weightPart, hne])
  have hY0 : Y ≠ 0 := fun h0 => h (by
    have := congrFun (congrFun h0 I) J
    simpa [hY, weightPart, hlam] using this)
  have hS : 0 < hsRe Y Y := hsRe_self_pos hY0
  have hcY : casimir Y = (L : ℂ) • Y := by
    rw [hY, casimir_weightPart, hX]
    ext I' J'
    simp [weightPart]
  set N : ι → ι → ℝ := fun a b => hsRe (genAct a b Y) (genAct a b Y) with hN
  have hN0 : ∀ a b, 0 ≤ N a b := fun a b => hsRe_self_nonneg _
  have hsum : ∑ a, ∑ b, N b a = L * hsRe Y Y := by
    have h1 : (Yᴴ * casimir Y).trace = (L : ℂ) * (Yᴴ * Y).trace := by
      rw [hcY, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul] at h2
    rw [hsRe, ← h2]
    simp only [casimir, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, hN, hsRe, trace_genAct_conjTranspose_mul]
  have hsum' : ∑ a, ∑ b, N a b = L * hsRe Y Y := by rw [Finset.sum_comm]; exact hsum
  have hdiag : ∀ a, N a a = (lam a : ℝ) ^ 2 * hsRe Y Y := fun a => by
    have h1 : genAct a a Y = (((lam a : ℝ) : ℂ)) • Y := by rw [genAct_self_of_weight hw]; simp
    simp only [hN, h1, hsRe, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
    ring
  have hterm : ∀ a b, (if a = b then (lam a : ℝ) ^ 2 * hsRe Y Y else 0) + |(lam a : ℝ) - lam b| / 2 * hsRe Y Y ≤
      (N a b + N b a) / 2 := fun a b => by
    split_ifs with hab
    · subst hab; rw [hdiag, sub_self, abs_zero]; linarith
    · have h1 := hsRe_genAct_sub hw a b
      have h2 : |(lam a : ℝ) - lam b| * hsRe Y Y = |N b a - N a b| := by
        simp only [hN]; rw [h1, abs_mul, abs_of_pos hS]
      have h3 : |N b a - N a b| ≤ N a b + N b a :=
        abs_sub_le_iff.mpr ⟨by linarith [hN0 a b], by linarith [hN0 b a]⟩
      linarith
  have h5 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm a b
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul] at h5
  rw [hsum, hsum'] at h5
  refine le_of_mul_le_mul_right ?_ hS
  linarith

end Rqc.Weingarten
