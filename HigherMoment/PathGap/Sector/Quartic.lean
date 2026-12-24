import PathGap.Sector.QuarticDefect
import PathGap.Sector.QuarticWeights
import PathGap.Sector.GramDefs

/-!
# The fourth-order bounds

Let `v` be a unit vector in a representation of the matrices on `ℂ^α ⊗ ℂ^β`, `a = |α| ≥ 1`, `n = |β| ≥ 4`, that is
killed by the matrices `B ⊗ 1` and `1 ⊗ Y` and is an eigenvector of the Casimir operator with eigenvalue `L`. The two
weights `tS = R.weightS v` and `tA = R.weightA v` of its second moments satisfy `tS + tA ≤ boundOne a n L` and
`(n/4 − 1) tS + (n/4 + 1) tA ≤ (n/4) boundOne a n L + boundTwo a n L`.

* `quartic_arith`: the scalar inequalities;
* `quarticBounds`: the theorem.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

/-- The scalar inequalities behind the fourth-order bounds. Here `S` is the total of the second moments, `D` the
expectation of the swap, `ρ` the squared norm of the partial trace, `u` the squared norm of the traceless doubly
antisymmetric part. -/
theorem quartic_arith {a n L S D ρ u : ℝ} (ha : 0 < a) (hn : 4 ≤ n) (hu : 0 ≤ u)
    (hS : (L ^ 2 - S) / 2 + 3 / 4 * (a * n) * L - (n / a + a / n) * L = u)
    (hD : a * L - (n / 2 * u + n ^ 2 / (2 * a) * L) ≤ D) (hρ : L ^ 2 / n ≤ ρ) :
    ((S + 1 * D) / 2 - (ρ - L ^ 2 / (2 * (n + 1))) / (n + 2 * 1))
        + ((S + -1 * D) / 2 - (ρ - L ^ 2 / (2 * (n + -1))) / (n + 2 * -1)) ≤ boundOne a n L ∧
      (n / 4 - 1) * ((S + 1 * D) / 2 - (ρ - L ^ 2 / (2 * (n + 1))) / (n + 2 * 1))
        + (n / 4 + 1) * ((S + -1 * D) / 2 - (ρ - L ^ 2 / (2 * (n + -1))) / (n + 2 * -1)) ≤
        n / 4 * boundOne a n L + boundTwo a n L := by
  have h0 : n ≠ 0 := by linarith
  have h1 : n + 1 ≠ 0 := by linarith
  have h2 : n + 2 ≠ 0 := by linarith
  have h3 : n - 1 ≠ 0 := by linarith
  have h4 : n - 2 ≠ 0 := by linarith
  have h5 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have hSe : S = L ^ 2 + 3 / 2 * (a * n) * L - 2 * (n / a + a / n) * L - 2 * u := by linarith
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ, 0 ≤ σ ∧ ρ = L ^ 2 / n + σ := ⟨ρ - L ^ 2 / n, by linarith, by ring⟩
  have hw : 0 ≤ σ / (n + 2) + σ / (n - 2) :=
    add_nonneg (div_nonneg hσ (by linarith)) (div_nonneg hσ (by linarith))
  have hw' : 0 ≤ (n / 4 - 1) * (σ / (n + 2)) + (n / 4 + 1) * (σ / (n - 2)) :=
    add_nonneg (mul_nonneg (by linarith) (div_nonneg hσ (by linarith)))
      (mul_nonneg (by linarith) (div_nonneg hσ (by linarith)))
  constructor
  · have e : boundOne a n L - (((S + 1 * D) / 2 - (L ^ 2 / n + σ - L ^ 2 / (2 * (n + 1))) / (n + 2 * 1))
        + ((S + -1 * D) / 2 - (L ^ 2 / n + σ - L ^ 2 / (2 * (n + -1))) / (n + 2 * -1)))
        = 2 * u + (σ / (n + 2) + σ / (n - 2)) := by
      rw [hSe, boundOne, kappa, mul_one, mul_neg_one, ← sub_eq_add_neg, ← sub_eq_add_neg]
      field_simp
      ring
    linarith
  · have e : n / 4 * boundOne a n L + boundTwo a n L
        - ((n / 4 - 1) * ((S + 1 * D) / 2 - (L ^ 2 / n + σ - L ^ 2 / (2 * (n + 1))) / (n + 2 * 1))
        + (n / 4 + 1) * ((S + -1 * D) / 2 - (L ^ 2 / n + σ - L ^ 2 / (2 * (n + -1))) / (n + 2 * -1)))
        = (D - (a * L - (n / 2 * u + n ^ 2 / (2 * a) * L)))
          + ((n / 4 - 1) * (σ / (n + 2)) + (n / 4 + 1) * (σ / (n - 2))) := by
      rw [hSe, boundOne, boundTwo, kappa, gammaC, mul_one, mul_neg_one, ← sub_eq_add_neg, ← sub_eq_add_neg]
      field_simp
      ring
    linarith

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The fourth-order bounds for the weights `R.weightS v` (symmetric) and `R.weightA v` (antisymmetric). The hypotheses
are: `v` is a unit vector (`hv`), it is killed by the matrices `B ⊗ 1` (`hA`) and `1 ⊗ Y` (`hB`), it is an eigenvector
of the Casimir operator with eigenvalue `L` (`hL`), `α` is nonempty and `|β| ≥ 4` (`hβ`). -/
theorem quarticBounds [Nonempty α] (hβ : 4 ≤ Fintype.card β) (R : LieRep (α × β) W) {v : W} {L : ℝ}
    (hv : ‖v‖ = 1) (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix β β ℂ)) v = 0)
    (hB : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) (hL : R.casimir v = (L : ℂ) • v) :
    QuarticBounds (Fintype.card α) (Fintype.card β) L (R.weightS v) (R.weightA v) := by
  rw [← R.weight_one, ← R.weight_neg_one]
  have h := R.unitFamily hv hA hB hL
  have hn : (4 : ℝ) ≤ Fintype.card β := by exact_mod_cast hβ
  have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  have ha : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hq := h.quad_ge
  have hc := h.sum_contract_quad_le
  rw [h.sum_sq_quad] at hq hc
  obtain ⟨b1, b2⟩ := quartic_arith ha hn (sub_nonneg.2 hq) rfl
    ((sub_le_sub_left hc _).trans h.swap_ge) h.sum_partial_ge
  have e1 := R.weight_eq h hB (ε := 1) (by norm_num) (by linarith) (by linarith)
  have e2 := R.weight_eq h hB (ε := -1) (by norm_num) (by linarith) (by linarith)
  have h0 : ∀ ε, 0 ≤ R.weight ε v := fun ε => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  refine ⟨h0 1, h0 (-1), ?_, ?_⟩
  · rw [e1, e2]; exact b1
  · rw [e1, e2]; exact b2

end PathGap

end
