import PathGap.Main
import PathGap.Qubit.Full
import StrongKDesign.Middle.PathGap

/-!
# The value of the path gap

The library `PathGap` (`HigherMoment/PathGap/`) computes the gap of the path Hamiltonian for every local dimension
`q ≥ 2`. Its definitions agree with those of `StrongKDesign/Middle/PathGap.lean`, so its lower bound
`(q − 1)² / (q² + 1)` can be used for the parameter `Δ` of the middle theorems of this library.

## Main results

* `pathGapAt_value`: the inequality of the library `PathGap` at one order and one length, with the constant
  `(q − 1)² / (q² + 1)`, for every order and every length `n ≥ 2`;
* **`pathGapGe_value`**: the path inequality `PathGapGe q k Δ` with `Δ = (q − 1)² / (q² + 1)`, for every `k`;
* `pathGapGe_value_pos`, `one_fifth_le_pathGapGe_value`: this `Δ` is positive, and at least its value `1/5` at `q = 2`;
* `exists_pathGapGe`: one `γ > 0`, depending only on `q`, with `PathGapGe q k γ` for every `k`.

The constant is the best one for `k ≥ 2`: `PathGap.pathGapTheorem` and `PathGap.Qubit.qubitPathGapTheorem`. For qubits
the gap of the path on three sites is an exception to the formula for general length, but it is larger than `1/5`.
-/

noncomputable section

namespace StrongKDesign

/-- **The path inequality at one order and one length**, with the constant `(q − 1)² / (q² + 1)`. For `q ≥ 3`, and for
`q = 2` at orders at most `3`, it follows from the three-site bound; for `q = 2` at higher orders from the exact gap. -/
theorem pathGapAt_value {q : ℕ} (hq : 2 ≤ q) (t : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    PathGap.PathGapAt q t n (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) := by
  rw [← PathGap.one_sub_two_overlap q]
  have key : PathGap.ThreeSiteBound q t → PathGap.PathGapAt q t n (1 - 2 * PathGap.overlap q) := fun h3 => by
    refine (PathGap.chainTheorem q t hq h3 n hn).mono ?_
    have hr : 0 ≤ 2 * PathGap.overlap q := mul_nonneg zero_le_two (PathGap.overlap_nonneg q)
    linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / n)) hr]
  rcases hq.eq_or_lt with rfl | hq3
  · rcases Nat.lt_or_ge t 4 with h4 | h4
    · exact key (PathGap.threeSiteBound_two (by omega))
    · have h : PathGap.PathGapAt 2 t n (1 - PathGap.qubitCos n t) :=
        (PathGap.Qubit.qubitGapTheorem t n (by omega) hn).1
      refine h.mono ?_
      rw [PathGap.two_mul_overlap_two]
      linarith only [PathGap.qubitCos_le n t]
  · exact key (PathGap.threeSiteTheorem q t hq3)

/-- **The path inequality with the constant `(q − 1)² / (q² + 1)`**, for `q ≥ 2`, all orders and all lengths. -/
theorem pathGapGe_value {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    PathGapGe q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) :=
  fun r _ _ _ hb => pathGapAt_value hq r hb

/-- The constant of `pathGapGe_value` is at least `1/5`, its value for qubits. -/
theorem one_fifth_le_pathGapGe_value {q : ℕ} (hq : 2 ≤ q) :
    1 / 5 ≤ ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (by linarith only [h2] : (0 : ℝ) ≤ 2 * q - 1) (sub_nonneg.2 h2)]

/-- The constant of `pathGapGe_value` is positive. -/
theorem pathGapGe_value_pos {q : ℕ} (hq : 2 ≤ q) : 0 < ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) :=
  (by norm_num : (0 : ℝ) < 1 / 5).trans_le (one_fifth_le_pathGapGe_value hq)

/-- A positive lower bound on the path gap that depends only on `q`, not on the order `k`. -/
theorem exists_pathGapGe {q : ℕ} (hq : 2 ≤ q) : ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, PathGapGe q k γ :=
  ⟨_, pathGapGe_value_pos hq, pathGapGe_value hq⟩

end StrongKDesign

end
