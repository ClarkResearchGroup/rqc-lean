import PathGap.Brickwork
import PathGap.Main
import PathGap.Qubit.Full
import Designs.Model.PathGapStatement

/-!
# The value of the path gap

The library `PathGap` (`HigherMoment/PathGap/`) computes the gap of the path Hamiltonian for every local dimension
`q ≥ 2`. Its definitions agree with those of `Designs/Model/PathGapStatement.lean`, so its lower bound
`(q − 1)² / (q² + 1)` can be used for the parameter `Δ` of the middle theorems of this library.

## Main results

* `pathGapAt_value`: the inequality of the library `PathGap` at one order and one length, with the constant
  `(q − 1)² / (q² + 1)`, for every order and every length `n ≥ 2`;
* **`pathGapGe_value`**: the path inequality `PathGapGe q k Δ` with `Δ = (q − 1)² / (q² + 1)`, for every `k`;
* `pathGapGe_value_pos`, `one_fifth_le_pathGapGe_value`: this `Δ` is positive, and at least its value `1/5` at `q = 2`;
* `exists_pathGapGe`: one `γ > 0`, depending only on `q`, with `PathGapGe q k γ` for every `k`;
* `brickworkBound_two_overlap`: `‖E_even E_odd − G‖ ≤ 2 overlap(q) = 2 q / (q² + 1)` for the two layers of brickwork
  on the path, for `q ≥ 2` and all orders and lengths.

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

/-! ## The brickwork bound on the path -/

/-- The brickwork bound is monotone in the constant. -/
theorem brickworkBound_mono {q t n : ℕ} {c c' : ℝ} (h : PathGap.BrickworkBound q t n c) (hc : 0 ≤ c) (hcc' : c ≤ c') :
    PathGap.BrickworkBound q t n c' := fun X =>
  (h X).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcc' 2) (Rqc.hsRe_self_nonneg X))

/-- **The brickwork bound with a constant that does not depend on the length**: `‖E_even E_odd − G‖ ≤ 2 overlap(q)` for
`q ≥ 2`, every order `t` and every length `n ≥ 2`. -/
theorem brickworkBound_two_overlap {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (t : ℕ) :
    PathGap.BrickworkBound q t n (2 * PathGap.overlap q) := by
  rcases hq.eq_or_lt with rfl | h3
  · by_cases h : n = 3
    · subst h
      refine brickworkBound_mono (PathGap.Qubit.brickworkBound_three_half t) (by norm_num) ?_
      rw [PathGap.two_mul_overlap_two]
      norm_num
    · refine brickworkBound_mono (PathGap.Qubit.brickworkBound_two_cos hn h t)
        (PathGap.Qubit.four_fifths_cos_nonneg hn) ?_
      rw [PathGap.two_mul_overlap_two]
      linarith only [Real.cos_le_one (Real.pi / (n : ℝ))]
  · refine brickworkBound_mono (PathGap.brickworkChainTheorem q t hq (PathGap.threeSiteTheorem q t h3) n hn) ?_ ?_
    · have h := Rqc.two_mul_cos_path_nonneg (N := n - 1) (by omega) (PathGap.overlap_nonneg q)
      rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h
    · exact mul_le_of_le_one_right (mul_nonneg zero_le_two (PathGap.overlap_nonneg q)) (Real.cos_le_one _)

end StrongKDesign

end
