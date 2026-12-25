import PathGap.Brickwork
import PathGap.MainStatement
import PathGap.Main
import PathGap.Qubit.Full
import StrongKDesign.Middle.PathGapSanity

/-!
# The value of the path gap

The library `PathGap` (`HigherMoment/PathGap/`) computes the gap of the path Hamiltonian for every local dimension
`q ≥ 2`. Its definitions agree with those of `StrongKDesign/Middle/PathGap.lean`, so its value is the value of
`StrongKDesign.pathGap`, the constant in the middle theorems of this library.

## Main results

* `pathGap_eq_pathGap`: `StrongKDesign.pathGap q k = PathGap.pathGap q k`;
* **`pathGap_eq`**: `pathGap q k = (q − 1)² / (q² + 1)` for `q ≥ 2` and `k ≥ 2`; it does not depend on `k`;
* `pathGapGe_value`: the path inequality `PathGapGe q k Δ` with this `Δ`, for every `k`;
* `exists_pathGapGe`: one `γ > 0`, depending only on `q`, with `PathGapGe q k γ` for every `k`;
* `brickworkBound_two_overlap`: `‖E_even E_odd − G‖ ≤ 2 overlap(q) = 2 q / (q² + 1)` for the two layers of brickwork
  on the path, for `q ≥ 2` and all orders and lengths.

For qubits the gap of the path on three sites is an exception to the formula for general length, but the infimum over
the length is not affected.
-/

noncomputable section

namespace StrongKDesign

/-- The two definitions of the path gap agree. -/
theorem pathGap_eq_pathGap (q k : ℕ) : pathGap q k = PathGap.pathGap q k := rfl

/-- **The path gap** is `(q − 1)² / (q² + 1)` for every `q ≥ 2` and every order `k ≥ 2`. -/
theorem pathGap_eq {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    pathGap q k = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
  rcases hq.eq_or_lt with rfl | h3
  · refine (pathGap_eq_pathGap 2 k).trans ((PathGap.Qubit.qubitPathGapTheorem k hk).trans ?_)
    norm_num
  · exact (pathGap_eq_pathGap q k).trans (PathGap.pathGapTheorem q k h3 hk)

/-- The path inequality with the constant `(q − 1)² / (q² + 1)`, for `q ≥ 2`, all orders and all lengths. -/
theorem pathGapGe_value {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    PathGapGe q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) := by
  intro r hr hrk
  have h : PathGapGe q (max k 2) (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) :=
    pathGap_eq hq (le_max_right k 2) ▸ pathGapGe_pathGap q (max k 2)
  exact h r hr (hrk.trans (le_max_left k 2))

/-- A positive lower bound on the path gap that depends only on `q`, not on the order `k`. -/
theorem exists_pathGapGe {q : ℕ} (hq : 2 ≤ q) : ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, PathGapGe q k γ := by
  refine ⟨((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1), ?_, pathGapGe_value hq⟩
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  positivity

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
