import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCount

/-!
# All-to-all random circuits: a strong `k`-design with an explicit constant

* `randomEdgeAllToAllExplicit`: `T ≥ 700 middleC q k · n log (n/ε)` gates on uniformly random pairs of sites form a
  strong `ε`-approximate `k`-design.

`randomEdgeAllToAllConstCasc` needs `C(q) n k log(2k) log(2nk/ε)` gates. That count has the same order in `n` and `ε` and
a far better dependence on `k`, but its constant `C(q)` is only shown to exist. Here the constant is explicit; it is very
large and grows very fast with `k` (see `middleC`). The proof is the bound for graphs with an expansion constant,
`randomEdgeExpansionDegConstCasc`, applied to the complete graph.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **All-to-all random circuits, explicit constant**: `T ≥ 700 · middleC q k · n log (n/ε)` gates on uniformly random
pairs of sites form a strong `ε`-approximate `k`-design. -/
def RandomEdgeAllToAllExplicit : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      700 * middleC q k * (n * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **All-to-all random circuits, explicit constant.** -/
theorem randomEdgeAllToAllExplicit : RandomEdgeAllToAllExplicit := by
  intro q k hq hk n ε T hn hε hε1 hT
  have hC : 0 < 350 * middleC q k := mul_pos (by norm_num) (middleC_pos hq hk)
  have H := randomEdgeExpansionDegConstCasc q k hq hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  rw [← ApproxDesign.randomEdgeLaw_reW_top hn]
  refine H n (n - 1) (n / 2) ε ⊤ T hn (by positivity) (me_maxDeg_top n) (me_expansion_top n) hε hε1 (le_trans ?_ hT)
  rw [show (700 : ℝ) * middleC q k * (n * Real.log (n / ε)) = 350 * middleC q k * (2 * (n * Real.log (n / ε))) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC.le
  rw [div_le_iff₀ (by positivity)]
  exact me_top_ratio hn

end StrongKDesign

end
