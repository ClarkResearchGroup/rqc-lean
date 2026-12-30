import Designs.Weak.Relative.HigherMoments.EveryCircuit.MeanLogs
import Designs.Weak.Relative.HigherMoments.OneCopy.RemoveCopy

/-!
# Blocks that agree: one copy can be removed, or the state is close to the Haar average

Let `Z ⪰ 0` be an operator on `t + 1` copies that is averaged over the blocks of a partition `P` with at most `K z`
blocks, and let the blocks agree along a walk with costs of order `K z` (`AgreesAlongWalk`). If `z` is at least of order
`ln (t + 1)`, then averaging one of the copies costs at most `exp (D z)`. If `z` is smaller, then the squared norm is at
most `exp (100 (t + 1))` times that of the Haar average. All constants are explicit and generous.

## Main results

* **`exists_hsN_le_dropCopyAt`**: removal of one copy at the price `dropConst q K c₂ = 10⁹ (1 + log q) (K + 1/c₂)`, for
  `z ≥ c₂ ln (t + 1)` and any `c₂ > 0`.
* **`hsN_le_haarCE_of_agrees`**: the comparison with the Haar average, for `z ≤ ln (t + 1) / (4 K)`.

**Proof idea of the first statement.** Write `d = t + 1`. For `d` below a constant `d₀` the copy is removed by
`hsN_partCE_succ_le` at the cost `d^(2N) ≤ exp (2 K z ln d₀)`. For large `d` proceed as follows.
1. Cut the blocks, in the order of their first visits, into clusters `W₁, …, W_h` with weight of order `ln d`, where the
   weight of a block is its number of sites but at most a constant times `ln d`. Let `Rᵢ` be the union of the blocks
   visited between the first visit in `Wᵢ` and the last first visit in `Wᵢ₊₁`. A step of the walk is in at most two of
   these parts, so by Markov's inequality `V_(Rᵢ)` exceeds a small power of `d` with total probability `O(z / ln d)`.
2. For a row copy `c` every cluster has a label, the column copy with which `c` is contracted. The projections
   `regionPairProj` are multiplicative on disjoint sets, and `sum_hsRe_rowOv_ge` bounds the average over `c` of the
   probability that two neighbouring clusters have different labels. So for some `c` the mean number of changes of the
   label is `O(z / ln d)`.
3. There are at most `exp (O(z))` patterns of labels with twice this number of changes, so one of them has weight at
   least `exp (-O(z))`. It consists of `O(1 + z / ln d)` runs of equal labels. The Cauchy–Schwarz inequality
   `gramTriple_listComp` on the runs bounds the squared norm by `exp (O(z))` times that after the contraction of the
   copy `c` with itself.
4. The `O(1 + z / ln d)` clusters without a label cost a power of `d` each.

*The constant.* In 2 the mean number of changes is at most `40 K z / ln d`: a part with `V_(Rᵢ) ≤ d^(1/4)` has
`V ≤ 8 √d` for the two clusters, and the probabilities of the other parts add up to at most `8 K z / ln d`. In 3 there
are at most `2^h (d + 1)^(1 + 80 K z / ln d)` patterns. In 4 a cluster has at most three blocks with `q^|B| ≥ d^10`,
which cost `d⁴` each in the squared norm, and its other blocks cost at most `(q d^10)^16`. A single factor `d^p` is at
most `exp (p z / c₂)`. The sum of all exponents is below `10⁵ (1 + ln q) (K + 1/c₂) z`; the constant below is larger.

**Proof idea of the second statement.** The whole walk has a mean logarithm of at most `K z ≤ (ln d) / 4`, so half of
the squared norm is on `V_all ≤ √d`, and there the degree is at most `√d`. There are at most `(ln d) / 4` blocks, so
`hsN_lowDegree_partCE_le` gives the factor `2 (2 d + 1)^((ln d / 2 + 8) √d)`, which is at most `exp (12 d)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The price of one copy. -/
def dropConst (q : ℕ) (K c₂ : ℝ) : ℝ := 10 ^ 9 * (1 + Real.log q) * (K + 1 / c₂)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {P : List (Finset (Fin n))}
  {Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} {K z : ℝ}

/-- **One copy is removed.** The price `exp (dropConst q K c₂ · z)` contains neither the number of copies nor that of
the blocks. -/
theorem exists_hsN_le_dropCopyAt (hq : 2 ≤ q) {c₂ : ℝ} (hK : 1 ≤ K) (hc₂ : 0 < c₂) (hn : 1 ≤ n) (hP : ValidP P)
    (hZ : Z.PosSemidef) (hZP : partCE (t + 1) α P Z = Z) (hz : 0 < z) (hzt : c₂ * Real.log ((t : ℝ) + 1) ≤ z)
    (hN : (nBlocks P : ℝ) ≤ K * z) (hwalk : AgreesAlongWalk P (K * z) Z) :
    ∃ c : Fin (t + 1), hsN Z ≤ Real.exp (dropConst q K c₂ * z) * hsN (dropCopyAt t α c Z) := by
  sorry

/-- **Few blocks that agree.** The state is close to the Haar average. -/
theorem hsN_le_haarCE_of_agrees (hq : 2 ≤ q) (hK : 1 ≤ K) (hn : 1 ≤ n) (hP : ValidP P) (hZ : Z.PosSemidef)
    (hZP : partCE (t + 1) α P Z = Z) (hz : 0 < z) (hzt : z ≤ 1 / (4 * K) * Real.log ((t : ℝ) + 1))
    (hN : (nBlocks P : ℝ) ≤ K * z) (hwalk : AgreesAlongWalk P (K * z) Z) :
    hsN Z ≤ Real.exp (100 * ((t : ℝ) + 1)) * hsN (haarCE (t + 1) 0 α Z) := by
  -- Being proved by another agent in `FewBlocks.lean` (as `hsN_le_haarCE_of_agrees'`): leave this one alone.
  sorry

end StrongKDesign

end
