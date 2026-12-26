import Designs.Strong.Relative.DegreeDecay.Regions
import RqcLean.Matrix.Projections.EvenOddChain
import RqcLean.Matrix.Projections.TwoLayers

/-!
# The quadratic form of a block on traceless operators

For an interval `[a, b)` of the chain with `N = q^(b - a)` configurations let `D` be
`(Casimir operator) / (2 N) + (2 j (j - 1) / N) (1 - F)`, with `F` the Haar average over the interval (`blockForm`).

## Main results

* `trace_blockForm`, `hsRe_blockForm_nonneg`, `blockForm_edgeTwirlL_comm`: `D` is symmetric, nonnegative, and commutes
  with the averages over the edges inside the interval and disjoint from it;
* **`half_hsRe_le_sum_rowProj`**: for one row copy, a traceless `X` satisfies `(1/2) ⟨X, X⟩ ≤ ∑_i ⟨X, X - L_i X⟩`, where
  `L_i` is the projection `rowProj` of the union of the blocks `i` and `i + 1`;
* **`half_mul_hsRe_le_sum_blockForm`**: `(j/2) ⟨X, X⟩ ≤ ∑_i ⟨X, D_i X⟩` for traceless `X` on `j` copies.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL)

variable {n q j m : ℕ} {start : ℕ → ℕ}

/-- `(Casimir operator of [a, b)) / (2 N) + (2 j (j - 1) / N) (1 - F)`, with `N = q^(b - a)` and `F` the Haar average over
the interval. -/
def blockForm (q j n a b : ℕ) : Op n q j →ₗ[ℂ] Op n q j :=
  ((1 / (2 * (q : ℝ) ^ (b - a)) : ℝ) : ℂ) • regionCas (splitReg (chainInterval n a b) q) +
    ((2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (b - a) : ℝ) : ℂ) •
      (LinearMap.id - PathGap.regionTwirl q j (chainInterval n a b))

theorem trace_blockForm (q j n a b : ℕ) (X Y : Op n q j) :
    ((blockForm q j n a b X)ᴴ * Y).trace = (Xᴴ * blockForm q j n a b Y).trace := by
  sorry

theorem hsRe_blockForm_nonneg (q j n a b : ℕ) (X : Op n q j) : 0 ≤ hsRe X (blockForm q j n a b X) := by
  sorry

theorem blockForm_edgeTwirlL_comm {a b : ℕ} (hb : b ≤ n) {e : Fin (n - 1)}
    (he : (a ≤ e.1 ∧ e.1 + 1 < b) ∨ e.1 + 1 < a ∨ b ≤ e.1) (X : Op n q j) :
    blockForm q j n a b (edgeTwirlL q j e X) = edgeTwirlL q j e (blockForm q j n a b X) := by
  sorry

/-- **One row copy.** Blocks with at least `32` configurations, unions of two neighbours with at least `32 j`. -/
theorem half_hsRe_le_sum_rowProj (hst : StrictMono start) (h0 : start 0 = 0) (hend : start m = n) (hm : 2 ≤ m)
    (hB : ∀ i < m, 32 ≤ q ^ (start (i + 1) - start i))
    (hI : ∀ i, i + 1 < m → 32 * j ≤ q ^ (start (i + 2) - start i)) (r : Fin j) {X : Op n q j} (hX : IsTracelessR X) :
    1 / 2 * hsRe X X ≤ ∑ i : Fin (m - 1),
      hsRe X (X - rowProj (splitReg (chainInterval n (start i.1) (start (i.1 + 2))) q) r X) := by
  sorry

/-- **The sum of the block forms on traceless operators.** -/
theorem half_mul_hsRe_le_sum_blockForm (hst : StrictMono start) (h0 : start 0 = 0) (hend : start m = n) (hm : 2 ≤ m)
    (hB : ∀ i < m, 32 ≤ q ^ (start (i + 1) - start i))
    (hI : ∀ i, i + 1 < m → 32 * j ≤ q ^ (start (i + 2) - start i)) {X : Op n q j} (hX : IsTracelessR X) :
    (j : ℝ) / 2 * hsRe X X ≤ ∑ i : Fin (m - 1), hsRe X (blockForm q j n (start i.1) (start (i.1 + 2)) X) := by
  sorry

end StrongKDesign

end
