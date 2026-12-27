import Misc.Designs.Sharpenings.SlowestGraph.Boundary
import Misc.Designs.Sharpenings.SlowestGraph.Lower
import Misc.Designs.Sharpenings.SlowestGraphWeak.Statement
import Misc.Designs.Sharpenings.SlowestGraphWeak.Trace

/-!
# Walls on the path of a lollipop

On a lollipop with `L` path sites an initial segment of the path is a set of sites with one boundary edge. Under the
chain on sets it becomes a longer or a shorter segment with weight at least `β/E` each, `β = q/(q² + 1)`, and stays with
weight at least `1 - 1/E`. So the segments contribute to the trace of `T` gates at least as much as a tridiagonal
matrix, and a weak 2-design with relative error `ε` needs many gates. The "lower note" is
`Notes/wip/lollipop/weak_lean_lower.md` (not in git).

## Main results

* `pathMat_le`: comparison with the tridiagonal matrix.
* `lollipop_trace_lower`: `(L - 2 m) (1 - κ/E)^T ≤ 8 m ε`, `κ = 1 - 2 β cos (π / (2 m))`, for every `m ≥ 1`.
* `one_sub_cWall_le`, `exp_neg_le_pow`, `gates_arith`, `path_length`: the estimates for real numbers that turn this into
  a number of gates. They do not depend on the rest of the file.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration
open StrongKDesign (reE reW)
open ApproxDesign (IsRelativeDesign randomEdgeLaw)

open private lollipop_adj from Misc.Designs.Sharpenings.SlowestGraph.Boundary
open private pair_weight_le from Misc.Designs.Sharpenings.SlowestGraph.Lower

/-! ## Initial segments -/

/-- The first `m` sites. -/
def wall (n m : ℕ) : Finset (Fin n) := univ.filter fun z => z.1 < m

theorem mem_wall {n m : ℕ} {z : Fin n} : z ∈ wall n m ↔ z.1 < m := by
  sorry

/-- For `a < b` the site `a` lies in the longer segment only. -/
theorem wall_inj {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : wall n a = wall n b) : a = b := by
  sorry

/-- It contains the site `0` and not the site `m`. -/
theorem isLive_wall {n m : ℕ} (h1 : 1 ≤ m) (h2 : m < n) : IsLive (wall n m) := by
  sorry

/-! ## One gate on an initial segment -/

variable {n L : ℕ}

/-- **Only one edge crosses.** Lower note, Section 3a: `lollipop_adj`, `mem_wall` and `omega`. -/
theorem lollipop_cross_wall {m : ℕ} (hm : m + 1 ≤ L) {e : Edge n} (he : (lollipop n L).Adj e.1.1 e.1.2)
    (hc : IsCross (wall n (m + 1)) (toGate e)) :
    (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) := by
  sorry

/-- **The segment stays.** Lower note, Section 3b: `avgCharMat_apply`, `lollipop_cross_wall`, `pair_weight_le` and
`StrongKDesign.sum_reW`. -/
theorem one_sub_le_avgCharMat_wall {q : ℝ} (hq : 1 < q) (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) :
    1 - 1 / (reE (lollipop n L) : ℝ) ≤
      avgCharMat q (reW (lollipop n L)) (wall n (m + 1)) (wall n (m + 1)) := by
  sorry

/-- **The segment moves**, to the segment with one site less and to the one with one site more. Lower note, Section 3c:
the two directions of the edge between the sites `m` and `m + 1`, with weight `1 / (2 E)` each; the lower bound `β` for
the entry of `charMat` is `hM` in the proof of `RelativeLower.charMat_step_ge`. -/
theorem beta_div_le_avgCharMat_wall {q : ℝ} (hq : 1 < q) (hL : L < n) {m : ℕ} (hm : m + 1 ≤ L) :
    beta q / (reE (lollipop n L) : ℝ) ≤ avgCharMat q (reW (lollipop n L)) (wall n m) (wall n (m + 1)) ∧
      beta q / (reE (lollipop n L) : ℝ) ≤
        avgCharMat q (reW (lollipop n L)) (wall n (m + 2)) (wall n (m + 1)) := by
  sorry

/-- **Comparison with the tridiagonal matrix.** Lower note, Section 3d: the cases `i = j`, `i + 1 = j`, `j + 1 = i`, and
`avgCharMat_nonneg` for the other entries. -/
theorem pathMat_le {q : ℝ} (hq : 1 < q) (hL : L < n) (i j : Fin L) :
    pathMat L (1 - 1 / (reE (lollipop n L) : ℝ)) (beta q / (reE (lollipop n L) : ℝ)) i j ≤
      avgCharMat q (reW (lollipop n L)) (wall n (i.1 + 1)) (wall n (j.1 + 1)) := by
  sorry

/-- **The main inequality.** Lower note, end of Section 4. The trace is at least `2` from the empty set and the set of
all sites (`one_le_pow_diag`, `avgCharMat_of_not_live`, `wc_not_isLive_iff`), plus the diagonal entries at the
`L - 2 m` segments `wall n (m + i + 1)`, `i < L - 2 m` (`pow_entry_le` with `pathMat_le`, `pow_le_pathMat_diag`);
compare `RelativeLower.le_trace`. The upper bound is `trace_pow_le_of_isRelativeDesign`. The rate is the one of
`pow_le_pathMat_diag` for `x = 1 - 1/E`, `y = β/E`, by the definition of `cWall`. -/
theorem lollipop_trace_lower {q m T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hL : L < n) (hm : 1 ≤ m)
    (hE : 2 ≤ reE (lollipop n L)) (hε : 0 ≤ ε)
    (h : IsRelativeDesign (randomEdgeLaw q (reW (lollipop n L)) T) 2 ε) :
    ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤ 8 * m * ε := by
  sorry

/-! ## Estimates for real numbers -/

/-- Lower note, Section 5a: `cos y ≥ 1 - y²/2` (`Real.one_sub_sq_div_two_le_cos`) at `y = π / (2 m)`, and `π² ≤ 10`. -/
theorem one_sub_cWall_le {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 1 - cWall (2 * m) (q : ℝ) ≤ weakGap q + 2 / m := by
  sorry

/-- Lower note, Section 5b: `log v ≥ 1 - 1/v` (`Real.one_sub_inv_le_log_of_pos`) at `v = 1 - κ/E`. -/
theorem exp_neg_le_pow {κ E y : ℝ} {T : ℕ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hE : 2 ≤ E) (h : T * κ ≤ y * (E - 1)) :
    Real.exp (-y) ≤ (1 - κ / E) ^ T := by
  sorry

/-- Lower note, Section 5c; `x` stands for `log n`. -/
theorem gates_arith {a g κ x N ℓ E T : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 16) (hκ : κ ≤ (1 + a) * g) (hx : 0 ≤ x)
    (hN1 : 1 ≤ N) (hN : 2 ≤ a * N) (hℓ : ℓ ≤ a * N) (hE : (N - ℓ) * (N - ℓ - 1) ≤ 2 * E) (hT0 : 0 ≤ T)
    (hT : T * (2 * g) ≤ (1 - 16 * a) * (N ^ 2 * x)) :
    (1 - 5 * a) * N ^ 2 ≤ 2 * (E - 1) ∧ T * κ ≤ (1 - 8 * a) * x * (E - 1) := by
  sorry

/-- The length of the path. Lower note, Section 5d. -/
theorem path_length {a : ℝ} (ha : 0 < a) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n / Nat.log 2 n < n ∧
    ((n / Nat.log 2 n : ℕ) : ℝ) ≤ a * n ∧ (n : ℝ) ≤ 4 * Real.log n * ((n / Nat.log 2 n : ℕ) : ℝ) := by
  sorry

end StrongDesign.SlowestGraphWeak

end
