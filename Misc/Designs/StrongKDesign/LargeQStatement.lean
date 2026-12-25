import StrongKDesign.LargeQStatement

/-!
# Strong `k`-designs at large local dimension: statements

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Imported result 5 (large-`q` relative
`t`-designs) and Theorem 11 (any architecture, any `k`, forward/transpose queries). The definitions of the errors and of
the Choi matrices are in `Designs/Lift/StrongKDesign/LargeQStatement.lean`. The proofs are in
`Misc/Designs/StrongKDesign/LargeQArith.lean`, `Misc/Designs/StrongKDesign/LargeQProof.lean` and
`Designs/Lift/StrongKDesign/LargeQAdaptive.lean`.

## The hypothesis

* `thK q t = 2 (1 − ∏_{i=1}^{t−1} ((q − i)/(q + i))²)`: the rate `th_t` of TEX Imported result 5.
* `LargeQSandwich n q` is TEX Imported result 5, restricted to `n ≥ 3` sites, `q ≥ 2` and `1 ≤ t ≤ q`: for every
  schedule with `K` disjoint consecutive windows (`HasWindows S K IsWindow`) and `δ = (n − 2) th_t^K < 1`, the sandwich
  `RelSandwich (lawChoi t S) (haarChoi t) δ` holds. It is not proved here.

## Main statements

* `LargeQTheorem` (TEX Theorem 11): `k ≥ 2`, integer `q ≥ 8k(k − 1)`, `n ≥ 3`, `0 < ε ≤ 1`, and `K ≥ log₂(4n/ε)`
  windows give forward/transpose and all-backward strong `k`-error `≤ ε/4` in the half norm.
* `LargeQTradeoff`: any `2 ≤ k ≤ q` with `th_k < 1` and `K ≥ log(n/ε)/log(1/th_k)` windows give error `≤ ε` in the
  half norm. With `th_k ≤ 4k(k − 1)/q` (`thK_le`) this needs only `q > 4k(k − 1)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `th_t = 2 (1 − ∏_{i=1}^{t−1} ((q − i)/(q + i))²)` (TEX Imported result 5). -/
def thK (q t : ℕ) : ℝ :=
  2 * (1 - ∏ i ∈ Finset.Ico 1 t, (((q : ℝ) - i) / ((q : ℝ) + i)) ^ 2)

/-- TEX Imported result 5 (large-`q` relative `t`-designs), for `n ≥ 3`, `q ≥ 2`, `1 ≤ t ≤ q`: `K` disjoint
consecutive windows and `δ = (n − 2) th_t^K < 1` give `(1 − δ) E^{t,0} ≤_CP Φ^{t,0}_{ν_S} ≤_CP E^{t,0}/(1 − δ)`. -/
def LargeQSandwich (n q : ℕ) : Prop :=
  3 ≤ n → 2 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q →
    ∀ (L K : ℕ) (S : Fin L → Edge n), HasWindows S K IsWindow →
      ((n : ℝ) - 2) * thK q t ^ K < 1 →
      RelSandwich (lawChoi (q := q) t S) (haarChoi t) (((n : ℝ) - 2) * thK q t ^ K)

/-- TEX Theorem 11 (half norm): given Imported result 5, `k ≥ 2`, integer `q ≥ 8k(k − 1)`, `n ≥ 3`, `0 < ε ≤ 1`, and
a schedule with `K ≥ log₂(4n/ε)` disjoint consecutive windows (other gates arbitrary), every experiment with at most
`k` queries, all in `{U, Uᵀ}` or all in `{U†, Ū}`, has error at most `ε/4` in the half norm. -/
def LargeQTheorem : Prop :=
  ∀ (n q k L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), LargeQSandwich n q → 3 ≤ n → 2 ≤ k →
    8 * k * (k - 1) ≤ q → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow → Real.logb 2 (4 * n / ε) ≤ K →
    SErrLeFT (lawAvg (q := q) S) k (ε / 4) ∧ SErrLeBwd (lawAvg (q := q) S) k (ε / 4)

/-- The trade-off of plan E10 (half norm): given Imported result 5, `2 ≤ k ≤ q`, `th_k < 1`, `n ≥ 3`, `0 < ε ≤ 1`, and
`K ≥ log(n/ε)/log(1/th_k)` disjoint consecutive windows, the forward/transpose and all-backward strong `k`-errors
are at most `ε`. -/
def LargeQTradeoff : Prop :=
  ∀ (n q k L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), LargeQSandwich n q → 3 ≤ n → 2 ≤ k → k ≤ q →
    thK q k < 1 → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    Real.log (n / ε) / Real.log (1 / thK q k) ≤ K →
    SErrLeFT (lawAvg (q := q) S) k ε ∧ SErrLeBwd (lawAvg (q := q) S) k ε

end StrongKDesign
