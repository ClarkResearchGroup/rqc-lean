import Misc.Designs.StrongKDesign.Middle.PathGap
import Designs.KCopies.Step2GatesToRegion.PathGapBasic

/-!
# Elementary facts on the path gap `pathGap q k`

`pathGap q k = sSup {Δ | PathGapGe q k Δ}` (`Misc/Designs/StrongKDesign/Middle/PathGap.lean`). The set is closed
(`isClosed_setOf_pathGapGe`), nonempty, and bounded above by `1` for `q ≥ 2`, `k ≥ 1`.

## Main results

* **`pathGapGe_zero`**: `PathGapGe q k 0` (each term `⟨X, X − E_{i,i+1} X⟩` is nonnegative).
* **`pathGapGe_pathGap`**: the supremum is attained, `PathGapGe q k (pathGap q k)` for all `q, k`.
* `pathGap_nonneg`, `pathGap_le_one`, `le_pathGap`, `pathGapGe_iff_le_pathGap` (`PathGapGe q k Δ ↔ Δ ≤ pathGap q k` for
  `q ≥ 2`, `k ≥ 1`).
* `pathGap_zero_right`: `pathGap q 0 = 0`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {q : ℕ}

/-- **`PathGapGe q k 0` holds**: every term `⟨X, X − E^{(r)}_{i,i+1} X⟩` of the path Hamiltonian is nonnegative. -/
theorem pathGapGe_zero (q k : ℕ) : PathGapGe q k 0 := by
  intro r _ _ b _ X
  rw [zero_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [edgeTwirlR_eq_groupTwirl]
  exact hsRe_sub_condExp_nonneg (isCondExp_edgeTwirlR r (pathEdge b i)) X

/-- The set of admissible `Δ` is closed: an intersection of closed half-lines `{Δ | Δ a ≤ c}`. -/
theorem isClosed_setOf_pathGapGe (q k : ℕ) : IsClosed {Δ : ℝ | PathGapGe q k Δ} := by
  have h : {Δ : ℝ | PathGapGe q k Δ} = ⋂ r : ℕ, ⋂ (_ : 1 ≤ r), ⋂ (_ : r ≤ k), ⋂ b : ℕ, ⋂ (_ : 2 ≤ b),
      ⋂ X : Matrix (Fin r → Reg b q) (Fin r → Reg b q) ℂ,
      {Δ : ℝ | Δ * (Xᴴ * (X - globalTwirlR q r b X)).trace.re ≤
        ∑ i : Fin (b - 1), (Xᴴ * (X - edgeTwirlR q r (pathEdge b i) X)).trace.re} := by
    ext Δ
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_iInter fun _ => isClosed_iInter fun X =>
      isClosed_le (continuous_id.mul continuous_const) continuous_const

/-- For `q ≥ 2`, `k ≥ 1` the set of admissible `Δ` is bounded above by `1` (`PathGapGe.le_one`). -/
theorem bddAbove_setOf_pathGapGe {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : BddAbove {Δ : ℝ | PathGapGe q k Δ} :=
  ⟨1, fun _ h => PathGapGe.le_one hq hk h⟩

/-- The set of admissible `Δ` is nonempty: it contains `0` (`pathGapGe_zero`). -/
theorem nonempty_setOf_pathGapGe (q k : ℕ) : {Δ : ℝ | PathGapGe q k Δ}.Nonempty :=
  ⟨0, pathGapGe_zero q k⟩

/-- **The supremum is attained**: `PathGapGe q k (pathGap q k)` for all `q, k` (closed nonempty set; if it is not
bounded above, `pathGap q k = 0`). -/
theorem pathGapGe_pathGap (q k : ℕ) : PathGapGe q k (pathGap q k) := by
  by_cases hb : BddAbove {Δ : ℝ | PathGapGe q k Δ}
  · exact (isClosed_setOf_pathGapGe q k).csSup_mem (nonempty_setOf_pathGapGe q k) hb
  · rw [pathGap, Real.sSup_of_not_bddAbove hb]
    exact pathGapGe_zero q k

/-- `0 ≤ pathGap q k` for all `q, k`. -/
theorem pathGap_nonneg (q k : ℕ) : 0 ≤ pathGap q k := by
  by_cases hb : BddAbove {Δ : ℝ | PathGapGe q k Δ}
  · exact le_csSup hb (pathGapGe_zero q k)
  · rw [pathGap, Real.sSup_of_not_bddAbove hb]

/-- `pathGap q k ≤ 1` for `q ≥ 2`, `k ≥ 1`. -/
theorem pathGap_le_one {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : pathGap q k ≤ 1 :=
  PathGapGe.le_one hq hk (pathGapGe_pathGap q k)

/-- Every admissible `Δ` is at most `pathGap q k` (`q ≥ 2`, `k ≥ 1`). -/
theorem le_pathGap {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (h : PathGapGe q k Δ) : Δ ≤ pathGap q k :=
  le_csSup (bddAbove_setOf_pathGapGe hq hk) h

/-- For `q ≥ 2`, `k ≥ 1`: `PathGapGe q k Δ ↔ Δ ≤ pathGap q k`. -/
theorem pathGapGe_iff_le_pathGap {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    PathGapGe q k Δ ↔ Δ ≤ pathGap q k :=
  ⟨le_pathGap hq hk, (pathGapGe_pathGap q k).mono⟩

/-- For `k = 0` the condition is vacuous and `pathGap q 0 = 0`. -/
theorem pathGap_zero_right (q : ℕ) : pathGap q 0 = 0 := by
  have h : {Δ : ℝ | PathGapGe q 0 Δ} = Set.univ := by
    refine Set.eq_univ_of_forall fun Δ => ?_
    show PathGapGe q 0 Δ
    intro r hr hr0
    omega
  rw [pathGap, h]
  exact Real.sSup_of_not_bddAbove not_bddAbove_univ

end StrongKDesign

end
