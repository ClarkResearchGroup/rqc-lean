import PathGap.MainStatement
import PathGap.Value
import PathGap.Reduction
import PathGap.Sector.SectorBound
import PathGap.SmallOrder.Criterion
import PathGap.SmallOrder.OrderThree
import PathGap.SmallOrder.OrderFive

/-!
# The spectral gap for local dimension at least three

* `threeSiteTheorem`: the three-site bound at every order, for `q ≥ 3`. By `reductionTheorem` it follows from the
  bound at one order (order 3 for `q ≥ 4`, order 5 for `q = 3`; `threeSiteBound_of_traceCriterion`) and from the Casimir
  sector bound (`casimirSectorBound_of_four_le`, `casimirSectorBound_three`);
* `gapTheorem`: the gap of the path Hamiltonian is `1 − 2 overlap(q) cos (π / n)` for `q ≥ 3` and `t ≥ 2`;
* `pathGapTheorem`: `pathGap q k = (q − 1)² / (q² + 1)` for `q ≥ 3` and `k ≥ 2`.
-/

noncomputable section

namespace PathGap

/-- **The three-site bound holds at every order for `q ≥ 3`.** -/
theorem threeSiteTheorem : ThreeSiteTheorem := by
  intro q t hq
  rcases Nat.lt_or_ge q 4 with h | h
  · obtain rfl : q = 3 := by omega
    refine reductionTheorem 3 6 (by norm_num) (by norm_num) (by norm_num)
      (threeSiteBound_of_traceCriterion (by norm_num) (by norm_num) (by norm_num) traceCriterion_five) (fun s _ => ?_) t
    convert casimirSectorBound_three s using 1
    norm_num
  · have h3 : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h 3
    refine reductionTheorem q 4 (by omega) (by norm_num) (by omega)
      (threeSiteBound_of_traceCriterion (by omega) le_rfl (by nlinarith) (traceCriterion_three hq)) (fun s _ => ?_) t
    convert casimirSectorBound_of_four_le h s using 1
    push_cast
    ring

/-- **The gap of the path Hamiltonian** for `q ≥ 3`, `t ≥ 2`, `n ≥ 2`. -/
theorem gapTheorem : GapTheorem := fun q t n hq ht hn =>
  ⟨chainTheorem q t (by omega) (threeSiteTheorem q t hq) n hn,
    fun _ hΔ => sharpTheorem q t n (by omega) ht hn _ hΔ⟩

/-- **The path gap** for `q ≥ 3` and `k ≥ 2`. -/
theorem pathGapTheorem : PathGapTheorem := fun q k hq hk =>
  pathGapValue q k (by omega) hk fun t _ _ => threeSiteTheorem q t hq

end PathGap

end
