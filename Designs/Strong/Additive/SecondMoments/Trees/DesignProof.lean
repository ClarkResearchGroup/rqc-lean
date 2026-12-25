import Designs.Strong.Additive.SecondMoments.Trees.Recursion.Budget
import Designs.Strong.Additive.SecondMoments.Trees.Design
import Designs.Strong.Additive.SecondMoments.RandomEdges.HittingBound
import Designs.Operational.Strong
import Designs.Operational.TwoQuery

/-!
# Strong 2-designs from random edges of the complete `d`-ary tree: the headline

The two statements of `DesignStatement.lean`.

* `treeDesignSeed`: a seed establishes its site within its budget with probability at least `3/5`, at every height
  (`IsDaryTree.budget_seed_est`, the induction over heights).
* `treeVoterFill : TreeVoterFill`: for `d ≥ 200 (q² + 1) H log d`, the voter chain on the complete `d`-ary tree of
  height `H`, started from any single site, is at the all-active configuration after `τ ≥ treeTau q n d H` gates with
  probability at least `2/5`.
* `strongDesignTree : StrongDesignTree`: under the same condition, `T ≥ 100 · treeTau q n d H · log(n/ε)`
  i.i.d. uniformly random edges with Haar-random gates give a strong `ε`-approximate 2-design.
  It follows from `treeVoterFill` through the block form of the core criteria (`annAdvantage_le_of_hit`), which bounds
  the advantage of every two-query experiment, `sErrLe_iidLawW_two_iff` and `isStrongDesign_randomEdgeLaw_iff`.

The closed form of the fill time is `treeDesign_tau_le` (`Design.lean`).
-/

namespace StrongDesign

/-- A seed establishes its site within its budget with probability at least `3/5`, at every height. -/
theorem treeDesignSeed : TreeDesignSeed := by
  intro n q d H root par ht T hq hH hd hbig z hz
  exact T.budget_seed_est ⟨hq, hH, hd, hbig⟩ z hz

/-- **Fill time of the voter chain on the complete `d`-ary tree.** -/
theorem treeVoterFill : TreeVoterFill := treeVoterFill_of_treeDesignSeed treeDesignSeed

/-- **Strong 2-designs from i.i.d. uniform edges of the complete `d`-ary tree.** -/
theorem strongDesignTree : StrongDesignTree := by
  intro n q d H _ root par ht T hq hH hd hbig ε hε hε1 T' hT'
  have hS : TreeBigSize q d H := ⟨hq, hH, hd, hbig⟩
  have hn9 := T.treeDesign_n_ge hS
  have hn2 : 2 ≤ n := by omega
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hτ0 := T.treeDesign_tau_ge hS
  have hτpos : 0 < treeTau q n d H := by linarith only [hτ0, hn']
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hn']
  have hL1 : 1 ≤ Real.log (n / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (by linarith only [Real.exp_one_lt_d9, hn'] : Real.exp 1 ≤ n).trans (le_div_self (Nat.cast_nonneg n) hε hε1)
  have hL2 : Real.log ((n : ℝ) ^ 2 / ε) ≤ 2 * Real.log (n / ε) := by
    have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
    rw [Real.log_div (pow_ne_zero 2 hn0) hε.ne', Real.log_div hn0 hε.ne', Real.log_pow]
    push_cast
    linarith only [hlogε]
  have hτc : (⌈treeTau q n d H⌉₊ : ℝ) ≤ treeTau q n d H + 1 := (Nat.ceil_lt_add_one hτpos.le).le
  have hhit : ∀ u v : Fin n, u ≠ v → (2 / 5 : ℝ) ≤
      ∑ D, (annVoter q (treeW root par) ^ ⌈treeTau q n d H⌉₊) {v} D * if u ∈ D then 1 else 0 := by
    intro u v _
    refine (treeVoterFill n q d H root par ht T hq hH hd hbig _ (Nat.le_ceil _) v).trans ?_
    have h := Finset.single_le_sum
      (f := fun D => (annVoter q (treeW root par) ^ ⌈treeTau q n d H⌉₊) {v} D * if u ∈ D then (1 : ℝ) else 0)
      (fun D _ => mul_nonneg (annVoter_pow_nonneg treeW_nonneg _ _ D) (by split_ifs <;> norm_num))
      (Finset.mem_univ Finset.univ)
    simpa using h
  refine (ApproxDesign.isStrongDesign_randomEdgeLaw_iff treeW_nonneg (T.sum_treeW hn2) T' 2 ε).2 ?_
  refine (StrongKDesign.sErrLe_iidLawW_two_iff (q := q) (w := treeW root par) treeW_nonneg (T.sum_treeW hn2)).2
    fun Q₁ Q₂ α _ _ x => ?_
  refine annAdvantage_le_of_hit hq hn2 treeW_nonneg (T.sum_treeW hn2) (Nat.ceil_pos.2 hτpos)
    (by norm_num : (0 : ℝ) < 2 / 5) hhit hε (le_trans ?_ hT') Q₁ Q₂ α x
  set L := Real.log (n / ε)
  set t := treeTau q n d H
  have ht : 1000 ≤ t := by linarith only [hτ0, hn']
  have h1 : 18 / (2 / 5) * Real.log ((n : ℝ) ^ 2 / ε) + 1 ≤ 90 * L + 1 := by linarith only [hL2]
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hτc (by linarith only [hL1])).trans ?_
  nlinarith only [mul_nonneg (by linarith only [ht] : 0 ≤ t) (sub_nonneg.2 hL1),
    mul_nonneg (by linarith only [hL1] : 0 ≤ L) (sub_nonneg.2 ht), hL1, ht]

end StrongDesign
