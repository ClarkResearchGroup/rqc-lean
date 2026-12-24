import Architectures.Tree.Recursion.Budget
import Architectures.Tree.Design
import StrongDesign.Core.RandomEdgeHit

/-!
# Strong 2-designs from random edges of the complete `d`-ary tree: the headline

The two statements of `Architectures/Tree/DesignStatement.lean`.

* `treeDesignSeed`: a seed establishes its site within its budget with probability at least `3/5`, at every height
  (`IsDaryTree.budget_seed_est`, the induction over heights).
* `treeVoterFill : TreeVoterFill`: for `d ≥ 200 (q² + 1) H log d`, the voter chain on the complete `d`-ary tree of
  height `H`, started from any single site, is at the all-active configuration after `τ ≥ treeTau q n d H` gates with
  probability at least `2/5`.
* `strongDesignTree : StrongDesignTree`: under the same condition, `T ≥ (treeTau q n d H + 1) (7 · log(n/ε) + 1)`
  i.i.d. uniformly random edges with Haar-random gates give advantage at most `ε` for every two-query experiment.
  It follows from `treeVoterFill` through the influence and connectivity criteria (`annAdvantage_le_of_hit`).

The closed form of the fill time is `treeDesign_tau_le` (`Architectures/Tree/Design.lean`).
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
  intro n q d H _ root par ht T hq hH hd hbig ε hε hε1 T' hT' Q₁ Q₂ α _ _ x
  have hS : TreeBigSize q d H := ⟨hq, hH, hd, hbig⟩
  have hn9 := T.treeDesign_n_ge hS
  have hn2 : 2 ≤ n := by omega
  have hn' : (9001 : ℝ) ≤ n := by exact_mod_cast hn9
  have hτ0 := T.treeDesign_tau_ge hS
  have hτpos : 0 < treeTau q n d H := by linarith only [hτ0, hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hL0 : 0 ≤ Real.log (n / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith only [hn', hε1]))
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hn0 : (n : ℝ) ≠ 0 := by linarith only [hn']
  have hL7 : 7 ≤ Real.log (n / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 7 ≤ 9001 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7
      rw [Real.exp_one_pow] at h
      norm_num at h
      linarith only [h]
    exact h1.trans (hn'.trans (le_div_self (Nat.cast_nonneg n) hε hε1))
  have hL2 : Real.log (2 * (n : ℝ) ^ 2 / ε) ≤ 21 / 10 * Real.log (n / ε) := by
    have h2 := Real.log_two_lt_d9
    norm_num at h2
    have e : Real.log (2 * (n : ℝ) ^ 2 / ε) = Real.log 2 + 2 * Real.log (n / ε) + Real.log ε := by
      rw [Real.log_div (by positivity) hε.ne', Real.log_mul two_ne_zero (pow_ne_zero 2 hn0),
        Real.log_div hn0 hε.ne', Real.log_pow]
      push_cast
      ring
    linarith only [e, h2, hlogε, hL7]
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
  refine annAdvantage_le_of_hit hq hn2 treeW_nonneg (T.sum_treeW hn2) (Nat.ceil_pos.2 hτpos)
    (by norm_num : (0 : ℝ) < 2 / 5) hhit (one_div_pos.2 hn1) (fun A hA => T.le_cutW_treeW hA) hε hε1
    (le_trans ?_ hT') (le_trans ?_ hT') Q₁ Q₂ α x
  · refine mul_le_mul hτc ?_ ?_ (by linarith only [hτpos])
    · linarith only [hL2]
    · have h0 : 0 ≤ Real.log (2 * (n : ℝ) ^ 2 / ε) := by
        refine Real.log_nonneg ((one_le_div hε).2 ?_)
        nlinarith only [hn', hε1]
      linarith only [h0]
  · rw [div_div_eq_mul_div, div_one]
    have h1 : 18 * ((n : ℝ) - 1) ≤ (treeTau q n d H + 1) * 7 := by linarith only [hτ0, hn']
    have h2 := mul_le_mul_of_nonneg_right h1 hL0
    linarith only [h2, hτpos]

end StrongDesign
