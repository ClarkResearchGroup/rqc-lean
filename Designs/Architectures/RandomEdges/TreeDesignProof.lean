import Architectures.RandomEdges.TreeBudget
import Architectures.RandomEdges.TreeDesign

/-!
# Strong 2-designs from random edges of the complete `d`-ary tree: the headline

The two statements of `Architectures/RandomEdges/TreeDesignStatement.lean`.

* `treeDesignSeed`: a seed establishes its site within its budget with probability at least `3/5`, at every height
  (`IsDaryTree.budget_seed_est`, the induction over heights).
* `treeVoterFill : TreeVoterFill`: for `d ≥ 200 (q² + 1) H log d`, the voter chain on the complete `d`-ary tree of
  height `H`, started from any single site, is at the all-active configuration after `τ ≥ treeTau q n d H` gates with
  probability at least `2/5`.
* `strongDesignTree : StrongDesignTree`: under the same condition, `T ≥ (treeTau q n d H + 1) (5/2 · log(n/ε) + 1)`
  i.i.d. uniformly random edges with Haar-random gates give advantage at most `ε` for every two-query experiment.

The closed form of the fill time is `treeDesign_tau_le` (`Architectures/RandomEdges/TreeDesign.lean`).
-/

namespace StrongDesign

/-- A seed establishes its site within its budget with probability at least `3/5`, at every height. -/
theorem treeDesignSeed : TreeDesignSeed := by
  intro n q d H root par ht T hq hH hd hbig z hz
  exact T.budget_seed_est ⟨hq, hH, hd, hbig⟩ z hz

/-- **Fill time of the voter chain on the complete `d`-ary tree.** -/
theorem treeVoterFill : TreeVoterFill := treeVoterFill_of_treeDesignSeed treeDesignSeed

/-- **Strong 2-designs from i.i.d. uniform edges of the complete `d`-ary tree.** -/
theorem strongDesignTree : StrongDesignTree := strongDesignTree_of_treeDesignSeed treeDesignSeed

end StrongDesign
