import Architectures.RandomEdges.TreeFillStatement

/-!
# Gate budgets for the tree fill-time bound

Definitions only. A seed at a site of height `k` gets a budget of own gates; the statement "a seed establishes its
site within its budget with probability at least `3/5`" is proved in `Architectures/RandomEdges/TreeBudget.lean`, and
the budgets are summed in `Architectures/RandomEdges/TreeDesign.lean`.

* `treeClock H = 1 + 1/(99 H)`: the factor per level that pays for comparing the clock of a child with the clock of
  its parent.
* `treeUnit q d H k = treeClock H ^ k * V_k`, with `V = treeV (treeD q d) (10 d) (106 (H + 2))`: the budget at height
  `k` in units of the number of own ordered edges of the site.
* `treeBudget q d H k = ⌈treeUnit q d H k * 2 (1 + d + ... + d^k)⌉`: the budget in own gates; `2 (1 + d + ... + d^k)`
  is the number of own ordered edges of a site of height `k` other than the root.
-/

noncomputable section

namespace StrongDesign

/-- The factor per level for comparing the clock of a child with the clock of its parent. -/
def treeClock (H : ℕ) : ℝ := 1 + 1 / (99 * (H : ℝ))

/-- The budget of a seed at height `k`, in units of the number of own ordered edges of its site. -/
def treeUnit (q d H k : ℕ) : ℝ := treeClock H ^ k * treeV (treeD q d) (10 * d) (106 * (H + 2)) k

/-- The budget of a seed at height `k`, in own gates. -/
def treeBudget (q d H k : ℕ) : ℕ :=
  ⌈treeUnit q d H k * (2 * ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i)⌉₊

end StrongDesign
