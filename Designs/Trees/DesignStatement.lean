import Trees.FillStatement
import Architectures.Tree.GraphStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Statement: strong 2-designs from random edges of the complete `d`-ary tree

This file imports only Mathlib (through `Architectures/Tree/GraphStatement.lean`, `Trees/FillStatement.lean` and
`StrongKDesign/RandomEdge/WeakStatement.lean`) and is an audit surface. Paper:
`Notes/13_12_tree_upper_bound_proof.tex` (Theorem 1 and Section 10 for the version in gates).

Each gate is Haar-random on an independent, uniformly random edge of the complete `d`-ary tree of height `H`
(`n = 1 + d + ... + d^H` sites, local dimension `q`). Let `D = treeD q d = 1 + (d + 1)/q²`.

* `treeTau q n d H = 100 · n · H · log(100 n) · V_H`, where `V = treeV D (10 d) (106 (H + 2))` is the time scale
  `V_1 = 10 d`, `V_k = V_{k-1} + min_{1 ≤ m ≤ k-1} (V_{k-m} + 106 (H + 2) D^m)`.
* `TreeVoterFill`: if `d ≥ 200 (q² + 1) H log d`, the annealed voter chain started from any single site is at the
  all-active configuration after `τ ≥ treeTau q n d H` gates with probability at least `2/5`.
* `StrongDesignTree`: under the same condition, `T ≥ 100 · treeTau q n d H · log(n/ε)` gates give
  strong 2-error at most `ε` (`SErrLe` of the law `iidLawW n q (treeW root par) T`). Equivalently, every two-query
  experiment has advantage at most `ε` (`sErrLe_iidLawW_two_iff`, `StrongKDesign/RandomSchedule/TwoQuery.lean`).
-/

noncomputable section

namespace StrongDesign

open StrongKDesign

/-- The fill time of the complete `d`-ary tree of height `H`, in gates:
`100 · n · H · log(100 n) · V_H` with `V = treeV (treeD q d) (10 d) (106 (H + 2))`. -/
def treeTau (q n d H : ℕ) : ℝ :=
  100 * n * H * Real.log (100 * n) * treeV (treeD q d) (10 * d) (106 * (H + 2)) H

/-- Fill time of the voter chain on the complete `d`-ary tree: for `d ≥ 200 (q² + 1) H log d`, the chain started
from any single site has reached `Finset.univ` after `τ ≥ treeTau q n d H` gates with probability at least `2/5`. -/
def TreeVoterFill : Prop :=
  ∀ (n q d H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ τ : ℕ, treeTau q n d H ≤ τ → ∀ x : Fin n,
      (2 / 5 : ℝ) ≤ (annVoter q (treeW root par) ^ τ) {x} Finset.univ

/-- Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree: for `d ≥ 200 (q² + 1) H log d`,
`T ≥ 100 · treeTau q n d H · log(n/ε)` gates give strong 2-error at most `ε`. -/
def StrongDesignTree : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    100 * treeTau q n d H * Real.log (n / ε) ≤ T →
    SErrLe (iidLawW n q (treeW root par) T) 2 ε

end StrongDesign
