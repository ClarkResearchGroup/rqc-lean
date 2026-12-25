import Mathlib

/-!
# Statement: the time scales `U_k` of the tree fill-time bound

This file imports only Mathlib and is an audit surface. It holds the definitions that the tree fill-time headline
uses; the paper source is `Notes/13_12_tree_upper_bound_proof.tex` (Definition 1, Proposition 2). The proofs about
them are in `Misc/Designs/Architectures/RandomEdges/TreeTime.lean`.

* `treeD q d = D = 1 + (d + 1)/q²`.
* `treeU q d k = U_k`: `U_1 = d` and, for `k ≥ 2`,
  `U_k = U_{k-1} + min_{1 ≤ m ≤ k-1} (U_{k-m} + 20 d D^(m-1)) + 2`; in the definition `j = m - 1`.
  Index `0` is a dummy with value `d`.
* `treeV D b a k = V_k`, the same recursion with real parameters: `V_1 = b` and, for `k ≥ 2`,
  `V_k = V_{k-1} + min_{1 ≤ m ≤ k-1} (V_{k-m} + a D^m)`; in the definition `j = m - 1`. Index `0` is a dummy
  with value `b`. The proofs about it are in `Designs/Strong/Additive/SecondMoments/Trees/Scales/TimeV.lean`.
-/

namespace StrongDesign

/-- `D = 1 + (d+1)/q²`. -/
noncomputable def treeD (q d : ℕ) : ℝ := 1 + ((d : ℝ) + 1) / (q : ℝ) ^ 2

/-- The time scale `U_k` of the tree fill-time bound (index `0` is a dummy). -/
noncomputable def treeU (q d : ℕ) : ℕ → ℝ
  | 0 => d
  | 1 => d
  | (k + 2) => treeU q d (k + 1)
      + (Finset.range (k + 1)).inf' ⟨0, by simp⟩
          (fun j => treeU q d (k + 1 - j) + 20 * d * treeD q d ^ j) + 2

/-- Time scale with base `b` and cost `a * D ^ m` for a detour of `m` levels:
`V 0 = V 1 = b`, `V (k + 2) = V (k + 1) + min_{0 ≤ j ≤ k} (V (k + 1 - j) + a * D ^ (j + 1))`. -/
noncomputable def treeV (D b a : ℝ) : ℕ → ℝ
  | 0 => b
  | 1 => b
  | (k + 2) => treeV D b a (k + 1)
      + (Finset.range (k + 1)).inf' ⟨0, by simp⟩ (fun j => treeV D b a (k + 1 - j) + a * D ^ (j + 1))

end StrongDesign
