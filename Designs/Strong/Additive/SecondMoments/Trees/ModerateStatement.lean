import Designs.ApproxDesign.LawStatement
import Designs.Graphs.CompleteTreeStatement

/-!
# Statement: strong 2-designs from random edges of complete trees of moderate degree

This file imports only Mathlib (through `Designs/Graphs/CompleteTreeStatement.lean` and
`Designs/ApproxDesign/LawStatement.lean`) and is an audit surface. The proof is in
`Designs/Strong/Additive/SecondMoments/Trees/Hit/`.

Each gate is Haar-random on an independent, uniformly random edge of the complete `d`-ary tree of height `H`
(`n = 1 + d + ... + d^H` sites, local dimension `q`).

* `StrongDesignTreeModerate`: if `q = 2` and `2 ≤ d ≤ 22`, or `(q² + 1 + d)² < d q⁴`, then
  `C n H (log (H + 2))^a log(n/ε)` gates give a strong `ε`-approximate 2-design
  (`ApproxDesign.IsStrongDesign`) for the law `randomEdgeLaw q (treeW root par) T`, where `C` and `a` depend only on `q` and `d`.
  Since `H ≤ log₂ n`, this is `n log n log(n/ε)` up to a power of `log log n`.

The second condition holds for `d` from `2` up to about `q⁴` (for `q = 3`, `2 ≤ d ≤ 59`) and never for `q = 2`.
For `d ≥ 8 q⁴` the voter chain needs more than `n (log n)^b` gates for every fixed `b`
(`LowerStatement.lean`).
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree of moderate degree. -/
def StrongDesignTreeModerate : Prop :=
  ∀ q d : ℕ, 2 ≤ q → 2 ≤ d → (q = 2 ∧ d ≤ 22) ∨ (q ^ 2 + 1 + d) ^ 2 < d * q ^ 4 →
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ,
      ∀ (n H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ), IsDaryTree d H root par ht → 1 ≤ H →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ, C * n * H * Real.log (H + 2) ^ a * Real.log (n / ε) ≤ T →
          IsStrongDesign (randomEdgeLaw q (treeW root par) T) 2 ε

end StrongDesign

end
