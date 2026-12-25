import Designs.Strong.Additive.SecondMoments.Trees.DesignStatement

/-!
# Statement: strong 2-designs from random edges of the complete `d`-ary tree, better constant

`StrongDesignTreeSharp`: `(treeTau + 1) (5/2 · log(n/ε) + 1)` gates, where `StrongDesignTree`
(`Designs/Strong/Additive/SecondMoments/Trees/DesignStatement.lean`) has `100 · treeTau · log(n/ε)`. It is proved by
restarting the voter chain, not through the influence criterion.
-/

noncomputable section

namespace StrongDesign

/-- Strong 2-design from i.i.d. uniform edges of the complete `d`-ary tree: for `d ≥ 200 (q² + 1) H log d`,
`T ≥ (treeTau q n d H + 1) (5/2 · log(n/ε) + 1)` gates give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignTreeSharp : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 1 ≤ H → 2 ≤ d →
    200 * ((q : ℝ) ^ 2 + 1) * H * Real.log d ≤ d →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (treeTau q n d H + 1) * (5 / 2 * Real.log (n / ε) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (treeW root par) T Q₁ Q₂ x ≤ ε

end StrongDesign
