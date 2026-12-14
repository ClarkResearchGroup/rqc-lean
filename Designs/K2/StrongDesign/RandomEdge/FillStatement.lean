import StrongDesign.RandomEdge.StrongStatement

/-!
# Statement: strong 2-designs from i.i.d. edges via a fill time

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. The
proof is in `StrongDesign/RandomEdge/Restart.lean`; the paper proof is in `Notes/13_12_tree_upper_bound.tex`,
Section 2 (Lemmas 1 and 2: monotone coupling and restart).

Each of the `T` gates is Haar-random on an independent edge drawn from `w`. The fill hypothesis says that the annealed
voter started at any single site has reached `Finset.univ` after `τ` steps with probability at least `c`. By
monotonicity of the voter model in its starting set and restarting every `τ` steps, the chain started anywhere is not
absorbed after `k τ` steps with probability at most `(1 − c)^k`.

## Main statement

* `StrongDesignRandomEdgeFill`: with the fill hypothesis, `T ≥ τ (log(n/ε)/c + 1)` (mixed types) and
  `T ≥ randSameTimeCut n q cG ε` (same types, `cG` a lower bound on the cut weight of every non-absorbed set) give
  advantage `≤ ε` for every two-query experiment.
-/

noncomputable section

namespace StrongDesign

/-- Strong 2-design from i.i.d. edges in terms of a fill time `τ` with fill probability `c`:
`T ≥ τ (log(n/ε)/c + 1)` and `T ≥ randSameTimeCut n q cG ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignRandomEdgeFill : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (cG c ε : ℝ) (τ : ℕ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < cG →
    (∀ A : Finset (Fin n), ¬ Absorbed A → cG ≤ cutW w A) →
    0 < c → c ≤ 1 → 1 ≤ τ → (∀ x : Fin n, c ≤ (annVoter q w ^ τ) {x} Finset.univ) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (τ : ℝ) * (Real.log (n / ε) / c + 1) ≤ T →
    randSameTimeCut n q cG ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign

end
