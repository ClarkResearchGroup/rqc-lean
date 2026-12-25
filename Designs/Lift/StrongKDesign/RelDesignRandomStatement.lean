import StrongKDesign.RelDesignStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Weak `k`-designs with relative error from random edges: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `StrongKDesign/RelDesign/RandomProof.lean`.

## The model

Each of `T` gates is an independent Haar gate on `U(q²)`, on an ordered pair of distinct sites drawn independently from
a probability vector `w`. `IsCutBoundE w c` says that `w` is a probability vector and that for every nonempty proper
subset of the sites the pairs with exactly one end in it have total weight at least `c`
(`StrongKDesign/RandomEdge/WeakStatement.lean`). There is no other condition on `w`. For uniformly random edges of a
connected graph with `E` edges and edge connectivity `m`, `c = m / E`.

## Main statements

* `iidChoi t w T`: the Choi matrix of `X ↦ 𝔼 U^{⊗t} X (U^{⊗t})†` for the law `iidLawW n q w T` of the random circuit,
  with the average over the gates and over the pairs of sites.
* `RelIidDesignLe q t w T ε`: `(1 − ε) haarChoi t ≤ iidChoi t w T ≤ (1 + ε) haarChoi t` in PSD order.
* `RelRandomEdge`: `T ≥ (C / c) log (n/ε)` gates give relative error `ε` for every `t ≤ k`, with `C` depending on `q`
  and `k` only.
* `RelRandomEdgeAdaptive`: the same number of gates gives error at most `ε` (total variation, i.e. half trace norm)
  against every adaptive experiment with at most `k` queries, on a fixed word in `{U, Uᵀ}` or in `{U†, Ū}`.

Both assume `n ≥ 2` and `0 < ε ≤ 1`. Experiments with queries to both `U` and `U†` are not covered. For the additive
weak error `WeakRandomEdgeCutGap` (`Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`) has a constant that is an explicit
function of `q`, `k` and `pathGap q k`.

The constants are existential. `C` is chosen after `q, k` and before `n, w, c, T, ε`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The `t`-fold Choi matrix of the circuit of `T` independent Haar gates on random pairs drawn from `w`: the mixture of
the Choi matrices of the schedules `S` with weights `∏ᵢ w (S i)`. -/
def iidChoi (t : ℕ) (w : Edge n → ℝ) (T : ℕ) : Matrix (TIdx n q t) (TIdx n q t) ℂ :=
  ∑ S : Fin T → Edge n, ((schedWeight w S : ℝ) : ℂ) • lawChoi t S

/-- The circuit of `T` random gates is a weak `t`-design with relative error `ε`: `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in PSD
order for the `t`-fold Choi matrices `J` of the random circuit and `J₀` of Haar. -/
def RelIidDesignLe (q t : ℕ) (w : Edge n → ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  (iidChoi (q := q) t w T - ((1 - ε : ℝ) : ℂ) • haarChoi t).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • haarChoi t - iidChoi (q := q) t w T).PosSemidef

/-- **Weak relative-error `k`-designs from random edges.** For all `q ≥ 2` and `k ≥ 1` there is `C` such that for every
law `w` of the pairs on `n ≥ 2` sites whose cuts all have weight at least `c > 0`, `T ≥ (C / c) log (n/ε)` random gates
have relative error `ε`, for every `t ≤ k`. -/
def RelRandomEdge : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → ∀ t ≤ k, RelIidDesignLe q t w T ε

/-- **Adaptive experiments with queries of one direction.** Under the same hypotheses every experiment with at most `k`
queries, on a fixed word in `{U, Uᵀ}` or in `{U†, Ū}`, has error at most `ε` in the half norm. -/
def RelRandomEdgeAdaptive : Prop :=
  ∀ q k : ℕ, 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → SErrLeFT (iidLawW n q w T) k ε ∧ SErrLeBwd (iidLawW n q w T) k ε

end StrongKDesign

end
