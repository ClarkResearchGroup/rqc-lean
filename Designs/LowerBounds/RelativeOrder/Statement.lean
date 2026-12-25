import StrongKDesign.RelDesignRandomStatement
import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Relative error from random edges: lower bounds linear in the order `k`

This file imports only Mathlib (through the Statement files it imports). The proofs are in
`LowerBounds/RelativeOrder/Proof.lean`.

## The setting

`n` sites of dimension `q`, and `T` independent Haar gates on `U(q²)`, each on an ordered pair of distinct sites drawn
from a probability vector `w`. `iidChoi k w T` is the `k`-fold Choi matrix of this random circuit and `haarChoi k` that
of Haar (`StrongKDesign/RelDesignRandomStatement.lean`). `A` is a set of sites and `c = cutW w A` is the total weight
of the pairs with exactly one end in `A`. Put `a = q^|A|` and `b = q^(n-|A|)`.

Only the upper half of the relative error is assumed: `C · haarChoi k − iidChoi k w T` is positive semidefinite
(`IidChoiLe q k w T C`). A relative-error `k`-design at error `ε` satisfies it with `C = 1 + ε`.

## Main statements

* `RelIidCutBound`: `(1 − c)^T ≤ C · cutAccept k a b`, where `cutAccept k a b = ∏_{j<k} (a+j)(b+j) / ((1+j)(ab+j))`.
  No condition on `k`, `A` or `c`.
* `RelIidCutGeom`: for `A` nonempty and proper and `k ≤ q^n`, `(1 − c)^T ≤ C (15/16)^(k−1)`.
* `RelIidOrderLower`: under the same conditions `(1 − c) ((k−1) log(16/15) − log C) ≤ c T`.
* `RelIidDesignOrderLower`: the same with `C = 1 + ε` for `RelIidDesignLe`.
* `RelRandomEdgeOrderLower`: for uniformly random edges of a graph with `E` edges and `m` edges across `A`,
  `(E − m) ((k−1) log(16/15) − log C) ≤ m T`, so `T` is at least of order `(E/m) k`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The upper half of the relative error with constant `C`: `C · haarChoi k − iidChoi k w T` is positive
semidefinite, where `iidChoi k w T` is the `k`-fold Choi matrix of `T` Haar gates on i.i.d. pairs drawn from `w`. -/
def IidChoiLe {n : ℕ} (q k : ℕ) (w : Edge n → ℝ) (T : ℕ) (C : ℝ) : Prop :=
  (((C : ℝ) : ℂ) • haarChoi (n := n) (q := q) k - iidChoi (q := q) k w T).PosSemidef

/-- `∏_{j<k} (a+j)(b+j) / ((1+j)(ab+j))`: the probability that the `k` copies of a Haar random pure state of
`ℂ^a ⊗ ℂ^b` pass the projection onto the symmetric subspace of the `k` copies of `ℂ^a`. -/
def cutAccept (k a b : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (((a : ℝ) + j) * ((b : ℝ) + j)) / ((1 + (j : ℝ)) * ((a : ℝ) * b + j))

/-- **Cut bound.** For every probability vector `w`, every set `A` of sites and every `k`,
`(1 − cutW w A)^T ≤ C · cutAccept k q^|A| q^(n−|A|)`. -/
def RelIidCutBound : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (C : ℝ), 1 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    IidChoiLe q k w T C → (1 - cutW w A) ^ T ≤ C * cutAccept k (q ^ A.card) (q ^ (n - A.card))

/-- **Geometric decay in `k`.** For `A` nonempty and proper and `1 ≤ k ≤ q^n`,
`(1 − cutW w A)^T ≤ C (15/16)^(k−1)`. -/
def RelIidCutGeom : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ n →
    A.Nonempty → A ≠ Finset.univ → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    IidChoiLe q k w T C → (1 - cutW w A) ^ T ≤ C * (15 / 16 : ℝ) ^ (k - 1)

/-- **Number of gates, linear in `k`.** For `A` nonempty and proper with cut weight `c` and `1 ≤ k ≤ q^n`,
`(1 − c) ((k−1) log(16/15) − log C) ≤ c T`. -/
def RelIidOrderLower : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ n →
    A.Nonempty → A ≠ Finset.univ → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    IidChoiLe q k w T C →
      (1 - cutW w A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C) ≤ cutW w A * T

/-- **Relative-error designs.** A weak `k`-design with relative error `ε` from i.i.d. pairs has
`(1 − c) ((k−1) log(16/15) − log(1+ε)) ≤ c T`, where `c` is the weight of any cut and `k ≤ q^n`. -/
def RelIidDesignOrderLower : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (ε : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ n →
    A.Nonempty → A ≠ Finset.univ → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    RelIidDesignLe q k w T ε →
      (1 - cutW w A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log (1 + ε)) ≤ cutW w A * T

/-- The number of edges of `G` from `A` to its complement. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) : ℕ :=
  ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

/-- **Uniformly random edges of a graph.** `G` has `E = reE G ≥ 1` edges, `m = cutEdges G A` of them across the
nonempty proper set `A`, and `1 ≤ k ≤ q^n`. Then `(E − m) ((k−1) log(16/15) − log C) ≤ m T`. -/
def RelRandomEdgeOrderLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : ℝ), 2 ≤ q → 1 ≤ k →
    k ≤ q ^ n → A.Nonempty → A ≠ Finset.univ → 1 ≤ reE G → IidChoiLe q k (reW G) T C →
      ((reE G : ℝ) - cutEdges G A) * (((k : ℝ) - 1) * Real.log (16 / 15) - Real.log C) ≤ cutEdges G A * T

end StrongKDesign

end
