import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement

/-!
# Weighted random gates: definitions

This file imports only Mathlib (through `Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement`). It holds the
definitions shared by the
relative-error criterion (`Designs/Weak/Relative/SecondMoments/CriterionStatement.lean`) and the older bound for the
sign chain with i.i.d. edges,
Theorem R of `Designs/TwoCopies/ConnectedBlocks/note/weak_random_edges.md`. That theorem is about the sign chain only
and is
superseded by the circuit-level statement `RelativeDesignEdges`
(`Designs/Weak/Relative/SecondMoments/ArchitecturesStatement.lean`); it is stated in
`Misc/Designs/BlockEquilibration/RandomEdgeStatement.lean`.

## Main definitions

* `cutWeight w A`: the total weight of the gates with exactly one endpoint in `A`; `IsCutBound w cG`.
* `pPrime q = ((q−1)/(q+1))²` and `constA n q = 2q²(1+q^{−n})/(q²−1)`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Gates are the ordered pairs of distinct sites. -/
def Gate.equivPair : Gate n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun e := ⟨(e.fst, e.snd), e.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Gate n) := Fintype.ofEquiv _ Gate.equivPair.symm

/-- The cut weight `w(∂A)`: total weight of the gates with exactly one endpoint in `A`. -/
def cutWeight (w : Gate n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e, if (e.fst ∈ A ↔ e.snd ∈ A) then 0 else w e

/-- `p' = ((q−1)/(q+1))²`. -/
def pPrime (q : ℝ) : ℝ := ((q - 1) / (q + 1)) ^ 2

/-- `A_q = 2q²(1 + q^{−n})/(q² − 1)`. -/
def constA (n : ℕ) (q : ℝ) : ℝ := 2 * q ^ 2 * (1 + q⁻¹ ^ n) / (q ^ 2 - 1)

/-- The hypotheses on the sampling: `w` is a probability vector and `cG ≥ 0` bounds every cut. -/
def IsCutBound (w : Gate n → ℝ) (cG : ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ 0 ≤ cG ∧
    ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → cG ≤ cutWeight w A

end BlockEquilibration
