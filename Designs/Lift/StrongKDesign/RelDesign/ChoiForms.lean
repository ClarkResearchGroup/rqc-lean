import StrongKDesign.LargeQStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Relative error for the `t`-fold Choi matrices `lawChoi` and `iidChoi`

The theorems on weak relative error are stated with `WeakRelLe` (`StrongKDesign/RelErrorStatement.lean`). Their proofs
work with the `t`-fold Choi matrices, one order `t` at a time, for a fixed circuit and for random edges. This file has
these two forms. They are used inside the proofs only; `StrongKDesign/RelDesign/ErrorForms.lean` proves that they are
the bounds of `WeakRelLe` in the sector `(t, 0)`.

## Main definitions

* `RelDesignLe q t S ε`: `(1 − ε) haarChoi t ≤ lawChoi t S ≤ (1 + ε) haarChoi t` in PSD order.
* `iidChoi t w T`: the `t`-fold Choi matrix of the circuit of `T` random gates on pairs drawn from `w`.
* `RelIidDesignLe q t w T ε`: `(1 − ε) haarChoi t ≤ iidChoi t w T ≤ (1 + ε) haarChoi t` in PSD order.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `S` is a weak `t`-design with relative error `ε`: `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in PSD order for the `t`-fold Choi
matrices `J` of the circuit and `J₀` of Haar. -/
def RelDesignLe (q t : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) : Prop :=
  (lawChoi (q := q) t S - ((1 - ε : ℝ) : ℂ) • haarChoi t).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • haarChoi t - lawChoi (q := q) t S).PosSemidef

/-- The `t`-fold Choi matrix of the circuit of `T` independent Haar gates on random pairs drawn from `w`: the mixture of
the Choi matrices of the schedules `S` with weights `∏ᵢ w (S i)`. -/
def iidChoi (t : ℕ) (w : Edge n → ℝ) (T : ℕ) : Matrix (TIdx n q t) (TIdx n q t) ℂ :=
  ∑ S : Fin T → Edge n, ((schedWeight w S : ℝ) : ℂ) • lawChoi t S

/-- The circuit of `T` random gates is a weak `t`-design with relative error `ε`: `(1 − ε) J₀ ≤ J ≤ (1 + ε) J₀` in PSD
order for the `t`-fold Choi matrices `J` of the random circuit and `J₀` of Haar. -/
def RelIidDesignLe (q t : ℕ) (w : Edge n → ℝ) (T : ℕ) (ε : ℝ) : Prop :=
  (iidChoi (q := q) t w T - ((1 - ε : ℝ) : ℂ) • haarChoi t).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • haarChoi t - iidChoi (q := q) t w T).PosSemidef

end StrongKDesign

end
