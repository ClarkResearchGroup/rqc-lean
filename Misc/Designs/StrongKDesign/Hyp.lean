import Designs.Model.MiddleStatement
import Designs.Model.ErrorStatement

/-!
# Strong `k`-designs: the analytic inputs, as hypotheses: superseded part

The part of `Designs/Model/MiddleStatement.lean` that the main line does not use.

## Main declarations

* `OneSidedSandwich n q k`: TEX (`Notes/02_12_strong_designs_brickwork_arbitrary.tex`) Proposition 6, both parts, with the
  constant `η + 2δ + 4√(2δ)`. It is proved for all `n, q, k` (`oneSidedSandwich`,
  `Misc/Designs/StrongKDesign/Sandwich/Assembly3.lean`).

TEX states Proposition 6 in the full norm: `s_full ≤ a_full + 2δ_full + 4√(2δ_full)`. With `x_full = 2 x` this reads
`s ≤ a + 2δ + 4√δ` in the half norm, which implies the form `s ≤ a + 2δ + 4√(2δ)` used here.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## TEX Proposition 6 -/

/-- One-sided sandwiching (TEX Proposition 6), for `U = A V B` with `B` firing first (the schedule
`cat (cat B V) A`) and a word `w` of length at most `k`:
(i) if the last letter is `U` or `Ū`, the error on `w` is at most `η + 2δ + 4√(2δ)` when `s_{k−1}(ν_A) ≤ δ` and
`a→_k(ν_V) ≤ η`, with no assumption on `B`;
(ii) if the last letter is `U†` or `Uᵀ`, the same holds when `s_{k−1}(ν_B) ≤ δ` and `a→_k(ν_V†) ≤ η`, with no
assumption on `A`. -/
def OneSidedSandwich (n q k : ℕ) : Prop :=
  ∀ (a v b : ℕ) (A : Fin a → Edge n) (V : Fin v → Edge n) (B : Fin b → Edge n) (δ η : ℝ) (r : ℕ)
    (w : Word (r + 1)), r + 1 ≤ k →
    ((w (Fin.last r) = .fwd ∨ w (Fin.last r) = .conj) →
      SErrLe (lawAvg (q := q) A) (k - 1) δ → AFwdLe (lawAvg (q := q) V) k η →
      WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ))) ∧
    ((w (Fin.last r) = .adj ∨ w (Fin.last r) = .trans) →
      SErrLe (lawAvg (q := q) B) (k - 1) δ → AFwdLe (lawInvAvg (q := q) V) k η →
      WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)))

end StrongKDesign
