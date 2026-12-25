import Designs.Model.ErrorStatement

/-!
# The two-block lift: statement

This file imports only Mathlib (through the Statement files imported by `Designs/Model/ErrorStatement.lean`) and is part
of the audit surface. It states that two blocks with small parallel error, one of them for the inverse law, give a
strong `k`-design when they follow each other.

Sources: `two-factor-cascade-strong-designs.pdf` (22 Dec 2026), Theorem 4.4; Anthropic note 000117, "Two weak make
one strong, against quantum queries" (github.com/anthropics/crypto-notes, MIT / CC0), Theorem 4.2.

## Statement

* `CascadeLift`: if every sector `U^{⊗p} ⊗ Ū^{⊗p'}` with `p + p' ≤ k` has error at most `η₁` for the law of `S` and
  at most `η₂` for the inverse law of `T`, then the circuit that fires `S` first and then `T` has strong `k`-error at
  most `(2k + 1)(√(2η₁) + √(2η₂))`. All errors are half norms, as in `Designs/Model/ErrorStatement.lean`.

The unitary of `cat S T` is `U_T U_S = (U_T†)† U_S`. The two factors of the cascade are therefore `U_T†`, whose law is
`lawInvAvg T`, and `U_S`, whose law is `lawAvg S`. The laws may differ and no schedule is reversed.

The proof is `StrongKDesign.cascadeLift` in `Proof.lean`.

## Degenerate cases (checked on paper)

The statement needs no side condition on `n`, `q`, `k`, `a`, `b` or on the signs of `η₁`, `η₂`:

* **Negative `η`.** `AFwdLe μ k η` includes the sector `p = p' = 0`, whose register has one element for all `n`, `q`.
  That sector has a test, and its error is nonnegative, so `AFwdLe μ k η` implies `0 ≤ η`. The value
  `Real.sqrt x = 0` for `x < 0` therefore plays no role.
* **`k = 0`.** The only word is empty, the outcome distribution does not depend on `U`, and the error is `0`.
* **`q = 0`, `n ≥ 1`.** The register is empty, so no input state has trace `1` and `SErrLe` holds vacuously.
* **`q = 1`, or `n = 0`.** The register has one element and every unitary is a phase. A phase on the register does not
  change the output of a fixed-word experiment, so the error is `0`.
* **`n = 1`, or empty schedules.** There are no gates (`Edge 1` is empty) or none are fired, and the circuit is `1`.
  Its law is a probability measure on the unitaries, and the argument applies to every pair of such laws.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The two-block lift.** `S` fires first, then `T`. If the law of `S` and the inverse law of `T` have parallel
errors at most `η₁` and `η₂` in every sector `p + p' ≤ k`, then `cat S T` has strong `k`-error at most
`(2k + 1)(√(2η₁) + √(2η₂))`. -/
def CascadeLift : Prop :=
  ∀ (n q k a b : ℕ) (S : Fin a → Edge n) (T : Fin b → Edge n) (η₁ η₂ : ℝ),
    AFwdLe (lawAvg (q := q) S) k η₁ → AFwdLe (lawInvAvg (q := q) T) k η₂ →
    SErrLe (lawAvg (q := q) (cat S T)) k ((2 * k + 1) * (√(2 * η₁) + √(2 * η₂)))

end StrongKDesign
