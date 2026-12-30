import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Designs.Graphs.GridDStatement

/-!
# Relative error for fixed schedules through the crossing rate: statements

This file imports only Mathlib (through the Statement files it imports). The main-line theorem for these schedules is
`RelativeDesignFixedSchedule` (`Results/Weak/Relative/SecondMoments.lean`), with
`log (2n/ε) / log ((q+1)²/(4q))` connected windows: for qubits `8.5 log (2n/ε)`, and fewer for larger `q`. The count
here is larger for all `n`, `q` and `ε`.

The conclusion is `X.IsRelativeTwoDesign q ε`, which compares the two-copy channels. It is the same as
`WeakRelLe (randLaw q X) 2 ε` of the main line (`isRelativeTwoDesign_iff_weakRelLe`).

## Main statements

* `RelativeDesignWindows`: a fixed schedule with `R ≥ 10 log (16 q n²/ε)` disjoint connected windows, on any graph.
* `RelativeDesignBrickwork`: `D`-dimensional brickwork of depth `T ≥ 2D (10 log (16 q n²/ε) + 1)`.
-/

noncomputable section

namespace StrongDesign

open Real

/-- The random circuit is a 2-design with relative error `ε`: its two-copy channel lies between `1 - ε` and `1 + ε`
times the Haar one in the completely positive order. -/
def RandomSchedule.IsRelativeTwoDesign {n : ℕ} (q : ℕ) (X : RandomSchedule n) (ε : ℝ) : Prop :=
  X.MomentGe q (1 - ε) ∧ X.MomentLe q (1 + ε)

/-- A fixed schedule with `R` disjoint connected windows and arbitrary gates between them. -/
def RelativeDesignWindows : Prop :=
  ∀ (n q M R : ℕ) [NeZero q] (S : Fin M → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 10 * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R →
    (RandomSchedule.fixed (List.ofFn S)).IsRelativeTwoDesign q ε

/-- `D`-dimensional brickwork on the grid of side `L` (`n = L^D` sites), in depth (number of layers `T`). -/
def RelativeDesignBrickwork : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    2 * D * (10 * log (16 * q * ((L : ℝ) ^ D) ^ 2 / ε) + 1) ≤ T →
    (RandomSchedule.fixed (List.ofFn S)).IsRelativeTwoDesign q ε

end StrongDesign
