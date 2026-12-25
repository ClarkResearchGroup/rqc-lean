import Designs.Model.ChoiStatement
import Designs.Model.LayeredSweepStatement
import Results.Definitions.Laws
import Results.Weak.Relative.HigherMoments

/-!
# Weak designs in relative error from a fixed sweep, constant depending on `k`: statement

This file imports only Mathlib (through the Statement files it imports).
The proof is in
`Misc/Designs/StrongKDesign/IntervalProj/Proof.lean`.

* `IntervalProj.WeakRelLe q k S ε`: `(1 − ε) haarChoi k ≤ lawChoi k S ≤ (1 + ε) haarChoi k` in PSD order, the weak
  relative error of order `k` in terms of the `k`-fold Choi matrices. The main line uses `WeakRelLe μ k ε`
  (`Designs/Model/RelativeErrorStatement.lean`) instead.
* `WeakRelSweepGap`: `WeakRelSweep` with a constant `C` that may depend on `k`.

Superseded: it follows from `WeakRelSweep` (`Results/Weak/Relative/HigherMoments.lean`),
where the constant does not depend on `k`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

variable {n : ℕ}

/-- The `k`-fold twirl of the circuit is within relative error `ε` of the Haar twirl, in completely positive order. -/
def WeakRelLe (q k : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) : Prop :=
  (lawChoi (q := q) k S - ((1 - ε : ℝ) : ℂ) • haarChoi k).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • haarChoi k - lawChoi (q := q) k S).PosSemidef

/-- **The same with a constant that may depend on `k`.** -/
def WeakRelSweepGap : Prop :=
  ∀ (q k Δ χ : ℕ), 2 ≤ q → 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → WeakRelLe q k S ε

end IntervalProj

end StrongKDesign

end
