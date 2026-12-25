import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.StrongKDesign.IntervalProj.Statement

/-!
# Weak `k`-designs in relative error from a fixed sweep, constant depending on `k`

* `intervalProj_weakRelLe_iff_sector`, `intervalProj_weakRelLe_iff_weakRelLe`: `IntervalProj.WeakRelLe` is the general
  weak relative error of `Designs/Model/RelativeErrorStatement.lean`.
* `weakRelSweepGap : WeakRelSweepGap`, from `weakRelSweep` (`Designs/Weak/Relative/HigherMoments/Criteria/Proof.lean`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `IntervalProj.WeakRelLe` is the two-sided bound in the sector `(t, 0)` for the law of the circuit. -/
theorem intervalProj_weakRelLe_iff_sector {n q : ℕ} (t : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    IntervalProj.WeakRelLe q t S ε ↔
      SecRelLower (lawAvg (q := q) S) t 0 (1 - ε) ∧ SecRelUpper (lawAvg (q := q) S) t 0 (1 + ε) :=
  relDesignLe_iff_sector t S ε

/-- **`IntervalProj.WeakRelLe q k` is weak relative error of order `k`.** -/
theorem intervalProj_weakRelLe_iff_weakRelLe {n q : ℕ} (hq : 1 ≤ q) (k : ℕ) {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) :
    IntervalProj.WeakRelLe q k S ε ↔ WeakRelLe (lawAvg (q := q) S) k ε :=
  relDesignLe_iff_weakRelLe hq k S ε

namespace IntervalProj

/-- **The same with a constant that may depend on `k`.** -/
theorem weakRelSweepGap : WeakRelSweepGap := by
  intro q k Δ χ hq hk
  obtain ⟨C, hC, h⟩ := weakRelSweep q Δ χ hq
  exact ⟨C, hC, fun n G _ B t W₀ W₁ L S ε hn hG hdeg hB hS hε hε1 ht =>
    (intervalProj_weakRelLe_iff_weakRelLe (q := q) (by omega) k S ε).2
      ((isRelativeDesign_circuitLaw_iff (by omega) S k ε).1 (h k n G B t W₀ W₁ L S ε hk hn hG hdeg hB hS hε hε1 ht))⟩

end IntervalProj

end StrongKDesign

end
