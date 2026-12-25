import StrongKDesign.IntervalProj.Proof
import Misc.Designs.StrongKDesign.IntervalProj.Statement

/-!
# Weak `k`-designs in relative error from a fixed sweep, constant depending on `k`

* `weakRelSweepGap : WeakRelSweepGap`, from `weakRelSweep` (`StrongKDesign/IntervalProj/Proof.lean`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign

/-- **The same with a constant that may depend on `k`.** -/
theorem weakRelSweepGap : WeakRelSweepGap := by
  intro q k Δ χ hq hk
  obtain ⟨C, hC, h⟩ := weakRelSweep q Δ χ hq
  exact ⟨C, hC, fun n G _ B t W₀ W₁ L S ε hn hG hdeg hB hS hε hε1 ht =>
    h k n G B t W₀ W₁ L S ε hk hn hG hdeg hB hS hε hε1 ht⟩

end IntervalProj

end StrongKDesign

end
