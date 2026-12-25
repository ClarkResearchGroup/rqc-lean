import Designs.ApproxDesign.LawStatement
import Designs.Model.LayeredSweepStatement

/-!
# Weak designs in relative error from a fixed sweep: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`. `B` is a fixed sweep: its gates are edges of `G`,
every edge of `G` occurs exactly once, and `B` is a concatenation of at most `χ` layers of vertex-disjoint gates
(`LayeredSweep`). The circuit contains `t` consecutive repetitions of `B`, with independent Haar gates on `U(q²)`; other
gates may come before and after them.

`circuitLaw q S` is the law of the circuit, and `ApproxDesign.IsRelativeDesign ν k ε`
(`Designs/ApproxDesign/Statement.lean`) is weak relative error `ε` of order `k`: every outcome of every experiment with
`k` queries to `U` has the same probability as for a Haar random `U`, up to a factor `1 ± ε`.

## Main definitions

* `relCount k n ε = k L_k log (1 + n / L_k) + log (1/ε)`, `L_k = log (2k)`.

## Statements

* `WeakRelSweep`: for all `q ≥ 2`, `Δ` and `χ` there is `C` such that for all `k ≥ 1`, `n ≥ 2`, `G`, `B`, `ε`, the condition
  `t ≥ C relCount k n ε` implies `IsRelativeDesign (circuitLaw q S) k ε`. The constant does not depend on `k`, `n`, `ε` or the graph.

There is no relation between `Δ` and `q`. The reversed sweep satisfies the same hypotheses, so the statement holds for both
directions of traversal.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

namespace IntervalProj

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- The count of sweeps up to a constant: `k L log (1 + n / L) + log (1/ε)` with `L = log (2k)`. -/
def relCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + Real.log (1 / ε)

/-- **Weak `k`-designs in relative error from a fixed sweep.** The constant is chosen after `q, Δ, χ` and before
`k, n, G, B, ε`. -/
def WeakRelSweep : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      1 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → IsRelativeDesign (circuitLaw q S) k ε

end IntervalProj

end StrongKDesign

end
