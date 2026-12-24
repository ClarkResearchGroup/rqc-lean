import StrongKDesign.LargeQStatement
import StrongKDesign.LayeredSweepStatement
import StrongKDesign.Middle.PathGap

/-!
# Weak designs in relative error from a fixed sweep: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`. `B` is a fixed sweep: its gates are edges of `G`,
every edge of `G` occurs exactly once, and `B` is a concatenation of at most `χ` layers of vertex-disjoint gates
(`LayeredSweep`). The circuit contains `t` consecutive repetitions of `B`, with independent Haar gates on `U(q²)`; other
gates may come before and after them.

`lawChoi k S` and `haarChoi k` are the Choi matrices of `X ↦ 𝔼 U^{⊗k} X (U^{⊗k})†` for the circuit and for Haar
(`LargeQStatement.lean`). The PSD order of Choi matrices is the completely positive order of the maps.

## Main definitions

* `WeakRelLe q k S ε`: `(1 − ε) haarChoi ≤ lawChoi ≤ (1 + ε) haarChoi` in PSD order.
* `relCount k n ε = k L_k log (1 + n / L_k) + log (1/ε)`, `L_k = log (2k)`.

## Statements

* `WeakRelSweep`: for all `q ≥ 2`, `Δ`, `χ` and `γ > 0` there is `C` such that for all `k ≥ 1`, `n ≥ 2`, `G`, `B`, `ε`, the
  condition `PathGapGe q k γ` and `t ≥ C relCount k n ε` imply `WeakRelLe q k S ε`. The constant does not depend on `k`,
  `n`, `ε` or the graph. `PathGapGe q k γ` is a bound for all orders `r ≤ k` and all path lengths.
* `WeakRelSweepGap`: the same without a gap hypothesis; here `C` depends on `k` as well (through `pathGap q k`).

There is no relation between `Δ` and `q`. The reversed sweep satisfies the same hypotheses, so the statement holds for both
directions of traversal.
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

/-- The count of sweeps up to a constant: `k L log (1 + n / L) + log (1/ε)` with `L = log (2k)`. -/
def relCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + Real.log (1 / ε)

/-- **Weak `k`-designs in relative error from a fixed sweep.** The constant is chosen after `q, Δ, χ, γ` and before
`k, n, G, B, ε`. -/
def WeakRelSweep : Prop :=
  ∀ (q Δ χ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : List (Edge n)) (t : ℕ) (W₀ W₁ : List (Edge n))
      (L : ℕ) (S : Fin L → Edge n) (ε : ℝ),
      1 ≤ k → 2 ≤ n → PathGapGe q k γ → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B →
      List.ofFn S = W₀ ++ (List.replicate t B).flatten ++ W₁ → 0 < ε → ε ≤ 1 →
      C * relCount k n ε ≤ t → WeakRelLe q k S ε

/-- **The same without a gap hypothesis**, with a constant that depends on `k`. -/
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
