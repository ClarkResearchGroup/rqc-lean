import StrongDesign.ExpanderDefs
import StrongDesign.UnifiedStatement
import StrongKDesign.ArbStatement
import StrongKDesign.SweepStatement

/-!
# Two copies on any connected graph: edge boundaries

Sweeps of a connected graph `G` of maximum degree `Δ` give a strong 2-design after
`O(Δ · boundarySum G + log (n/ε))` of them, where `boundarySum G` is read off from the edge boundaries of `G`. This
file imports only Mathlib (through the Statement and Defs files it imports) and is part of the audit surface.

## Main definitions

* `edgeProfile G s`: the least number of edges between `A` and its complement over the sets `A` with `s ≤ |A|` and
  `s ≤ n − |A|` (`0` if there is no such set, that is for `s > n/2`).
* `boundarySum G = ∑_{1 ≤ s ≤ n/2} 1 / edgeProfile G s`. It is meaningful for connected `G`, where
  `edgeProfile G s ≥ 1` on this range.
* `boundaryR₂ Δ G ε = 24 Δ · boundarySum G + 26 log (2n/ε)`, the count of windows.

## Statements

A window is a gate list that fires every edge of `G` (`CoversG G`); it may contain other gates, and there may be
arbitrary gates between windows. The local dimension is any `q ≥ 2`.

* `ProfileK2`: `boundaryR₂` windows give strong 2-error and mixed `(1,1)` error at most `ε`.
* `ProfileSweepK`: strong `k`-designs from consecutive graph sweeps, with `boundaryR₂` as the count for `k = 2`.
* `BoundarySumHalf`: `boundarySum G ≤ n/2` on every connected graph.
* `BoundarySumLog`: edge expansion `≥ h` gives `boundarySum G ≤ (1 + log n) / h`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

open Classical in
/-- The least number of edges between `A` and its complement over `A` whose two sides both have at least `s` sites. -/
def edgeProfile (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card = m}

/-- `∑_{1 ≤ s ≤ n/2} 1 / edgeProfile G s`. -/
def boundarySum (G : SimpleGraph (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (edgeProfile G s : ℝ)

/-- The number of windows for `k = 2`. -/
def boundaryR₂ (Δ : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  24 * Δ * boundarySum G + 26 * Real.log (2 * n / ε)

/-- The `k = 2` input from the edge boundaries. -/
def ProfileK2 : Prop :=
  ∀ (n q Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → 2 ≤ q → G.Connected →
    (∀ v, G.degree v ≤ Δ) → K2Windows n q (CoversG G) (boundaryR₂ Δ G)

/-- Strong `k`-designs from consecutive sweeps, with the edge-boundary count for `k = 2`. -/
def ProfileSweepK : Prop :=
  ∀ (n q k g Δ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) →
    HasWindows S 1 (Tiled R (GraphSweep G g)) → sweepR (boundaryR₂ Δ G) n q k g (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- `boundarySum G ≤ n/2`. -/
def BoundarySumHalf : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → boundarySum G ≤ n / 2

/-- Edge expansion makes `boundarySum G` logarithmic. -/
def BoundarySumLog : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ), 0 < h → EdgeExpansionGe G h →
    boundarySum G ≤ (1 + Real.log n) / h

end StrongKDesign

end
