import Designs.Graphs.ExpansionStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.WindowsStatement
import Designs.Model.SweepStatement
import Misc.Designs.StrongKDesign.SweepStatement

/-!
# Two copies on any connected graph: the matching profile

Sweeps of a connected graph `G` give a strong 2-design after `O(W_G + log (n/ε))` of them, where `W_G` is read off
from the crossing matchings of `G`. This file imports only Mathlib (through the Statement and Defs files it imports).
The main line states these results with the edge-boundary sum `boundarySum G` instead
(`Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement.lean`).

## Main definitions

* `IsCrossMatching G A M`: `M` is a matching of `G`-edges from `A` to its complement; `crossMatch G A` is the size
  of the largest one.
* `matchProfile G s = f_G(s)`: the least `crossMatch G A` over the sets `A` with `s ≤ |A|` and `s ≤ n − |A|`
  (`0` if there is no such set, that is for `s > n/2`).
* `profileW G = W_G = ∑_{1 ≤ s ≤ n/2} 1 / f_G(s)`. It is meaningful for connected `G`, where `f_G(s) ≥ 1` on this
  range.
* `profileR₂ G ε = (128/3) W_G + 40 log (n/ε)`, the count of windows.

## Statements

A window is a gate list that fires every edge of `G` (`CoversG G`); it may contain other gates, and there may be
arbitrary gates between windows. The local dimension is any `q ≥ 2`.

* `ProfileVoter`: after `R` windows the voter model started at one site is not absorbed with probability at most
  `exp (((32/3) W_G − R/4) / 10)`.
* `MatchingProfileK2`: `profileR₂` windows give a strong `ε`-approximate 2-design.
* `MatchingProfileSweepK`: strong `k`-designs from consecutive graph sweeps, with `profileR₂` as the count for `k = 2`.
* `ProfileWHalf`: `W_G ≤ n/2` on every connected graph.
* `ProfileWLog`: if every cut has a crossing matching of size at least `h · min (|A|, n − |A|)`, then
  `W_G ≤ (1 + log n) / h`.
* `RowExpanderW`: edge expansion `≥ h` and degree at most `∆` give `W_G ≤ (2∆ − 1)(1 + log n) / h`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- `M` is a matching of `G`-edges, each oriented from `A` to the complement of `A`. -/
def IsCrossMatching (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ m ∈ M, m.1 ∈ A ∧ m.2 ∉ A ∧ G.Adj m.1 m.2) ∧ ∀ m ∈ M, ∀ m' ∈ M, m.1 = m'.1 ∨ m.2 = m'.2 → m = m'

open Classical in
/-- The size of the largest matching of `G`-edges crossing `A`. -/
def crossMatch (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun M => IsCrossMatching G A M).sup Finset.card

/-- `f_G(s)`: the least `crossMatch G A` over `A` whose two sides both have at least `s` sites. -/
def matchProfile (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset (Fin n), s ≤ A.card ∧ s ≤ n - A.card ∧ crossMatch G A = m}

/-- `W_G = ∑_{1 ≤ s ≤ n/2} 1 / f_G(s)`. -/
def profileW (G : SimpleGraph (Fin n)) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (matchProfile G s : ℝ)

/-- The number of windows for `k = 2`. -/
def profileR₂ (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ := 128 / 3 * profileW G + 40 * Real.log (n / ε)

/-- The voter model after `R` windows. -/
def ProfileVoter : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (M R : ℕ) (S : Fin M → Edge n) (y : Fin n),
    2 ≤ n → 2 ≤ q → G.Connected → HasWindows S R (CoversG G) →
    alphaAt q S y ≤ Real.exp ((32 / 3 * profileW G - R / 4) / 10)

/-- The `k = 2` input from the matching profile. -/
def MatchingProfileK2 : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → 2 ≤ q → G.Connected → K2Windows n q (CoversG G) (profileR₂ G)

/-- Strong `k`-designs from consecutive sweeps, with the matching-profile count for `k = 2`. -/
def MatchingProfileSweepK : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected →
    HasWindows S 1 (Tiled R (GraphSweep G g)) → sweepR (profileR₂ G) n q k g (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- `W_G ≤ n/2`. -/
def ProfileWHalf : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → profileW G ≤ n / 2

/-- Matching expansion makes `W_G` logarithmic. -/
def ProfileWLog : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (h : ℝ), 0 < h →
    (∀ A : Finset (Fin n), h * (min A.card (n - A.card) : ℕ) ≤ crossMatch G A) →
    profileW G ≤ (1 + Real.log n) / h

/-- Edge expansion bounds the matching profile weight. -/
def RowExpanderW : Prop :=
  ∀ (n Δ : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ Δ → 0 < h → (∀ v, G.degree v ≤ Δ) →
    EdgeExpansionGe G h → profileW G ≤ (2 * (Δ : ℝ) - 1) * (1 + Real.log n) / h

end StrongKDesign

end
