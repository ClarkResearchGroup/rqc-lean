import StrongDesign.Brickwork.GridDStatement
import StrongDesign.RelativeStatement
import StrongKDesign.RandomEdge.AllToAllStatement
import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Weak 2-designs with relative error, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures/RelativeTwoDesign.lean`, as corollaries of the relative-error criterion
(`RelativeCriterion` in `StrongDesign/RelativeStatement.lean`). Gates are independent Haar unitaries on `U(q²)`,
`q ≥ 2`, on `n ≥ 2` sites, and `0 < ε ≤ 1`. "2-design with relative error `ε`" means that the two-copy channel of the
circuit lies between `1 - ε` and `1 + ε` times that of a Haar unitary in the completely positive order.

## Main statements

* `RelativeDesignBlocks`: `R ≥ (10/κ) log (16 q n²/ε)` independent blocks of crossing rate at least `κ`.
* `RelativeDesignEdges`: `T ≥ 20 (E/m) log (16 q n²/ε)` uniformly random edges of an `m`-edge-connected graph with `E`
  edges.
* `RelativeDesignTree`: `T ≥ 20 (n - 1) log (16 q n²/ε)` uniformly random edges of a tree.
* `RelativeDesignAllToAll`: `T ≥ 10 n log (16 q n²/ε)` gates on uniformly random pairs of sites.
* `RelativeDesignWindows`: a fixed schedule with `R ≥ 10 log (16 q n²/ε)` disjoint connected windows, on any graph.
* `RelativeDesignBrickwork`: `D`-dimensional brickwork of depth `T ≥ 2D (10 log (16 q n²/ε) + 1)`.
* `RelativeDesignThinned`: `R ≥ (10/p) log (16 q n²/ε)` repetitions of a connected list of gates, when every gate is
  present independently with probability `p`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real

/-- The random circuit is a 2-design with relative error `ε`: its two-copy channel lies between `1 - ε` and `1 + ε`
times the Haar one in the completely positive order. -/
def RandomSchedule.IsRelativeTwoDesign {n : ℕ} (q : ℕ) (X : RandomSchedule n) (ε : ℝ) : Prop :=
  X.MomentGe q (1 - ε) ∧ X.MomentLe q (1 + ε)

/-- `T` independent gates, each on a random edge with law `w`. -/
def randomEdges {n : ℕ} (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) : RandomSchedule n :=
  RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))

open Classical in
/-- **Independent blocks**: the relative-error criterion with one logarithm and the same constants for every `q`. The
other blocks of `Bs` are arbitrary. -/
def RelativeDesignBlocks : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    10 / κ * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R → (RandomSchedule.concat Bs).IsRelativeTwoDesign q ε

/-! ## Random edges -/

/-- Uniformly random edges of an `m`-edge-connected graph. The hypotheses `h0` and `h1` say that `reW G` is a
probability distribution, which holds as soon as `G` has an edge. -/
def RelativeDesignEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → 1 ≤ m → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    20 * ((reE G : ℝ) / m) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    (randomEdges (reW G) h0 h1 T).IsRelativeTwoDesign q ε

/-- Uniformly random edges of a tree, in particular of a path or a star. -/
def RelativeDesignTree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → G.IsTree → 0 < ε → ε ≤ 1 →
    20 * ((n : ℝ) - 1) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    (randomEdges (reW G) h0 h1 T).IsRelativeTwoDesign q ε

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def RelativeDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → 10 * n * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    (randomEdges (unifW n) h0 h1 T).IsRelativeTwoDesign q ε

/-! ## Fixed schedules -/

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

/-- `R` repetitions of a connected list of gates, when every gate is present independently with probability `p`. -/
def RelativeDesignThinned : Prop :=
  ∀ (n q R : ℕ) [NeZero q] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : List (Edge n)) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 0 < p → IsWindow S → 0 < ε → ε ≤ 1 → 10 / p * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R →
    (RandomSchedule.concat (List.replicate R (thinned p h0 h1 S))).IsRelativeTwoDesign q ε

end StrongDesign
