import Architectures.Hypercube.HypercubeStatement
import Architectures.RandomEdges.DepthStatement
import StrongDesign.BlockStatement
import StrongDesign.Brickwork.GridDStatement
import StrongKDesign.RandomEdge.AllToAllStatement

/-!
# Strong 2-designs, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures/TwoDesign.lean`. Gates are independent Haar unitaries on `U(q²)`, `q ≥ 2`, on `n ≥ 2` sites, and
`0 < ε ≤ 1`. "Strong 2-design with error `ε`" means that every two-query experiment, of any query types, has advantage
at most `ε`. `E = reE G` is the number of edges of `G` and `h` its edge expansion (`EdgeExpansionGe G h`).

## Main statements

* `TwoDesignExpansion`: `T ≥ 18 (E/h) log (2n/ε)` uniformly random edges of `G`.
* `TwoDesignAllToAll`: `T ≥ 9 n log (2n/ε)` gates on uniformly random pairs of sites.
* `TwoDesignStar`: `T ≥ 18 (n − 1) log (2n/ε)` uniformly random edges of a star.
* `TwoDesignTypical`: one sample of `T ≥ 34 (E/h) log (8n/(εδ))` random edges, with probability at least `1 − δ`.
* `TwoDesignTypicalAllToAll`: the same for `T ≥ 17 n log (8n/(εδ))` random pairs.
* `TwoDesignExpanderSweeps`: `R ≥ 50 (Δ/h) log (2n/ε)` blocks that fire every edge (maximum degree `Δ`).
* `TwoDesignBrickworkWindows`: `D`-dimensional grid of side `L`, `R ≥ 67 D² L + 26 log (2n/ε)` grid windows.
* `TwoDesignBrickwork`: the same for brickwork, at depth `T ≥ 2D (67 D² L + 26 log (2n/ε) + 1)`.
* `TwoDesignBrickworkLine`: one dimension, depth `T ≥ 2 (max (3.11 (L − 2) + 4.49 log (L/ε), 17 log (L/ε)) + 1)`.
* `TwoDesignHypercube`: `R ≥ 24 (1 + log (n/2)) + 26 log (2n/ε)` hypercube blocks.
* `TwoDesignMatchings`: `R ≥ 136 log (2n/ε)` independent uniformly random matching layers.
* `TwoDesignWeak`: two queries in the same direction, `T ≥ 18 (E/m) log (n/ε)` random edges of an `m`-edge-connected
  graph.
* `TwoDesignWeakTree`: two queries in the same direction, `T ≥ 18 (n − 1) log (n/ε)` random edges of a tree.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real

/-- Uniformly random edges of a graph with edge expansion at least `h`. -/
def TwoDesignExpansion : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
    18 * ((reE G : ℝ) / h) * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def TwoDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    9 * n * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (unifW n) T Q₁ Q₂ x ≤ ε

/-- Uniformly random edges of a star. -/
def TwoDesignStar : Prop :=
  ∀ (n q : ℕ) [NeZero q] (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    18 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) (reW (starGraph c)) T Q₁ Q₂ x ≤ ε

open Classical in
/-- A sample of `T` uniformly random edges of an expander fails to be a strong 2-design with probability at most `δ`. -/
def TwoDesignTypical : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h ε δ : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    34 * ((reE G : ℝ) / h) * log (8 * n / (ε * δ)) ≤ T →
    (∑ S : Fin T → Edge n, schedWeight (reW G) S * if IsStrongTwoDesign q (List.ofFn S) ε then 0 else 1) ≤ δ

open Classical in
/-- `TwoDesignTypical` for uniformly random pairs of sites. -/
def TwoDesignTypicalAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε δ : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    17 * n * log (8 * n / (ε * δ)) ≤ T →
    (∑ S : Fin T → Edge n, schedWeight (unifW n) S * if IsStrongTwoDesign q (List.ofFn S) ε then 0 else 1) ≤ δ

/-- Independent blocks, fixed or random, that fire every edge of a graph of maximum degree `Δ` and edge expansion at
least `h`. -/
def TwoDesignExpanderSweeps : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (h ε : ℝ)
    (Bs : List (RandomSchedule n)) (R : ℕ),
    2 ≤ q → 2 ≤ n → MaxDegLe G Δ → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → CoversG G (B.sched ω)) Bs →
    50 * ((Δ : ℝ) / h) * log (2 * n / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- `D`-dimensional grid with side `L`, `n = L^D` sites: windows that contain every grid edge (for example one period
of `2D` brickwork layers), with arbitrary gates between them. -/
def TwoDesignBrickworkWindows : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    67 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ D) q α), advantage S Q₁ Q₂ x ≤ ε

/-- `D`-dimensional brickwork in depth (number of layers `T`). -/
def TwoDesignBrickwork : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    2 * D * (67 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ D) q α), advantage S Q₁ Q₂ x ≤ ε

/-- One-dimensional brickwork on `L` sites (`L ^ 1`), `T` layers. -/
def TwoDesignBrickworkLine : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 1 × Fin 2) (S : Fin M → Edge (L ^ 1)) (ε : ℝ),
    2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 T σ →
    2 * (max (3.11 * ((L : ℝ) - 2) + 4.49 * log (L / ε)) (17 * log (L / ε)) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 1) q α), advantage S Q₁ Q₂ x ≤ ε

/-- Hypercube on `n = 2^d` sites: independent blocks, each one layer per dimension in some (possibly random) order. -/
def TwoDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (ε : ℝ) (Bs : List (RandomSchedule (2 ^ d))) (R : ℕ),
    1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → ∃ σ : Equiv.Perm (Fin d), B.sched ω = hcBlock d σ) Bs →
    24 * (1 + log ((2 : ℝ) ^ d / 2)) + 26 * log (2 * (2 : ℝ) ^ d / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (2 ^ d) q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- One layer of gates on a uniformly random matching with `⌊n/2⌋` pairs (perfect when `n` is even). -/
def matchingBlock (n : ℕ) : RandomSchedule n where
  Ω := Equiv.Perm (Fin n)
  prob _ := 1 / (n.factorial : ℝ)
  prob_nonneg _ := by positivity
  sum_prob := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  sched := matchLayer

/-- Independent uniformly random matching layers. -/
def TwoDesignMatchings : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (R : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    136 * log (2 * n / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat (List.replicate R (matchingBlock n))).advantage Q₁ Q₂ x ≤ ε

/-- **Weak designs** (both queries in the same direction): random edges of an `m`-edge-connected graph. -/
def TwoDesignWeak : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 1 ≤ m → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    18 * ((reE G : ℝ) / m) * log (n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-- **Weak designs on trees**, in particular on paths and stars. -/
def TwoDesignWeakTree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → G.IsTree → 0 < ε → ε ≤ 1 →
    18 * ((n : ℝ) - 1) * log (n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

end StrongDesign

end
