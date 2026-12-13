import StrongDesign.RandomEdge.Statement
import StrongDesign.StrongStatement

/-!
# The wall profile of an architecture: statements

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface.

Theorem 3b (`DepthStatement.lean`) takes a function `f` with a matching bound as a hypothesis. Here the profile is an
invariant of the architecture. Cut the schedule into blocks `B_1, …, B_R` (with arbitrary gates between them). The
wall cost of a block at a set `A` is the least number of conflicts along any path of the voter model through the
block started at `A`, in either orientation of the block (`wallCost`). The wall profile `wallProfile n Bw s` is the
least wall cost over the blocks and over the sets `A` with `s ≤ |A| ≤ n − s`; it is nondecreasing in `s` by
construction, and it is `≥ 1` when every block is a window. The wall time is `wallTime n Bw = ∑_{s=1}^{⌊n/2⌋} 1/f(s)`.

## Main statements

* `WallTheorem`: blocks that are windows and `R ≥ 27 · wallTime + 97 log(n/η) + 510` give `alpha(S, V) ≤ η`.
* `WallMatching`: a matching bound `f` for every block (Theorem 3b's hypothesis) gives `wallTime ≤ 2 Σ_f`, so
  `WallTheorem` contains Corollary 3b.
* `WallTimeLe`: when every block is a window, `wallTime ≤ ⌊n/2⌋`.
* `StrongDesignWall`: blocks that are windows and `R ≥ 27 · wallTime + 97 log(n²/ε) + 510` give advantage `≤ ε` for
  every two-query experiment, of any query types.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- The least number of conflicts along any path of the voter model through the gate list `B`, started at `V`
(at a conflict the path may go either way: both endpoints join, or both leave). -/
def minConf : List (Edge n) → Finset (Fin n) → ℕ
  | [], _ => 0
  | e :: B, V =>
    if IsConflict V e then
      1 + min (minConf B (insert e.1.1 (insert e.1.2 V))) (minConf B ((V.erase e.1.1).erase e.1.2))
    else minConf B V

/-- Wall cost of a block at `A`, in either orientation of the block. -/
def wallCost (B : List (Edge n)) (A : Finset (Fin n)) : ℕ := min (minConf B A) (minConf B.reverse A)

/-- The wall profile `f_S(s)`: the least wall cost over the blocks and over the sets that separate at least `s`
sites from at least `s` sites. -/
def wallProfile (n : ℕ) {R : ℕ} (Bw : Fin R → List (Edge n)) (s : ℕ) : ℕ :=
  sInf {m | ∃ (k : Fin R) (A : Finset (Fin n)), s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost (Bw k) A = m}

/-- The wall time `∑_{s=1}^{⌊n/2⌋} 1/f_S(s)`, in blocks. -/
def wallTime (n : ℕ) {R : ℕ} (Bw : Fin R → List (Edge n)) : ℝ :=
  ∑ s ∈ Finset.Icc 1 (n / 2), 1 / (wallProfile n Bw s : ℝ)

/-- Theorem 3b with the wall profile: if `S = W₀ B₁ W₁ ⋯ B_R W_R` with every block `B_k` a window and
`R ≥ 27 · wallTime + 97 log(n/η) + 510`, then `alpha(S, V) ≤ η`. -/
def WallTheorem : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n))
    (V : Finset (Fin n)) (η : ℝ), 2 ≤ q → 2 ≤ n → 0 < η → η ≤ 1 → (∀ k, IsWindow (Bw k)) →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    27 * wallTime n Bw + 97 * Real.log (n / η) + 510 ≤ R →
    alphaFrom q S V ≤ η

/-- A matching bound for every block gives `wallTime ≤ 2 Σ_f`. -/
def WallMatching : Prop :=
  ∀ (n R : ℕ) (Bw : Fin R → List (Edge n)) (f : ℕ → ℝ), 2 ≤ n → 1 ≤ R → AdmissibleF n f →
    (∀ k, IsWindow (Bw k) ∧ MatchingBound n f (Bw k)) → wallTime n Bw ≤ 2 * sigmaF n f

/-- When every block is a window, `wallTime ≤ ⌊n/2⌋`. -/
def WallTimeLe : Prop :=
  ∀ (n R : ℕ) (Bw : Fin R → List (Edge n)), 2 ≤ n → 1 ≤ R → (∀ k, IsWindow (Bw k)) →
    wallTime n Bw ≤ (n / 2 : ℕ)

/-- Strong 2-design with the wall profile: blocks that are windows and `R ≥ 27 · wallTime + 97 log(n²/ε) + 510`
give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignWall : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n))
    (Bw : Fin R → List (Edge n)) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 → (∀ k, IsWindow (Bw k)) →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    27 * wallTime n Bw + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
