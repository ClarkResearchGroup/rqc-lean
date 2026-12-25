import Misc.Designs.Sharpenings.WallStatement

/-!
# A depth bound with no blocks: statements

This file imports only Mathlib (through other Statement files). It sharpens, for schedules that are not cut into
blocks in advance, the main-line theorem `StrongDesign.WallBlocks`
(`Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean`). Note: `Designs/TwoCopies/note/wall_profile.md`, final
remark.

`crossTime S s` is the least `ℓ` such that every `ℓ` consecutive gates of `S` contain, for every set `A` with
`s ≤ |A| ≤ n − s`, a gate with exactly one endpoint in `A`: one more than the longest stretch of the schedule during
which some such region stays isolated. It is nonincreasing in `s`. If `S` as a whole leaves some region isolated, no
`ℓ ≤ L` works and `crossTime S s = L + 1` (every `ℓ > L` works vacuously); then the hypotheses below cannot hold.

Proof idea: cut each path of the voter model into stretches, a stretch starting at a set whose smaller side has `u`
sites being `crossTime S u` gates long. Each complete stretch contains a conflict (until the first conflict the set is
unchanged, and the stretch contains a gate crossing it), and the band count of Theorem 3b, with one conflict per stretch
and weight `crossTime S u` per stretch, gives the bound.

## Main statements

* `BlockFreeTheorem`: `L ≥ 27 ∑_{s=1}^{⌊n/2⌋} crossTime S s + (97 log(n/η) + 510) crossTime S 1` gates give
  `alpha(S, V) ≤ η`.
* `StrongDesignBlockFree`: `L ≥ 27 ∑_s crossTime S s + (97 log(n²/ε) + 510) crossTime S 1` gates give advantage `≤ ε`
  for every two-query experiment; `StrongDesignBlockFreeMeas`: the same in measurable error.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- `crossTime S s`: the least `ℓ` such that every `ℓ` consecutive gates of `S` cross every set `A` with
`s ≤ |A| ≤ n − s`. -/
def crossTime {L : ℕ} (S : Fin L → Edge n) (s : ℕ) : ℕ :=
  sInf {ℓ | ∀ t : ℕ, t + ℓ ≤ L → ∀ A : Finset (Fin n), s ≤ A.card → A.card ≤ n - s →
    ∃ i : Fin L, t ≤ i.1 ∧ i.1 < t + ℓ ∧ IsConflict A (S i)}

/-- `∑_{s=1}^{⌊n/2⌋} crossTime S s`. -/
def crossSum {L : ℕ} (S : Fin L → Edge n) : ℝ := ∑ s ∈ Finset.Icc 1 (n / 2), (crossTime S s : ℝ)

/-- No blocks: `L ≥ 27 ∑_s crossTime S s + (97 log(n/η) + 510) crossTime S 1` gives `alpha(S, V) ≤ η`. -/
def BlockFreeTheorem : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (η : ℝ), 2 ≤ q → 2 ≤ n → 0 < η → η ≤ 1 →
    27 * crossSum S + (97 * Real.log (n / η) + 510) * crossTime S 1 ≤ L →
    alphaFrom q S V ≤ η

/-- No blocks, strong 2-design: `L ≥ 27 ∑_s crossTime S s + (97 log(n²/ε) + 510) crossTime S 1` gives advantage
`≤ ε` for every two-query experiment. -/
def StrongDesignBlockFree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    27 * crossSum S + (97 * Real.log ((n : ℝ) ^ 2 / ε) + 510) * crossTime S 1 ≤ L →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- `StrongDesignBlockFree` in measurable error. -/
def StrongDesignBlockFreeMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    27 * crossSum S + (97 * Real.log ((n : ℝ) ^ 2 / ε) + 510) * crossTime S 1 ≤ L →
    MeasErrLe (q := q) S ε

end StrongDesign
