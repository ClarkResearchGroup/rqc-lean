import Designs.Weak.Relative.SecondMoments.CriterionStatement

/-!
# Weak 2-designs with relative error: the colouring rate of a random block (statements)

This file imports only Mathlib (through the Statement files of `StrongDesign`). It restates the relative-error criterion
of the main line (`RelativeCriterion` in `Designs/Weak/Relative/SecondMoments/CriterionStatement.lean`) with another
rate of a block.

A labelling `l` splits the sites into `m` parts. Give every part a fair coin colour, independently of the block. The
block misses the colouring if none of its gates joins two sites of different colours.

* The *crossing rate* `κ` of the main line bounds the probability that no gate joins two different parts, by
  `(1 - κ)^(m-1)`.
* The *colouring rate* `α` bounds the probability that the block misses the random colouring, by `2^(-α (m-1))`.

The two rates agree up to constants (`ColouringRateLe`, `CrossingRateLe`). The criterion in terms of `α` has a single
`log (n/ε)` where the one in terms of `κ` has `log (n²/ε)`: for qubits `(10.5/α) log (61 n/ε) + 2` blocks against
`(10/κ) log (27 n²/ε) + 2`. The proved comparison of the rates does not make either count the
smaller one for every block.

## Main definitions

* `RandomSchedule.missProb B l`: the probability that no gate of `B` joins two different colours.
* `RandomSchedule.MissesRarely α B`: this probability is at most `2^(-α (m-1))` for every labelling with `m ≥ 2` parts.
* `RandomSchedule.colouringRate B`: the largest such `α ∈ [0, 1]`.

## Main statements

* `ColouringCriterion`, `ColouringCriterionQubit`: enough blocks of colouring rate at least `α` form a 2-design with
  relative error `ε`.
* `ColouringRateLe`, `CrossingRateLe`: `colouringRate/2 ≤ crossingRate ≤ 2.4 colouringRate`.
* `ColouringRateConnected`: the colouring rate is `1` for a block that always connects all sites.
* `ConnectedCriterion`, `ConnectedCriterionQubit`: a sharper count for such blocks.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## The colouring rate -/

open Classical in
/-- The probability, over the block and a uniformly random colouring `c` of the labels, that no gate of the block joins
two sites whose labels have different colours. -/
def RandomSchedule.missProb (B : RandomSchedule n) (l : Fin n → Fin n) : ℝ :=
  (∑ c : Fin n → Bool, B.mean fun S => if ∃ e ∈ S, c (l e.1.1) ≠ c (l e.1.2) then 0 else 1) / 2 ^ n

/-- For every labelling with `m ≥ 2` parts the block misses the random colouring with probability at most
`2^(-α (m-1))`. -/
def RandomSchedule.MissesRarely (α : ℝ) (B : RandomSchedule n) : Prop :=
  ∀ l : Fin n → Fin n, 2 ≤ (Finset.univ.image l).card →
    B.missProb l ≤ (2 : ℝ) ^ (-(α * (((Finset.univ.image l).card : ℝ) - 1)))

/-- The largest `α ∈ [0, 1]` with `MissesRarely α B`. -/
def RandomSchedule.colouringRate (B : RandomSchedule n) : ℝ := sSup {α | 0 ≤ α ∧ α ≤ 1 ∧ B.MissesRarely α}

/-! ## The criterion -/

/-- `2 q² (1 + q^(-n))/(q² - 1)`, the constant in the bound on the sign chain. It is at most `10/3` for `n, q ≥ 2`. -/
def chainConst (n q : ℕ) : ℝ := 2 * (q : ℝ) ^ 2 * (1 + 1 / (q : ℝ) ^ n) / ((q : ℝ) ^ 2 - 1)

open Classical in
/-- **Relative-error criterion with the colouring rate.** If `R` of the independent blocks of `Bs` have colouring rate
at least `α`, and `R ≥ (1/(α log 2)) log (2 n μ²/ε) + (1/(α γ)) log (5.16 A (q+1) n/((q-1) ε)) + 2` with
`μ = q²(q²+1)/2 - 1`, `γ = ((q-1)/(q+1))²` and `A = 2q²(1+q^(-n))/(q²-1)`, then the circuit is a 2-design with relative
error `ε`. The other blocks are arbitrary. The main-line theorem `RelativeCriterion` has the crossing rate `κ` in place
of `α`, coefficient `1` in place of `1/log 2` in the first term, and `log (5.4 q² n²/((q-1)² ε))` in the second. -/
def ColouringCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (α ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < α → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => α ≤ B.colouringRate) Bs →
    1 / (α * Real.log 2) * Real.log (2 * n * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε) +
      1 / (α * (((q : ℝ) - 1) / ((q : ℝ) + 1)) ^ 2) *
        Real.log (5.16 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε)) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe q (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe q (1 + ε)

open Classical in
/-- The criterion for qubits: `(10.5/α) log (61 n/ε) + 2` blocks. The main line has `(10/κ) log (27 n²/ε) + 2`
(`RelativeCriterionQubit`), with another rate, so neither count is the smaller one for every block. -/
def ColouringCriterionQubit : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (α ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < α → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => α ≤ B.colouringRate) Bs →
    10.5 / α * Real.log (61 * n / ε) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe 2 (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe 2 (1 + ε)

/-! ## Comparison of the two rates -/

/-- Half of the colouring rate is a lower bound for the crossing rate of the main line. -/
def ColouringRateLe : Prop := ∀ (n : ℕ) (B : RandomSchedule n), B.colouringRate / 2 ≤ B.crossingRate

/-- The crossing rate of the main line is at most `2.4` times the colouring rate. -/
def CrossingRateLe : Prop := ∀ (n : ℕ) (B : RandomSchedule n), B.crossingRate ≤ 2.4 * B.colouringRate

/-! ## Blocks that always connect all sites -/

/-- A block that connects all sites with probability one has colouring rate `1`. The main-line counterpart is
`CrossingRateConnected`. -/
def ColouringRateConnected : Prop := ∀ (n : ℕ) (B : RandomSchedule n), B.AlwaysConnected → B.colouringRate = 1

open Classical in
/-- **Blocks that always connect all sites.** `R ≥ log (1.72 A (q+1) n/((q-1) ε)) / log ((q+1)²/(4q))` such blocks form
a 2-design with relative error `ε`, with `A = 2q²(1+q^(-n))/(q²-1)`. The other blocks are arbitrary. Every site is
touched, so the first term of `RelativeCriterion` is absent. The right side is positive, so `R ≥ 1` holds by itself. -/
def ConnectedCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < ε → ε ≤ 1 → R ≤ countBlocks RandomSchedule.AlwaysConnected Bs →
    Real.log (1.72 * chainConst n q * ((q : ℝ) + 1) * n / (((q : ℝ) - 1) * ε)) /
      Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R →
    (RandomSchedule.concat Bs).MomentGe q (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe q (1 + ε)

open Classical in
/-- For qubits `8.5 log (17.2 n/ε)` blocks that always connect all sites suffice. `RelativeCriterionQubit` with `κ = 1`
asks for `10 log (27 n²/ε) + 2`. -/
def ConnectedCriterionQubit : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < ε → ε ≤ 1 → R ≤ countBlocks RandomSchedule.AlwaysConnected Bs → 8.5 * Real.log (17.2 * n / ε) ≤ R →
    (RandomSchedule.concat Bs).MomentGe 2 (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe 2 (1 + ε)

end StrongDesign
