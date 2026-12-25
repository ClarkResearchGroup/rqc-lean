import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement

/-!
# Weak 2-designs with relative error: the crossing rate of a random block

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. It is the
relative-error counterpart of the connectivity criterion (`ConnectivityTheorem` in
`Designs/Model/TwoQueries/CriteriaStatement.lean`).

## Main definitions

* `RandomSchedule.CrossesJointly κ B`: for disjoint nonempty sets `A₁, …, A_k` of sites that do not cover
  everything, the probability that no gate of the block `B` crosses the boundary of any `A_i` is at most `(1 - κ)^k`.
  For `k = 1` this is `CrossesCuts κ`: every cut is crossed with probability at least `κ`.
* `RandomSchedule.crossingRate B`: the largest such `κ ∈ [0, 1]`.
* `RandomSchedule.moment` and `haarMoment`: the two-copy channel `ρ ↦ E (U ⊗ U ⊗ 1) ρ (U ⊗ U ⊗ 1)†` with an ancilla.
* `RandomSchedule.MomentLe b`, `MomentGe a`: the two-copy channel is at most `b` times, at least `a` times, the Haar
  one in the completely positive order.

## Main statements

* `RelativeCriterion`: enough independent blocks of crossing rate at least `κ` form a 2-design with relative error `ε`.
* `RelativeCriterionQubit`: for qubits `(10/κ) log (27 n²/ε) + 2` blocks suffice.
* `RelativeConverse`: if `R` independent copies of `B` satisfy the upper bound with error `1/4`, then
  `R ≥ 1/(8 crossingRate B)`.
* `CrossingRateConnected`, `CrossingRateEdge`, `CrossingRateThinned`: the crossing rate is `1` for a block that always
  connects all sites, at least `c/2` for one random edge whose cuts have weight at least `c`, and at least `p` for a
  connected list whose gates are present independently with probability `p`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The crossing rate -/

open Classical in
/-- For disjoint nonempty sets of sites that do not cover everything, the probability that no gate crosses the boundary
of any of them is at most `(1 - κ)^k`, where `k` is the number of sets. -/
def RandomSchedule.CrossesJointly (κ : ℝ) (B : RandomSchedule n) : Prop :=
  ∀ 𝒜 : Finset (Finset (Fin n)), (∀ A ∈ 𝒜, A.Nonempty) → (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint id →
    𝒜.biUnion id ≠ Finset.univ →
    B.mean (fun S => if ∃ A ∈ 𝒜, ∃ e ∈ S, IsConflict A e then 0 else 1) ≤ (1 - κ) ^ 𝒜.card

/-- The largest `κ ∈ [0, 1]` with `CrossesJointly κ B`. -/
def RandomSchedule.crossingRate (B : RandomSchedule n) : ℝ := sSup {κ | 0 ≤ κ ∧ κ ≤ 1 ∧ B.CrossesJointly κ}

/-! ## Two-copy channels -/

/-- Operators on two copies of the register and an ancilla `R`. -/
abbrev TwoCopyOp (n q : ℕ) (R : Type) := Matrix ((Reg n q × Reg n q) × R) ((Reg n q × Reg n q) × R) ℂ

/-- `(C ⊗ C ⊗ 1) ρ (C ⊗ C ⊗ 1)†`. -/
def twoCopyConj {R : Type} [Fintype R] [DecidableEq R] (C : Matrix (Reg n q) (Reg n q) ℂ) (ρ : TwoCopyOp n q R) :
    TwoCopyOp n q R :=
  ((C ⊗ₖ C) ⊗ₖ (1 : Matrix R R ℂ)) * ρ * ((C ⊗ₖ C) ⊗ₖ (1 : Matrix R R ℂ))ᴴ

/-- The two-copy channel of the random circuit. -/
def RandomSchedule.moment (X : RandomSchedule n) {R : Type} [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R) :
    TwoCopyOp n q R :=
  Matrix.of fun a b => ∑ ω, (X.prob ω : ℂ) *
    ∫ g, twoCopyConj (circuit (X.sched ω).get g) ρ a b ∂ gateMeasure q (X.sched ω).length

/-- The two-copy channel of a Haar unitary on the register. -/
def haarMoment {R : Type} [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R) : TwoCopyOp n q R :=
  Matrix.of fun a b => ∫ U, twoCopyConj (U : Matrix (Reg n q) (Reg n q) ℂ) ρ a b ∂ haar (Reg n q)

/-- The circuit channel is at most `b` times the Haar channel, in the completely positive order. -/
def RandomSchedule.MomentLe (q : ℕ) (X : RandomSchedule n) (b : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R), ρ.PosSemidef →
    ((b : ℂ) • haarMoment ρ - X.moment ρ).PosSemidef

/-- The circuit channel is at least `a` times the Haar channel, in the completely positive order. -/
def RandomSchedule.MomentGe (q : ℕ) (X : RandomSchedule n) (a : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : TwoCopyOp n q R), ρ.PosSemidef →
    (X.moment ρ - (a : ℂ) • haarMoment ρ).PosSemidef

/-! ## Statements -/

open Classical in
/-- **Relative-error criterion.** If `R` of the independent blocks of `Bs` have crossing rate at least `κ`, and
`κ R ≥ log (2 n μ²/ε) + ((q+1)/(q-1))² log (5.4 q² n²/((q-1)² ε)) + 2 κ` with `μ = q²(q²+1)/2 - 1`, then the circuit is
a 2-design with relative error `ε`. The other blocks are arbitrary. -/
def RelativeCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    1 / κ * Real.log (2 * n * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε) +
      1 / κ * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 *
        Real.log (5.4 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (((q : ℝ) - 1) ^ 2 * ε)) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe q (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe q (1 + ε)

open Classical in
/-- The criterion for qubits. -/
def RelativeCriterionQubit : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    10 / κ * Real.log (27 * (n : ℝ) ^ 2 / ε) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe 2 (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe 2 (1 + ε)

/-- **Converse.** If `R` independent copies of `B` satisfy the upper bound with error `1/4`, then
`R ≥ 1/(8 crossingRate B)`. -/
def RelativeConverse : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (B : RandomSchedule n) (R : ℕ),
    (RandomSchedule.concat (List.replicate R B)).MomentLe q (5 / 4) → 1 / 8 ≤ R * B.crossingRate

/-! ## Crossing rates -/

/-- A block that connects all sites with probability one has crossing rate `1`. -/
def CrossingRateConnected : Prop :=
  ∀ (n : ℕ) (B : RandomSchedule n), 2 ≤ n → B.AlwaysConnected → B.crossingRate = 1

/-- One random edge whose cuts all have weight at least `c` has crossing rate at least `c/2`. -/
def CrossingRateEdge : Prop :=
  ∀ (n : ℕ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (c : ℝ), 2 ≤ n → 0 ≤ c →
    (∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A) → c / 2 ≤ (edgeBlock w h0 h1).crossingRate

/-- The list `S` with each gate kept independently with probability `p`. -/
def thinned (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : List (Edge n) → RandomSchedule n
  | [] => RandomSchedule.fixed []
  | e :: S => RandomSchedule.append
      { Ω := Bool
        prob := fun b => if b then p else 1 - p
        prob_nonneg := fun b => by cases b <;> simp [h0, h1]
        sum_prob := by simp
        sched := fun b => if b then [e] else [] } (thinned p h0 h1 S)

/-- A connected list whose gates are present independently with probability `p` has crossing rate at least `p`. -/
def CrossingRateThinned : Prop :=
  ∀ (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : List (Edge n)), 2 ≤ n → IsWindow S →
    p ≤ (thinned p h0 h1 S).crossingRate

end StrongDesign
