import StrongDesign.Statement

/-!
# Approximate unitary designs: operational definitions

Alice flips a fair coin. On heads she draws a unitary `U` on `ℂ^ι` from the ensemble `ν`, on tails from Haar measure.
Bob may query `U` as a black box `t` times, and then has to say which it was. Both definitions are worst-case over Bob's
experiments.

* `IsStrongDesign ν t ε`: Bob, whose queries are each to one of `U, Uᵀ, U†, Ū`, is right with probability at most
  `1/2 + ε/2`.
* `IsRelativeDesign ν t ε`: if Bob queries only `U`, every outcome he can see has the same probability under `ν` as
  under Haar up to a factor `1 ± ε`. So no outcome, however rare, is strong evidence for either.

A relative-error design need not be a strong one, because it bounds only queries to `U`.

These are the definitions that the theorems about circuits use (`CircuitStatement.lean`). `EquivalenceStatement.lean`
states that they agree with the usual ones: total variation distance for adaptive experiments, and the completely
positive order of the `t`-copy channels. `AdditiveStatement.lean` compares strong designs with additive error, the
diamond norm for parallel queries. The `ε` of a strong design is a total variation distance. The papers on strong
designs (arXiv:2509.26310) bound the trace norm between Bob's final states, so their `ε` is twice the one here.

An ensemble is a measure `ν` on the unitary group `UG ι`; `haar ι` is Haar measure, and `Query` lists the four query
types (all three from `StrongDesign/Statement.lean`). This file imports only Mathlib and that Statement file.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- What Bob does: he prepares the state `ρ` on the system `ℂ^ι` and a memory of any finite size. Before the `k`-th
query he applies the channel with Kraus operators `K k` to both, and at the end he performs the measurement `M`. The
experiment is adaptive: the memory can hold earlier measurement results, and the channels can depend on them. Only the
types `query k` of the queries are fixed in advance. -/
structure Experiment (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) where
  {Memory Kraus Outcome : Type}
  [fintypeMemory : Fintype Memory]
  [decEqMemory : DecidableEq Memory]
  [fintypeKraus : Fintype Kraus]
  [fintypeOutcome : Fintype Outcome]
  query : Fin t → Query
  ρ : Matrix (ι × Memory) (ι × Memory) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  K : Fin t → Kraus → Matrix (ι × Memory) (ι × Memory) ℂ
  K_sum : ∀ k, ∑ j, (K k j)ᴴ * K k j = 1
  M : Outcome → Matrix (ι × Memory) (ι × Memory) ℂ
  M_psd : ∀ o, (M o).PosSemidef
  M_sum : ∑ o, M o = 1

namespace Experiment

attribute [instance] fintypeMemory decEqMemory fintypeKraus fintypeOutcome

/-- Bob's state after the `t` queries, when the black box is `U`. -/
def run (x : Experiment ι t) (U : Matrix ι ι ℂ) : Matrix (ι × x.Memory) (ι × x.Memory) ℂ :=
  Fin.foldl t (fun σ k =>
    let A := (x.query k).apply U ⊗ₖ (1 : Matrix x.Memory x.Memory ℂ)
    A * (∑ j, x.K k j * σ * (x.K k j)ᴴ) * Aᴴ) x.ρ

/-- The probability that Bob sees the outcome `o`, when the black box is drawn from `ν`. -/
def prob (x : Experiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : ℝ :=
  ∫ U, (x.M o * x.run U).trace.re ∂ν

/-- The probability that Bob is right, when he says "`ν`" on the outcomes with `guess o = true` and "Haar" on the
others. -/
def successProb (x : Experiment ι t) (ν : Measure (UG ι)) (guess : x.Outcome → Bool) : ℝ :=
  1 / 2 * ∑ o, if guess o then x.prob ν o else x.prob (haar ι) o

/-- Bob queries only `U` itself, never `Uᵀ`, `U†` or `Ū`. -/
def QueriesOnlyU (x : Experiment ι t) : Prop := ∀ k, x.query k = .fwd

end Experiment

/-- **Strong `ε`-approximate `t`-design**: with `t` queries, each to one of `U, Uᵀ, U†, Ū`, Bob is right with
probability at most `1/2 + ε/2`. -/
def IsStrongDesign (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (x : Experiment ι t) (guess : x.Outcome → Bool), x.successProb ν guess ≤ 1 / 2 + ε / 2

/-- **Relative-error `ε`-approximate `t`-design**: with `t` queries to `U`, every outcome of every experiment has
probability within a factor `1 ± ε` of its probability under Haar. -/
def IsRelativeDesign (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ x : Experiment ι t, x.QueriesOnlyU → ∀ o, |x.prob ν o - x.prob (haar ι) o| ≤ ε * x.prob (haar ι) o

end ApproxDesign
