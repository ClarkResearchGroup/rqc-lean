import Results.Definitions.ScheduleLaw

/-!
# Approximate unitary designs with coherent queries

In `Results/Definitions/Designs.lean` Bob fixes in advance which of `U, Uᵀ, U†, Ū` each query uses. Here he may choose the
type of a query in superposition, and also whether to query at all.

* `oracle f U`: the black box controlled by the memory. In the memory state `a` it applies `U, Uᵀ, U†` or `Ū` if `f a` is
  this type, and nothing if `f a = none`. If the memory has a register with the five values of `Option Query` and `f` reads
  it, this is the block-diagonal unitary `1 ⊕ U ⊕ Uᵀ ⊕ U† ⊕ Ū`.
* `IsCoherentDesign ν t ε`: with `t` queries of this kind Bob is right with probability at most `1/2 + ε/2`.

A query that is skipped in superposition makes a global phase of `U` visible, and so does a superposition of `U` and `Ū`. The
definition is therefore of interest only for ensembles that are invariant under a random global phase. A circuit with at
least one Haar random gate is.

## Statements

* `CoherentDoubling`: for circuits the two definitions agree up to a factor `2` in the depth. A coherent design is a strong
  design with the same `ε`; and if a random circuit is a strong design with error `ε² / (8 (2t + 1)²)`, then two independent
  copies of it, one after the other, are a coherent design with error `ε`.
* `CoherentIffStrongTwo`: for two queries and circuits that touch every site the two definitions are the same, with the same
  `ε` and without any change of the depth.
* `CoherentSeparation`: without the invariance under a global phase they differ. On every register there is an ensemble that is
  a strong design with error `0` for every number of queries, and that one coherent query tells from Haar.

The proofs are in `Designs/Operational/Coherent/`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar Query Reg EveryTouched RandomSchedule)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The black box `U`, controlled by a memory `N`: in the memory state `a` the query is of the type `f a`, and there is no
query if `f a = none`. -/
def oracle {N : Type} [DecidableEq N] (f : N → Option Query) (U : Matrix ι ι ℂ) : Matrix (ι × N) (ι × N) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then ((f a.2).elim (1 : Matrix ι ι ℂ) fun Q => Q.apply U) a.1 b.1 else 0

/-- What Bob does when he may choose the types of the queries in superposition. The fields are those of `Experiment`, except
that the type of the `k`-th query is a function `query k` of the state of the memory. -/
structure CoherentExperiment (ι : Type) [Fintype ι] [DecidableEq ι] (t : ℕ) where
  {Memory Kraus Outcome : Type}
  [fintypeMemory : Fintype Memory]
  [decEqMemory : DecidableEq Memory]
  [fintypeKraus : Fintype Kraus]
  [fintypeOutcome : Fintype Outcome]
  query : Fin t → Memory → Option Query
  ρ : Matrix (ι × Memory) (ι × Memory) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  K : Fin t → Kraus → Matrix (ι × Memory) (ι × Memory) ℂ
  K_sum : ∀ k, ∑ j, (K k j)ᴴ * K k j = 1
  M : Outcome → Matrix (ι × Memory) (ι × Memory) ℂ
  M_psd : ∀ o, (M o).PosSemidef
  M_sum : ∑ o, M o = 1

namespace CoherentExperiment

attribute [instance] fintypeMemory decEqMemory fintypeKraus fintypeOutcome

/-- Bob's state after the `t` queries, when the black box is `U`. -/
def run (x : CoherentExperiment ι t) (U : Matrix ι ι ℂ) : Matrix (ι × x.Memory) (ι × x.Memory) ℂ :=
  Fin.foldl t (fun σ k => oracle (x.query k) U * (∑ j, x.K k j * σ * (x.K k j)ᴴ) * (oracle (x.query k) U)ᴴ) x.ρ

/-- The probability that Bob sees the outcome `o`, when the black box is drawn from `ν`. -/
def prob (x : CoherentExperiment ι t) (ν : Measure (UG ι)) (o : x.Outcome) : ℝ :=
  ∫ U, (x.M o * x.run U).trace.re ∂ν

/-- The probability that Bob is right, when he says "`ν`" on the outcomes with `guess o = true` and "Haar" on the
others. -/
def successProb (x : CoherentExperiment ι t) (ν : Measure (UG ι)) (guess : x.Outcome → Bool) : ℝ :=
  1 / 2 * ∑ o, if guess o then x.prob ν o else x.prob (haar ι) o

end CoherentExperiment

/-- **Coherent `ε`-approximate `t`-design**: with `t` queries, for each of which Bob chooses in superposition between
`U, Uᵀ, U†, Ū` and no query, he is right with probability at most `1/2 + ε/2`. -/
def IsCoherentDesign (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (x : CoherentExperiment ι t) (guess : x.Outcome → Bool), x.successProb ν guess ≤ 1 / 2 + ε / 2

/-! ## Statements -/

/-- **Coherent and strong designs agree up to a factor `2` in the depth.** `X` is a random circuit that always has at least
one gate. If it is a coherent design, it is a strong design with the same error. If it is a strong design with error
`ε² / (8 (2t + 1)²)`, then `X` followed by an independent copy of `X` is a coherent design with error `ε`, for the same
number `t` of queries. -/
def CoherentDoubling : Prop :=
  ∀ (n q t : ℕ) (X : RandomSchedule n) (ε : ℝ), 0 ≤ ε → (∀ ω, X.prob ω ≠ 0 → X.sched ω ≠ []) →
    (IsCoherentDesign (scheduleLaw q X) t ε → IsStrongDesign (scheduleLaw q X) t ε) ∧
      (IsStrongDesign (scheduleLaw q X) t (ε ^ 2 / (8 * (2 * t + 1) ^ 2)) →
        IsCoherentDesign (scheduleLaw q (X.append X)) t ε)

/-- **For two queries coherent and strong designs are the same**, with the same error, for every random circuit in which
each site is touched by at least one gate. -/
def CoherentIffStrongTwo : Prop :=
  ∀ (n q : ℕ), 1 ≤ n → 2 ≤ q → ∀ (X : RandomSchedule n), (∀ ω, X.prob ω ≠ 0 → EveryTouched (X.sched ω).get) →
    ∀ ε : ℝ, IsCoherentDesign (scheduleLaw q X) 2 ε ↔ IsStrongDesign (scheduleLaw q X) 2 ε

/-- **Coherent queries can be stronger.** On every nonempty finite register there is a law that no experiment with
prescribed query types tells from Haar, for any number of queries, but one coherent query tells it from Haar with total
variation distance at least `1/(2d)`, `d` the dimension. -/
def CoherentSeparation : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], ∃ ν : Measure (UG ι),
    (∀ t : ℕ, IsStrongDesign ν t 0) ∧ ∀ ε : ℝ, ε < 1 / (2 * (Fintype.card ι : ℝ)) → ¬ IsCoherentDesign ν 1 ε

end ApproxDesign
