import StrongDesign.Brickwork.GridDStatement

/-!
# Strong `k`-designs: error notions and segments

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Definitions 1–2 and Proposition 6; plan
`Notes/plans/ANALYSIS.md` §0.2 and §4(a). This file imports only Mathlib (through the Statement files of
`StrongDesign`): it states definitions only, and the lemmas about them are in `StrongKDesign/Segment.lean` and
`StrongKDesign/Sanity.lean`.

## Conventions

* **Schedules and firing order.** As in `StrongDesign/Statement.lean`, a schedule is `S : Fin L → Edge n` in firing
  order (`S 0` fires first), with i.i.d. Haar gates (`gateMeasure q L`), and `circuit S g = U_L ⋯ U_1`.
* **Segments.** `cat S T` (`Fin.append S T`) fires `S` first and then `T`, so its unitary is
  `circuit T h * circuit S g` (`circuit_cat`, `StrongKDesign/Segment.lean`). In the operator product `A V B` of TEX
  Proposition 6, `B` fires first: `A V B` is the schedule `cat (cat B V) A`.
* **Ensembles.** An ensemble of unitaries on the register is given by its expectation functional `Avg n q` on real
  test functions: the law of a schedule (`lawAvg S`), its inverse law, the law of `U†` (`lawInvAvg S`), and Haar
  (`haarLaw`). The inverse law of `S` is the law of the reversed schedule with adjoint gates
  (`circuit_rev_adjGates`), so `lawInvAvg S = lawAvg (rev S)` (`lawInvAvg_eq_lawAvg_rev`,
  `StrongKDesign/Bridge2.lean`).
* **Norms.** Every error is a total variation distance of outcome distributions, so a supremum over measurements
  gives half the trace norm. Repo errors are half the full-norm errors of TEX (`ε_repo = ε_TEX / 2`), as for
  `MeasErrLe` in `StrongDesign/MeasurableStatement.lean`.
* **No suprema.** Every error notion is a `Prop` "`≤ ε`" quantified over all experiments, as `MeasErrLe` is.

## Main definitions

* `KComb n q r α κ Ω`: a fixed-word `r`-query adaptive experiment. Ancilla (memory and reference) `α`, input state
  `ρ`, a trace-preserving Kraus channel `K j` on system and ancilla before query `j`, a POVM `M` with outcomes `Ω`.
  `kOutput w c U` is the output state when query `j` applies `(w j).apply U` (one of `U, Uᵀ, U†, Ū`) to the
  register. Processing after the last query is part of `M`; the channel `K 0` before the first query can be
  absorbed into `ρ`. For `r = 2` this is the `Comb` of `StrongDesign/MeasurableStatement.lean` up to that channel.
* `wordErr μ w c`, `WordErrLe μ w ε`: the error of the ensemble `μ` against Haar on the word `w` (all experiments);
  `SErrLe μ k ε`: the strong error `s_k(μ) ≤ ε` (TEX Def. 1, half norm): every word of length `r ≤ k`.
* `parRep p p' U = U^{⊗p} ⊗ Ū^{⊗p'}` on `PReg n q p p'`; `ParTest`: input state on `PReg × α` (a reference `α`),
  POVM. `ParErrLe μ p p' ε`: `½ ‖Φ^{p,p'}_μ − E^{p,p'}‖_◇ ≤ ε`, since the diamond norm is the supremum over
  input states with a reference and the trace norm is the supremum over measurements.
  `AFwdLe μ k ε`: `a→_k(μ) ≤ ε` (all `p + p' ≤ k`). `MErrLe S ε`: `m(ν_S) ≤ ε`, the `(1,1)` sector for the law of
  `S` and for its inverse law.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Ensembles -/

/-- An ensemble of unitaries on the register, given by its expectation functional on real test functions. -/
abbrev Avg (n q : ℕ) := (Matrix (Reg n q) (Reg n q) ℂ → ℝ) → ℝ

/-- The law `ν_S` of the circuit of the schedule `S` with i.i.d. Haar gates. -/
def lawAvg {L : ℕ} (S : Fin L → Edge n) : Avg n q :=
  fun f => ∫ g, f (circuit S g) ∂gateMeasure q L

/-- The inverse law `ν_S†`: the law of `(circuit S g)†`. -/
def lawInvAvg {L : ℕ} (S : Fin L → Edge n) : Avg n q :=
  fun f => ∫ g, f (circuit S g)ᴴ ∂gateMeasure q L

/-- The Haar ensemble on `U(q^n)`. -/
def haarLaw : Avg n q :=
  fun f => ∫ U, f (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

/-! ## Segments -/

/-- Concatenation of segments: `S` fires first, then `T`. The unitary is `circuit T h * circuit S g`. -/
abbrev cat {a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n) : Fin (a + b) → Edge n := Fin.append S T

/-- The gates of the inverse circuit: reversed order, adjoint gates. With `rev S` they give `(circuit S g)†`. -/
def adjGates {L : ℕ} (g : Fin L → UG (Fin q × Fin q)) : Fin L → UG (Fin q × Fin q) :=
  fun i => star (g (Fin.rev i))

/-! ## Fixed-word `r`-query experiments -/

/-- A word of `r` query letters, in query order. -/
abbrev Word (r : ℕ) := Fin r → Query

/-- A fixed-word `r`-query adaptive experiment: ancilla `α`, input state `ρ`, a trace-preserving channel
(Kraus family `K j`) on system and ancilla before query `j`, and a POVM `M` with outcomes `Ω`. -/
structure KComb (n q r : ℕ) (α κ Ω : Type*) [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] where
  ρ : Matrix (Reg n q × α) (Reg n q × α) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ
  K_tp : ∀ j, ∑ i, (K j i)ᴴ * K j i = 1
  M : Ω → Matrix (Reg n q × α) (Reg n q × α) ℂ
  M_psd : ∀ o, (M o).PosSemidef
  M_sum : ∑ o, M o = 1

/-- The channel `X ↦ ∑ᵢ Kᵢ X Kᵢ†`. -/
def krausApply {β κ : Type*} [Fintype β] [Fintype κ] (K : κ → Matrix β β ℂ) (X : Matrix β β ℂ) : Matrix β β ℂ :=
  ∑ i, K i * X * (K i)ᴴ

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- One round: the channel `K`, then the query `Q` applied to the register: `X ↦ Y K(X) Y†`, `Y = Q(U) ⊗ 1`. -/
def queryStep (Q : Query) (U : Matrix (Reg n q) (Reg n q) ℂ) (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) : Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  (Q.apply U ⊗ₖ (1 : Matrix α α ℂ)) * krausApply K X * (Q.apply U ⊗ₖ (1 : Matrix α α ℂ))ᴴ

/-- The output state of the experiment `c` on the word `w` (rounds `0, …, r − 1` in this order). -/
def kOutput {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Reg n q × α) (Reg n q × α) ℂ :=
  Fin.foldl r (fun X j => queryStep (w j) U (c.K j) X) c.ρ

/-- Probability of the outcome `o`. -/
def kProb {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) : ℝ :=
  (c.M o * kOutput w c U).trace.re

/-- Error of the ensemble `μ` on the word `w` and the experiment `c`: total variation distance of the outcome
distributions under `μ` and under Haar. -/
def wordErr (μ : Avg n q) {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) : ℝ :=
  tv (fun o => μ fun U => kProb w c U o) (fun o => haarLaw fun U => kProb w c U o)

/-- Every experiment on the word `w` has error at most `ε` (half trace norm). -/
def WordErrLe (μ : Avg n q) {r : ℕ} (w : Word r) (ε : ℝ) : Prop :=
  ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω] (c : KComb n q r α κ Ω),
    wordErr μ w c ≤ ε

/-- Strong error `s_k(μ) ≤ ε` (TEX Def. 1, half trace norm): every word of length at most `k`, of any letters
`U, Uᵀ, U†, Ū`, every experiment. -/
def SErrLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ w : Word r, WordErrLe μ w ε

/-! ## Parallel moments -/

/-- The register of `p` copies of `U` and `p'` copies of `Ū`. -/
abbrev PReg (n q p p' : ℕ) := (Fin p → Reg n q) × (Fin p' → Reg n q)

/-- `R_{p,p'}(U) = U^{⊗p} ⊗ Ū^{⊗p'}`. -/
def parRep (p p' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (PReg n q p p') (PReg n q p p') ℂ :=
  Matrix.of fun x y => (∏ i, U (x.1 i) (y.1 i)) * ∏ j, star (U (x.2 j) (y.2 j))

/-- A parallel test of the `(p, p')` sector: an input state on `PReg × α` (reference `α`) and a POVM. -/
structure ParTest (n q p p' : ℕ) (α Ω : Type*) [Fintype α] [DecidableEq α] [Fintype Ω] where
  ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ
  ρ_psd : ρ.PosSemidef
  ρ_trace : ρ.trace = 1
  M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ
  M_psd : ∀ o, (M o).PosSemidef
  M_sum : ∑ o, M o = 1

/-- Probability of the outcome `o` on the state `(R_{p,p'}(U) ⊗ 1) ρ (R_{p,p'}(U) ⊗ 1)†`. -/
def parProb {p p' : ℕ} (t : ParTest n q p p' α Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) : ℝ :=
  (t.M o * ((parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * t.ρ * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re

/-- Error of the parallel test `t` for the ensemble `μ` against Haar. -/
def parErr (μ : Avg n q) {p p' : ℕ} (t : ParTest n q p p' α Ω) : ℝ :=
  tv (fun o => μ fun U => parProb t U o) (fun o => haarLaw fun U => parProb t U o)

/-- `½ ‖Φ^{p,p'}_μ − E^{p,p'}‖_◇ ≤ ε`: every parallel test of the `(p, p')` sector has error at most `ε`. -/
def ParErrLe (μ : Avg n q) (p p' : ℕ) (ε : ℝ) : Prop :=
  ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω), parErr μ t ≤ ε

/-- The parallel forward-moment error `a→_k(μ) ≤ ε` (half norm): every sector with `p + p' ≤ k`. -/
def AFwdLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p p', p + p' ≤ k → ParErrLe μ p p' ε

/-- `m(ν_S) ≤ ε` (half norm): the `(1,1)` sector, for the law of `S` and for its inverse law. -/
def MErrLe {L : ℕ} (S : Fin L → Edge n) (ε : ℝ) : Prop :=
  ParErrLe (lawAvg (q := q) S) 1 1 ε ∧ ParErrLe (lawInvAvg (q := q) S) 1 1 ε

end StrongKDesign
