import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Fin.Tuple.Basic
import RqcLean.Matrix.Basic
import RqcLean.Matrix.PartialTrace

/-!
# Quantum strategies, co-strategies and testers (Gutoski–Watrous) in finite dimension

An `r`-round strategy interacts with its environment in rounds `0, …, r − 1`: in round `j` it receives an input on
`α` and returns an output on `β`. Its Choi (link) operator lives on the wires `Wires β α r = Fin r → β × α`, one
pair `(output, input)` per round, rounds in time order (the convention of `Misc/AdaptiveTests/Link.lean`, where the
first factor of a vectorization is the output). Throughout, every round has the same input space `α` and output
space `β`.

Splitting off the last round, `lastSplit : Wires β α (r + 1) ≃ (Wires β α r × α) × β` puts the earlier wires and
the last input first and the last output last, so the existing partial trace `ptraceRight`
(`RqcLean/Matrix/PartialTrace.lean`) traces out the last output:

* `traceLastOut S = Tr_{O_r} S` on `Wires β α r × α`;
* `idLastOut Ξ = 1_{O_r} ⊗ Ξ` on `Wires β α (r + 1)`.

Definitions (G. Gutoski and J. Watrous, STOC 2007; G. Gutoski, J. Math. Phys. 53, 032202 (2012); Eisert notes
eqs. (3.3), (3.4)):

* `IsStrategy r S` (a deterministic `r`-round strategy): `S = 1` for `r = 0`; for `r + 1` rounds, `S ⪰ 0` and
  `Tr_{O_r} S = S' ⊗ 1_{I_r}` with `S'` an `r`-round strategy. The causal recursion: a later input cannot change
  the statistics of earlier outputs.
* `IsCoStrategy r N` (a deterministic `r`-round co-strategy): `N = 1` for `r = 0`; for `r + 1` rounds,
  `N = 1_{O_r} ⊗ Ξ` with `Ξ ⪰ 0` and `Tr_{I_r} Ξ = N'` an `r`-round co-strategy.
* `IsTester r T`: `0 ⪯ T ⪯ N` for some co-strategy `N` (a binary effect of an experiment).

Main results:

* `trace_mul_eq_one`: `Tr(N S) = 1` for every strategy `S` and co-strategy `N`;
* `IsStrategy.posSemidef`, `IsCoStrategy.posSemidef`;
* `IsTester.re_trace_mul_mem`: `0 ≤ re Tr(T S) ≤ 1` (the acceptance probability of a tester on a strategy);
* `trace_idLastOut_mul : Tr((1 ⊗ Ξ) S) = Tr(Ξ · Tr_{O_r} S)`, the one-round duality step.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

/-- `tr(reindex e⁻¹ A · B) = tr(A · reindex e B)`. -/
theorem trace_reindex_symm_mul {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix n n ℂ)
    (B : Matrix m m ℂ) : (reindex e.symm e.symm A * B).trace = (A * reindex e e B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp

/-! ## Wires and the last round -/

/-- The wires of `r` rounds: `(output, input)` of each round, rounds in time order. -/
abbrev Wires (β α : Type*) (r : ℕ) := Fin r → β × α

variable {α β : Type*}

/-- Splitting off the last round: `X ↦ ((X₀ ⋯ X_{r−1}, a_r), b_r)`, the earlier rounds and the last input first,
the last output last. -/
def lastSplit (β α : Type*) (r : ℕ) : Wires β α (r + 1) ≃ (Wires β α r × α) × β where
  toFun X := ((Fin.init X, (X (Fin.last r)).2), (X (Fin.last r)).1)
  invFun p := Fin.snoc (α := fun _ => β × α) p.1.1 (p.2, p.1.2)
  left_inv X := by simp
  right_inv := fun ⟨⟨x, a⟩, b⟩ => by simp

@[simp] theorem lastSplit_apply {r : ℕ} (X : Wires β α (r + 1)) :
    lastSplit β α r X = ((Fin.init X, (X (Fin.last r)).2), (X (Fin.last r)).1) := rfl

@[simp] theorem lastSplit_symm_apply {r : ℕ} (p : (Wires β α r × α) × β) :
    (lastSplit β α r).symm p = Fin.snoc (α := fun _ => β × α) p.1.1 (p.2, p.1.2) := rfl

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `Tr_{O_r} S`: the partial trace over the output of the last round. -/
def traceLastOut {r : ℕ} (S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    Matrix (Wires β α r × α) (Wires β α r × α) ℂ :=
  ptraceRight (reindex (lastSplit β α r) (lastSplit β α r) S)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem traceLastOut_apply {r : ℕ} (S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ)
    (x y : Wires β α r) (a a' : α) :
    traceLastOut S (x, a) (y, a') =
      ∑ b, S (Fin.snoc (α := fun _ => β × α) x (b, a)) (Fin.snoc (α := fun _ => β × α) y (b, a')) := rfl

/-- `1_{O_r} ⊗ Ξ`: the identity on the output of the last round, tensored with `Ξ`. -/
def idLastOut {r : ℕ} (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ) :
    Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ :=
  reindex (lastSplit β α r).symm (lastSplit β α r).symm (Ξ ⊗ₖ (1 : Matrix β β ℂ))

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem idLastOut_apply {r : ℕ} (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ)
    (x y : Wires β α r) (b b' : β) (a a' : α) :
    idLastOut Ξ (Fin.snoc (α := fun _ => β × α) x (b, a)) (Fin.snoc (α := fun _ => β × α) y (b', a')) =
      Ξ (x, a) (y, a') * (1 : Matrix β β ℂ) b b' := by
  simp [idLastOut, kroneckerMap_apply]

omit [DecidableEq α] in
/-- The one-round duality step: `Tr((1_{O_r} ⊗ Ξ) S) = Tr(Ξ · Tr_{O_r} S)`. -/
theorem trace_idLastOut_mul {r : ℕ} (Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ)
    (S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ) :
    (idLastOut Ξ * S).trace = (Ξ * traceLastOut S).trace := by
  rw [idLastOut, trace_reindex_symm_mul, trace_kronecker_one_mul]
  rfl

omit [DecidableEq α] in
theorem posSemidef_idLastOut {r : ℕ} {Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ} (hΞ : Ξ.PosSemidef) :
    (idLastOut Ξ).PosSemidef := by
  rw [idLastOut, reindex_apply]
  exact (hΞ.kronecker PosSemidef.one).submatrix _

/-! ## Strategies, co-strategies and testers -/

/-- A deterministic `r`-round strategy (Gutoski–Watrous): `S = 1` for no rounds; for `r + 1` rounds, `S ⪰ 0` and
`Tr_{O_r} S = S' ⊗ 1_{I_r}` with `S'` an `r`-round strategy. -/
def IsStrategy : (r : ℕ) → Matrix (Wires β α r) (Wires β α r) ℂ → Prop
  | 0, S => S = 1
  | r + 1, S => S.PosSemidef ∧
      ∃ S' : Matrix (Wires β α r) (Wires β α r) ℂ, IsStrategy r S' ∧ traceLastOut S = S' ⊗ₖ (1 : Matrix α α ℂ)

/-- A deterministic `r`-round co-strategy: `N = 1` for no rounds; for `r + 1` rounds, `N = 1_{O_r} ⊗ Ξ` with
`Ξ ⪰ 0` and `Tr_{I_r} Ξ = N'` an `r`-round co-strategy. -/
def IsCoStrategy : (r : ℕ) → Matrix (Wires β α r) (Wires β α r) ℂ → Prop
  | 0, N => N = 1
  | r + 1, N => ∃ Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ, Ξ.PosSemidef ∧ N = idLastOut Ξ ∧
      ∃ N' : Matrix (Wires β α r) (Wires β α r) ℂ, IsCoStrategy r N' ∧ ptraceRight Ξ = N'

/-- An `r`-round tester (a binary effect of an experiment): `0 ⪯ T ⪯ N` for a co-strategy `N`. -/
def IsTester (r : ℕ) (T : Matrix (Wires β α r) (Wires β α r) ℂ) : Prop :=
  ∃ N, IsCoStrategy r N ∧ T.PosSemidef ∧ (N - T).PosSemidef

omit [Fintype α] in
theorem isStrategy_zero {S : Matrix (Wires β α 0) (Wires β α 0) ℂ} : IsStrategy 0 S ↔ S = 1 := Iff.rfl

omit [Fintype α] in
theorem isStrategy_succ {r : ℕ} {S : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ} :
    IsStrategy (r + 1) S ↔ S.PosSemidef ∧
      ∃ S' : Matrix (Wires β α r) (Wires β α r) ℂ, IsStrategy r S' ∧
        traceLastOut S = S' ⊗ₖ (1 : Matrix α α ℂ) := Iff.rfl

omit [Fintype β] in
theorem isCoStrategy_zero {N : Matrix (Wires β α 0) (Wires β α 0) ℂ} : IsCoStrategy 0 N ↔ N = 1 := Iff.rfl

omit [Fintype β] in
theorem isCoStrategy_succ {r : ℕ} {N : Matrix (Wires β α (r + 1)) (Wires β α (r + 1)) ℂ} :
    IsCoStrategy (r + 1) N ↔ ∃ Ξ : Matrix (Wires β α r × α) (Wires β α r × α) ℂ, Ξ.PosSemidef ∧
      N = idLastOut Ξ ∧ ∃ N' : Matrix (Wires β α r) (Wires β α r) ℂ, IsCoStrategy r N' ∧
        ptraceRight Ξ = N' := Iff.rfl

omit [Fintype α] in
theorem IsStrategy.posSemidef {r : ℕ} {S : Matrix (Wires β α r) (Wires β α r) ℂ} (hS : IsStrategy r S) :
    S.PosSemidef := by
  cases r with
  | zero => rw [isStrategy_zero.1 hS]; exact PosSemidef.one
  | succ r => exact (isStrategy_succ.1 hS).1

theorem IsCoStrategy.posSemidef {r : ℕ} {N : Matrix (Wires β α r) (Wires β α r) ℂ} (hN : IsCoStrategy r N) :
    N.PosSemidef := by
  cases r with
  | zero => rw [isCoStrategy_zero.1 hN]; exact PosSemidef.one
  | succ r =>
    obtain ⟨Ξ, hΞ, rfl, -⟩ := isCoStrategy_succ.1 hN
    exact posSemidef_idLastOut hΞ

/-- **Normalization.** `Tr(N S) = 1` for every deterministic strategy `S` and co-strategy `N`. -/
theorem trace_mul_eq_one {r : ℕ} {N S : Matrix (Wires β α r) (Wires β α r) ℂ} (hN : IsCoStrategy r N)
    (hS : IsStrategy r S) : (N * S).trace = 1 := by
  induction r with
  | zero =>
    rw [isCoStrategy_zero.1 hN, isStrategy_zero.1 hS, Matrix.mul_one, Matrix.trace_one]
    simp
  | succ r ih =>
    obtain ⟨Ξ, -, rfl, N', hN', hΞ⟩ := isCoStrategy_succ.1 hN
    obtain ⟨-, S', hS', hT⟩ := isStrategy_succ.1 hS
    rw [trace_idLastOut_mul, hT, Matrix.trace_mul_comm, trace_kronecker_one_mul, hΞ, Matrix.trace_mul_comm]
    exact ih hN' hS'

/-- The acceptance probability of a tester on a strategy lies in `[0, 1]`. -/
theorem IsTester.re_trace_mul_mem {r : ℕ} {T S : Matrix (Wires β α r) (Wires β α r) ℂ} (hT : IsTester r T)
    (hS : IsStrategy r S) : 0 ≤ (T * S).trace.re ∧ (T * S).trace.re ≤ 1 := by
  obtain ⟨N, hN, hT0, hNT⟩ := hT
  refine ⟨re_trace_mul_nonneg hT0 hS.posSemidef, ?_⟩
  have h := re_trace_mul_nonneg hNT hS.posSemidef
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, trace_mul_eq_one hN hS, Complex.one_re] at h
  linarith

end Rqc
