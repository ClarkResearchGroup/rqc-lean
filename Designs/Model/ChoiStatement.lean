import Designs.Model.ErrorStatement

/-!
# Restricted strong errors and `t`-fold Choi matrices: definitions

This file imports only Mathlib (through `ErrorStatement.lean`) and is part of the audit surface.

## Main definitions

* `SErrLeFT μ k ε`, `SErrLeBwd μ k ε`: the strong error restricted to words in `{U, Uᵀ}^r` (forward/transpose
  queries), resp. `{U†, Ū}^r` (all-backward words), `r ≤ k`; half trace norm, as `SErrLe`.
* `vecT t U s = ∏_m U_{s.1 m, s.2 m}`: the entries of `U^{⊗t}`, and `choiT t avg`, the matrix
  `J[s, s'] = E[(U^{⊗t})_s (U^{⊗t})_{s'}^*]`. This is the Choi matrix of the `t`-fold twirl
  `Φ^{t,0}(X) = E[U^{⊗t} X U^{†⊗t}]` (with its indices ordered as (output, input)), so the CP order of twirls is
  the PSD order of these matrices. At `t = 2` it is `choi2` of `Designs/Model/TwoQueries/Statement.lean` up to the order
  of the indices. `lawChoi t S` and `haarChoi t` are the cases `ν_S` and Haar.
* `RelSandwich J J₀ δ`: `(1 − δ) J₀ ≤ J ≤ J₀ / (1 − δ)` in PSD order
  (`RelErr` of `Designs/Model/TwoQueries/Statement.lean` has `1 + ε` in place of `1/(1 − δ)`).

The large-`q` theorems stated with these definitions are in `Misc/Designs/StrongKDesign/LargeQStatement.lean`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Restricted strong errors -/

/-- Strong error restricted to forward/transpose words: every word in `{U, Uᵀ}^r`, `r ≤ k`, every experiment, has
error at most `ε` (half trace norm). -/
def SErrLeFT (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ w : Word r, (∀ j, (w j).forward = true) → WordErrLe μ w ε

/-- Strong error restricted to all-backward words: every word in `{U†, Ū}^r`, `r ≤ k`, every experiment, has error
at most `ε` (half trace norm). -/
def SErrLeBwd (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ r ≤ k, ∀ w : Word r, (∀ j, (w j).forward = false) → WordErrLe μ w ε

/-! ## `t`-fold Choi matrices -/

/-- Index pairs `(rows, columns)` of `U^{⊗t}`. -/
abbrev TIdx (n q t : ℕ) := (Fin t → Reg n q) × (Fin t → Reg n q)

/-- The entry `(U^{⊗t})_{s.1, s.2} = ∏_m U_{s.1 m, s.2 m}`. -/
def vecT (t : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (s : TIdx n q t) : ℂ :=
  ∏ m, U (s.1 m) (s.2 m)

/-- The Choi matrix of the `t`-fold twirl of an ensemble given by its complex expectation `avg`:
`J[s, s'] = avg (U ↦ (U^{⊗t})_s · conj (U^{⊗t})_{s'})`. -/
def choiT (t : ℕ) (avg : (Matrix (Reg n q) (Reg n q) ℂ → ℂ) → ℂ) : Matrix (TIdx n q t) (TIdx n q t) ℂ :=
  Matrix.of fun s s' => avg fun U => vecT t U s * star (vecT t U s')

/-- The `t`-fold Choi matrix of the law `ν_S`. -/
def lawChoi (t : ℕ) {L : ℕ} (S : Fin L → Edge n) : Matrix (TIdx n q t) (TIdx n q t) ℂ :=
  choiT t fun F => ∫ g, F (circuit S g) ∂gateMeasure q L

/-- The `t`-fold Choi matrix of Haar. -/
def haarChoi (t : ℕ) : Matrix (TIdx n q t) (TIdx n q t) ℂ :=
  choiT t fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

/-- `(1 − δ) J₀ ≤ J ≤ J₀ / (1 − δ)` in PSD order. -/
def RelSandwich {ι : Type*} [Fintype ι] (J J₀ : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  (J - ((1 - δ : ℝ) : ℂ) • J₀).PosSemidef ∧ ((((1 - δ)⁻¹ : ℝ) : ℂ) • J₀ - J).PosSemidef

end StrongKDesign
