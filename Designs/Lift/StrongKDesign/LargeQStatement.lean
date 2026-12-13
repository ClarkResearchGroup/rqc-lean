import StrongKDesign.Defs

/-!
# Strong `k`-designs at large local dimension: statements

Notes: `Notes/02_12_strong_designs_brickwork_arbitrary.tex` (TEX), Imported result 5 (large-`q` relative
`t`-designs, from the refereed paper, l.4603–4644) and Theorem 11 (any architecture, any `k`, forward/transpose
queries); plan `Notes/plans/ANALYSIS.md` §4(c)1 and E10. This file imports only Mathlib (through
`StrongKDesign/Defs.lean`). The proofs are in `StrongKDesign/LargeQArith.lean`, `StrongKDesign/LargeQAdaptive.lean`
and `StrongKDesign/LargeQProof.lean`.

## Main definitions

* `SErrLeFT μ k ε`, `SErrLeBwd μ k ε`: the strong error restricted to words in `{U, Uᵀ}^r` (forward/transpose
  queries), resp. `{U†, Ū}^r` (all-backward words), `r ≤ k`; half trace norm, as `SErrLe`.
* `thK q t = 2 (1 − ∏_{i=1}^{t−1} ((q − i)/(q + i))²)`: the rate `th_t` of TEX Imported result 5.
* `vecT t U s = ∏_m U_{s.1 m, s.2 m}`: the entries of `U^{⊗t}`, and `choiT t avg`, the matrix
  `J[s, s'] = E[(U^{⊗t})_s (U^{⊗t})_{s'}^*]`. This is the Choi matrix of the `t`-fold twirl
  `Φ^{t,0}(X) = E[U^{⊗t} X U^{†⊗t}]` (with its indices ordered as (output, input)), so the CP order of twirls is
  the PSD order of these matrices. At `t = 2` it is `choi2` of `StrongDesign/Statement.lean` up to the order of
  the indices. `lawChoi t S` and `haarChoi t` are the cases `ν_S` and Haar.
* `RelSandwich J J₀ δ`: `(1 − δ) J₀ ≤ J ≤ J₀ / (1 − δ)` in PSD order, the form of TEX Imported result 5
  (`RelErr` of `StrongDesign/Statement.lean` has `1 + ε` in place of `1/(1 − δ)`).

## The hypothesis

`LargeQSandwich n q` is TEX Imported result 5, restricted to `n ≥ 3` sites, `q ≥ 2` and `1 ≤ t ≤ q`: for every
schedule with `K` disjoint consecutive windows (`HasWindows S K IsWindow`, the window notion of
`StrongDesign/DepthStatement.lean`: a gate list whose graph on the `n` sites is connected) and
`δ = (n − 2) th_t^K < 1`, the sandwich `RelSandwich (lawChoi t S) (haarChoi t) δ` holds. It is not proved here.
(Its `t = 1` instance says that one window makes `ν_S` an exact 1-design, which is true: `th_1 = 0`.)

## Main statements (proved in `StrongKDesign/LargeQProof.lean`)

* `LargeQTheorem` (TEX Theorem 11): `k ≥ 2`, integer `q ≥ 8k(k − 1)`, `n ≥ 3`, `0 < ε ≤ 1`, and `K ≥ log₂(4n/ε)`
  windows give forward/transpose and all-backward strong `k`-error `≤ ε/4` in the half norm (`≤ ε/2` in the full
  norm of TEX, which claims `< ε`).
* `LargeQTradeoff` (plan E10): any `2 ≤ k ≤ q` with `th_k < 1` and `K ≥ log(n/ε)/log(1/th_k)` windows give error
  `≤ ε` in the half norm. With `th_k ≤ 4k(k − 1)/q` (`thK_le`) this needs only `q > 4k(k − 1)`.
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

/-! ## The rate of Imported result 5 -/

/-- `th_t = 2 (1 − ∏_{i=1}^{t−1} ((q − i)/(q + i))²)` (TEX Imported result 5). -/
def thK (q t : ℕ) : ℝ :=
  2 * (1 - ∏ i ∈ Finset.Ico 1 t, (((q : ℝ) - i) / ((q : ℝ) + i)) ^ 2)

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

/-! ## The imported hypothesis -/

/-- TEX Imported result 5 (large-`q` relative `t`-designs), for `n ≥ 3`, `q ≥ 2`, `1 ≤ t ≤ q`: `K` disjoint
consecutive windows and `δ = (n − 2) th_t^K < 1` give `(1 − δ) E^{t,0} ≤_CP Φ^{t,0}_{ν_S} ≤_CP E^{t,0}/(1 − δ)`. -/
def LargeQSandwich (n q : ℕ) : Prop :=
  3 ≤ n → 2 ≤ q → ∀ t : ℕ, 1 ≤ t → t ≤ q →
    ∀ (L K : ℕ) (S : Fin L → Edge n), HasWindows S K IsWindow →
      ((n : ℝ) - 2) * thK q t ^ K < 1 →
      RelSandwich (lawChoi (q := q) t S) (haarChoi t) (((n : ℝ) - 2) * thK q t ^ K)

/-! ## Headline statements -/

/-- TEX Theorem 11 (half norm): given Imported result 5, `k ≥ 2`, integer `q ≥ 8k(k − 1)`, `n ≥ 3`, `0 < ε ≤ 1`, and
a schedule with `K ≥ log₂(4n/ε)` disjoint consecutive windows (other gates arbitrary), every experiment with at most
`k` queries, all in `{U, Uᵀ}` or all in `{U†, Ū}`, has error at most `ε/4` in the half norm. -/
def LargeQTheorem : Prop :=
  ∀ (n q k L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), LargeQSandwich n q → 3 ≤ n → 2 ≤ k →
    8 * k * (k - 1) ≤ q → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow → Real.logb 2 (4 * n / ε) ≤ K →
    SErrLeFT (lawAvg (q := q) S) k (ε / 4) ∧ SErrLeBwd (lawAvg (q := q) S) k (ε / 4)

/-- The trade-off of plan E10 (half norm): given Imported result 5, `2 ≤ k ≤ q`, `th_k < 1`, `n ≥ 3`, `0 < ε ≤ 1`, and
`K ≥ log(n/ε)/log(1/th_k)` disjoint consecutive windows, the forward/transpose and all-backward strong `k`-errors
are at most `ε`. -/
def LargeQTradeoff : Prop :=
  ∀ (n q k L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), LargeQSandwich n q → 3 ≤ n → 2 ≤ k → k ≤ q →
    thK q k < 1 → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    Real.log (n / ε) / Real.log (1 / thK q k) ≤ K →
    SErrLeFT (lawAvg (q := q) S) k ε ∧ SErrLeBwd (lawAvg (q := q) S) k ε

end StrongKDesign
