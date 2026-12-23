import StrongKDesign.Tools.BellDefect.DefectStep
import StrongKDesign.Tools.BellDefect.SingleArith

/-!
# The boundary bound for a state with small Bell weights

For a positive definite `σ` of trace one in the sector `(r + 1, r' + 1)` with `re tr(K_S σ) ≤ 3 u_S`:

* `bellHq_cap_le`, `bellHq_cap_le_const`, `bellHq_cap_le_top`: three bounds on the Bell entropy of `σ` on `S`, with the
  numbers `seedC1`, `seedC2`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The slope constant of the boundary bound. -/
def seedC1 (q r r' : ℕ) (R B0 : ℝ) : ℝ :=
  3 * (2 * bellK0 r r' + 2) * Real.log q + 2 * R * bellK0 r r' * Real.log q + 8 * B0

/-- The intercept constant of the boundary bound. -/
def seedC2 (B0 N : ℝ) : ℝ := 2 + 8 * B0 * N

theorem seedC1_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {B0 : ℝ} (hB0 : 0 ≤ B0) :
    0 ≤ seedC1 q r r' R B0 := by
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hK := bellK0_pos r r'
  unfold seedC1
  have h1 : 0 ≤ 3 * (2 * bellK0 r r' + 2) * Real.log q := by positivity
  have h2 : 0 ≤ 2 * R * bellK0 r r' * Real.log q := by positivity
  linarith

theorem seedC2_nonneg {B0 : ℝ} (hB0 : 0 ≤ B0) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ seedC2 B0 N := by
  unfold seedC2
  have : 0 ≤ 8 * B0 * N := by positivity
  linarith

/-- **Boundary bound of `H_S` from a cap on the Bell weight**: for a positive definite state of trace one with
`re tr(K_S σ) ≤ 3 u_S`, `H_S(σ) ≤ (c₁ |S| + c₂) / q^|S|`. -/
theorem bellHq_cap_le (hq : 2 ≤ q) {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N) (S : Finset (Fin n))
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (hcap : (bellK α S * σ).trace.re ≤ 3 * bellU q S) :
    bellHq α R (stepBeta B0 N) S σ ≤ (seedC1 q r r' R B0 * S.card + seedC2 B0 N) / (q : ℝ) ^ S.card := by
  have h := bellHq_le_boundary (by omega : 1 ≤ q) hR S (stepBeta_nonneg hB0 hN S.card) hσ htr hcap
  refine h.trans (le_of_eq ?_)
  unfold seedC1 seedC2 stepBeta
  congr 1
  ring

/-- `bellHq_cap_le` without the dependence on `|S|`. -/
theorem bellHq_cap_le_const (hq : 2 ≤ q) {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (S : Finset (Fin n))
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (hcap : (bellK α S * σ).trace.re ≤ 3 * bellU q S) :
    bellHq α R (stepBeta B0 N) S σ ≤ seedC1 q r r' R B0 + seedC2 B0 N :=
  (bellHq_cap_le hq hR hB0 hN S hσ htr hcap).trans
    (boundary_le (seedC1_nonneg (by omega) hR hB0) (seedC2_nonneg hB0 hN) hq S.card)

/-- `bellHq_cap_le` for sets of size `L`. -/
theorem bellHq_cap_le_top (hq : 2 ≤ q) {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    {L : ℕ} (S : Finset (Fin n)) (hSL : S.card = L)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) (hcap : (bellK α S * σ).trace.re ≤ 3 * bellU q S) :
    bellHq α R (stepBeta B0 N) S σ ≤
      (seedC1 q r r' R B0 + seedC2 B0 N) * ((L : ℝ) + 1) / (q : ℝ) ^ L := by
  have h := bellHq_cap_le hq hR hB0 hN S hσ htr hcap
  rw [hSL] at h
  exact h.trans (boundary_le_succ (seedC1_nonneg (by omega) hR hB0) (seedC2_nonneg hB0 hN) hq L)

end StrongKDesign
