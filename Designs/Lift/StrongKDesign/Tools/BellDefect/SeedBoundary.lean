import StrongKDesign.Tools.BellDefect.DefectStep
import StrongKDesign.Tools.BellDefect.SeedWeight
import StrongKDesign.Tools.BellDefect.SingleArith

/-!
# The boundary bound for the seed state

For the seed `σ = Φ^{a+t}(mixId δ ρ)` (sector `(r + 1, r' + 1)`), `|S| ≤ L`, `η, δ ≤ q^(-2L)`:

## Main results

* `re_trace_bellK_seed_le`: `re tr(K_S σ) ≤ 3 u_S`;
* `bellHq_cap_le`, `bellHq_cap_le_const`, `bellHq_cap_le_top`: the three bounds below for any positive definite `σ` of
  trace one with `re tr(K_S σ) ≤ 3 u_S`;
* `bellHq_seed_le`: `H_S(σ) ≤ (c₁ |S| + c₂) / q^|S|` with `c₁ = seedC1`, `c₂ = seedC2`;
* `bellHq_seed_le_const`: `H_S(σ) ≤ c₁ + c₂`;
* `bellHq_seed_le_top`: for `|S| = L`, `H_S(σ) ≤ (c₁ + c₂)(L + 1) / q^L`.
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

theorem re_trace_bellK_seed_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {L : ℕ} (hη : η ≤ 1 / (q : ℝ) ^ (2 * L)) (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (bellK α S * annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)).trace.re ≤
      3 * bellU q S := by
  have h := re_trace_bellK_annChanW_mixId_le hq hw0 hw1 hW t hρ hQ hδ0.le (by linarith) S
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hle : (q : ℝ) ^ (2 * S.card) ≤ (q : ℝ) ^ (2 * L) :=
    pow_le_pow_right₀ hqr (by omega)
  have hpos : (0 : ℝ) < (q : ℝ) ^ (2 * S.card) := by positivity
  have hU : bellU q S = 1 / (q : ℝ) ^ (2 * S.card) := by
    unfold bellU
    rw [← pow_mul, mul_comm, one_div]
  have hcmp : 1 / (q : ℝ) ^ (2 * L) ≤ bellU q S := by
    rw [hU]
    exact one_div_le_one_div_of_le hpos hle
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

theorem bellHq_seed_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {L : ℕ} (hη : η ≤ 1 / (q : ℝ) ^ (2 * L)) (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (S : Finset (Fin n)) (hS : S.card ≤ L) :
    bellHq α R (stepBeta B0 N) S (annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)) ≤
      (seedC1 q r r' R B0 * S.card + seedC2 B0 N) / (q : ℝ) ^ S.card := by
  have hpd := Rqc.posDef_mixId hρ.1 hρ.2 hδ0 (by linarith)
  have htr : (annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)).trace.re = 1 := by
    rw [trace_annChanW _ _ α _ hw1]
    exact Rqc.re_trace_mixId hρ.2 δ
  exact bellHq_cap_le hq hR hB0 hN S (posDef_annChanW (r + 1) (r' + 1) α w hw0 hw1 (a + t) hpd) htr
    (re_trace_bellK_seed_le hq hw0 hw1 hW t hρ hQ hδ0 hδ1 hη hδL S hS)

theorem bellHq_seed_le_const (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {L : ℕ} (hη : η ≤ 1 / (q : ℝ) ^ (2 * L)) (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (S : Finset (Fin n)) (hS : S.card ≤ L) :
    bellHq α R (stepBeta B0 N) S (annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)) ≤
      seedC1 q r r' R B0 + seedC2 B0 N :=
  (bellHq_seed_le hq hw0 hw1 hW t hρ hQ hδ0 hδ1 hη hδL hR hB0 hN S hS).trans
    (boundary_le (seedC1_nonneg (by omega) hR hB0) (seedC2_nonneg hB0 hN) hq S.card)

theorem bellHq_seed_le_top (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {a : ℕ} {η : ℝ} (hW : ParErrLe (iidLawW n q w a) 1 1 η) (t : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {L : ℕ} (hη : η ≤ 1 / (q : ℝ) ^ (2 * L)) (hδL : δ ≤ 1 / (q : ℝ) ^ (2 * L))
    {R B0 N : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B0) (hN : 0 ≤ N)
    (S : Finset (Fin n)) (hSL : S.card = L) :
    bellHq α R (stepBeta B0 N) S (annChanW (r + 1) (r' + 1) α w (a + t) (Rqc.mixId δ ρ)) ≤
      (seedC1 q r r' R B0 + seedC2 B0 N) * ((L : ℝ) + 1) / (q : ℝ) ^ L := by
  have h := bellHq_seed_le hq hw0 hw1 hW t hρ hQ hδ0 hδ1 hη hδL hR hB0 hN S hSL.le
  rw [hSL] at h
  exact h.trans (boundary_le_succ (seedC1_nonneg (by omega) hR hB0) (seedC2_nonneg hB0 hN) hq L)

end StrongKDesign
