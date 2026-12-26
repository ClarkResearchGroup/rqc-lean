import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneGate
import RqcLean.Entropy.JensenShannon.SkewHellinger

/-!
# The pair defect after one random gate, with a parameter of polynomial size

`bellHq_avgGateCEw_le` (`Step7SetProcess/OneGate.lean`) needs `2^(m+1) ≤ 1 + R` with `12/m ≤ δ`, so `R` is exponential
in `1/δ`. With the Hellinger term of `one_add_mul_qjs_skew_le` the condition becomes `48/(1 + R) ≤ δ`, and the
coefficients of the conditions on `β` grow by `12`.

## Main results

* `bellU_mul_whell_bellZ_le`, `qjs_bellOm_le`: the Jensen–Shannon divergence of the optimizer is bounded by the pair
  defect with the factor `4/(1 + R)`, plus the Hellinger term.
* `bellHq_avgGateCEw_le_of_inv`: one random gate.
* `stepBeta_cond_add`: the conditions on `β(a) = B0 (a + N)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section Step

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The Hellinger distance of `Z` and `F ρ`, times `u`, is at most `tr(K (√ρ − √(F ρ))²)`. -/
theorem bellU_mul_whell_bellZ_le (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellU q A * whell 1 (bellZ α A ρ) (latIndepCE (r + 1) (r' + 1) α A ρ) ≤
      whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ) := by
  sorry

/-- The Jensen–Shannon divergence of `F ρ` and the optimizer `ω`. -/
theorem qjs_bellOm_le (hq : 1 ≤ q) {R : ℝ} (hR : 1 ≤ R) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    (1 + R) * bellU q A * qjs (latIndepCE (r + 1) (r' + 1) α A ρ) (bellOm α R A ρ) ≤
      4 / (1 + R) * bellH α R A ρ + whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ) := by
  sorry

/-- **The scaled pair defect after one random gate**, for `48/(1 + R) ≤ δ`. -/
theorem bellHq_avgGateCEw_le_of_inv (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 < t) {δ : ℝ}
    (hδ : 48 / (1 + R) ≤ δ) {β : ℕ → ℝ} {A : Finset (Fin n)} (hβ : 0 ≤ β A.card)
    (hβM : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1))
    (hβP : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ : LatM} (hρ : ρ.PosDef) :
    bellHq α R β A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHq α R β A ρ
        + stepLam q δ / (2 * (reE G : ℝ)) *
          ∑ p ∈ SetChain.bd G A, (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ)
        + stepKappa q r r' R t β A.card / (reE G : ℝ) *
          ∑ p ∈ SetChain.bd G A, Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) := by
  sorry

end Step

/-- **The conditions on the coefficients** `β(a) = B0 (a + N)`, with the additional `12`. The hypotheses are those of
`stepBeta_cond`. -/
theorem stepBeta_cond_add {q r r' : ℕ} (hq : 2 ≤ q) {δ t B0 N : ℝ} (hδ : 0 < δ) (hN1 : 1 ≤ N)
    (hN : 4 * (1 + δ) ≤ δ * N) (ht : (1 + t) ^ 2 ≤ 1 + δ / 4)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0) {a : ℕ} (ha : 1 ≤ a) :
    2 * stepLog q r r' a + 12 + (1 + t) ^ 2 * stepBeta B0 N a ≤ (1 + δ) * stepBeta B0 N (a - 1) ∧
      2 * stepLog q r r' a + 12 + (1 + t) ^ 2 * stepBeta B0 N a ≤ (1 + δ) * stepBeta B0 N (a + 1) := by
  sorry

end StrongKDesign

end
