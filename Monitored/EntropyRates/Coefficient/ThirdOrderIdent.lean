import EntropyRates.Coefficient.ThirdOrderData
import EntropyRates.Coefficient.BrownianClosedForms

/-!
# Rate note 2, Lemma 4.4 (i): the four exponential-polynomial identities

The pieces `F` of Lemma 4.4 as functions of `(ξ, ι) = (τ/d, 1/d)` (`d = 1/ι`), built from the closed
forms of `BrownianClosedForms.lean` (`VBf`, `KcovR`, `E0covR`, `E1covR`), and the identities
`(e^ξ − 1)^k (F − P) = ExpPoly.eval l` with the term lists of `ThirdOrderData.lean`.

Proof template (per piece): `Term.eval_eq` rewrites `e^{ξ(al + be ι)} = A^al B^be` (`A = e^ξ`,
`B = e^{ξι}`, `zpow`); unfold `F`, rewrite `ξ/(1/ι) = ξι` inside `exp` so that only the atoms `A`, `B`
remain (`exp_add`, `exp_sub`, `exp_neg`, `Real.exp_nat_mul`); `field_simp` (`ι ≠ 0`, `A ≠ 0`,
`B ≠ 0`, `A − 1 ≠ 0` for `k = 1`); `ring`. The identities hold as rational-function identities in
`(A, B, ξ, ι)` (checked exactly when the lists were produced).
-/

open Real

noncomputable section

namespace Coefficient.ThirdOrder

open Coefficient.ExpPoly

/-! ## The pieces `F` and targets `P` -/

/-- `F = V_B` -/
def FVB (ξ ι : ℝ) : ℝ := VBf (1 / ι) ξ
/-- `F = ι²K` -/
def FK (ξ ι : ℝ) : ℝ := ι ^ 2 * KcovR (1 / ι) ξ
/-- `F = ι²E₀ᶜ` -/
def FE0c (ξ ι : ℝ) : ℝ := ι ^ 2 * E0covR (1 / ι) ξ
/-- `F = ι²E₁ᶜ` -/
def FE1c (ξ ι : ℝ) : ℝ := ι ^ 2 * E1covR (1 / ι) ξ

/-- `e^{ξ(al + be ι)} = (e^ξ)^al (e^{ξι})^be` -/
theorem Term.eval_eq (T : Term) (ξ ι : ℝ) :
    T.eval ξ ι = (T.c : ℝ) * ξ ^ T.a * ι ^ T.b * (exp ξ ^ T.al * exp (ξ * ι) ^ T.be) := by
  unfold Term.eval
  rw [mul_add, Real.exp_add, Real.exp_mul, show ξ * (T.be * ι) = ξ * ι * T.be by ring, Real.exp_mul,
    Real.rpow_intCast, Real.rpow_intCast]

/-- the common finish: unfold the term list, clear denominators, `ring` -/
macro "o3_finish" : tactic => `(tactic| (
  simp only [zpow_neg, zpow_ofNat, Int.reduceNeg]
  push_cast
  field_simp
  ring))

/-! ## (i): the identities -/

theorem id_VB (ξ ι : ℝ) (hι : 0 < ι) : FVB ξ ι - ξ ^ 2 / 2 = eval lVB ξ ι := by
  simp only [eval, lVB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FVB VBf
  have e1 : ξ * (1 / ι - 1) / (1 / ι) = ξ - ξ * ι := by field_simp
  have e2 : ξ * (1 / ι + 1) / (1 / ι) = ξ + ξ * ι := by field_simp
  rw [e1, e2, Real.exp_sub, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  o3_finish

theorem id_K (ξ ι : ℝ) (hι : 0 < ι) : FK ξ ι - -(ξ ^ 2 / 2) = eval lK ξ ι := by
  simp only [eval, lK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FK KcovR
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  o3_finish

theorem id_E0c (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE0c ξ ι - (ξ ^ 2 / 4 + ξ * ι - ι ^ 2 / 2)) = eval lE0c ξ ι := by
  simp only [eval, lE0c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE0c E0covR JcovR
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

theorem id_E1c (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE1c ξ ι - (ι ^ 2 - ξ * ι) / 2) = eval lE1c ξ ι := by
  simp only [eval, lE1c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE1c E1covR JcovR
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

end Coefficient.ThirdOrder
