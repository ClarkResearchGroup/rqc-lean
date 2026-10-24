import EntropyRates.Coefficient.ThirdOrderData
import EntropyRates.Coefficient.BrownianClosedForms

/-!
# Rate note 2, Lemma 4.4 (i): the seven exponential-polynomial identities

The pieces `F` of Lemma 4.4 as functions of `(ξ, ι) = (τ/d, 1/d)` (`d = 1/ι`), built from the closed
forms of `BrownianClosedForms.lean` (`VBf`, `KcovR`, `E0covR`, `E1covR`, `K2f`, `E0f`, `E1f`), and the identities
`(e^ξ − 1)^k (F − P) = ExpPoly.eval l` with the term lists of `ThirdOrderData.lean`.

Proof template (per piece): `Term.eval_eq` rewrites `e^{ξ(al + be ι)} = A^al B^be` (`A = e^ξ`,
`B = e^{ξι}`, `zpow`); unfold `F`, rewrite `ξ/(1/ι) = ξι` inside `exp` so that only the atoms `A`, `B`
remain (`exp_add`, `exp_sub`, `exp_neg`, `Real.exp_nat_mul`); `field_simp` (`ι ≠ 0`, `A ≠ 0`,
`B ≠ 0`, `A − 1 ≠ 0` for `k = 1`); `ring`. The identities hold as rational-function identities in
`(A, B, ξ, ι)` (asserted by `checks/o3exact.py` (i), which is how the lists were produced).
Expected cost: seconds for `VB`, `K`, `E1c`; the 81-term `E0` may need `ring_nf` in stages or
splitting `N0` by powers of `D` (put it in its own file if it exceeds ~1 min).
-/

open Real

noncomputable section

namespace Coefficient.ThirdOrder

set_option maxHeartbeats 4000000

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
/-- `F = K₂` -/
def FK2 (ξ ι : ℝ) : ℝ := K2f (1 / ι) ξ
/-- `F = E₀` -/
def FE0 (ξ ι : ℝ) : ℝ := E0f (1 / ι) ξ
/-- `F = E₁` -/
def FE1 (ξ ι : ℝ) : ℝ := E1f (1 / ι) ξ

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
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ * (1 / ι - 1) / (1 / ι) = ξ - ξ * ι := by field_simp
  have e2 : ξ * (1 / ι + 1) / (1 / ι) = ξ + ξ * ι := by field_simp
  rw [e1, e2, Real.exp_sub, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  o3_finish

theorem id_K (ξ ι : ℝ) (hι : 0 < ι) : FK ξ ι - -(ξ ^ 2 / 2) = eval lK ξ ι := by
  simp only [eval, lK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FK KcovR
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  o3_finish

theorem id_E0c (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE0c ξ ι - (ξ ^ 2 / 4 + ξ * ι - ι ^ 2 / 2)) = eval lE0c ξ ι := by
  simp only [eval, lE0c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE0c E0covR JcovR
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

theorem id_E1c (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE1c ξ ι - (ι ^ 2 - ξ * ι) / 2) = eval lE1c ξ ι := by
  simp only [eval, lE1c, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE1c E1covR JcovR
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

theorem id_K2 (ξ ι : ℝ) (hι : 0 < ι) : FK2 ξ ι - -(ξ ^ 2 / 2) = eval lK2 ξ ι := by
  simp only [eval, lK2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FK2 K2f EZ3f VBf nW3 nW21 nW111
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ * (1 / ι - 1) / (1 / ι) = ξ - ξ * ι := by field_simp
  have e2 : ξ * (1 / ι + 1) / (1 / ι) = ξ + ξ * ι := by field_simp
  have e3 : 3 * ξ * (1 / ι - 1) / (1 / ι) = 3 * ξ - 3 * (ξ * ι) := by field_simp
  have e4 : 3 * ξ / (1 / ι) = 3 * (ξ * ι) := by field_simp
  have e5 : 3 * ξ * (1 / ι + 1) / (1 / ι) = 3 * ξ + 3 * (ξ * ι) := by field_simp
  rw [e1, e2, e3, e4, e5]
  simp only [Real.exp_sub, Real.exp_add, Real.exp_neg]
  rw [show (3 : ℝ) * ξ = ((3 : ℕ) : ℝ) * ξ by norm_num,
    show (3 : ℝ) * (ξ * ι) = ((3 : ℕ) : ℝ) * (ξ * ι) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  o3_finish

theorem id_E0 (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE0 ξ ι - (ξ * ι - ξ ^ 2) / 2) = eval lE0 ξ ι := by
  simp only [eval, lE0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE0 E0f N0
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

theorem id_E1 (ξ ι : ℝ) (hξ : 0 < ξ) (hι : 0 < ι) :
    (exp ξ - 1) * (FE1 ξ ι - -(ξ * ι / 2)) = eval lE1 ξ ι := by
  simp only [eval, lE1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval_eq]
  unfold FE1 E1f N1
  have hι0 : ι ≠ 0 := hι.ne'
  have e1 : ξ / (1 / ι) = ξ * ι := by field_simp
  simp only [e1]
  have hA : exp ξ ≠ 0 := (exp_pos _).ne'
  have hB : exp (ξ * ι) ≠ 0 := (exp_pos _).ne'
  have hA1 : exp ξ - 1 ≠ 0 := by have := Real.add_one_lt_exp hξ.ne'; linarith
  o3_finish

end Coefficient.ThirdOrder
