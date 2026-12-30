import Designs.LowerBounds.RelativeMixed.Proof
import RqcLean.Haar.Weingarten.SiteMomentBound

/-!
# High moments of the one-site part of an operator after a Haar gate on two qubits

`blochSq y O` is the total weight of a Hermitian operator `O` on the three Pauli operators at the site `y`. A Haar gate on
the sites `y` and `z` spreads this weight. The lemmas bound the mean of its `K`-th power from below, for `K = 2, 3, 4`.
The exact constant for a one-site operator is `6 / ((K + 1)(K + 2)(2K + 3))`, that is `1/14`, `1/30`, `1/55`. The smaller
constants `2/35`, `11/500`, `4/1225` are enough here. They follow from integration by parts on the unitary group
(`Rqc.Weingarten.integral_site_ibp`) and one pointwise inequality.

## Proof for a one-site operator

Let `x` and `y` be the weights of `u† (v ⊗ 1) u` at the first and at the second site. Integration by parts with the test
functions `1` and `x` gives `E x = E y = 1/5` and `E (5 x² + 2 x y - 2 x) = 0`. By symmetry `E x^K = E y^K`.

* `K = 2`: `2 x y ≤ x² + y²`, hence `7 E x² ≥ 2/5`.
* `K = 3`: `4 x y ≤ (1 - x - y)²` and `cube_add_cube_ge`.
* `K = 4`: `E x⁴ ≥ (E x²)²`.

## Main results

* `integral_localWeight_pow_ge`: the bound for a one-site operator.
* `blochSq_gate_le`: the bound for every Hermitian operator, for the two sites of the gate.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign StrongDesign.MixedLower RelativeMixed

variable {n : ℕ}

/-- The weight of `O` on the three Pauli operators at the site `y`. -/
def blochSq (y : Fin n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : ℝ := ∑ a ∈ inside 2 {y}, ‖pc O a‖ ^ 2

/-- The weight of an operator on two qubits on the three Pauli operators at the first one. -/
def localWeight (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  ∑ a ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0,
    ‖(1 / 4 : ℂ) * ((weyl 2 a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * M).trace‖ ^ 2

/-- The constant of the one-gate bound: `2/35` for `K = 2`, `11/500` for `K = 3`, `4/1225` for `K = 4`. -/
def gateFloor (K : ℕ) : ℝ := if K = 2 then 2 / 35 else if K = 3 then 11 / 500 else 4 / 1225

/-- The operator `u† (v ⊗ 1) u` on two qubits. -/
def gateConj (v : Matrix (Fin 2) (Fin 2) ℂ) (u : UG (Fin 2 × Fin 2)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ * (v ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
    (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- The exchange of the two qubits. -/
def swapSites (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  M.submatrix Prod.swap Prod.swap

/-- The pointwise inequality for the third powers. The brackets in the last two terms have mean zero for the weights of
`gateConj v u`, and `x + y` has mean `2/5`. -/
theorem cube_add_cube_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + y ≤ 1) (h : 4 * (x * y) ≤ (1 - x - y) ^ 2) :
    11 / 250 + 11 / 100 * (x + y - 2 / 5) +
      1 / 5 * ((5 * x ^ 2 + 2 * (x * y) - 2 * x) + (5 * y ^ 2 + 2 * (x * y) - 2 * y)) ≤ x ^ 3 + y ^ 3 := by
  obtain ⟨p, hp⟩ : ∃ p, p = x + y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * (x * y) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact add_nonneg hx hy
  have hp1 : p ≤ 1 := by rw [hp]; exact h1
  have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg (by norm_num) (mul_nonneg hx hy)
  have hm1 : 0 ≤ (1 - p) ^ 2 - m := by
    have e : (1 - p) ^ 2 - m = (1 - x - y) ^ 2 - 4 * (x * y) := by rw [hp, hm]; ring
    rw [e]
    exact sub_nonneg.2 h
  have hm2 : 0 ≤ p ^ 2 - m := by
    have e : p ^ 2 - m = (x - y) ^ 2 := by rw [hp, hm]; ring
    rw [e]
    exact sq_nonneg _
  have key : 0 ≤ p ^ 3 - 3 / 4 * p * m - p ^ 2 + 29 / 100 * p + 3 / 10 * m := by
    rcases le_total p (2 / 5) with h2 | h2
    · have e : p ^ 3 - 3 / 4 * p * m - p ^ 2 + 29 / 100 * p + 3 / 10 * m =
          p * ((p - 1 / 2) ^ 2 + 1 / 25) + m * (3 / 4 * (2 / 5 - p)) := by ring
      rw [e]
      exact add_nonneg (mul_nonneg hp0 (add_nonneg (sq_nonneg _) (by norm_num)))
        (mul_nonneg hm0 (mul_nonneg (by norm_num) (sub_nonneg.2 h2)))
    · have h3 : 0 ≤ 3 / 4 * (p - 2 / 5) := mul_nonneg (by norm_num) (sub_nonneg.2 h2)
      rcases le_total p (1 / 2) with h4 | h4
      · have e : p ^ 3 - 3 / 4 * p * m - p ^ 2 + 29 / 100 * p + 3 / 10 * m =
            p * ((1 / 2 - p) * (23 / 40 - 1 / 4 * p) + 1 / 400) + (p ^ 2 - m) * (3 / 4 * (p - 2 / 5)) := by ring
        rw [e]
        exact add_nonneg (mul_nonneg hp0 (add_nonneg
          (mul_nonneg (sub_nonneg.2 h4) (by linarith only [h4])) (by norm_num))) (mul_nonneg hm2 h3)
      · have e : p ^ 3 - 3 / 4 * p * m - p ^ 2 + 29 / 100 * p + 3 / 10 * m =
            1 / 4 * (p + 27 / 25) * (p - 27 / 50) ^ 2 + 4 / 5 * (p - 2629 / 5000) ^ 2 +
              (373 / 3906250 - p / 50000) + ((1 - p) ^ 2 - m) * (3 / 4 * (p - 2 / 5)) := by ring
        rw [e]
        have h5 : 0 ≤ 1 / 4 * (p + 27 / 25) * (p - 27 / 50) ^ 2 :=
          mul_nonneg (by linarith only [hp0]) (sq_nonneg _)
        have h6 : 0 ≤ 4 / 5 * (p - 2629 / 5000) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have h7 := mul_nonneg hm1 h3
        linarith only [h5, h6, h7, hp1]
  have e : x ^ 3 + y ^ 3 - (11 / 250 + 11 / 100 * (x + y - 2 / 5) +
      1 / 5 * ((5 * x ^ 2 + 2 * (x * y) - 2 * x) + (5 * y ^ 2 + 2 * (x * y) - 2 * y))) =
        p ^ 3 - 3 / 4 * p * m - p ^ 2 + 29 / 100 * p + 3 / 10 * m := by
    rw [hp, hm]
    ring
  rw [← e] at key
  exact sub_nonneg.1 key

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Mat₄" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ## Powers of real numbers -/

private theorem mid_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    ((x + y) / 2) ^ k ≤ (x ^ k + y ^ k) / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 0 ≤ (x ^ k - y ^ k) * (x - y) := by
      rcases le_total x y with h | h
      · have h3 := mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hx h k)) (sub_nonneg.2 h)
        have e : (x ^ k - y ^ k) * (x - y) = (y ^ k - x ^ k) * (y - x) := by ring
        rw [e]
        exact h3
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hy h k)) (sub_nonneg.2 h)
    have h0 : 0 ≤ (x + y) / 2 := div_nonneg (add_nonneg hx hy) zero_le_two
    have h2 := mul_le_mul_of_nonneg_right ih h0
    have e : (x ^ (k + 1) + y ^ (k + 1)) / 2 - (x ^ k + y ^ k) / 2 * ((x + y) / 2) =
        (x ^ k - y ^ k) * (x - y) / 4 := by ring
    have e2 : ((x + y) / 2) ^ (k + 1) = ((x + y) / 2) ^ k * ((x + y) / 2) := pow_succ _ _
    linarith only [h1, h2, e, e2]

private theorem pow_add_pow_le_four {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) {p q x₁ x₂ x₃ x₄ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) (h : 4 * (p + q) ≤ x₁ + x₂ + x₃ + x₄) :
    p ^ K + q ^ K ≤ (x₁ ^ K + x₂ ^ K + x₃ ^ K + x₄ ^ K) / 4 := by
  have hpq := mul_nonneg hp hq
  have h5 : p ^ K + q ^ K ≤ (p + q) ^ K := by
    obtain hk | hk | hk : K = 2 ∨ K = 3 ∨ K = 4 := by omega
    · rw [hk]
      have e : (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
      linarith only [e, hpq]
    · rw [hk]
      have e : (p + q) ^ 3 = p ^ 3 + q ^ 3 + 3 * (p * (p * q)) + 3 * (q * (p * q)) := by ring
      linarith only [e, mul_nonneg hp hpq, mul_nonneg hq hpq]
    · rw [hk]
      have e : (p + q) ^ 4 = p ^ 4 + q ^ 4 + 4 * (p ^ 2 * (p * q)) + 4 * (q ^ 2 * (p * q)) + 6 * (p * q) ^ 2 := by ring
      linarith only [e, mul_nonneg (sq_nonneg p) hpq, mul_nonneg (sq_nonneg q) hpq, sq_nonneg (p * q)]
  have h6 : (p + q) ^ K ≤ (((x₁ + x₂) / 2 + (x₃ + x₄) / 2) / 2) ^ K :=
    pow_le_pow_left₀ (add_nonneg hp hq) (by linarith only [h]) K
  have h12 : 0 ≤ (x₁ + x₂) / 2 := div_nonneg (add_nonneg h₁ h₂) zero_le_two
  have h34 : 0 ≤ (x₃ + x₄) / 2 := div_nonneg (add_nonneg h₃ h₄) zero_le_two
  linarith only [h5, h6, mid_pow h12 h34 K, mid_pow h₁ h₂ K, mid_pow h₃ h₄ K]

/-! ## The exchange of the two qubits -/

private theorem swapSites_swapSites (M : Mat₄) : swapSites (swapSites M) = M := Matrix.ext fun _ _ => rfl

private theorem swapSites_add (M N : Mat₄) : swapSites (M + N) = swapSites M + swapSites N :=
  Matrix.ext fun _ _ => rfl

private theorem swapSites_smul (c : ℂ) (M : Mat₄) : swapSites (c • M) = c • swapSites M := Matrix.ext fun _ _ => rfl

private theorem swapSites_mul (M N : Mat₄) : swapSites (M * N) = swapSites M * swapSites N := by
  ext i j
  have h : swapSites (M * N) i j = (M * N) i.swap j.swap := rfl
  rw [h, Matrix.mul_apply, Matrix.mul_apply]
  exact ((Equiv.prodComm (Fin 2) (Fin 2)).sum_comp fun k => M i.swap k * N k j.swap).symm

private theorem swapSites_kronecker (A B : Mat₂) : swapSites (A ⊗ₖ B) = B ⊗ₖ A :=
  Matrix.ext fun i j => mul_comm (A i.2 j.2) (B i.1 j.1)

private theorem swapSites_one : swapSites (1 : Mat₄) = 1 := by
  have h := swapSites_kronecker 1 1
  rw [Matrix.one_kronecker_one] at h
  exact h

private theorem trace_swapSites (M : Mat₄) : (swapSites M).trace = M.trace :=
  (Equiv.prodComm (Fin 2) (Fin 2)).sum_comp fun k => M k k

private theorem ptraceRight_swapSites (M : Mat₄) : Rqc.ptraceRight (swapSites M) = Rqc.ptraceLeft M :=
  Matrix.ext fun _ _ => rfl

private theorem ptraceLeft_swapSites (M : Mat₄) : Rqc.ptraceLeft (swapSites M) = Rqc.ptraceRight M :=
  Matrix.ext fun _ _ => rfl

private theorem ptraceRight_one_kronecker_conj {C C' : Mat₂} (h : C' * C = 1) (X : Mat₄) :
    Rqc.ptraceRight (((1 : Mat₂) ⊗ₖ C) * X * ((1 : Mat₂) ⊗ₖ C')) = Rqc.ptraceRight X := by
  have h1 := Rqc.ptraceLeft_kronecker_one_conj (κ := Fin 2) h (swapSites X)
  have e : (C ⊗ₖ (1 : Mat₂)) * swapSites X * (C' ⊗ₖ (1 : Mat₂)) =
      swapSites (((1 : Mat₂) ⊗ₖ C) * X * ((1 : Mat₂) ⊗ₖ C')) := by
    rw [swapSites_mul, swapSites_mul, swapSites_kronecker, swapSites_kronecker]
  rw [e, ptraceLeft_swapSites, ptraceLeft_swapSites] at h1
  exact h1

/-! ## The weight as a sum of squares -/

/-- The coefficient of the Pauli operator `a` at the first site. -/
def fstCoef (a : Fin 2 × Fin 2) (N : Mat₄) : ℂ :=
  (1 / 4 : ℂ) * ((weyl 2 a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * N).trace

private theorem localWeight_eq_sum (N : Mat₄) :
    localWeight N = ∑ a ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0, ‖fstCoef a N‖ ^ 2 := rfl

private theorem fstCoef_add (a : Fin 2 × Fin 2) (M N : Mat₄) : fstCoef a (M + N) = fstCoef a M + fstCoef a N := by
  rw [fstCoef, fstCoef, fstCoef, Matrix.mul_add, Matrix.trace_add, mul_add]

private theorem fstCoef_smul (a : Fin 2 × Fin 2) (c : ℂ) (N : Mat₄) : fstCoef a (c • N) = c * fstCoef a N := by
  rw [fstCoef, fstCoef, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_left_comm]

theorem localWeight_nonneg (N : Mat₄) : 0 ≤ localWeight N := by
  rw [localWeight_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_localWeight : Continuous localWeight := by
  have h : ∀ a, Continuous fun N : Mat₄ => fstCoef a N := fun a =>
    continuous_const.mul (continuous_const.matrix_mul continuous_id).matrix_trace
  have h2 : Continuous fun N : Mat₄ => ∑ a ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0, ‖fstCoef a N‖ ^ 2 :=
    continuous_finsetSum _ fun a _ => (h a).norm.pow 2
  exact h2

private theorem norm_quarter_sq : ‖(1 / 4 : ℂ)‖ ^ 2 = 1 / 16 := by
  have e : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem norm_half_sq : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem norm_half_add_sq_le (z w : ℂ) : ‖(1 / 2 : ℂ) * (z + w)‖ ^ 2 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have h2 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  rw [norm_mul, mul_pow, norm_half_sq]
  nlinarith only [h2, sq_nonneg (‖z‖ - ‖w‖)]

private theorem localWeight_mid (M N : Mat₄) :
    localWeight ((1 / 2 : ℂ) • (M + N)) ≤ (localWeight M + localWeight N) / 2 := by
  rw [localWeight_eq_sum, localWeight_eq_sum, localWeight_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [fstCoef_smul, fstCoef_add]
  exact norm_half_add_sq_le _ _

private theorem norm_four_signs (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 + ‖a - b + c - d‖ ^ 2 + ‖a + b - c - d‖ ^ 2 + ‖a - b - c + d‖ ^ 2 =
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Parseval for the four Weyl operators of one qubit. -/
private theorem sum_norm_trace_weyl (A : Mat₂) :
    ∑ a : Fin 2 × Fin 2, ‖((weyl 2 a)ᴴ * A).trace‖ ^ 2 = 2 * Rqc.hsRe A A := by
  apply Complex.ofReal_injective
  have h2 : ∀ a : Fin 2 × Fin 2, ((‖((weyl 2 a)ᴴ * A).trace‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin 2 × Fin 2, ∑ r : Fin 2 × Fin 2,
        A p.1 p.2 * star (A r.1 r.2) * (weyl 2 a r.1 r.2 * star (weyl 2 a p.1 p.2)) := by
    intro a
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, Rqc.trace_conjTranspose_mul_eq_sum, star_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [star_mul', star_star]
    ring
  have h3 : ((Rqc.hsRe A A : ℝ) : ℂ) = ∑ p : Fin 2 × Fin 2, A p.1 p.2 * star (A p.1 p.2) := by
    rw [Rqc.Weingarten.hsRe_self_eq_sum, Fintype.sum_prod_type]
    simp only [Complex.ofReal_sum, Complex.star_def, Complex.mul_conj]
  have h5 : ∀ p r : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2,
      A p.1 p.2 * star (A r.1 r.2) * (weyl 2 a r.1 r.2 * star (weyl 2 a p.1 p.2)) =
        A p.1 p.2 * star (A r.1 r.2) * (if r.1 = p.1 ∧ r.2 = p.2 then ((2 : ℕ) : ℂ) else 0) := by
    intro p r
    rw [← Finset.mul_sum]
    exact congrArg (fun z => A p.1 p.2 * star (A r.1 r.2) * z) (Rqc.sum_weyl_mul_star (q := 2) r.1 r.2 p.1 p.2)
  have h4 : ∀ p : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2, ∑ r : Fin 2 × Fin 2,
      A p.1 p.2 * star (A r.1 r.2) * (weyl 2 a r.1 r.2 * star (weyl 2 a p.1 p.2)) =
        2 * (A p.1 p.2 * star (A p.1 p.2)) := by
    intro p
    rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ => h5 p r, Finset.sum_eq_single p]
    · rw [ite_eq_left (⟨rfl, rfl⟩ : p.1 = p.1 ∧ p.2 = p.2), Nat.cast_ofNat, mul_comm]
    · intro r _ hr
      rw [ite_eq_right fun h : r.1 = p.1 ∧ r.2 = p.2 => hr (Prod.ext h.1 h.2), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_comm,
    Finset.sum_congr rfl fun p _ => h4 p, ← Finset.mul_sum, ← h3, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The weight in terms of the partial trace over the second site. -/
theorem localWeight_eq_hsRe (N : Mat₄) :
    localWeight N = (2 * Rqc.hsRe (Rqc.ptraceRight N) (Rqc.ptraceRight N) - ‖N.trace‖ ^ 2) / 16 := by
  have h1 : ∀ a, ‖fstCoef a N‖ ^ 2 = 1 / 16 * ‖((weyl 2 a)ᴴ * Rqc.ptraceRight N).trace‖ ^ 2 := by
    intro a
    rw [fstCoef, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Rqc.trace_kronecker_one_mul, norm_mul, mul_pow,
      norm_quarter_sq]
  have h0 : ((weyl 2 (0 : Fin 2 × Fin 2))ᴴ * Rqc.ptraceRight N).trace = N.trace := by
    have hw : weyl 2 (0 : Fin 2 × Fin 2) = 1 := weyl_zero'
    rw [hw, Matrix.conjTranspose_one, Matrix.one_mul, Rqc.trace_ptraceRight]
  have h2 := Finset.add_sum_erase univ (fun a : Fin 2 × Fin 2 => ‖((weyl 2 a)ᴴ * Rqc.ptraceRight N).trace‖ ^ 2)
    (Finset.mem_univ 0)
  have h3 : ‖N.trace‖ ^ 2 + ∑ a ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0,
      ‖((weyl 2 a)ᴴ * Rqc.ptraceRight N).trace‖ ^ 2 = 2 * Rqc.hsRe (Rqc.ptraceRight N) (Rqc.ptraceRight N) := by
    rw [← h0, ← sum_norm_trace_weyl]
    exact h2
  rw [localWeight_eq_sum, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum]
  linarith only [h3]

/-- The weight if the partial trace over the second site is diagonal. -/
private theorem localWeight_of_diagonal {N : Mat₄} (h01 : Rqc.ptraceRight N 0 1 = 0) (h10 : Rqc.ptraceRight N 1 0 = 0) :
    localWeight N = ‖(1 / 4 : ℂ) * (Rqc.ptraceRight N 0 0 - Rqc.ptraceRight N 1 1)‖ ^ 2 := by
  have h1 : Rqc.hsRe (Rqc.ptraceRight N) (Rqc.ptraceRight N) =
      Complex.normSq (Rqc.ptraceRight N 0 0) + Complex.normSq (Rqc.ptraceRight N 1 1) := by
    rw [Rqc.Weingarten.hsRe_self_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h01, h10,
      Complex.normSq_zero, add_zero, zero_add]
  have h2 : N.trace = Rqc.ptraceRight N 0 0 + Rqc.ptraceRight N 1 1 := by
    rw [← Rqc.trace_ptraceRight, Matrix.trace_fin_two]
  rw [localWeight_eq_hsRe, h1, h2, norm_mul, mul_pow, norm_quarter_sq]
  generalize Rqc.ptraceRight N 0 0 = p
  generalize Rqc.ptraceRight N 1 1 = q
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-! ## Averages over a Haar gate -/

/-- The mean of the `K`-th power of the weight of `u† M u` at the first site. -/
def gateMean (K : ℕ) (M : Mat₄) : ℝ :=
  ∫ u : UG (Fin 2 × Fin 2), localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K ∂haar (Fin 2 × Fin 2)

private theorem continuous_conj (M : Mat₄) :
    Continuous fun u : UG (Fin 2 × Fin 2) => (u : Mat₄)ᴴ * M * (u : Mat₄) := by
  have h : Continuous fun u : UG (Fin 2 × Fin 2) => (u : Mat₄) := continuous_subtype_val
  exact (h.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul h

private theorem continuous_weight (M : Mat₄) :
    Continuous fun u : UG (Fin 2 × Fin 2) => localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) :=
  continuous_localWeight.comp (continuous_conj M)

private theorem integrable_weight_pow (M : Mat₄) (K : ℕ) :
    Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K) (haar (Fin 2 × Fin 2)) :=
  integrable_haar_of_continuous ((continuous_weight M).pow K)

private theorem integral_haar_left (f : UG (Fin 2 × Fin 2) → ℝ) (g : UG (Fin 2 × Fin 2)) :
    ∫ u, f (g * u) ∂haar (Fin 2 × Fin 2) = ∫ u, f u ∂haar (Fin 2 × Fin 2) :=
  integral_mul_left_eq_self f g

private theorem integral_haar_right (f : UG (Fin 2 × Fin 2) → ℝ) (g : UG (Fin 2 × Fin 2)) :
    ∫ u, f (u * g) ∂haar (Fin 2 × Fin 2) = ∫ u, f u ∂haar (Fin 2 × Fin 2) :=
  integral_mul_right_eq_self f g

private theorem gateMean_conj (K : ℕ) (M : Mat₄) (g : UG (Fin 2 × Fin 2)) :
    gateMean K ((g : Mat₄)ᴴ * M * (g : Mat₄)) = gateMean K M := by
  have hpt : ∀ u : UG (Fin 2 × Fin 2),
      localWeight ((u : Mat₄)ᴴ * ((g : Mat₄)ᴴ * M * (g : Mat₄)) * (u : Mat₄)) ^ K =
        localWeight (((g * u : UG (Fin 2 × Fin 2)) : Mat₄)ᴴ * M * ((g * u : UG (Fin 2 × Fin 2)) : Mat₄)) ^ K := by
    intro u
    have e : ((g * u : UG (Fin 2 × Fin 2)) : Mat₄) = (g : Mat₄) * (u : Mat₄) := rfl
    rw [e, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold gateMean
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_haar_left (fun u => localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K) g)

/-- The mean is a midpoint convex function of the operator. -/
private theorem gateMean_mid (K : ℕ) (M : Mat₄) (g : UG (Fin 2 × Fin 2)) :
    gateMean K ((1 / 2 : ℂ) • (M + (g : Mat₄)ᴴ * M * (g : Mat₄))) ≤ gateMean K M := by
  obtain ⟨M', hM'⟩ : ∃ M' : Mat₄, M' = (g : Mat₄)ᴴ * M * (g : Mat₄) := ⟨_, rfl⟩
  have h3 : gateMean K M' = gateMean K M := by rw [hM', gateMean_conj]
  rw [← hM']
  have h1 : ∀ u : UG (Fin 2 × Fin 2), localWeight ((u : Mat₄)ᴴ * ((1 / 2 : ℂ) • (M + M')) * (u : Mat₄)) ^ K ≤
      (localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K + localWeight ((u : Mat₄)ᴴ * M' * (u : Mat₄)) ^ K) / 2 := by
    intro u
    have e : (u : Mat₄)ᴴ * ((1 / 2 : ℂ) • (M + M')) * (u : Mat₄) =
        (1 / 2 : ℂ) • ((u : Mat₄)ᴴ * M * (u : Mat₄) + (u : Mat₄)ᴴ * M' * (u : Mat₄)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    rw [e]
    exact (pow_le_pow_left₀ (localWeight_nonneg _) (localWeight_mid _ _) K).trans
      (mid_pow (localWeight_nonneg _) (localWeight_nonneg _) K)
  have hi : Integrable (fun u : UG (Fin 2 × Fin 2) => (localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * M' * (u : Mat₄)) ^ K) / 2) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous ((((continuous_weight M).pow K).add ((continuous_weight M').pow K)).div_const 2)
  have h2 : gateMean K ((1 / 2 : ℂ) • (M + M')) ≤ ∫ u : UG (Fin 2 × Fin 2), (localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * M' * (u : Mat₄)) ^ K) / 2 ∂haar (Fin 2 × Fin 2) :=
    integral_mono (integrable_weight_pow ((1 / 2 : ℂ) • (M + M')) K) hi h1
  have h4 : ∫ u : UG (Fin 2 × Fin 2), (localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * M' * (u : Mat₄)) ^ K) / 2 ∂haar (Fin 2 × Fin 2) = (gateMean K M + gateMean K M') / 2 := by
    rw [integral_div, integral_add (integrable_weight_pow M K) (integrable_weight_pow M' K)]
    rfl
  rw [h4, h3] at h2
  linarith only [h2]

/-! ### Permutations of the basis -/

/-- The permutation of the basis vectors as a unitary matrix. -/
def relabelU (π : Equiv.Perm (Fin 2 × Fin 2)) : UG (Fin 2 × Fin 2) :=
  ⟨Matrix.of fun p r => if p = π r then (1 : ℂ) else 0, by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul]
    ext p r
    rw [Matrix.mul_apply, Finset.sum_eq_single (π p)]
    · rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ite_eq_left (rfl : π p = π p), star_one, one_mul]
      by_cases h : p = r
      · rw [h, ite_eq_left (rfl : π r = π r), Matrix.one_apply_eq]
      · rw [ite_eq_right fun h' : π p = π r => h (π.injective h'), Matrix.one_apply_ne h]
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, ite_eq_right hb, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h⟩

private theorem mul_relabelU_apply (X : Mat₄) (π : Equiv.Perm (Fin 2 × Fin 2)) (p r : Fin 2 × Fin 2) :
    (X * (relabelU π : Mat₄)) p r = X p (π r) := by
  have h : ∀ b, (relabelU π : Mat₄) b r = if b = π r then 1 else 0 := fun _ => rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (π r)]
  · rw [h, ite_eq_left (rfl : π r = π r), mul_one]
  · intro b _ hb
    rw [h, ite_eq_right hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem relabelU_conj (X : Mat₄) (π : Equiv.Perm (Fin 2 × Fin 2)) :
    (relabelU π : Mat₄)ᴴ * X * (relabelU π : Mat₄) = X.submatrix π π := by
  ext p r
  have e : (relabelU π : Mat₄)ᴴ * X = (Xᴴ * (relabelU π : Mat₄))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [mul_relabelU_apply, e, Matrix.conjTranspose_apply, mul_relabelU_apply, Matrix.conjTranspose_apply, star_star,
    Matrix.submatrix_apply]

private theorem gateMean_submatrix (K : ℕ) (M : Mat₄) (π : Equiv.Perm (Fin 2 × Fin 2)) :
    gateMean K (M.submatrix π π) = gateMean K M := by
  rw [← relabelU_conj, gateMean_conj]

/-- The unitary that exchanges the two qubits. -/
def swapU : UG (Fin 2 × Fin 2) := relabelU (Equiv.prodComm (Fin 2) (Fin 2))

private theorem mul_swapU_conj (M : Mat₄) (u : UG (Fin 2 × Fin 2)) :
    ((u * swapU : UG (Fin 2 × Fin 2)) : Mat₄)ᴴ * M * ((u * swapU : UG (Fin 2 × Fin 2)) : Mat₄) =
      swapSites ((u : Mat₄)ᴴ * M * (u : Mat₄)) := by
  have e : ((u * swapU : UG (Fin 2 × Fin 2)) : Mat₄) = (u : Mat₄) * (swapU : Mat₄) := rfl
  have h : (swapU : Mat₄)ᴴ * ((u : Mat₄)ᴴ * M * (u : Mat₄)) * (swapU : Mat₄) =
      swapSites ((u : Mat₄)ᴴ * M * (u : Mat₄)) := relabelU_conj _ (Equiv.prodComm (Fin 2) (Fin 2))
  rw [← h, e, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The weight at the second site has the same distribution. -/
private theorem integral_swapSites_pow (K : ℕ) (M : Mat₄) :
    ∫ u : UG (Fin 2 × Fin 2), localWeight (swapSites ((u : Mat₄)ᴴ * M * (u : Mat₄))) ^ K ∂haar (Fin 2 × Fin 2) =
      gateMean K M := by
  have hpt : ∀ u : UG (Fin 2 × Fin 2), localWeight (swapSites ((u : Mat₄)ᴴ * M * (u : Mat₄))) ^ K =
      localWeight (((u * swapU : UG (Fin 2 × Fin 2)) : Mat₄)ᴴ * M * ((u * swapU : UG (Fin 2 × Fin 2)) : Mat₄)) ^ K := by
    intro u
    rw [mul_swapU_conj]
  unfold gateMean
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_haar_right (fun u => localWeight ((u : Mat₄)ᴴ * M * (u : Mat₄)) ^ K) swapU)

/-! ## Algebra of the one-site parts -/

private theorem ext_two {A B : Mat₂} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private theorem one_zero_one : (1 : Mat₂) 0 1 = 0 := Matrix.one_apply_ne (by decide)

private theorem one_one_zero : (1 : Mat₂) 1 0 = 0 := Matrix.one_apply_ne (by decide)

/-- The anticommutator with a traceless matrix of size two. -/
private theorem anticomm_two {A : Mat₂} (h : A.trace = 0) (N : Mat₂) :
    A * N + N * A = N.trace • A + (A * N).trace • (1 : Mat₂) := by
  have h11 : A 1 1 = -A 0 0 := by
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  refine ext_two ?_ ?_ ?_ ?_
  · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.trace_fin_two,
      Matrix.trace_fin_two, Matrix.one_apply_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, h11]
    ring
  · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.trace_fin_two,
      Matrix.trace_fin_two, one_zero_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, h11]
    ring
  · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.trace_fin_two,
      Matrix.trace_fin_two, one_one_zero]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, h11]
    ring
  · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.trace_fin_two,
      Matrix.trace_fin_two, Matrix.one_apply_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, h11]
    ring

private theorem sq_two {A : Mat₂} (h : A.trace = 0) : A * A = ((A * A).trace / 2) • (1 : Mat₂) := by
  have h1 := anticomm_two h A
  rw [h, zero_smul, zero_add] at h1
  have h2 : (2 : ℂ) • (A * A) = (A * A).trace • (1 : Mat₂) := by rw [two_smul, h1]
  have h3 : A * A = (1 / 2 : ℂ) • ((2 : ℂ) • (A * A)) := by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have h4 : (1 / 2 : ℂ) * (A * A).trace = (A * A).trace / 2 := by ring
  rw [h2, smul_smul, h4] at h3
  exact h3

/-- The part of `(tr₂ M ⊗ 1) M` on the second site is a multiple of the identity if `M²` is one. -/
private theorem ptraceLeft_part_mul {M : Mat₄} (hMM : M * M = (1 / 4 : ℂ) • (1 : Mat₄)) :
    Rqc.ptraceLeft ((Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * M) =
      ((Rqc.ptraceRight M * Rqc.ptraceRight M).trace / 2) • (1 : Mat₂) := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = Rqc.ptraceLeft ((Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * M) := ⟨_, rfl⟩
  have hR : ∀ k l, R k l = ∑ i : Fin 2, ∑ j : Fin 2, (∑ m : Fin 2, M (i, m) (j, m)) * M (j, k) (i, l) := by
    intro k l
    rw [hRdef]
    simp only [Rqc.ptraceLeft_apply, Rqc.kronecker_one_mul_apply, Rqc.ptraceRight_apply]
  have hS : ∀ k l, Rqc.ptraceLeft (M * M) k l =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ m : Fin 2, M (i, k) (j, m) * M (j, m) (i, l) := by
    intro k l
    simp only [Rqc.ptraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hS1 : Rqc.ptraceLeft (M * M) = (1 / 2 : ℂ) • (1 : Mat₂) := by
    rw [hMM, Rqc.ptraceLeft_smul, ← Matrix.one_kronecker_one, Rqc.ptraceLeft_kronecker, Matrix.trace_one,
      Fintype.card_fin, smul_smul]
    congr 1
    norm_num
  have h01 : R 0 1 = 0 := by
    have e : R 0 1 = Rqc.ptraceLeft (M * M) 0 1 := by
      rw [hR, hS]
      simp only [Fin.sum_univ_two]
      ring
    rw [e, hS1, Matrix.smul_apply, one_zero_one, smul_zero]
  have h10 : R 1 0 = 0 := by
    have e : R 1 0 = Rqc.ptraceLeft (M * M) 1 0 := by
      rw [hR, hS]
      simp only [Fin.sum_univ_two]
      ring
    rw [e, hS1, Matrix.smul_apply, one_one_zero, smul_zero]
  have h11 : R 0 0 = R 1 1 := by
    have e : R 0 0 - R 1 1 = Rqc.ptraceLeft (M * M) 0 0 - Rqc.ptraceLeft (M * M) 1 1 := by
      rw [hR, hR, hS, hS]
      simp only [Fin.sum_univ_two]
      ring
    rw [hS1, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, sub_self] at e
    exact sub_eq_zero.1 e
  have htr : R 0 0 + R 1 1 = (Rqc.ptraceRight M * Rqc.ptraceRight M).trace := by
    rw [← Matrix.trace_fin_two, hRdef, Rqc.trace_ptraceLeft, Rqc.trace_kronecker_one_mul]
  rw [← hRdef]
  refine ext_two ?_ ?_ ?_ ?_
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linear_combination (1 / 2 : ℂ) * htr + (1 / 2 : ℂ) * h11
  · rw [Matrix.smul_apply, one_zero_one, smul_zero, h01]
  · rw [Matrix.smul_apply, one_one_zero, smul_zero, h10]
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linear_combination (1 / 2 : ℂ) * htr - (1 / 2 : ℂ) * h11

/-- The anticommutator of `M` with its part on the first site. -/
private theorem anticomm_fst {M : Mat₄} (h0 : M.trace = 0) (hMM : M * M = (1 / 4 : ℂ) • (1 : Mat₄)) :
    (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * M + M * (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) =
      (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) +
        ((Rqc.ptraceRight M * Rqc.ptraceRight M).trace / 2) • (1 : Mat₄) := by
  have hR := ptraceLeft_part_mul hMM
  have hA : (Rqc.ptraceRight M).trace = 0 := by rw [Rqc.trace_ptraceRight, h0]
  obtain ⟨A, hAdef⟩ : ∃ A, A = Rqc.ptraceRight M := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (A * A).trace / 2 := ⟨_, rfl⟩
  rw [← hAdef] at hR hA ⊢
  rw [← hx] at hR ⊢
  ext ⟨i, k⟩ ⟨j, l⟩
  obtain ⟨N, hN⟩ : ∃ N : Mat₂, N = Matrix.of fun a b => M (a, k) (b, l) := ⟨_, rfl⟩
  have hNa : ∀ a b, N a b = M (a, k) (b, l) := fun a b => by rw [hN, Matrix.of_apply]
  have e1 : ∀ a b, ((A ⊗ₖ (1 : Mat₂)) * M) (a, k) (b, l) = (A * N) a b := by
    intro a b
    rw [Rqc.kronecker_one_mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [hNa]
  have e2 : (M * (A ⊗ₖ (1 : Mat₂))) (i, k) (j, l) = (N * A) i j := by
    rw [Rqc.mul_kronecker_one_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [hNa]
  have e3 : N.trace = Rqc.ptraceLeft M k l := by
    rw [Matrix.trace_fin_two, Rqc.ptraceLeft_apply, Fin.sum_univ_two, hNa, hNa]
  have e4 : (A * N).trace = x * (1 : Mat₂) k l := by
    have h1 := congrFun (congrFun hR k) l
    rw [Rqc.ptraceLeft_apply, Fin.sum_univ_two, e1, e1, Matrix.smul_apply, smul_eq_mul] at h1
    rw [Matrix.trace_fin_two, h1]
  have e5 : ((A ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M)) (i, k) (j, l) = A i j * Rqc.ptraceLeft M k l := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.kroneckerMap_apply]
  have e6 : (1 : Mat₄) (i, k) (j, l) = (1 : Mat₂) i j * (1 : Mat₂) k l := by
    rw [← Matrix.one_kronecker_one, Matrix.kroneckerMap_apply]
  have h := congrFun (congrFun (anticomm_two hA N) i) j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, e3, e4] at h
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e1, e2, e5, e6, h]
  ring

/-- The anticommutator of `M` with its part on the second site. -/
private theorem anticomm_snd {M : Mat₄} (h0 : M.trace = 0) (hMM : M * M = (1 / 4 : ℂ) • (1 : Mat₄)) :
    ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) * M + M * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) =
      (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) +
        ((Rqc.ptraceLeft M * Rqc.ptraceLeft M).trace / 2) • (1 : Mat₄) := by
  have h1 : (swapSites M).trace = 0 := by rw [trace_swapSites, h0]
  have h2 : swapSites M * swapSites M = (1 / 4 : ℂ) • (1 : Mat₄) := by
    rw [← swapSites_mul, hMM, swapSites_smul, swapSites_one]
  have h := congrArg swapSites (anticomm_fst h1 h2)
  rw [ptraceRight_swapSites, ptraceLeft_swapSites, swapSites_add, swapSites_add, swapSites_mul, swapSites_mul,
    swapSites_mul, swapSites_smul, swapSites_one, swapSites_swapSites, swapSites_kronecker, swapSites_kronecker] at h
  have hc : (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) =
      ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) * (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [hc]
  exact h

section TraceIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q M : Matrix ι ι ℂ} {x y : ℂ}

/-- The Hilbert–Schmidt products of the commutators of `M` with its one-site parts. -/
private theorem trace_commutators (hP : P * P = x • (1 : Matrix ι ι ℂ)) (hMM : M * M = (1 / 4 : ℂ) • (1 : Matrix ι ι ℂ))
    (h1 : P * M + M * P = P * Q + x • (1 : Matrix ι ι ℂ)) (h2 : Q * M + M * Q = P * Q + y • (1 : Matrix ι ι ℂ))
    (tPM : (P * M).trace = 2 * x) (tQM : (Q * M).trace = 2 * y) (tPQ : (P * Q).trace = 0)
    (t1 : (1 : Matrix ι ι ℂ).trace = 4) :
    ((M * P - P * M) * (P * M - M * P)).trace = 4 * x * (1 - x - y) ∧
      ((M * P - P * M) * (Q * M - M * Q)).trace = -8 * x * y := by
  have hMP : M * P = P * Q + x • (1 : Matrix ι ι ℂ) - P * M := by
    rw [← h1]
    abel
  have hMQ : M * Q = P * Q + y • (1 : Matrix ι ι ℂ) - Q * M := by
    rw [← h2]
    abel
  have e1 : P * M * (P * M) = x • (Q * M) + x • (P * M) - (x * (1 / 4)) • (1 : Matrix ι ι ℂ) := by
    calc P * M * (P * M) = P * (M * P) * M := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q + x • (1 : Matrix ι ι ℂ) - P * M) * M := by rw [hMP]
      _ = P * P * (Q * M) + x • (P * M) - P * P * (M * M) := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hP, hMM, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have e2 : P * M * (Q * M) = x • (Q * M) + y • (P * M) - (1 / 4 : ℂ) • (P * Q) := by
    calc P * M * (Q * M) = P * (M * Q) * M := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q + y • (1 : Matrix ι ι ℂ) - Q * M) * M := by rw [hMQ]
      _ = P * P * (Q * M) + y • (P * M) - P * Q * (M * M) := by
          simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hP, hMM, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have f1 : (P * M * (P * M)).trace = 2 * x * y + 2 * x * x - x := by
    rw [e1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, tPM, tQM, t1,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have f2 : (P * M * (Q * M)).trace = 4 * x * y := by
    rw [e2, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, tPM, tQM, tPQ,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have g1 : (M * (P * P) * M).trace = x := by
    rw [hP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hMM, Matrix.trace_smul, Matrix.trace_smul, t1, smul_eq_mul,
      smul_eq_mul]
    ring
  have g2 : (P * (M * M) * P).trace = x := by
    rw [hMM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP, Matrix.trace_smul, Matrix.trace_smul, t1, smul_eq_mul,
      smul_eq_mul]
    ring
  have g3 : (M * (P * M * P)).trace = (P * M * (P * M)).trace := by
    rw [Matrix.trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  have g4 : (M * (P * Q) * M).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, tPQ,
      smul_zero]
  have g5 : (P * (M * M) * Q).trace = 0 := by
    rw [hMM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, tPQ, smul_zero]
  have g6 : (M * (P * M * Q)).trace = (P * M * (Q * M)).trace := by
    rw [Matrix.trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  constructor
  · have e : (M * P - P * M) * (P * M - M * P) =
        M * (P * P) * M - M * (P * M * P) - P * M * (P * M) + P * (M * M) * P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, g1, g2, g3, f1]
    ring
  · have e : (M * P - P * M) * (Q * M - M * Q) =
        M * (P * Q) * M - M * (P * M * Q) - P * M * (Q * M) + P * (M * M) * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, g4, g5, g6, f2]
    ring

end TraceIdentities

/-- The discriminant inequality in the form needed below. -/
private theorem four_mul_le_of_forall {u w s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (H : ∀ b : ℝ, 0 ≤ 4 * u * s + 2 * b * (-8 * u * w) + b ^ 2 * (4 * w * s)) : 4 * (u * w) ≤ s ^ 2 := by
  rcases eq_or_lt_of_le hs with h | h
  · have h1 := H 1
    rw [← h] at h1 ⊢
    linarith only [h1]
  rcases eq_or_lt_of_le hu with h0 | h0
  · rw [← h0, zero_mul, mul_zero]
    exact sq_nonneg s
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b * s = 2 * u := ⟨2 * u / s, div_mul_cancel₀ _ h.ne'⟩
  have h1 := H b
  have e : 4 * u * s + 2 * b * (-8 * u * w) + b ^ 2 * (4 * w * s) = 4 * u * (s - 2 * b * w) := by
    linear_combination (4 * b * w) * hb
  rw [e] at h1
  have h2 : 0 ≤ s - 2 * b * w := (mul_nonneg_iff_of_pos_left (mul_pos four_pos h0)).1 h1
  have h3 := mul_nonneg hs h2
  have e3 : s * (s - 2 * b * w) = s ^ 2 - 4 * (u * w) := by linear_combination (-2 * w) * hb
  rw [e3] at h3
  exact sub_nonneg.1 h3

private theorem star_half : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [Complex.star_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]

/-- **The one-site parts of an operator with square `1/4`.** The first statement is an identity for the commutator with the
part on the first site. -/
private theorem site_identities {M : Mat₄} (hM : M.IsHermitian) (h0 : M.trace = 0)
    (hMM : M * M = (1 / 4 : ℂ) • (1 : Mat₄)) :
    Rqc.hsRe (Rqc.Weingarten.siteComm M) (Rqc.Weingarten.siteComm M) =
        Rqc.Weingarten.siteU M * (1 - Rqc.Weingarten.siteU M - Rqc.Weingarten.siteW M) ∧
      Rqc.Weingarten.siteU M + Rqc.Weingarten.siteW M ≤ 1 ∧
      4 * (Rqc.Weingarten.siteU M * Rqc.Weingarten.siteW M) ≤
        (1 - Rqc.Weingarten.siteU M - Rqc.Weingarten.siteW M) ^ 2 := by
  have hu := Rqc.Weingarten.siteU_nonneg hM
  have hw := Rqc.Weingarten.siteW_nonneg hM
  have hM1 : (M * M).trace = 1 := by
    rw [hMM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hw1 := Rqc.Weingarten.siteW_le_one hM hM1
  have hAH : (Rqc.ptraceRight M).IsHermitian := Rqc.Weingarten.isHermitian_ptrR hM
  have hBH : (Rqc.ptraceLeft M).IsHermitian := Rqc.Weingarten.isHermitian_ptrL hM
  have hA0 : (Rqc.ptraceRight M).trace = 0 := by rw [Rqc.trace_ptraceRight, h0]
  have hB0 : (Rqc.ptraceLeft M).trace = 0 := by rw [Rqc.trace_ptraceLeft, h0]
  have hanti1 := anticomm_fst h0 hMM
  have hanti2 := anticomm_snd h0 hMM
  have hZ : Rqc.Weingarten.siteProj M = (1 / 2 : ℂ) • (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) := by
    change ((Fintype.card (Fin 2) : ℕ) : ℂ)⁻¹ • (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) = _
    rw [Fintype.card_fin, Nat.cast_ofNat, one_div]
  have hxA : (Rqc.ptraceRight M * Rqc.ptraceRight M).trace = 2 * ((Rqc.Weingarten.siteU M : ℝ) : ℂ) := by
    have h : Rqc.Weingarten.siteU M = (Rqc.ptraceRight M * Rqc.ptraceRight M).trace.re / 2 := by
      change (Rqc.ptraceRight M * Rqc.ptraceRight M).trace.re / ((Fintype.card (Fin 2) : ℕ) : ℝ) = _
      rw [Fintype.card_fin, Nat.cast_ofNat]
    rw [h, Complex.ofReal_div, Rqc.Weingarten.site_ofReal_re_trace_mul hAH hAH, Complex.ofReal_ofNat]
    ring
  have hyB : (Rqc.ptraceLeft M * Rqc.ptraceLeft M).trace = 2 * ((Rqc.Weingarten.siteW M : ℝ) : ℂ) := by
    have h : Rqc.Weingarten.siteW M = (Rqc.ptraceLeft M * Rqc.ptraceLeft M).trace.re / 2 := by
      change (Rqc.ptraceLeft M * Rqc.ptraceLeft M).trace.re / ((Fintype.card (Fin 2) : ℕ) : ℝ) = _
      rw [Fintype.card_fin, Nat.cast_ofNat]
    rw [h, Complex.ofReal_div, Rqc.Weingarten.site_ofReal_re_trace_mul hBH hBH, Complex.ofReal_ofNat]
    ring
  have hsqA := sq_two hA0
  have hsqB := sq_two hB0
  have tPM : ((Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * M).trace = 2 * ((Rqc.Weingarten.siteU M : ℝ) : ℂ) := by
    rw [Rqc.trace_kronecker_one_mul, hxA]
  have tQM : (((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) * M).trace = 2 * ((Rqc.Weingarten.siteW M : ℝ) : ℂ) := by
    rw [Rqc.trace_one_kronecker_mul, hyB]
  have tPQ : ((Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M)).trace = 0 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_kronecker, hA0, zero_mul]
  have hPQ : (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) =
      ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) * (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have t1 : (1 : Mat₄).trace = 4 := by
    rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
    norm_num
  rw [hxA, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at hanti1 hsqA
  rw [hyB, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)] at hanti2 hsqB
  have hPP : (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) * (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂)) =
      ((Rqc.Weingarten.siteU M : ℝ) : ℂ) • (1 : Mat₄) := by
    rw [← Matrix.mul_kronecker_mul, hsqA, Matrix.mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hQQ : ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) * ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M) =
      ((Rqc.Weingarten.siteW M : ℝ) : ℂ) • (1 : Mat₄) := by
    rw [← Matrix.mul_kronecker_mul, hsqB, Matrix.mul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hPH : (Rqc.ptraceRight M ⊗ₖ (1 : Mat₂))ᴴ = Rqc.ptraceRight M ⊗ₖ (1 : Mat₂) := by
    rw [Matrix.conjTranspose_kronecker, hAH.eq, Matrix.conjTranspose_one]
  have hQH : ((1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M)ᴴ = (1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M := by
    rw [Matrix.conjTranspose_kronecker, hBH.eq, Matrix.conjTranspose_one]
  have hcomm : Rqc.Weingarten.siteComm M =
      Complex.I • (Rqc.Weingarten.siteProj M * M - M * Rqc.Weingarten.siteProj M) := rfl
  rw [hZ] at hcomm
  obtain ⟨P, hPdef⟩ : ∃ P, P = Rqc.ptraceRight M ⊗ₖ (1 : Mat₂) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (1 : Mat₂) ⊗ₖ Rqc.ptraceLeft M := ⟨_, rfl⟩
  rw [← hPdef] at hcomm hPP hPH hPQ tPM tPQ hanti1 hanti2
  rw [← hQdef] at hQQ hQH hPQ tQM tPQ hanti1 hanti2
  obtain ⟨u, hudef⟩ : ∃ u, u = Rqc.Weingarten.siteU M := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = Rqc.Weingarten.siteW M := ⟨_, rfl⟩
  rw [← hudef] at hu hPP tPM hanti1 ⊢
  rw [← hwdef] at hw hw1 hQQ tQM hanti2 ⊢
  obtain ⟨c1, c2⟩ := trace_commutators hPP hMM hanti1 hanti2 tPM tQM tPQ t1
  have tQP : (Q * P).trace = 0 := by rw [← hPQ, tPQ]
  rw [hPQ] at hanti1 hanti2
  obtain ⟨c3, _⟩ := trace_commutators hQQ hMM hanti2 hanti1 tQM tPM tQP t1
  have hCH : (P * M - M * P)ᴴ = M * P - P * M := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hPH]
  have hDH : (Q * M - M * Q)ᴴ = M * Q - Q * M := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq, hQH]
  have r1 : Rqc.hsRe (P * M - M * P) (P * M - M * P) = 4 * u * (1 - u - w) := by
    have e : 4 * (u : ℂ) * (1 - u - w) = ((4 * u * (1 - u - w) : ℝ) : ℂ) := by push_cast; ring
    rw [Rqc.hsRe, hCH, c1, e, Complex.ofReal_re]
  have r2 : Rqc.hsRe (P * M - M * P) (Q * M - M * Q) = -8 * u * w := by
    have e : -8 * (u : ℂ) * w = ((-8 * u * w : ℝ) : ℂ) := by push_cast; ring
    rw [Rqc.hsRe, hCH, c2, e, Complex.ofReal_re]
  have r3 : Rqc.hsRe (Q * M - M * Q) (Q * M - M * Q) = 4 * w * (1 - u - w) := by
    have e : 4 * (w : ℂ) * (1 - w - u) = ((4 * w * (1 - u - w) : ℝ) : ℂ) := by push_cast; ring
    rw [Rqc.hsRe, hDH, c3, e, Complex.ofReal_re]
  have hS : Rqc.Weingarten.siteComm M = (Complex.I * (1 / 2)) • (P * M - M * P) := by
    rw [hcomm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul]
  have hκ : Rqc.hsRe (Rqc.Weingarten.siteComm M) (Rqc.Weingarten.siteComm M) = u * (1 - u - w) := by
    have hc : star (Complex.I * (1 / 2 : ℂ)) * (Complex.I * (1 / 2)) = ((1 / 4 : ℝ) : ℂ) := by
      rw [star_mul', star_half, Complex.star_def, Complex.conj_I]
      push_cast
      linear_combination (-(1 / 4) : ℂ) * Complex.I_mul_I
    have h1 : ((Rqc.Weingarten.siteComm M)ᴴ * Rqc.Weingarten.siteComm M).trace =
        ((1 / 4 : ℝ) : ℂ) * ((P * M - M * P)ᴴ * (P * M - M * P)).trace := by
      rw [hS, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, Matrix.trace_smul, smul_eq_mul]
    rw [Rqc.hsRe, h1, Complex.re_ofReal_mul]
    change 1 / 4 * Rqc.hsRe (P * M - M * P) (P * M - M * P) = _
    rw [r1]
    ring
  have hsum : u + w ≤ 1 := by
    rcases eq_or_lt_of_le hu with h | h
    · rw [← h, zero_add]
      exact hw1
    · have h1 := Rqc.hsRe_self_nonneg (Rqc.Weingarten.siteComm M)
      rw [hκ] at h1
      have h2 := (mul_nonneg_iff_of_pos_left h).1 h1
      linarith only [h2]
  refine ⟨hκ, hsum, four_mul_le_of_forall hu (by linarith only [hsum]) fun b => ?_⟩
  have h1 := Rqc.hsRe_self_nonneg ((P * M - M * P) + (b : ℂ) • (Q * M - M * Q))
  rw [Rqc.hsRe_add_left, Rqc.hsRe_add_right, Rqc.hsRe_add_right, Rqc.hsRe_smul_left, Rqc.hsRe_smul_left,
    Rqc.hsRe_smul_right, Rqc.hsRe_smul_right, Rqc.hsRe_symm (Q * M - M * Q) (P * M - M * P), r1, r2, r3] at h1
  refine h1.trans_eq ?_
  ring

/-! ## One-site operators with square one -/

private theorem half_isUnitTraceless {v : Mat₂} (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    Rqc.Weingarten.IsUnitTraceless ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) where
  isHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, hv.eq, Matrix.conjTranspose_one,
      star_half]
  trace_eq_zero := by rw [Matrix.trace_smul, Matrix.trace_kronecker, hv0, zero_mul, smul_zero]
  trace_sq := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, hv1, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    norm_num

private theorem gateConj_eq_rot (v : Mat₂) (u : UG (Fin 2 × Fin 2)) :
    gateConj v u = (2 : ℂ) • Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u := by
  have h : (2 : ℂ) • Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u =
      (u : Mat₄)ᴴ * (v ⊗ₖ (1 : Mat₂)) * (u : Mat₄) := by
    rw [Rqc.Weingarten.rot, Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  exact h.symm

private theorem rot_mul_self {v : Mat₂} (hv1 : v * v = 1) (u : UG (Fin 2 × Fin 2)) :
    Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u * Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u =
      (1 / 4 : ℂ) • (1 : Mat₄) := by
  obtain ⟨ω, hωdef⟩ : ∃ ω : Mat₄, ω = (1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂)) := ⟨_, rfl⟩
  have hωω : ω * ω = (1 / 4 : ℂ) • (1 : Mat₄) := by
    rw [hωdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul, hv1, Matrix.one_mul,
      Matrix.one_kronecker_one, show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
  rw [← hωdef]
  calc Rqc.Weingarten.rot ω u * Rqc.Weingarten.rot ω u =
        (u : Mat₄)ᴴ * ω * ((u : Mat₄) * (u : Mat₄)ᴴ) * ω * (u : Mat₄) := by
        simp only [Rqc.Weingarten.rot, Matrix.mul_assoc]
    _ = (u : Mat₄)ᴴ * (ω * ω) * (u : Mat₄) := by
        rw [Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hωω, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup u.2]

private theorem localWeight_two_smul {N : Mat₄} (hN : Rqc.Weingarten.IsUnitTraceless N) :
    localWeight ((2 : ℂ) • N) = Rqc.Weingarten.siteU N := by
  have hA : (Rqc.ptraceRight N).IsHermitian := Rqc.Weingarten.isHermitian_ptrR hN.isHermitian
  have h1 : Rqc.hsRe (Rqc.ptraceRight N) (Rqc.ptraceRight N) = (Rqc.ptraceRight N * Rqc.ptraceRight N).trace.re := by
    rw [Rqc.hsRe, hA.eq]
  have h2 : Rqc.Weingarten.siteU N = (Rqc.ptraceRight N * Rqc.ptraceRight N).trace.re / 2 := by
    change (Rqc.ptraceRight N * Rqc.ptraceRight N).trace.re / ((Fintype.card (Fin 2) : ℕ) : ℝ) = _
    rw [Fintype.card_fin, Nat.cast_ofNat]
  have h3 : Rqc.hsRe ((2 : ℂ) • Rqc.ptraceRight N) ((2 : ℂ) • Rqc.ptraceRight N) =
      4 * Rqc.hsRe (Rqc.ptraceRight N) (Rqc.ptraceRight N) := by
    have e : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [e, Rqc.hsRe_smul_left, Rqc.hsRe_smul_right]
    ring
  rw [localWeight_eq_hsRe, Rqc.ptraceRight_smul, h3, Matrix.trace_smul, hN.trace_eq_zero, smul_zero, norm_zero, h1, h2]
  ring

private theorem localWeight_swapSites_two_smul {N : Mat₄} (hN : Rqc.Weingarten.IsUnitTraceless N) :
    localWeight (swapSites ((2 : ℂ) • N)) = Rqc.Weingarten.siteW N := by
  have e : swapSites N = Rqc.Weingarten.siteSwap N := Matrix.ext fun _ _ => rfl
  have h1 : Rqc.Weingarten.IsUnitTraceless (swapSites N) := by
    rw [e]
    exact hN.siteSwap
  have h2 : Rqc.Weingarten.siteU (swapSites N) = Rqc.Weingarten.siteW N := rfl
  rw [swapSites_smul, localWeight_two_smul h1, h2]

/-- The two weights in the notation of `RqcLean/Haar/Weingarten/SiteMomentBound.lean`. -/
private theorem localWeight_gateConj_eq {v : Mat₂} (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1)
    (u : UG (Fin 2 × Fin 2)) :
    localWeight (gateConj v u) =
        Rqc.Weingarten.siteU (Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u) ∧
      localWeight (swapSites (gateConj v u)) =
        Rqc.Weingarten.siteW (Rqc.Weingarten.rot ((1 / 2 : ℂ) • (v ⊗ₖ (1 : Mat₂))) u) := by
  have hN := (half_isUnitTraceless hv hv0 hv1).rot u
  rw [gateConj_eq_rot]
  exact ⟨localWeight_two_smul hN, localWeight_swapSites_two_smul hN⟩

private theorem continuous_swapSites : Continuous swapSites :=
  continuous_matrix fun i j => continuous_id.matrix_elem i.swap j.swap

private theorem continuous_weight_fst (v : Mat₂) :
    Continuous fun u : UG (Fin 2 × Fin 2) => localWeight (gateConj v u) := continuous_weight (v ⊗ₖ (1 : Mat₂))

private theorem continuous_weight_snd (v : Mat₂) :
    Continuous fun u : UG (Fin 2 × Fin 2) => localWeight (swapSites (gateConj v u)) :=
  continuous_localWeight.comp (continuous_swapSites.comp (continuous_conj (v ⊗ₖ (1 : Mat₂))))

private theorem integral_eq_zero_of_neg {F G : UG (Fin 2 × Fin 2) → ℝ} (h : ∫ u, F u ∂haar (Fin 2 × Fin 2) = 0)
    (hG : ∀ u, G u = -F u) : ∫ u, G u ∂haar (Fin 2 × Fin 2) = 0 := by
  have e : ∫ u, G u ∂haar (Fin 2 × Fin 2) = ∫ u, -F u ∂haar (Fin 2 × Fin 2) :=
    integral_congr_ae (Filter.Eventually.of_forall hG)
  rw [e, integral_neg, h, neg_zero]

section OneSite

variable {v : Matrix (Fin 2) (Fin 2) ℂ}

/-- The two one-site weights of an operator with square one: `x + y ≤ 1` and `4 x y ≤ (1 - x - y)²`. -/
theorem localWeight_gateConj_le (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) (u : UG (Fin 2 × Fin 2)) :
    localWeight (gateConj v u) + localWeight (swapSites (gateConj v u)) ≤ 1 ∧
      4 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) ≤
        (1 - localWeight (gateConj v u) - localWeight (swapSites (gateConj v u))) ^ 2 := by
  have hN := (half_isUnitTraceless hv hv0 hv1).rot u
  have h := site_identities hN.isHermitian hN.trace_eq_zero (rot_mul_self hv1 u)
  obtain ⟨e1, e2⟩ := localWeight_gateConj_eq hv hv0 hv1 u
  rw [e1, e2]
  exact h.2

/-- The two sites have the same distribution. -/
theorem integral_localWeight_swapSites (v : Matrix (Fin 2) (Fin 2) ℂ) (K : ℕ) :
    ∫ u, localWeight (swapSites (gateConj v u)) ^ K ∂haar (Fin 2 × Fin 2) =
      ∫ u, localWeight (gateConj v u) ^ K ∂haar (Fin 2 × Fin 2) :=
  integral_swapSites_pow K (v ⊗ₖ (1 : Mat₂))

private theorem integral_weight_snd (v : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ u, localWeight (swapSites (gateConj v u)) ∂haar (Fin 2 × Fin 2) =
      ∫ u, localWeight (gateConj v u) ∂haar (Fin 2 × Fin 2) := by
  have h := integral_localWeight_swapSites v 1
  simp only [pow_one] at h
  exact h

/-- The mean of the weight for a one-site operator with square one. -/
theorem integral_localWeight (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    ∫ u, localWeight (gateConj v u) ∂haar (Fin 2 × Fin 2) = 1 / 5 := by
  have h := Rqc.Weingarten.integral_site_ibp (φ := fun _ => 1) (φ' := fun _ => 0) (half_isUnitTraceless hv hv0 hv1)
    (fun x _ => hasDerivAt_const x 1) continuousOn_const
  have h1 : ∫ u : UG (Fin 2 × Fin 2), (localWeight (swapSites (gateConj v u)) + 4 * localWeight (gateConj v u) - 1)
      ∂haar (Fin 2 × Fin 2) = 0 := by
    refine integral_eq_zero_of_neg h fun u => ?_
    obtain ⟨e1, e2⟩ := localWeight_gateConj_eq hv hv0 hv1 u
    rw [e1, e2]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring
  have i1 := integrable_haar_of_continuous (continuous_weight_fst v)
  have i2 := integrable_haar_of_continuous (continuous_weight_snd v)
  have i3 : Integrable (fun u : UG (Fin 2 × Fin 2) => 4 * localWeight (gateConj v u)) (haar (Fin 2 × Fin 2)) :=
    i1.const_mul 4
  have i4 : Integrable (fun u : UG (Fin 2 × Fin 2) =>
      localWeight (swapSites (gateConj v u)) + 4 * localWeight (gateConj v u)) (haar (Fin 2 × Fin 2)) := i2.add i3
  rw [integral_sub i4 (integrable_const _), integral_add i2 i3, integral_const_mul, integral_weight_snd, integral_const,
    probReal_univ, one_smul] at h1
  linarith only [h1]

/-- Integration by parts with the weight itself as test function, for both sites. -/
theorem integral_localWeight_quadratic (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    ∫ u, (5 * localWeight (gateConj v u) ^ 2 +
        2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
          2 * localWeight (gateConj v u)) ∂haar (Fin 2 × Fin 2) = 0 ∧
      ∫ u, (5 * localWeight (swapSites (gateConj v u)) ^ 2 +
        2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
          2 * localWeight (swapSites (gateConj v u))) ∂haar (Fin 2 × Fin 2) = 0 := by
  have h := Rqc.Weingarten.integral_site_ibp (φ := fun t => t) (φ' := fun _ => 1) (half_isUnitTraceless hv hv0 hv1)
    (fun x _ => hasDerivAt_id' x) continuousOn_const
  have h1 : ∫ u : UG (Fin 2 × Fin 2), (5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
        2 * localWeight (gateConj v u)) ∂haar (Fin 2 × Fin 2) = 0 := by
    refine integral_eq_zero_of_neg h fun u => ?_
    have hN := (half_isUnitTraceless hv hv0 hv1).rot u
    have hκ := (site_identities hN.isHermitian hN.trace_eq_zero (rot_mul_self hv1 u)).1
    obtain ⟨e1, e2⟩ := localWeight_gateConj_eq hv hv0 hv1 u
    rw [e1, e2]
    simp only [Fintype.card_fin, Nat.cast_ofNat, hκ]
    ring
  refine ⟨h1, ?_⟩
  have hpt : ∀ u : UG (Fin 2 × Fin 2), 5 * localWeight (swapSites (gateConj v u)) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
        2 * localWeight (swapSites (gateConj v u)) =
      5 * localWeight (gateConj v (u * swapU)) ^ 2 +
        2 * (localWeight (gateConj v (u * swapU)) * localWeight (swapSites (gateConj v (u * swapU)))) -
          2 * localWeight (gateConj v (u * swapU)) := by
    intro u
    have e : gateConj v (u * swapU) = swapSites (gateConj v u) := mul_swapU_conj (v ⊗ₖ (1 : Mat₂)) u
    rw [e, swapSites_swapSites]
    ring
  exact ((integral_congr_ae (Filter.Eventually.of_forall hpt)).trans
    (integral_haar_right (fun u => 5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
        2 * localWeight (gateConj v u)) swapU)).trans h1

/-- The second moment of the weight. -/
private theorem integral_localWeight_sq_ge (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    2 / 35 ≤ ∫ u, localWeight (gateConj v u) ^ 2 ∂haar (Fin 2 × Fin 2) := by
  have cX := continuous_weight_fst v
  have cY := continuous_weight_snd v
  have hq := (integral_localWeight_quadratic hv hv0 hv1).1
  have hm := integral_localWeight hv hv0 hv1
  have hs := integral_localWeight_swapSites v 2
  have hpt : ∀ u : UG (Fin 2 × Fin 2), 5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) - 2 * localWeight (gateConj v u) ≤
        6 * localWeight (gateConj v u) ^ 2 + localWeight (swapSites (gateConj v u)) ^ 2 -
          2 * localWeight (gateConj v u) := fun u => by
    linarith only [sq_nonneg (localWeight (gateConj v u) - localWeight (swapSites (gateConj v u))),
      sub_sq (localWeight (gateConj v u)) (localWeight (swapSites (gateConj v u)))]
  have i1 : Integrable (fun u : UG (Fin 2 × Fin 2) => 6 * localWeight (gateConj v u) ^ 2) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (continuous_const.mul (cX.pow 2))
  have i2 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (swapSites (gateConj v u)) ^ 2)
      (haar (Fin 2 × Fin 2)) := integrable_haar_of_continuous (cY.pow 2)
  have i3 : Integrable (fun u : UG (Fin 2 × Fin 2) => 2 * localWeight (gateConj v u)) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (continuous_const.mul cX)
  have i4 : Integrable (fun u : UG (Fin 2 × Fin 2) =>
      6 * localWeight (gateConj v u) ^ 2 + localWeight (swapSites (gateConj v u)) ^ 2) (haar (Fin 2 × Fin 2)) := i1.add i2
  have i5 : Integrable (fun u : UG (Fin 2 × Fin 2) => 5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) - 2 * localWeight (gateConj v u))
      (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous
      (((continuous_const.mul (cX.pow 2)).add (continuous_const.mul (cX.mul cY))).sub (continuous_const.mul cX))
  have h2 : ∫ u : UG (Fin 2 × Fin 2), (5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) - 2 * localWeight (gateConj v u))
        ∂haar (Fin 2 × Fin 2) ≤
      ∫ u : UG (Fin 2 × Fin 2), (6 * localWeight (gateConj v u) ^ 2 + localWeight (swapSites (gateConj v u)) ^ 2 -
        2 * localWeight (gateConj v u)) ∂haar (Fin 2 × Fin 2) := integral_mono i5 (i4.sub i3) hpt
  rw [hq, integral_sub i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, hs, hm] at h2
  linarith only [h2]

/-- The third moment of the weight. -/
private theorem integral_localWeight_cube_ge (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    11 / 500 ≤ ∫ u, localWeight (gateConj v u) ^ 3 ∂haar (Fin 2 × Fin 2) := by
  have cX := continuous_weight_fst v
  have cY := continuous_weight_snd v
  obtain ⟨hq1, hq2⟩ := integral_localWeight_quadratic hv hv0 hv1
  have hm := integral_localWeight hv hv0 hv1
  have hs1 := integral_weight_snd v
  have hs := integral_localWeight_swapSites v 3
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : UG (Fin 2 × Fin 2) → ℝ, q₁ = fun u => 5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) - 2 * localWeight (gateConj v u) :=
    ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : UG (Fin 2 × Fin 2) → ℝ, q₂ = fun u => 5 * localWeight (swapSites (gateConj v u)) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
        2 * localWeight (swapSites (gateConj v u)) := ⟨_, rfl⟩
  have c1 : Continuous q₁ := by
    rw [hq₁]
    exact ((continuous_const.mul (cX.pow 2)).add (continuous_const.mul (cX.mul cY))).sub (continuous_const.mul cX)
  have c2 : Continuous q₂ := by
    rw [hq₂]
    exact ((continuous_const.mul (cY.pow 2)).add (continuous_const.mul (cX.mul cY))).sub (continuous_const.mul cY)
  have hq1' : ∫ u, q₁ u ∂haar (Fin 2 × Fin 2) = 0 := by
    rw [hq₁]
    exact hq1
  have hq2' : ∫ u, q₂ u ∂haar (Fin 2 × Fin 2) = 0 := by
    rw [hq₂]
    exact hq2
  have hpt : ∀ u : UG (Fin 2 × Fin 2), (11 / 100 * (localWeight (gateConj v u) + localWeight (swapSites (gateConj v u))) +
      1 / 5 * (q₁ u + q₂ u)) ≤
        localWeight (gateConj v u) ^ 3 + localWeight (swapSites (gateConj v u)) ^ 3 := fun u => by
    obtain ⟨k1, k2⟩ := localWeight_gateConj_le hv hv0 hv1 u
    have k3 := cube_add_cube_ge (localWeight_nonneg _) (localWeight_nonneg _) k1 k2
    have e1 : q₁ u = 5 * localWeight (gateConj v u) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) - 2 * localWeight (gateConj v u) := by
      rw [hq₁]
    have e2 : q₂ u = 5 * localWeight (swapSites (gateConj v u)) ^ 2 +
      2 * (localWeight (gateConj v u) * localWeight (swapSites (gateConj v u))) -
        2 * localWeight (swapSites (gateConj v u)) := by
      rw [hq₂]
    rw [e1, e2]
    linarith only [k3]
  have i1 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (gateConj v u)) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous cX
  have i2 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (swapSites (gateConj v u))) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous cY
  have i3 : Integrable (fun u : UG (Fin 2 × Fin 2) => q₁ u) (haar (Fin 2 × Fin 2)) := integrable_haar_of_continuous c1
  have i4 : Integrable (fun u : UG (Fin 2 × Fin 2) => q₂ u) (haar (Fin 2 × Fin 2)) := integrable_haar_of_continuous c2
  have i5 : Integrable (fun u : UG (Fin 2 × Fin 2) =>
      11 / 100 * (localWeight (gateConj v u) + localWeight (swapSites (gateConj v u)))) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (continuous_const.mul (cX.add cY))
  have i6 : Integrable (fun u : UG (Fin 2 × Fin 2) => 1 / 5 * (q₁ u + q₂ u)) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (continuous_const.mul (c1.add c2))
  have i7 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (gateConj v u) ^ 3) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (cX.pow 3)
  have i8 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (swapSites (gateConj v u)) ^ 3)
      (haar (Fin 2 × Fin 2)) := integrable_haar_of_continuous (cY.pow 3)
  have h2 : ∫ u : UG (Fin 2 × Fin 2),
      (11 / 100 * (localWeight (gateConj v u) + localWeight (swapSites (gateConj v u))) + 1 / 5 * (q₁ u + q₂ u))
        ∂haar (Fin 2 × Fin 2) ≤
      ∫ u : UG (Fin 2 × Fin 2), (localWeight (gateConj v u) ^ 3 + localWeight (swapSites (gateConj v u)) ^ 3)
        ∂haar (Fin 2 × Fin 2) := integral_mono (i5.add i6) (i7.add i8) hpt
  rw [integral_add i5 i6, integral_const_mul, integral_const_mul, integral_add i1 i2, integral_add i3 i4,
    integral_add i7 i8, hq1', hq2', hs, hs1, hm] at h2
  linarith only [h2]

/-- The fourth moment of the weight. -/
private theorem integral_localWeight_fourth_ge (hv : v.IsHermitian) (hv0 : v.trace = 0) (hv1 : v * v = 1) :
    4 / 1225 ≤ ∫ u, localWeight (gateConj v u) ^ 4 ∂haar (Fin 2 × Fin 2) := by
  have cX := continuous_weight_fst v
  have h1 := integral_localWeight_sq_ge hv hv0 hv1
  have hpt : ∀ u : UG (Fin 2 × Fin 2), 4 / 35 * localWeight (gateConj v u) ^ 2 - 4 / 1225 ≤
      localWeight (gateConj v u) ^ 4 := fun u => by
    have e : localWeight (gateConj v u) ^ 4 - (4 / 35 * localWeight (gateConj v u) ^ 2 - 4 / 1225) =
        (localWeight (gateConj v u) ^ 2 - 2 / 35) ^ 2 := by ring
    linarith only [e, sq_nonneg (localWeight (gateConj v u) ^ 2 - 2 / 35)]
  have i1 : Integrable (fun u : UG (Fin 2 × Fin 2) => 4 / 35 * localWeight (gateConj v u) ^ 2) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (continuous_const.mul (cX.pow 2))
  have i2 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight (gateConj v u) ^ 4) (haar (Fin 2 × Fin 2)) :=
    integrable_haar_of_continuous (cX.pow 4)
  have h2 : ∫ u : UG (Fin 2 × Fin 2), (4 / 35 * localWeight (gateConj v u) ^ 2 - 4 / 1225) ∂haar (Fin 2 × Fin 2) ≤
      ∫ u : UG (Fin 2 × Fin 2), localWeight (gateConj v u) ^ 4 ∂haar (Fin 2 × Fin 2) :=
    integral_mono (i1.sub (integrable_const _)) i2 hpt
  rw [integral_sub i1 (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at h2
  linarith only [h1, h2]

/-- **One gate, for a one-site operator with square one.** -/
theorem integral_localWeight_pow_ge {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) (hv : v.IsHermitian) (hv0 : v.trace = 0)
    (hv1 : v * v = 1) : gateFloor K ≤ ∫ u, localWeight (gateConj v u) ^ K ∂haar (Fin 2 × Fin 2) := by
  obtain hk | hk | hk : K = 2 ∨ K = 3 ∨ K = 4 := by omega
  · subst hk
    have e : gateFloor 2 = 2 / 35 := by norm_num [gateFloor]
    rw [e]
    exact integral_localWeight_sq_ge hv hv0 hv1
  · subst hk
    have e : gateFloor 3 = 11 / 500 := by norm_num [gateFloor]
    rw [e]
    exact integral_localWeight_cube_ge hv hv0 hv1
  · subst hk
    have e : gateFloor 4 = 4 / 1225 := by norm_num [gateFloor]
    rw [e]
    exact integral_localWeight_fourth_ge hv hv0 hv1

end OneSite

/-! ## Diagonal operators -/

/-- The signs of the Pauli operator `Z`. -/
def zSign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

private theorem zSign_zero : zSign 0 = 1 := ite_eq_left rfl

private theorem zSign_one : zSign 1 = -1 := ite_eq_right (by decide)

private theorem zSign_cases {p : Fin 2 → Prop} (h0 : p 0) (h1 : p 1) (i : Fin 2) : p i := by
  fin_cases i
  · exact h0
  · exact h1

private theorem star_zSign (i : Fin 2) : star (zSign i) = zSign i := by
  refine zSign_cases (p := fun i => star (zSign i) = zSign i) ?_ ?_ i
  · change star (zSign 0) = zSign 0
    rw [zSign_zero, star_one]
  · change star (zSign 1) = zSign 1
    rw [zSign_one, star_neg, star_one]

private theorem zSign_mul_self (i : Fin 2) : zSign i * zSign i = 1 := by
  refine zSign_cases (p := fun i => zSign i * zSign i = 1) ?_ ?_ i
  · change zSign 0 * zSign 0 = 1
    rw [zSign_zero, one_mul]
  · change zSign 1 * zSign 1 = 1
    rw [zSign_one]
    norm_num

private theorem zSign_half {i j : Fin 2} (h : i ≠ j) : zSign i * zSign j = -1 := by
  revert h
  refine zSign_cases (p := fun i => i ≠ j → zSign i * zSign j = -1) ?_ ?_ i
  · refine zSign_cases (p := fun j => (0 : Fin 2) ≠ j → zSign 0 * zSign j = -1) ?_ ?_ j
    · intro h
      exact absurd rfl h
    · intro _
      change zSign 0 * zSign 1 = -1
      rw [zSign_zero, zSign_one, one_mul]
  · refine zSign_cases (p := fun j => (1 : Fin 2) ≠ j → zSign 1 * zSign j = -1) ?_ ?_ j
    · intro _
      change zSign 1 * zSign 0 = -1
      rw [zSign_zero, zSign_one, mul_one]
    · intro h
      exact absurd rfl h

private theorem zSign_swap (i : Fin 2) : zSign (Equiv.swap 0 1 i) = -zSign i := by
  refine zSign_cases (p := fun i => zSign (Equiv.swap 0 1 i) = -zSign i) ?_ ?_ i
  · change zSign (Equiv.swap 0 1 0) = -zSign 0
    rw [Equiv.swap_apply_left, zSign_zero, zSign_one]
  · change zSign (Equiv.swap 0 1 1) = -zSign 1
    rw [Equiv.swap_apply_right, zSign_zero, zSign_one, neg_neg]

/-- A diagonal matrix of signs as a unitary. -/
def signU (ε : Fin 2 × Fin 2 → ℂ) (h : ∀ p, star (ε p) * ε p = 1) : UG (Fin 2 × Fin 2) :=
  ⟨Matrix.diagonal ε, by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext h)⟩

private theorem signU_conj_apply (ε : Fin 2 × Fin 2 → ℂ) (h : ∀ p, star (ε p) * ε p = 1) (X : Mat₄)
    (p r : Fin 2 × Fin 2) : ((signU ε h : Mat₄)ᴴ * X * (signU ε h : Mat₄)) p r = star (ε p) * X p r * ε r := by
  change ((Matrix.diagonal ε)ᴴ * X * Matrix.diagonal ε) p r = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Pi.star_apply]

private theorem half_signs {X : Mat₄} {s t : ℂ} (p r : Fin 2 × Fin 2) (h1 : s = 1 ∨ s = -1) (_ht : t = s) :
    (1 / 2 : ℂ) * (X p r + t * X p r) = if s = 1 then X p r else 0 := by
  rcases h1 with h | h
  · rw [_ht, h, ite_eq_left (rfl : (1 : ℂ) = 1)]
    ring
  · rw [_ht, h, ite_eq_right (by norm_num : ¬(-1 : ℂ) = 1)]
    ring

/-- Removing the entries off the diagonal does not increase the mean. -/
private theorem gateMean_diagonal_le (K : ℕ) (X : Mat₄) :
    gateMean K (Matrix.diagonal fun p => X p p) ≤ gateMean K X := by
  have k1 : ∀ p : Fin 2 × Fin 2, star (zSign p.1) * zSign p.1 = 1 := fun p => by rw [star_zSign, zSign_mul_self]
  have k2 : ∀ p : Fin 2 × Fin 2, star (zSign p.2) * zSign p.2 = 1 := fun p => by rw [star_zSign, zSign_mul_self]
  obtain ⟨Y, hY⟩ : ∃ Y : Mat₄, Y = (1 / 2 : ℂ) • (X + (signU (fun p => zSign p.1) k1 : Mat₄)ᴴ * X *
    (signU (fun p => zSign p.1) k1 : Mat₄)) := ⟨_, rfl⟩
  have h1 : gateMean K Y ≤ gateMean K X := by
    rw [hY]
    exact gateMean_mid K X _
  have h2 := gateMean_mid K Y (signU (fun p => zSign p.2) k2)
  have eY : ∀ i k j l, Y (i, k) (j, l) = (1 / 2 : ℂ) * (1 + zSign i * zSign j) * X (i, k) (j, l) := by
    intro i k j l
    rw [hY, Matrix.smul_apply, Matrix.add_apply, signU_conj_apply, star_zSign, smul_eq_mul]
    ring
  have e : (1 / 2 : ℂ) • (Y + (signU (fun p => zSign p.2) k2 : Mat₄)ᴴ * Y * (signU (fun p => zSign p.2) k2 : Mat₄)) =
      Matrix.diagonal fun p => X p p := by
    ext ⟨i, k⟩ ⟨j, l⟩
    have e1 : ((1 / 2 : ℂ) • (Y + (signU (fun p => zSign p.2) k2 : Mat₄)ᴴ * Y *
        (signU (fun p => zSign p.2) k2 : Mat₄))) (i, k) (j, l) =
          (1 / 2 : ℂ) * (1 + zSign k * zSign l) * ((1 / 2 : ℂ) * (1 + zSign i * zSign j)) * X (i, k) (j, l) := by
      rw [Matrix.smul_apply, Matrix.add_apply, signU_conj_apply, star_zSign, smul_eq_mul, eY]
      ring
    rw [e1]
    by_cases hi : i = j
    · by_cases hk : k = l
      · rw [hi, hk, zSign_mul_self, zSign_mul_self, Matrix.diagonal_apply_eq]
        ring
      · have hne : ((i, k) : Fin 2 × Fin 2) ≠ (j, l) := fun h => hk (Prod.mk.inj h).2
        rw [zSign_half hk, Matrix.diagonal_apply_ne _ hne]
        ring
    · have hne : ((i, k) : Fin 2 × Fin 2) ≠ (j, l) := fun h => hi (Prod.mk.inj h).1
      rw [zSign_half hi, Matrix.diagonal_apply_ne _ hne]
      ring
  rw [e] at h2
  exact h2.trans h1

/-- The Pauli operator `Z` at the first site. -/
def zFst : Mat₄ := Matrix.diagonal fun p => zSign p.1

/-- The Pauli operator `Z` at the second site. -/
def zSnd : Mat₄ := Matrix.diagonal fun p => zSign p.2

/-- The product of the Pauli operators `Z` at the two sites. -/
def zBoth : Mat₄ := Matrix.diagonal fun p => zSign p.1 * zSign p.2

/-- A diagonal operator written in the four products of `1` and `Z`. -/
def zComb (m r t c : ℂ) : Mat₄ :=
  Matrix.diagonal fun p => m + r * zSign p.1 + t * zSign p.2 + c * (zSign p.1 * zSign p.2)

private theorem zComb_eq (m r t c : ℂ) :
    zComb m r t c = m • (1 : Mat₄) + r • zFst + t • zSnd + c • zBoth := by
  ext p p'
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply, zComb, zFst, zSnd, zBoth]
  by_cases h : p = p'
  · rw [h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
      add_zero]

private theorem submatrix_diag (d : Fin 2 × Fin 2 → ℂ) (π : Equiv.Perm (Fin 2 × Fin 2)) :
    (Matrix.diagonal d).submatrix π π = Matrix.diagonal fun p => d (π p) := by
  ext p r
  rw [Matrix.submatrix_apply]
  by_cases h : p = r
  · rw [h, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun h' => h (π.injective h')]

/-- The flips of the two qubits change signs. -/
private theorem gateMean_flips (K : ℕ) (m r t c : ℂ) :
    gateMean K (zComb m (-r) t (-c)) = gateMean K (zComb m r t c) ∧
      gateMean K (zComb m r (-t) (-c)) = gateMean K (zComb m r t c) ∧
      gateMean K (zComb m (-r) (-t) c) = gateMean K (zComb m r t c) := by
  have a1 : ∀ m r t c : ℂ, gateMean K (zComb m (-r) t (-c)) = gateMean K (zComb m r t c) := by
    intro m r t c
    rw [← gateMean_submatrix K (zComb m r t c) (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl (Fin 2))), zComb, zComb,
      submatrix_diag]
    refine congrArg (fun d : Fin 2 × Fin 2 → ℂ => gateMean K (Matrix.diagonal d)) (funext fun p => ?_)
    change m + -r * zSign p.1 + t * zSign p.2 + -c * (zSign p.1 * zSign p.2) =
      m + r * zSign (Equiv.swap 0 1 p.1) + t * zSign p.2 + c * (zSign (Equiv.swap 0 1 p.1) * zSign p.2)
    rw [zSign_swap]
    ring
  have a2 : ∀ m r t c : ℂ, gateMean K (zComb m r (-t) (-c)) = gateMean K (zComb m r t c) := by
    intro m r t c
    rw [← gateMean_submatrix K (zComb m r t c) (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap 0 1)), zComb, zComb,
      submatrix_diag]
    refine congrArg (fun d : Fin 2 × Fin 2 → ℂ => gateMean K (Matrix.diagonal d)) (funext fun p => ?_)
    change m + r * zSign p.1 + -t * zSign p.2 + -c * (zSign p.1 * zSign p.2) =
      m + r * zSign p.1 + t * zSign (Equiv.swap 0 1 p.2) + c * (zSign p.1 * zSign (Equiv.swap 0 1 p.2))
    rw [zSign_swap]
    ring
  refine ⟨a1 m r t c, a2 m r t c, ?_⟩
  have h := (a1 m r (-t) (-c)).trans (a2 m r t c)
  rw [neg_neg] at h
  exact h

private theorem fstCoef_conj_zComb (a : Fin 2 × Fin 2) (u : UG (Fin 2 × Fin 2)) (m r t c : ℂ) :
    fstCoef a ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) =
      m * fstCoef a ((u : Mat₄)ᴴ * (1 : Mat₄) * (u : Mat₄)) + r * fstCoef a ((u : Mat₄)ᴴ * zFst * (u : Mat₄)) +
        t * fstCoef a ((u : Mat₄)ᴴ * zSnd * (u : Mat₄)) + c * fstCoef a ((u : Mat₄)ᴴ * zBoth * (u : Mat₄)) := by
  rw [zComb_eq, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    fstCoef_add, fstCoef_add, fstCoef_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, fstCoef_smul, fstCoef_smul, fstCoef_smul,
    fstCoef_smul]

/-- The mean over the four sign patterns removes the cross terms. -/
private theorem four_weights_ge (u : UG (Fin 2 × Fin 2)) (m r t c : ℂ) :
    4 * (‖r‖ ^ 2 * localWeight ((u : Mat₄)ᴴ * zFst * (u : Mat₄)) +
        ‖t‖ ^ 2 * localWeight ((u : Mat₄)ᴴ * zSnd * (u : Mat₄))) ≤
      localWeight ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄)) +
        localWeight ((u : Mat₄)ᴴ * zComb m r (-t) (-c) * (u : Mat₄)) +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) (-t) c * (u : Mat₄)) := by
  have hs : ∀ a ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0,
      4 * (‖r‖ ^ 2 * ‖fstCoef a ((u : Mat₄)ᴴ * zFst * (u : Mat₄))‖ ^ 2 +
        ‖t‖ ^ 2 * ‖fstCoef a ((u : Mat₄)ᴴ * zSnd * (u : Mat₄))‖ ^ 2) ≤
      ‖fstCoef a ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄))‖ ^ 2 +
        ‖fstCoef a ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄))‖ ^ 2 +
        ‖fstCoef a ((u : Mat₄)ᴴ * zComb m r (-t) (-c) * (u : Mat₄))‖ ^ 2 +
        ‖fstCoef a ((u : Mat₄)ᴴ * zComb m (-r) (-t) c * (u : Mat₄))‖ ^ 2 := by
    intro a _
    rw [fstCoef_conj_zComb, fstCoef_conj_zComb, fstCoef_conj_zComb, fstCoef_conj_zComb]
    generalize fstCoef a ((u : Mat₄)ᴴ * (1 : Mat₄) * (u : Mat₄)) = z₀
    generalize fstCoef a ((u : Mat₄)ᴴ * zFst * (u : Mat₄)) = z₁
    generalize fstCoef a ((u : Mat₄)ᴴ * zSnd * (u : Mat₄)) = z₂
    generalize fstCoef a ((u : Mat₄)ᴴ * zBoth * (u : Mat₄)) = z₃
    have h := norm_four_signs (m * z₀) (r * z₁) (t * z₂) (c * z₃)
    have e1 : m * z₀ + -r * z₁ + t * z₂ + -c * z₃ = m * z₀ - r * z₁ + t * z₂ - c * z₃ := by ring
    have e2 : m * z₀ + r * z₁ + -t * z₂ + -c * z₃ = m * z₀ + r * z₁ - t * z₂ - c * z₃ := by ring
    have e3 : m * z₀ + -r * z₁ + -t * z₂ + c * z₃ = m * z₀ - r * z₁ - t * z₂ + c * z₃ := by ring
    have e4 : ‖r * z₁‖ ^ 2 = ‖r‖ ^ 2 * ‖z₁‖ ^ 2 := by rw [norm_mul, mul_pow]
    have e5 : ‖t * z₂‖ ^ 2 = ‖t‖ ^ 2 * ‖z₂‖ ^ 2 := by rw [norm_mul, mul_pow]
    rw [e1, e2, e3, ← e4, ← e5]
    linarith only [h, sq_nonneg ‖m * z₀‖, sq_nonneg ‖c * z₃‖]
  have h := Finset.sum_le_sum hs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [localWeight_eq_sum]
  exact h

private theorem zFst_eq : zFst = (Matrix.diagonal zSign : Mat₂) ⊗ₖ (1 : Mat₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [zFst, Matrix.kroneckerMap_apply]
  by_cases hi : i = j
  · by_cases hk : k = l
    · rw [hi, hk, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    · have hne : ((i, k) : Fin 2 × Fin 2) ≠ (j, l) := fun h => hk (Prod.mk.inj h).2
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hk, mul_zero]
  · have hne : ((i, k) : Fin 2 × Fin 2) ≠ (j, l) := fun h => hi (Prod.mk.inj h).1
    rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hi, zero_mul]

private theorem gateFloor_le_gateMean_zFst {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) : gateFloor K ≤ gateMean K zFst := by
  have h1 : (Matrix.diagonal zSign : Mat₂).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext star_zSign)
  have h2 : (Matrix.diagonal zSign : Mat₂).trace = 0 := by
    rw [Matrix.trace_fin_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, zSign_zero, zSign_one, add_neg_cancel]
  have h3 : (Matrix.diagonal zSign : Mat₂) * Matrix.diagonal zSign = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext zSign_mul_self)
  rw [zFst_eq]
  exact integral_localWeight_pow_ge hK hK' h1 h2 h3

private theorem gateMean_zSnd (K : ℕ) : gateMean K zSnd = gateMean K zFst := by
  have e : zSnd = zFst.submatrix (Equiv.prodComm (Fin 2) (Fin 2)) (Equiv.prodComm (Fin 2) (Fin 2)) := by
    rw [zFst, submatrix_diag]
    rfl
  rw [e, gateMean_submatrix]

private theorem zComb_gate_le {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) (m r t c : ℂ) :
    gateFloor K * ((‖r‖ ^ 2) ^ K + (‖t‖ ^ 2) ^ K) ≤ gateMean K (zComb m r t c) := by
  obtain ⟨f1, f2, f3⟩ := gateMean_flips K m r t c
  have hfl := gateFloor_le_gateMean_zFst hK hK'
  have hpt : ∀ u : UG (Fin 2 × Fin 2),
      (‖r‖ ^ 2) ^ K * localWeight ((u : Mat₄)ᴴ * zFst * (u : Mat₄)) ^ K +
        (‖t‖ ^ 2) ^ K * localWeight ((u : Mat₄)ᴴ * zSnd * (u : Mat₄)) ^ K ≤
      (localWeight ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m r (-t) (-c) * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) (-t) c * (u : Mat₄)) ^ K) / 4 := by
    intro u
    rw [← mul_pow, ← mul_pow]
    exact pow_add_pow_le_four hK hK' (mul_nonneg (sq_nonneg _) (localWeight_nonneg _))
      (mul_nonneg (sq_nonneg _) (localWeight_nonneg _)) (localWeight_nonneg _) (localWeight_nonneg _)
      (localWeight_nonneg _) (localWeight_nonneg _) (four_weights_ge u m r t c)
  have i1 := (integrable_weight_pow zFst K).const_mul ((‖r‖ ^ 2) ^ K)
  have i2 := (integrable_weight_pow zSnd K).const_mul ((‖t‖ ^ 2) ^ K)
  have j1 := integrable_weight_pow (zComb m r t c) K
  have j2 := integrable_weight_pow (zComb m (-r) t (-c)) K
  have j3 := integrable_weight_pow (zComb m r (-t) (-c)) K
  have j4 := integrable_weight_pow (zComb m (-r) (-t) c) K
  have j12 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄)) ^ K) (haar (Fin 2 × Fin 2)) := j1.add j2
  have j123 : Integrable (fun u : UG (Fin 2 × Fin 2) => localWeight ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄)) ^ K +
      localWeight ((u : Mat₄)ᴴ * zComb m r (-t) (-c) * (u : Mat₄)) ^ K) (haar (Fin 2 × Fin 2)) := j12.add j3
  have h : ∫ u : UG (Fin 2 × Fin 2), ((‖r‖ ^ 2) ^ K * localWeight ((u : Mat₄)ᴴ * zFst * (u : Mat₄)) ^ K +
        (‖t‖ ^ 2) ^ K * localWeight ((u : Mat₄)ᴴ * zSnd * (u : Mat₄)) ^ K) ∂haar (Fin 2 × Fin 2) ≤
      ∫ u : UG (Fin 2 × Fin 2), (localWeight ((u : Mat₄)ᴴ * zComb m r t c * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) t (-c) * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m r (-t) (-c) * (u : Mat₄)) ^ K +
        localWeight ((u : Mat₄)ᴴ * zComb m (-r) (-t) c * (u : Mat₄)) ^ K) / 4 ∂haar (Fin 2 × Fin 2) :=
    integral_mono (i1.add i2) ((j123.add j4).div_const 4) hpt
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_div, integral_add j123 j4,
    integral_add j12 j3, integral_add j1 j2] at h
  change (‖r‖ ^ 2) ^ K * gateMean K zFst + (‖t‖ ^ 2) ^ K * gateMean K zSnd ≤
    (gateMean K (zComb m r t c) + gateMean K (zComb m (-r) t (-c)) + gateMean K (zComb m r (-t) (-c)) +
      gateMean K (zComb m (-r) (-t) c)) / 4 at h
  rw [gateMean_zSnd, f1, f2, f3] at h
  have h5 := mul_le_mul_of_nonneg_left hfl (pow_nonneg (sq_nonneg ‖r‖) K)
  have h6 := mul_le_mul_of_nonneg_left hfl (pow_nonneg (sq_nonneg ‖t‖) K)
  linarith only [h, h5, h6]

/-! ## General operators on two qubits -/

/-- The unitary `a ⊗ b`. -/
def localU (a b : UG (Fin 2)) : UG (Fin 2 × Fin 2) :=
  ⟨(a : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (b : Matrix (Fin 2) (Fin 2) ℂ), Matrix.kronecker_mem_unitary a.2 b.2⟩

private theorem ptraceRight_localU_conj (a b : UG (Fin 2)) (M : Mat₄) :
    Rqc.ptraceRight ((localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄)) =
      (a : Mat₂)ᴴ * Rqc.ptraceRight M * (a : Mat₂) := by
  have hb : (b : Mat₂) * (b : Mat₂)ᴴ = 1 := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup b.2
  have e : (localU a b : Mat₄) = (a : Mat₂) ⊗ₖ (b : Mat₂) := rfl
  have e1 : (a : Mat₂) ⊗ₖ (b : Mat₂) = ((a : Mat₂) ⊗ₖ (1 : Mat₂)) * ((1 : Mat₂) ⊗ₖ (b : Mat₂)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄) = ((1 : Mat₂) ⊗ₖ (b : Mat₂)ᴴ) *
      (((a : Mat₂)ᴴ ⊗ₖ (1 : Mat₂)) * M * ((a : Mat₂) ⊗ₖ (1 : Mat₂))) * ((1 : Mat₂) ⊗ₖ (b : Mat₂)) := by
    rw [e, e1, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
    simp only [Matrix.mul_assoc]
  rw [e2, ptraceRight_one_kronecker_conj hb, Rqc.ptraceRight_kronecker_one_mul_mul]

private theorem ptraceLeft_localU_conj (a b : UG (Fin 2)) (M : Mat₄) :
    Rqc.ptraceLeft ((localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄)) =
      (b : Mat₂)ᴴ * Rqc.ptraceLeft M * (b : Mat₂) := by
  have h := ptraceRight_localU_conj b a (swapSites M)
  have e : (localU b a : Mat₄)ᴴ * swapSites M * (localU b a : Mat₄) =
      swapSites ((localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄)) := by
    have e1 : (localU b a : Mat₄) = swapSites (localU a b : Mat₄) := (swapSites_kronecker (a : Mat₂) (b : Mat₂)).symm
    have e2 : (swapSites (localU a b : Mat₄))ᴴ = swapSites (localU a b : Mat₄)ᴴ := Matrix.ext fun _ _ => rfl
    rw [e1, e2, swapSites_mul, swapSites_mul]
  rw [e, ptraceRight_swapSites, ptraceRight_swapSites] at h
  exact h

private theorem hsRe_unitary_conj (a : UG (Fin 2)) (A : Mat₂) :
    Rqc.hsRe ((a : Mat₂)ᴴ * A * (a : Mat₂)) ((a : Mat₂)ᴴ * A * (a : Mat₂)) = Rqc.hsRe A A := by
  rw [Rqc.Weingarten.hsRe_mul_unitary a.2, Rqc.Weingarten.hsRe_unitary_mul (Rqc.conjTranspose_mem_unitaryGroup a.2)]

private theorem trace_unitary_conj (u : UG (Fin 2 × Fin 2)) (M : Mat₄) :
    ((u : Mat₄)ᴴ * M * (u : Mat₄)).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2, Matrix.one_mul]

private theorem localWeight_localU_conj (a b : UG (Fin 2)) (M : Mat₄) :
    localWeight ((localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄)) = localWeight M := by
  rw [localWeight_eq_hsRe, localWeight_eq_hsRe, ptraceRight_localU_conj, hsRe_unitary_conj, trace_unitary_conj]

private theorem localWeight_swapSites_localU_conj (a b : UG (Fin 2)) (M : Mat₄) :
    localWeight (swapSites ((localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄))) = localWeight (swapSites M) := by
  rw [localWeight_eq_hsRe, localWeight_eq_hsRe, ptraceRight_swapSites, ptraceRight_swapSites, ptraceLeft_localU_conj,
    hsRe_unitary_conj, trace_swapSites, trace_swapSites, trace_unitary_conj]

private theorem exists_unitary_conj_diagonal {A : Mat₂} (hA : A.IsHermitian) :
    ∃ a : UG (Fin 2), ((a : Mat₂)ᴴ * A * (a : Mat₂)) 0 1 = 0 ∧ ((a : Mat₂)ᴴ * A * (a : Mat₂)) 1 0 = 0 := by
  obtain ⟨a, d, h⟩ := Rqc.exists_unitary_diagonal hA
  have ha : (a : Mat₂)ᴴ * (a : Mat₂) = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup a.2
  have e : (a : Mat₂)ᴴ * A * (a : Mat₂) = Matrix.diagonal fun i => (d i : ℂ) := by
    calc (a : Mat₂)ᴴ * A * (a : Mat₂) = (a : Mat₂)ᴴ * ((a : Mat₂) * (Matrix.diagonal fun i => (d i : ℂ)) * (a : Mat₂)ᴴ) *
          (a : Mat₂) := by rw [← h]
      _ = ((a : Mat₂)ᴴ * (a : Mat₂)) * (Matrix.diagonal fun i => (d i : ℂ)) * ((a : Mat₂)ᴴ * (a : Mat₂)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, Matrix.one_mul, Matrix.mul_one]
  exact ⟨a, by rw [e, Matrix.diagonal_apply_ne _ (by decide)], by rw [e, Matrix.diagonal_apply_ne _ (by decide)]⟩

/-- A diagonal operator in the form `zComb`. -/
private theorem diagonal_eq_zComb (d : Fin 2 × Fin 2 → ℂ) :
    Matrix.diagonal d = zComb ((1 / 4 : ℂ) * (d (0, 0) + d (0, 1) + d (1, 0) + d (1, 1)))
      ((1 / 4 : ℂ) * ((d (0, 0) + d (0, 1)) - (d (1, 0) + d (1, 1))))
      ((1 / 4 : ℂ) * ((d (0, 0) + d (1, 0)) - (d (0, 1) + d (1, 1))))
      ((1 / 4 : ℂ) * (d (0, 0) - d (0, 1) - d (1, 0) + d (1, 1))) := by
  rw [zComb]
  refine congrArg Matrix.diagonal (funext fun p => ?_)
  obtain ⟨i, k⟩ := p
  fin_cases i <;> fin_cases k
  · change d (0, 0) = _ + _ * zSign 0 + _ * zSign 0 + _ * (zSign 0 * zSign 0)
    rw [zSign_zero]
    ring
  · change d (0, 1) = _ + _ * zSign 0 + _ * zSign 1 + _ * (zSign 0 * zSign 1)
    rw [zSign_zero, zSign_one]
    ring
  · change d (1, 0) = _ + _ * zSign 1 + _ * zSign 0 + _ * (zSign 1 * zSign 0)
    rw [zSign_zero, zSign_one]
    ring
  · change d (1, 1) = _ + _ * zSign 1 + _ * zSign 1 + _ * (zSign 1 * zSign 1)
    rw [zSign_one]
    ring

/-- **One gate, for operators on two qubits.** The weights at the two sites both feed the weight at the first one. -/
theorem localWeight_gate_le {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M.IsHermitian) :
    gateFloor K * (localWeight M ^ K + localWeight (swapSites M) ^ K) ≤
      ∫ u : UG (Fin 2 × Fin 2), localWeight ((u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ᴴ * M *
        (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ^ K ∂haar (Fin 2 × Fin 2) := by
  change gateFloor K * (localWeight M ^ K + localWeight (swapSites M) ^ K) ≤ gateMean K M
  have hA : (Rqc.ptraceRight M).IsHermitian := Rqc.Weingarten.isHermitian_ptrR hM
  have hB : (Rqc.ptraceLeft M).IsHermitian := Rqc.Weingarten.isHermitian_ptrL hM
  obtain ⟨a, a01, a10⟩ := exists_unitary_conj_diagonal hA
  obtain ⟨b, b01, b10⟩ := exists_unitary_conj_diagonal hB
  rw [← ptraceRight_localU_conj a b] at a01 a10
  rw [← ptraceLeft_localU_conj a b] at b01 b10
  rw [← localWeight_localU_conj a b M, ← localWeight_swapSites_localU_conj a b M, ← gateMean_conj K M (localU a b)]
  obtain ⟨X, hX⟩ : ∃ X : Mat₄, X = (localU a b : Mat₄)ᴴ * M * (localU a b : Mat₄) := ⟨_, rfl⟩
  rw [← hX] at a01 a10 b01 b10 ⊢
  rw [← ptraceRight_swapSites] at b01 b10
  have h1 : localWeight X = ‖(1 / 4 : ℂ) * ((X (0, 0) (0, 0) + X (0, 1) (0, 1)) -
      (X (1, 0) (1, 0) + X (1, 1) (1, 1)))‖ ^ 2 := by
    rw [localWeight_of_diagonal a01 a10, Rqc.ptraceRight_apply, Rqc.ptraceRight_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h2 : localWeight (swapSites X) = ‖(1 / 4 : ℂ) * ((X (0, 0) (0, 0) + X (1, 0) (1, 0)) -
      (X (0, 1) (0, 1) + X (1, 1) (1, 1)))‖ ^ 2 := by
    rw [localWeight_of_diagonal b01 b10, ptraceRight_swapSites, Rqc.ptraceLeft_apply, Rqc.ptraceLeft_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
  have h3 := zComb_gate_le hK hK' ((1 / 4 : ℂ) * (X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (1, 0) (1, 0) + X (1, 1) (1, 1)))
    ((1 / 4 : ℂ) * ((X (0, 0) (0, 0) + X (0, 1) (0, 1)) - (X (1, 0) (1, 0) + X (1, 1) (1, 1))))
    ((1 / 4 : ℂ) * ((X (0, 0) (0, 0) + X (1, 0) (1, 0)) - (X (0, 1) (0, 1) + X (1, 1) (1, 1))))
    ((1 / 4 : ℂ) * (X (0, 0) (0, 0) - X (0, 1) (0, 1) - X (1, 0) (1, 0) + X (1, 1) (1, 1)))
  have h4 := diagonal_eq_zComb fun p => X p p
  rw [← h1, ← h2, ← h4] at h3
  exact h3.trans (gateMean_diagonal_le K X)

/-! ## The register -/

/-- The partial trace of `O` on the two sites of `e`, as the matrix `R` with `tr (G R) = tr ((G on e) O)`. -/
def edgePart (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p r => (embedGate e (Matrix.single r p (1 : ℂ)) * O).trace

private theorem embedGate_expand (e : Edge n) (G : Mat₄) :
    (embedGate e G : Matrix (Reg n 2) (Reg n 2) ℂ) =
      ∑ p, ∑ r, G p r • embedGate e (Matrix.single p r (1 : ℂ)) := by
  have hs : ∀ a b, ∑ p, ∑ r, G p r * (Matrix.single p r (1 : ℂ) : Mat₄) a b = G a b := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [Matrix.single_apply_same, mul_one]
    · intro r _ hr
      rw [Matrix.single_apply, ite_eq_right fun h : a = a ∧ r = b => hr h.2, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Matrix.single_apply, ite_eq_right fun h : p = a ∧ r = b => hp h.1, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, embedGate_apply]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k
  · simp only [ite_eq_left h]
    exact (hs _ _).symm
  · simp only [ite_eq_right h, mul_zero, Finset.sum_const_zero]

private theorem trace_embedGate_mul_edgePart (e : Edge n) (G : Mat₄) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    (embedGate e G * O).trace = (G * edgePart e O).trace := by
  have h1 : (embedGate e G * O).trace =
      ∑ p, ∑ r, G p r * (embedGate e (Matrix.single p r (1 : ℂ)) * O).trace := by
    rw [embedGate_expand e G]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 : (G * edgePart e O).trace = ∑ p, (G * edgePart e O) p p := rfl
  rw [h1, h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => rfl

private theorem edgePart_conj (e : Edge n) (u : Mat₄) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    edgePart e ((embedGate e u)ᴴ * O * embedGate e u) = uᴴ * edgePart e O * u := by
  ext p r
  have h1 : ∀ X : Mat₄, (Matrix.single r p (1 : ℂ) * X).trace = X p r := fun X => by
    rw [Matrix.trace_single_mul, one_smul]
  have h2 : (embedGate e (Matrix.single r p (1 : ℂ)) * ((embedGate e u)ᴴ * O * embedGate e u)).trace =
      (embedGate e (u * Matrix.single r p (1 : ℂ) * uᴴ) * O).trace := by
    rw [← embedGate_mul, ← embedGate_mul, ← conjTranspose_embedGate, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (u * Matrix.single r p (1 : ℂ) * uᴴ * edgePart e O).trace =
      (Matrix.single r p (1 : ℂ) * (uᴴ * edgePart e O * u)).trace := by
    rw [Matrix.mul_assoc (u * Matrix.single r p (1 : ℂ)), Matrix.mul_assoc u, Matrix.trace_mul_comm u]
    simp only [Matrix.mul_assoc]
  rw [← h1 (uᴴ * edgePart e O * u), ← h3, ← trace_embedGate_mul_edgePart, ← h2]
  rfl

private theorem isHermitian_edgePart (e : Edge n) {O : Matrix (Reg n 2) (Reg n 2) ℂ} (hO : O.IsHermitian) :
    (edgePart e O).IsHermitian := by
  refine Matrix.ext fun p r => ?_
  change star (embedGate e (Matrix.single p r (1 : ℂ)) * O).trace = (embedGate e (Matrix.single r p (1 : ℂ)) * O).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hO.eq, conjTranspose_embedGate, Matrix.conjTranspose_single,
    star_one, Matrix.trace_mul_comm]

/-- The operator on the two sites of `e` with the same one-site weights as `O`. -/
def edgeOp (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((4 * ((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • edgePart e O

private theorem isHermitian_edgeOp (e : Edge n) {O : Matrix (Reg n 2) (Reg n 2) ℂ} (hO : O.IsHermitian) :
    (edgeOp e O).IsHermitian := by
  rw [Matrix.IsHermitian, edgeOp, Matrix.conjTranspose_smul, (isHermitian_edgePart e hO).eq, Complex.star_def,
    Complex.conj_ofReal]

private theorem edgeOp_conj (e : Edge n) (u : Mat₄) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    edgeOp e ((embedGate e u)ᴴ * O * embedGate e u) = uᴴ * edgeOp e O * u := by
  rw [edgeOp, edgeOp, edgePart_conj, Matrix.mul_smul, Matrix.smul_mul]

/-- The coefficient of a Pauli string that is a gate on `e`. -/
private theorem pc_of_embedGate (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) {a : PString n 2} {G : Mat₄}
    (h : pauli a = embedGate e G) : pc O a = (1 / 4 : ℂ) * (Gᴴ * edgeOp e O).trace := by
  have h1 : (Gᴴ * edgeOp e O).trace = ((4 * ((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (Gᴴ * edgePart e O).trace := by
    rw [edgeOp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [pc, h, conjTranspose_embedGate, trace_embedGate_mul_edgePart, h1]
  push_cast
  ring

private theorem pauli_eq_embedGate {e : Edge n} {a : PString n 2} (h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a k = 0) :
    pauli a = embedGate e (weyl 2 (a e.1.1) ⊗ₖ weyl 2 (a e.1.2)) := by
  have h0 : upd e a 0 = 0 := by
    funext k
    by_cases hi : k = e.1.1
    · rw [hi, upd_fst]
      rfl
    by_cases hj : k = e.1.2
    · rw [hj, upd_snd]
      rfl
    rw [upd_off _ _ hi hj, h k hi hj]
    rfl
  have h1 : pauli (0 : PString n 2) = 1 := Rqc.pauliStr_zero
  have h2 := pauli_eq_embedGate_mul (e := e) a
  rw [h0, h1, Matrix.mul_one] at h2
  exact h2

private theorem mem_inside_single {y : Fin n} {a : PString n 2} :
    a ∈ inside 2 {y} ↔ a y ≠ 0 ∧ ∀ k, k ≠ y → a k = 0 := by
  rw [mem_inside]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ k, k ≠ y → a k = 0 := fun k hk => h2 k fun h => hk (Finset.mem_singleton.1 h)
    refine ⟨fun h4 => h1 (funext fun k => ?_), h3⟩
    by_cases hk : k = y
    · rw [hk, h4]
      rfl
    · rw [h3 k hk]
      rfl
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (congrFun h y), fun k hk => h2 k fun h => hk (Finset.mem_singleton.2 h)⟩

private theorem mem_erase_zero {l : Fin 2 × Fin 2} : l ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0 ↔ l ≠ 0 :=
  ⟨fun h => Finset.ne_of_mem_erase h, fun h => Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩⟩

/-- The string with the label `l` at `y` and the identity elsewhere. -/
private def oneSite (y : Fin n) (l : Fin 2 × Fin 2) : PString n 2 := fun k => if k = y then l else 0

private theorem oneSite_self (y : Fin n) (l : Fin 2 × Fin 2) : oneSite y l y = l := ite_eq_left rfl

private theorem oneSite_ne {y k : Fin n} (h : k ≠ y) (l : Fin 2 × Fin 2) : oneSite y l k = 0 := ite_eq_right h

/-- The weight at a site as a sum over the labels at that site. -/
private theorem blochSq_eq_sum (y : Fin n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) (f : Fin 2 × Fin 2 → ℂ)
    (hf : ∀ a : PString n 2, (∀ k, k ≠ y → a k = 0) → pc O a = f (a y)) :
    blochSq y O = ∑ l ∈ (univ : Finset (Fin 2 × Fin 2)).erase 0, ‖f l‖ ^ 2 := by
  rw [blochSq]
  refine Finset.sum_nbij' (fun a => a y) (oneSite y) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_erase_zero.2 (mem_inside_single.1 ha).1
  · intro l hl
    refine mem_inside_single.2 ⟨?_, fun k hk => oneSite_ne hk l⟩
    rw [oneSite_self]
    exact mem_erase_zero.1 hl
  · intro a ha
    funext k
    by_cases hk : k = y
    · rw [hk]
      exact oneSite_self y (a y)
    · rw [(mem_inside_single.1 ha).2 k hk]
      exact oneSite_ne hk (a y)
  · intro l _
    exact oneSite_self y l
  · intro a ha
    rw [hf a (mem_inside_single.1 ha).2]

private theorem blochSq_fst (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    blochSq e.1.1 O = localWeight (edgeOp e O) := by
  refine blochSq_eq_sum e.1.1 O (fun l => fstCoef l (edgeOp e O)) fun a ha => ?_
  have h1 := pauli_eq_embedGate (e := e) (a := a) fun k hk _ => ha k hk
  have h2 : weyl 2 (a e.1.2) = 1 := by
    rw [ha e.1.2 (Ne.symm e.2)]
    exact weyl_zero'
  rw [h2] at h1
  exact pc_of_embedGate e O h1

private theorem blochSq_snd (e : Edge n) (O : Matrix (Reg n 2) (Reg n 2) ℂ) :
    blochSq e.1.2 O = localWeight (swapSites (edgeOp e O)) := by
  refine blochSq_eq_sum e.1.2 O (fun l => fstCoef l (swapSites (edgeOp e O))) fun a ha => ?_
  have h1 := pauli_eq_embedGate (e := e) (a := a) fun k _ hk => ha k hk
  have h2 : weyl 2 (a e.1.1) = 1 := by
    rw [ha e.1.1 e.2]
    exact weyl_zero'
  rw [h2] at h1
  have h3 : ((weyl 2 (a e.1.2) ⊗ₖ (1 : Mat₂))ᴴ * swapSites (edgeOp e O)).trace =
      (((1 : Mat₂) ⊗ₖ weyl 2 (a e.1.2))ᴴ * edgeOp e O).trace := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← swapSites_kronecker, ← swapSites_mul,
      trace_swapSites]
  change pc O a = (1 / 4 : ℂ) * ((weyl 2 (a e.1.2) ⊗ₖ (1 : Mat₂))ᴴ * swapSites (edgeOp e O)).trace
  rw [h3]
  exact pc_of_embedGate e O h1

/-- **One gate on the register**, for both sites of the gate. -/
theorem blochSq_gate_le {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 4) (e : Edge n) {O : Matrix (Reg n 2) (Reg n 2) ℂ}
    (hO : O.IsHermitian) :
    gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) ≤
        ∫ u : UG (Fin 2 × Fin 2), blochSq e.1.1 ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
          embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ^ K ∂haar (Fin 2 × Fin 2) ∧
      gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) ≤
        ∫ u : UG (Fin 2 × Fin 2), blochSq e.1.2 ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
          embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) ^ K ∂haar (Fin 2 × Fin 2) := by
  have h : gateFloor K * (blochSq e.1.1 O ^ K + blochSq e.1.2 O ^ K) ≤ gateMean K (edgeOp e O) := by
    rw [blochSq_fst, blochSq_snd]
    exact localWeight_gate_le hK hK' (isHermitian_edgeOp e hO)
  have h1 : ∀ u : UG (Fin 2 × Fin 2),
      blochSq e.1.1 ((embedGate e (u : Mat₄))ᴴ * O * embedGate e (u : Mat₄)) ^ K =
        localWeight ((u : Mat₄)ᴴ * edgeOp e O * (u : Mat₄)) ^ K := fun u => by rw [blochSq_fst, edgeOp_conj]
  have h2 : ∀ u : UG (Fin 2 × Fin 2),
      blochSq e.1.2 ((embedGate e (u : Mat₄))ᴴ * O * embedGate e (u : Mat₄)) ^ K =
        localWeight (swapSites ((u : Mat₄)ᴴ * edgeOp e O * (u : Mat₄))) ^ K := fun u => by
    rw [blochSq_snd, edgeOp_conj]
  constructor
  · refine h.trans_eq ?_
    unfold gateMean
    exact (integral_congr_ae (Filter.Eventually.of_forall h1)).symm
  · refine h.trans_eq ?_
    rw [← integral_swapSites_pow]
    exact (integral_congr_ae (Filter.Eventually.of_forall h2)).symm

/-- A gate does not change the weight at the other sites. -/
theorem blochSq_gate_of_ne (e : Edge n) {y : Fin n} (h1 : y ≠ e.1.1) (h2 : y ≠ e.1.2) (O : Matrix (Reg n 2) (Reg n 2) ℂ)
    (u : UG (Fin 2 × Fin 2)) :
    blochSq y ((embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ * O *
      embedGate e (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = blochSq y O := by
  rw [blochSq, blochSq]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := (mem_inside_single.1 ha).2
  have hz : a e.1.1 = 0 ∧ a e.1.2 = 0 := ⟨ha' _ h1.symm, ha' _ h2.symm⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Reg n 2) (Reg n 2) ℂ, E = embedGate e (u : Mat₄) := ⟨_, rfl⟩
  have hu : E * Eᴴ = 1 := by
    have h3 : (u : Mat₄) * (u : Mat₄)ᴴ = 1 := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2
    rw [hE, conjTranspose_embedGate, embedGate_mul, h3]
    exact StrongDesign.Mixed.embedGate_one
  have hc : E * (pauli a)ᴴ = (pauli a)ᴴ * E := by
    have h4 : pauli a * Eᴴ = Eᴴ * pauli a := by
      rw [hE, conjTranspose_embedGate]
      exact pauli_comm_embedGate hz _
    have h5 := congrArg Matrix.conjTranspose h4
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h5
    exact h5
  have ht : ((pauli a)ᴴ * (Eᴴ * O * E)).trace = ((pauli a)ᴴ * O).trace := by
    calc ((pauli a)ᴴ * (Eᴴ * O * E)).trace = ((pauli a)ᴴ * Eᴴ * O * E).trace := by simp only [Matrix.mul_assoc]
      _ = (E * ((pauli a)ᴴ * Eᴴ * O)).trace := Matrix.trace_mul_comm _ _
      _ = (E * (pauli a)ᴴ * (Eᴴ * O)).trace := by simp only [Matrix.mul_assoc]
      _ = ((pauli a)ᴴ * (E * Eᴴ) * O).trace := by
          rw [hc]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  rw [← hE, pc, pc, ht]

end StrongKDesign.SlowestGraphConstants

end
