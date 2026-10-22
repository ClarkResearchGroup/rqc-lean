import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Alternants, Vandermonde ratios and the spherical function (algebra only)

Labels are real vectors `α : Fin d → ℝ`; spectra are `y : Fin d → ℝ` with positive entries.

* `alternant y α = det [y_i^{α_j}]`, `vand α = det (vandermonde α)` (so `vand α = ±Δ(α)`; only ratios
  `vand α / vand β` occur, and those are convention-free),
* `staircase d = δ = (d−1, d−2, …, 0)`, `shift α n m = α + n e_m`,
* `alternantPsi α y = (vand δ / vand α) · (alternant y α / alternant y δ)`, the alternant form of the spherical
  function `ψ_α`, with Lean's `x / 0 = 0` convention at repeated labels or repeated spectra,
* `cm d m n = Δ(δ+ne_m)/Δ(δ)`, the node-shift coefficient.

Proved here, with no axioms beyond Mathlib's:
* `vand_shift_mul` : `Δ(α+ne_m) ∏_{j≠m}(α_m−α_j) = Δ(α) ∏_{j≠m}(α_m+n−α_j)`, the Lagrange form of
  `c_m(n) = Δ(δ+ne_m)/Δ(δ)` (`vand_shift_div`);
* `node_shift` : `p_n(y) a_α(y) = Σ_m a_{α+ne_m}(y)` with `p_n(y) = rpowSum y n`;
* `master_pointwise` : `p_n(y) · a_α(y)/a_δ(y) = Σ_m (Δ(α+ne_m)/Δ(δ)) ψ_{α+ne_m}(y)` for every
  positive `y` (the algebraic half of the master formula `Rqc.Spectral.master`);
* `alternantPsi_perm` : `ψ` is a symmetric function of the label;
* the node-shift coefficients `c_1(1) = d` (`c_zero_one`), `c_1(2)` at `δ+(2)` and the shifts of `δ+(1,1)`
  (`c_zero_two`, `vand_alpha1_shift*`).
-/

open Matrix BigOperators Finset

namespace Rqc.Spherical

variable {d : ℕ}

/-! ## Alternants, Vandermonde, staircase -/

/-- the alternant `a_α(y) = det [y_i^{α_j}]` (real exponents) -/
noncomputable def alternant (y α : Fin d → ℝ) : ℝ :=
  det (Matrix.of fun i j => y i ^ α j)

/-- `Δ(α)` up to a global sign: `det (vandermonde α) = ∏_{i<j} (α_j − α_i)` -/
noncomputable def vand (α : Fin d → ℝ) : ℝ := det (vandermonde α)

/-- the power sum `p_n(y) = Σ_i y_i^n` with a real exponent -/
noncomputable def rpowSum (y : Fin d → ℝ) (n : ℝ) : ℝ := ∑ i, y i ^ n

/-- `α + n e_m` -/
def shift (α : Fin d → ℝ) (n : ℝ) (m : Fin d) : Fin d → ℝ :=
  fun j => α j + if j = m then n else 0

/-- the staircase `δ = (d−1, d−2, …, 0)` -/
def staircase (d : ℕ) : Fin d → ℝ := fun i => (d : ℝ) - 1 - (i : ℝ)

/-- the spherical function `ψ_α(y) = (Δ(δ)/Δ(α)) · a_α(y)/a_δ(y)` -/
noncomputable def alternantPsi (α y : Fin d → ℝ) : ℝ :=
  vand (staircase d) / vand α * (alternant y α / alternant y (staircase d))

theorem staircase_injective : Function.Injective (staircase d) := by
  intro i j h
  simp only [staircase] at h
  have : (i : ℝ) = j := by linarith
  exact Fin.ext (by exact_mod_cast this)

theorem vand_staircase_ne_zero : vand (staircase d) ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr staircase_injective

/-- a label with a repeated entry has vanishing alternant (two equal columns) -/
theorem alternant_eq_zero_of_vand_eq_zero (y α : Fin d → ℝ) (h : vand α = 0) :
    alternant y α = 0 := by
  obtain ⟨i, j, hij, hne⟩ := det_vandermonde_eq_zero_iff.mp h
  exact det_zero_of_column_eq hne (fun k => by simp [hij])

/-! ## Node shift -/

theorem node_shift (y α : Fin d → ℝ) (n : ℝ) (hy : ∀ i, 0 < y i) :
    rpowSum y n * alternant y α = ∑ m, alternant y (shift α n m) := by
  set M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => y i ^ α j with hM
  set D : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => y i ^ n with hD
  have hcol : ∀ m, alternant y (shift α n m) = (M.adjugate * (D * M)) m m := by
    intro m
    have h1 : (Matrix.of fun i j => y i ^ shift α n m j) = M.updateCol m (fun i => (D * M) i m) := by
      ext i j
      simp only [hM, hD, shift, Matrix.of_apply, Matrix.updateCol_apply, diagonal_mul]
      by_cases hj : j = m
      · subst hj
        simp [Real.rpow_add (hy i), mul_comm]
      · simp [hj]
    unfold alternant
    rw [h1, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  calc rpowSum y n * alternant y α
      = (M * M.adjugate * D).trace := by
          rw [mul_adjugate, smul_mul_assoc, one_mul, trace_smul, trace_diagonal]
          simp [rpowSum, alternant, hM, smul_eq_mul, mul_comm]
    _ = (M.adjugate * (D * M)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ m, alternant y (shift α n m) := by
          simp only [Matrix.trace, Matrix.diag]
          exact Finset.sum_congr rfl fun m _ => (hcol m).symm

/-! ## The Lagrange form of `Δ(α + n e_m)/Δ(α)` -/

/-- `Δ(α+ne_m) · ∏_{j≠m}(α_m − α_j) = Δ(α) · ∏_{j≠m}(α_m + n − α_j)` (cleared of denominators). -/
theorem vand_shift_mul (α : Fin d → ℝ) (n : ℝ) (m : Fin d) :
    vand (shift α n m) * ∏ j ∈ univ.erase m, (α m - α j)
      = vand α * ∏ j ∈ univ.erase m, (α m + n - α j) := by
  unfold vand
  rw [det_vandermonde, det_vandermonde]
  rw [← Finset.mul_prod_erase univ (fun i => ∏ j ∈ Ioi i, (shift α n m j - shift α n m i)) (mem_univ m),
    ← Finset.mul_prod_erase univ (fun i => ∏ j ∈ Ioi i, (α j - α i)) (mem_univ m)]
  have hsplit : (univ.erase m) = Iio m ∪ Ioi m := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    constructor
    · intro h; exact lt_or_gt_of_ne h
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
  have hdisj : Disjoint (Iio m) (Ioi m) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact absurd ((mem_Iio.mp hj).trans (mem_Ioi.mp hj')) (lt_irrefl _)
  simp only [hsplit, Finset.prod_union hdisj]
  -- the four kinds of inner products
  have hI : ∀ i ∈ Iio m, ∏ j ∈ Ioi i, (shift α n m j - shift α n m i)
      = (α m + n - α i) * ∏ j ∈ (Ioi i).erase m, (α j - α i) := by
    intro i hi
    have hmi : m ∈ Ioi i := mem_Ioi.mpr (mem_Iio.mp hi)
    have him : i ≠ m := ne_of_lt (mem_Iio.mp hi)
    rw [← Finset.mul_prod_erase _ _ hmi]
    congr 1
    · simp [shift, him]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hjm : j ≠ m := (mem_erase.mp hj).1
      simp [shift, hjm, him]
  have hI' : ∀ i ∈ Iio m, ∏ j ∈ Ioi i, (α j - α i)
      = (α m - α i) * ∏ j ∈ (Ioi i).erase m, (α j - α i) := by
    intro i hi
    have hmi : m ∈ Ioi i := mem_Ioi.mpr (mem_Iio.mp hi)
    rw [← Finset.mul_prod_erase _ _ hmi]
  have hO : ∀ i ∈ Ioi m, ∏ j ∈ Ioi i, (shift α n m j - shift α n m i)
      = ∏ j ∈ Ioi i, (α j - α i) := by
    intro i hi
    have him : m < i := mem_Ioi.mp hi
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : i < j := mem_Ioi.mp hj
    have h1 : j ≠ m := ne_of_gt (him.trans hj')
    have h2 : i ≠ m := ne_of_gt him
    simp [shift, h1, h2]
  have hM : ∏ j ∈ Ioi m, (shift α n m j - shift α n m m) = ∏ j ∈ Ioi m, (α j - α m - n) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ m := ne_of_gt (mem_Ioi.mp hj)
    simp [shift, this]; ring
  rw [Finset.prod_congr rfl hI, Finset.prod_congr rfl hO, hM, Finset.prod_congr rfl hI']
  simp only [Finset.prod_mul_distrib]
  have key : (∏ j ∈ Ioi m, (α j - α m - n)) * ∏ j ∈ Ioi m, (α m - α j)
      = (∏ j ∈ Ioi m, (α j - α m)) * ∏ j ∈ Ioi m, (α m + n - α j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  linear_combination
    ((∏ i ∈ Iio m, (α m + n - α i)) * (∏ i ∈ Iio m, (α m - α i))
      * (∏ i ∈ Iio m, ∏ j ∈ (Ioi i).erase m, (α j - α i))
      * (∏ i ∈ Ioi m, ∏ j ∈ Ioi i, (α j - α i))) * key

/-- `c_m(n) = Δ(α+ne_m)/Δ(α) = ∏_{j≠m} (α_m + n − α_j)/(α_m − α_j)` for injective `α`. -/
theorem vand_shift_div (α : Fin d → ℝ) (hα : Function.Injective α) (n : ℝ) (m : Fin d) :
    vand (shift α n m) / vand α = ∏ j ∈ univ.erase m, (α m + n - α j) / (α m - α j) := by
  have hv : vand α ≠ 0 := det_vandermonde_ne_zero_iff.mpr hα
  have hp : ∏ j ∈ univ.erase m, (α m - α j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have : j ≠ m := (mem_erase.mp hj).1
    exact sub_ne_zero.mpr fun h => this (hα h).symm
  rw [Finset.prod_div_distrib, div_eq_div_iff hv hp]
  exact (vand_shift_mul α n m).trans (mul_comm _ _)

/-- a label with two equal entries, produced by a shift: `Δ(α + n e_m) = 0` when `α_m + n = α_j`,
`j ≠ m` -/
theorem vand_shift_eq_zero (α : Fin d → ℝ) (n : ℝ) (m j : Fin d) (hj : j ≠ m) (h : α m + n = α j) :
    vand (shift α n m) = 0 := by
  apply det_vandermonde_eq_zero_iff.mpr
  refine ⟨m, j, ?_, Ne.symm hj⟩
  simp [shift, hj, h]

/-! ## Symmetry of `ψ` in the label -/

theorem alternant_perm (y α : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    alternant y (α ∘ σ) = (Equiv.Perm.sign σ : ℤ) * alternant y α := by
  unfold alternant
  have : (Matrix.of fun i j => y i ^ (α ∘ σ) j) = (Matrix.of fun i j => y i ^ α j).submatrix id σ := by
    ext i j; simp
  rw [this, det_permute']

theorem vand_perm (α : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    vand (α ∘ σ) = (Equiv.Perm.sign σ : ℤ) * vand α := by
  unfold vand
  have : vandermonde (α ∘ σ) = (vandermonde α).submatrix σ id := by
    ext i j; simp [vandermonde]
  rw [this, det_permute]

/-- `ψ_{α∘σ} = ψ_α` -/
theorem alternantPsi_perm (α y : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) : alternantPsi (α ∘ σ) y = alternantPsi α y := by
  unfold alternantPsi
  rw [alternant_perm, vand_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, div_neg, neg_div]

/-! ## The pointwise master identity -/

/-- `p_n(y) · a_α(y)/a_δ(y) = Σ_m (Δ(α+ne_m)/Δ(δ)) ψ_{α+ne_m}(y)` for every positive `y`; with the
`x/0 = 0` convention both sides vanish when `y` has a repeated entry, and a shifted label with a
repeated entry contributes `0` on both sides. -/
theorem master_pointwise (y α : Fin d → ℝ) (n : ℝ) (hy : ∀ i, 0 < y i) :
    rpowSum y n * (alternant y α / alternant y (staircase d))
      = ∑ m, (vand (shift α n m) / vand (staircase d)) * alternantPsi (shift α n m) y := by
  have hvδ := vand_staircase_ne_zero (d := d)
  have hterm : ∀ m, (vand (shift α n m) / vand (staircase d)) * alternantPsi (shift α n m) y
      = alternant y (shift α n m) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (shift α n m) = 0
    · rw [hv, alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp
    · unfold alternantPsi
      field_simp
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← node_shift y α n hy, mul_assoc]

/-! ## `E Z_t = (tr A / d)^t` -/

theorem prod_erase_zero {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∏ j ∈ univ.erase (0 : Fin (k + 1)), f j = ∏ j : Fin k, f j.succ := by
  rw [Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
  rfl

theorem prod_telescope (k : ℕ) :
    ∏ j ∈ Finset.range k, (((j : ℝ) + 2) / ((j : ℝ) + 1)) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- `c_1(1) = Δ(δ+e_1)/Δ(δ) = d` -/
theorem c_zero_one {k : ℕ} :
    vand (shift (staircase (k + 1)) 1 0) / vand (staircase (k + 1)) = (k : ℝ) + 1 := by
  rw [vand_shift_div _ staircase_injective, prod_erase_zero]
  have : ∀ j : Fin k, (staircase (k + 1) 0 + 1 - staircase (k + 1) j.succ)
      / (staircase (k + 1) 0 - staircase (k + 1) j.succ) = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    intro j
    simp only [staircase, Fin.val_succ, Fin.val_zero]
    push_cast
    congr 1 <;> ring
  simp_rw [this]
  rw [Fin.prod_univ_eq_prod_range (fun j => ((j : ℝ) + 2) / ((j : ℝ) + 1)) k]
  exact prod_telescope k

/-- for `m ≥ 1`, `δ + e_m` has a repeated entry (`δ_m + 1 = δ_{m−1}`) -/
theorem vand_shift_staircase_one_succ {k : ℕ} (m : Fin k) :
    vand (shift (staircase (k + 1)) 1 m.succ) = 0 := by
  apply vand_shift_eq_zero _ _ _ m.castSucc
  · intro h
    have := congrArg Fin.val h
    simp at this
  · simp only [staircase, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring

/-! ## The degree-2 labels `δ+(2)` and `δ+(1,1)`

With `S = tr A`, `Q = tr A²`, the spherical functions of the two partitions of `2` are
`ψ_{δ+(2)}(A) = (S²+Q)/(d(d+1))` and `ψ_{δ+(1,1)}(A) = (S²−Q)/(d(d−1))`, with Lagrange coefficients
`c_1(2) = d(d+1)/2` and `Δ(δ+e_1+e_2)/Δ(δ+e_1) = (d−1)/2`.  The lemmas below compute these
coefficients and the vanishing of `Δ` at the repeated labels `δ + 2e_m` and `δ + e_1 + e_m` for `m ≥ 2`. -/

section Degree2Labels
variable {k : ℕ}

/-- `α₁ = δ + e_1 = (d, d−2, …, 0)`, `d = k+2` -/
noncomputable abbrev alpha1 (k : ℕ) : Fin (k + 2) → ℝ := shift (staircase (k + 2)) 1 0

theorem alpha1_zero : alpha1 k 0 = (k : ℝ) + 2 := by
  simp [alpha1, shift, staircase]; try ring

theorem alpha1_one : alpha1 k 1 = (k : ℝ) := by
  simp [alpha1, shift, staircase]; ring

theorem alpha1_succ_succ (j : Fin k) : alpha1 k j.succ.succ = (k : ℝ) - 1 - (j : ℝ) := by
  simp [alpha1, shift, staircase, Fin.val_succ]; ring

theorem staircase_succ_succ (j : Fin k) : staircase (k + 2) j.succ.succ = (k : ℝ) - 1 - (j : ℝ) := by
  simp [staircase, Fin.val_succ]; ring

theorem prod_erase_eq_prod_ite (g : Fin (k + 2) → ℝ) (m : Fin (k + 2)) :
    ∏ j ∈ univ.erase m, g j = ∏ j, (if j = m then 1 else g j) := by
  rw [← Finset.mul_prod_erase univ (fun j => if j = m then 1 else g j) (mem_univ m), ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

theorem prod_telescope2 (k : ℕ) :
    ∏ j ∈ Finset.range k, (((j : ℝ) + 3) / ((j : ℝ) + 1)) = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- `Δ(δ+2e_1)/Δ(δ) = d(d+1)/2 = s_{(2)}(1^d)` -/
theorem c_zero_two :
    vand (shift (staircase (k + 2)) 2 0) / vand (staircase (k + 2))
      = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2 := by
  rw [vand_shift_div _ staircase_injective, prod_erase_zero]
  have : ∀ j : Fin (k + 1), (staircase (k + 2) 0 + 2 - staircase (k + 2) j.succ)
      / (staircase (k + 2) 0 - staircase (k + 2) j.succ) = ((j : ℝ) + 3) / ((j : ℝ) + 1) := by
    intro j
    simp only [staircase, Fin.val_succ, Fin.val_zero]
    push_cast
    congr 1 <;> ring
  simp_rw [this]
  rw [Fin.prod_univ_eq_prod_range (fun j => ((j : ℝ) + 3) / ((j : ℝ) + 1)) (k + 1), prod_telescope2]
  push_cast
  ring

theorem prod_succ_pos : 0 < ∏ j : Fin k, ((j : ℝ) + 1) :=
  Finset.prod_pos fun j _ => by positivity

theorem prod_succ_two : ∏ j : Fin k, ((j : ℝ) + 2) = ((k : ℝ) + 1) * ∏ j : Fin k, ((j : ℝ) + 1) := by
  have h := prod_telescope k
  rw [← Fin.prod_univ_eq_prod_range (fun j => ((j : ℝ) + 2) / ((j : ℝ) + 1)) k,
    Finset.prod_div_distrib, div_eq_iff prod_succ_pos.ne'] at h
  exact h

/-- `Δ(δ+e_1+e_2) = Δ(δ+e_1) · (d−1)/2` -/
theorem vand_alpha1_shift :
    vand (shift (alpha1 k) 1 1) = vand (alpha1 k) * (((k : ℝ) + 1) / 2) := by
  have h := vand_shift_mul (alpha1 k) 1 1
  have hden : ∏ j ∈ univ.erase (1 : Fin (k + 2)), (alpha1 k 1 - alpha1 k j)
      = (-2) * ∏ j : Fin k, ((j : ℝ) + 1) := by
    rw [prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e0 : (if (0 : Fin (k + 2)) = 1 then (1 : ℝ) else alpha1 k 1 - alpha1 k 0) = -2 := by
      rw [ite_eq_right (by simp), alpha1_one, alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else alpha1 k 1 - alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [ite_eq_left (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ) else alpha1 k 1 - alpha1 k j.succ.succ)
        = (j : ℝ) + 1 := by
      intro j
      rw [ite_eq_right (Fin.succ_succ_ne_one j), alpha1_one, alpha1_succ_succ]; ring
    rw [e0, e1, one_mul]
    simp_rw [e2]
  have hnum : ∏ j ∈ univ.erase (1 : Fin (k + 2)), (alpha1 k 1 + 1 - alpha1 k j)
      = (-1) * ∏ j : Fin k, ((j : ℝ) + 2) := by
    rw [prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e0 : (if (0 : Fin (k + 2)) = 1 then (1 : ℝ) else alpha1 k 1 + 1 - alpha1 k 0) = -1 := by
      rw [ite_eq_right (by simp), alpha1_one, alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else alpha1 k 1 + 1 - alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [ite_eq_left (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ) else alpha1 k 1 + 1 - alpha1 k j.succ.succ)
        = (j : ℝ) + 2 := by
      intro j
      rw [ite_eq_right (Fin.succ_succ_ne_one j), alpha1_one, alpha1_succ_succ]; ring
    rw [e0, e1, one_mul]
    simp_rw [e2]
  rw [hden, hnum, prod_succ_two] at h
  have hp := prod_succ_pos (k := k)
  have : (vand (shift (alpha1 k) 1 1) - vand (alpha1 k) * (((k : ℝ) + 1) / 2)) * ((-2) * ∏ j : Fin k, ((j : ℝ) + 1)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · exfalso; have : (-2 : ℝ) * ∏ j : Fin k, ((j : ℝ) + 1) < 0 := by linarith
    linarith

/-- `δ + 2e_2 = (δ + e_1 + e_2) ∘ swap 1 2` -/
theorem shift_two_one_eq :
    shift (staircase (k + 2)) 2 1 = shift (alpha1 k) 1 1 ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
  funext j
  by_cases h0 : j = 0
  · subst h0; simp [shift, staircase, Equiv.swap_apply_left]; try ring
  by_cases h1 : j = 1
  · subst h1; simp [shift, staircase, Equiv.swap_apply_right]; try ring
  · simp [shift, Equiv.swap_apply_of_ne_of_ne h0 h1, h0, h1]

/-- `m ≥ 2`: `δ + 2e_m` is repeated (`δ_m + 2 = δ_{m−2}`) -/
theorem vand_shift_staircase_two_ss (j : Fin k) :
    vand (shift (staircase (k + 2)) 2 j.succ.succ) = 0 := by
  apply vand_shift_eq_zero _ _ _ j.castSucc.castSucc
  · intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  · rw [staircase_succ_succ]; simp [staircase]; ring

/-- `m ≥ 2`: `δ + e_1 + e_m` is repeated (`δ_m + 1 = δ_{m−1}`) -/
theorem vand_alpha1_shift_ss (j : Fin k) :
    vand (shift (alpha1 k) 1 j.succ.succ) = 0 := by
  apply vand_shift_eq_zero _ _ _ j.succ.castSucc
  · intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  · rw [alpha1_succ_succ]
    have : j.succ.castSucc ≠ (0 : Fin (k + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [alpha1, shift, staircase, Fin.val_succ]; ring

/-! ## Pieri steps -/

/-- First Pieri step: `(Σ yᵢ) · a_δ(y) = a_{δ+e₁}(y)` for `d = k + 1` (the labels `δ + e_m`, `m ≥ 2`, have a
repeated entry). -/
theorem sum_mul_alternant_staircase {k : ℕ} (y : Fin (k + 1) → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i) * alternant y (staircase (k + 1)) = alternant y (shift (staircase (k + 1)) 1 0) := by
  have h := node_shift y (staircase (k + 1)) 1 hy
  rw [Fin.sum_univ_succ] at h
  have hz : ∀ m : Fin k, alternant y (shift (staircase (k + 1)) 1 m.succ) = 0 := fun m =>
    alternant_eq_zero_of_vand_eq_zero _ _ (vand_shift_staircase_one_succ m)
  simp only [hz, Finset.sum_const_zero, add_zero] at h
  have hpow : rpowSum y 1 = ∑ i, y i := by simp [rpowSum, Real.rpow_one]
  rw [hpow] at h
  exact h

/-- Second Pieri step, `d = k + 2`: `(Σ yᵢ)² · a_δ(y) = a_{δ+(2)}(y) + a_{δ+(1,1)}(y)`, with
`δ+(2) = shift δ 2 0` and `δ+(1,1) = shift (alpha1 k) 1 1`. -/
theorem sum_sq_mul_alternant_staircase {k : ℕ} (y : Fin (k + 2) → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i) ^ 2 * alternant y (staircase (k + 2))
      = alternant y (shift (staircase (k + 2)) 2 0) + alternant y (shift (alpha1 k) 1 1) := by
  have hns1 : alternant y (alpha1 k) = (∑ i, y i) * alternant y (staircase (k + 2)) :=
    (sum_mul_alternant_staircase y hy).symm
  have hlab : shift (alpha1 k) 1 0 = shift (staircase (k + 2)) 2 0 := by
    funext j; simp [alpha1, shift]; split_ifs <;> ring
  have h := node_shift y (alpha1 k) 1 hy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simp only [Fin.succ_zero_eq_one] at h
  have hz' : ∀ j : Fin k, alternant y (shift (alpha1 k) 1 j.succ.succ) = 0 :=
    fun j => alternant_eq_zero_of_vand_eq_zero _ _ (vand_alpha1_shift_ss j)
  have hpow1 : rpowSum y 1 = ∑ i, y i := by simp [rpowSum]
  simp only [hz', Finset.sum_const_zero, add_zero, hpow1, hns1, hlab] at h
  rw [← h]; ring

end Degree2Labels

/-! ## The node-shift coefficients `c_m(n)` -/

/-- `c_m(n) = Δ(δ+ne_m)/Δ(δ)` -/
noncomputable def cm (d : ℕ) (m : Fin d) (n : ℝ) : ℝ :=
  vand (shift (staircase d) n m) / vand (staircase d)

end Rqc.Spherical
