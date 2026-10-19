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
# Alternants, Vandermonde ratios and the spherical transform (algebra only)

Labels are real vectors `α : Fin d → ℝ`; spectra are `y : Fin d → ℝ` with positive entries.

* `alternant y α = det [y_i^{α_j}]`, `vand α = det (vandermonde α)` (so `vand α = ±Δ(α)`; only ratios
  `vand α / vand β` occur, and those are convention-free),
* `staircase d = δ = (d−1, d−2, …, 0)`, `shift α n m = α + n e_m`,
* `psi α y = (vand δ / vand α) · (alternant y α / alternant y δ)`, the alternant form of `ψ_α`
  of (eq:psidef), with Lean's `x / 0 = 0` convention at repeated labels or repeated spectra.

Proved here, with no axioms beyond Mathlib's:
* `vand_shift_mul` : `Δ(α+ne_m) ∏_{j≠m}(α_m−α_j) = Δ(α) ∏_{j≠m}(α_m+n−α_j)` — the Lagrange form
  (eq:lagrange) of `c_m(n) = Δ(δ+ne_m)/Δ(δ)`;
* `node_shift` : `p_n(y) a_α(y) = Σ_m a_{α+ne_m}(y)` (Lemma shift);
* `master_pointwise` : `p_n(y) · a_α(y)/a_δ(y) = Σ_m (Δ(α+ne_m)/Δ(δ)) ψ_{α+ne_m}(y)` for every
  positive `y` (the algebraic half of Theorem master);
* `psi_perm` : `ψ` is a symmetric function of the label;
* the node-shift coefficients `c_1(1) = d` (`c_zero_one`), `c_m(2)` at `δ+(2)`, `δ+(1,1)`
  (`c_zero_two`, `vand_alpha1_shift*`), and the confluent helpers `cm`, `cOne`, `Rfac`
  (`cm_zero_eq`, `cm_succ`, `cm_succ_hasDerivAt`, `cOne_hasDerivAt`, `Rfac_one'`).
-/

open Matrix BigOperators Finset

namespace Spherical

variable {d : ℕ}

/-! ## Alternants, Vandermonde, staircase -/

/-- the alternant `a_α(y) = det [y_i^{α_j}]` (real exponents) -/
noncomputable def alternant (y α : Fin d → ℝ) : ℝ :=
  det (Matrix.of fun i j => y i ^ α j)

/-- `Δ(α)` up to a global sign: `det (vandermonde α) = ∏_{i<j} (α_j − α_i)` -/
noncomputable def vand (α : Fin d → ℝ) : ℝ := det (vandermonde α)

/-- the power sum `p_n(y) = Σ_i y_i^n` -/
noncomputable def powerSum (y : Fin d → ℝ) (n : ℝ) : ℝ := ∑ i, y i ^ n

/-- `α + n e_m` -/
def shift (α : Fin d → ℝ) (n : ℝ) (m : Fin d) : Fin d → ℝ :=
  fun j => α j + if j = m then n else 0

/-- the staircase `δ = (d−1, d−2, …, 0)` -/
def staircase (d : ℕ) : Fin d → ℝ := fun i => (d : ℝ) - 1 - (i : ℝ)

/-- the spherical function `ψ_α(y) = (Δ(δ)/Δ(α)) · a_α(y)/a_δ(y)` -/
noncomputable def psi (α y : Fin d → ℝ) : ℝ :=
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

/-! ## Node shift (Lemma shift) -/

theorem node_shift (y α : Fin d → ℝ) (n : ℝ) (hy : ∀ i, 0 < y i) :
    powerSum y n * alternant y α = ∑ m, alternant y (shift α n m) := by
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
  calc powerSum y n * alternant y α
      = (M * M.adjugate * D).trace := by
          rw [mul_adjugate, smul_mul_assoc, one_mul, trace_smul, trace_diagonal]
          simp [powerSum, alternant, hM, smul_eq_mul, mul_comm]
    _ = (M.adjugate * (D * M)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ m, alternant y (shift α n m) := by
          simp only [Matrix.trace, Matrix.diag]
          exact Finset.sum_congr rfl fun m _ => (hcol m).symm

/-! ## The Lagrange form of `Δ(α + n e_m)/Δ(α)` -/

/-- `Δ(α+ne_m) · ∏_{j≠m}(α_m − α_j) = Δ(α) · ∏_{j≠m}(α_m + n − α_j)` (eq:lagrange, cleared of
denominators). -/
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
theorem psi_perm (α y : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) : psi (α ∘ σ) y = psi α y := by
  unfold psi
  rw [alternant_perm, vand_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, div_neg, neg_div]

/-! ## The pointwise master identity -/

/-- `p_n(y) · a_α(y)/a_δ(y) = Σ_m (Δ(α+ne_m)/Δ(δ)) ψ_{α+ne_m}(y)` for every positive `y`; with the
`x/0 = 0` convention both sides vanish when `y` has a repeated entry, and a shifted label with a
repeated entry contributes `0` on both sides. -/
theorem master_pointwise (y α : Fin d → ℝ) (n : ℝ) (hy : ∀ i, 0 < y i) :
    powerSum y n * (alternant y α / alternant y (staircase d))
      = ∑ m, (vand (shift α n m) / vand (staircase d)) * psi (shift α n m) y := by
  have hvδ := vand_staircase_ne_zero (d := d)
  have hterm : ∀ m, (vand (shift α n m) / vand (staircase d)) * psi (shift α n m) y
      = alternant y (shift α n m) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (shift α n m) = 0
    · rw [hv, alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp
    · unfold psi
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
  · simp only [staircase, Fin.val_succ, Fin.coe_castSucc]
    push_cast
    ring

/-! ## `E Z_t²` through the labels `δ+(2)` and `δ+(1,1)` (Corollary VarZ, spherical route)

With `S = tr A`, `Q = tr A²`: `E (tr X_t)² = (d(d+1)/2) ζ₊^t + (d(d−1)/2) ζ₋^t`,
`ζ₊ = (S²+Q)/(d(d+1)) = ψ_{δ+(2)}(A)`, `ζ₋ = (S²−Q)/(d(d−1)) = ψ_{δ+(1,1)}(A)`.
This is the same closed form as `HaarTwirl.var_Z` (obtained there from degree-2 twirling), now from
the master formula; the two derivations share nothing but the process. -/

section VarZ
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
  rw [← Finset.mul_prod_erase univ (fun j => if j = m then 1 else g j) (mem_univ m), if_pos rfl, one_mul]
  exact Finset.prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm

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
      rw [if_neg (by simp), alpha1_one, alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else alpha1 k 1 - alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [if_pos (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ) else alpha1 k 1 - alpha1 k j.succ.succ)
        = (j : ℝ) + 1 := by
      intro j
      rw [if_neg (Fin.succ_succ_ne_one j), alpha1_one, alpha1_succ_succ]; ring
    rw [e0, e1, one_mul]
    simp_rw [e2]
  have hnum : ∏ j ∈ univ.erase (1 : Fin (k + 2)), (alpha1 k 1 + 1 - alpha1 k j)
      = (-1) * ∏ j : Fin k, ((j : ℝ) + 2) := by
    rw [prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e0 : (if (0 : Fin (k + 2)) = 1 then (1 : ℝ) else alpha1 k 1 + 1 - alpha1 k 0) = -1 := by
      rw [if_neg (by simp), alpha1_one, alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else alpha1 k 1 + 1 - alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [if_pos (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ) else alpha1 k 1 + 1 - alpha1 k j.succ.succ)
        = (j : ℝ) + 2 := by
      intro j
      rw [if_neg (Fin.succ_succ_ne_one j), alpha1_one, alpha1_succ_succ]; ring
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
  · intro h; have := congrArg Fin.val h; simp only [Fin.coe_castSucc, Fin.val_succ] at this; omega
  · rw [staircase_succ_succ]; simp [staircase]; ring

/-- `m ≥ 2`: `δ + e_1 + e_m` is repeated (`δ_m + 1 = δ_{m−1}`) -/
theorem vand_alpha1_shift_ss (j : Fin k) :
    vand (shift (alpha1 k) 1 j.succ.succ) = 0 := by
  apply vand_shift_eq_zero _ _ _ j.succ.castSucc
  · intro h; have := congrArg Fin.val h; simp only [Fin.coe_castSucc, Fin.val_succ] at this; omega
  · rw [alpha1_succ_succ]
    have : j.succ.castSucc ≠ (0 : Fin (k + 2)) := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [alpha1, shift, staircase, this, Fin.val_succ]; ring

end VarZ



/-- the factor `(l − i)/(l − i − 1)` on ℕ indices -/
noncomputable def rfac (i l : ℕ) : ℝ := ((l : ℝ) - i) / ((l : ℝ) - i - 1)

lemma prod_succ_div_succ_succ (n : ℕ) :
    ∏ l ∈ range n, ((l : ℝ) + 1) / ((l : ℝ) + 2) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    push_cast
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring

lemma prod_succ_succ_div_succ (n : ℕ) :
    ∏ p ∈ range n, ((p : ℝ) + 2) / ((p : ℝ) + 1) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    push_cast
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff h]
    ring

/-- `∏_{l<i} (l−i)/(l−i−1) = 1/(i+1)` -/
lemma prod_rfac_range (i : ℕ) :
    ∏ l ∈ range i, rfac i l = 1 / ((i : ℝ) + 1) := by
  rw [← prod_range_reflect (rfac i) i, ← prod_succ_div_succ_succ i]
  refine prod_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hc : ((i - 1 - l : ℕ) : ℝ) = (i : ℝ) - 1 - l := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold rfac
  rw [hc]
  have h1 : (i : ℝ) - 1 - l - i = -((l : ℝ) + 1) := by ring
  have h2 : (i : ℝ) - 1 - l - i - 1 = -((l : ℝ) + 2) := by ring
  rw [h2, h1, neg_div_neg_eq]

/-- `∏_{l ∈ [i+2, k]} (l−i)/(l−i−1) = k − i` -/
lemma prod_rfac_Ico (k i : ℕ) (hi : i < k) :
    ∏ l ∈ Ico (i + 2) (k + 1), rfac i l = (k : ℝ) - i := by
  rw [prod_Ico_eq_prod_range]
  have : ∏ p ∈ range (k + 1 - (i + 2)), rfac i (i + 2 + p)
      = ∏ p ∈ range (k + 1 - (i + 2)), ((p : ℝ) + 2) / ((p : ℝ) + 1) := by
    refine prod_congr rfl fun p _ => ?_
    unfold rfac
    push_cast
    congr 1 <;> ring
  rw [this, prod_succ_succ_div_succ, Nat.cast_sub (by omega)]
  push_cast
  ring

lemma image_val_erase (k : ℕ) (i : Fin k) :
    ((univ.erase i.succ).erase i.castSucc).image (Fin.val : Fin (k + 1) → ℕ)
      = range i ∪ Ico (i + 2) (k + 1) := by
  have hi := i.isLt
  ext l
  simp only [mem_image, mem_erase, mem_univ, and_true, mem_union, mem_range, mem_Ico, ne_eq,
    Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    have := j.isLt
    omega
  · intro h
    refine ⟨⟨l, by omega⟩, ⟨?_, ?_⟩, rfl⟩ <;> simp <;> omega

/-- **Target.** For `k : ℕ`, `i : Fin k`, with `δ = staircase (k+1)` and `m = i.succ` (so the node `m−1 = i.castSucc`):
`∏_{j ∉ {i.castSucc, i.succ}} (δ_m + 1 − δ_j)/(δ_m − δ_j) = (k − i)/(i + 1)`. -/
theorem Rfac_one (k : ℕ) (i : Fin k) :
    ∏ j ∈ (univ.erase i.succ).erase i.castSucc,
      (staircase (k + 1) i.succ + 1 - staircase (k + 1) j) / (staircase (k + 1) i.succ - staircase (k + 1) j)
    = ((k : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) := by
  have hi := i.isLt
  have h1 : ∏ j ∈ (univ.erase i.succ).erase i.castSucc,
      (staircase (k + 1) i.succ + 1 - staircase (k + 1) j) / (staircase (k + 1) i.succ - staircase (k + 1) j)
      = ∏ j ∈ (univ.erase i.succ).erase i.castSucc, rfac i (j : ℕ) := by
    refine prod_congr rfl fun j _ => ?_
    simp only [staircase, rfac, Fin.val_succ]
    push_cast
    congr 1 <;> ring
  have h2 : ∏ j ∈ (univ.erase i.succ).erase i.castSucc, rfac i (j : ℕ)
      = ∏ l ∈ ((univ.erase i.succ).erase i.castSucc).image (Fin.val : Fin (k + 1) → ℕ),
          rfac i l := by
    rw [prod_image]
    intro x _ y _ h
    exact Fin.val_injective h
  have hdisj : Disjoint (range (i : ℕ)) (Ico ((i : ℕ) + 2) (k + 1)) := by
    rw [disjoint_left]
    intro l hl hl'
    rw [mem_range] at hl
    rw [mem_Ico] at hl'
    omega
  rw [h1, h2, image_val_erase, prod_union hdisj, prod_rfac_range, prod_rfac_Ico k i hi]
  ring



/-- `c_1(n) = ∏_{j<k} (n + j + 1)/(j + 1)` is the Lagrange coefficient `Δ(δ + n e_1)/Δ(δ)` of the paper, `d = k+1`. -/
noncomputable def cOne (k : ℕ) (n : ℝ) : ℝ := ∏ j : Fin k, ((n + ((j : ℝ) + 1)) / ((j : ℝ) + 1))

/-- The telescoping product `∏_{j<k} (j+2)/(j+1) = k+1`, over `Finset.range`. -/
lemma prod_range_ratio (k : ℕ) :
    ∏ j ∈ range k, ((1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- `c_1(1) = d` -/
theorem cOne_one (k : ℕ) : cOne k 1 = (k : ℝ) + 1 := by
  unfold cOne
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ((1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1)))]
  exact prod_range_ratio k

/-- Each factor of `c_1` has derivative `1/(j+1)`. -/
lemma cOne_factor_hasDerivAt (k : ℕ) (j : Fin k) :
    HasDerivAt (fun n : ℝ => (n + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) 1 :=
  ((hasDerivAt_id' (1 : ℝ)).add_const ((j : ℝ) + 1)).div_const ((j : ℝ) + 1)

/-- The product over all indices except `j`, evaluated at `n = 1`. -/
lemma cOne_prod_erase (k : ℕ) (j : Fin k) :
    ∏ i ∈ (univ : Finset (Fin k)).erase j, ((1 + ((i : ℝ) + 1)) / ((i : ℝ) + 1))
      = ((k : ℝ) + 1) * ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
  have hprod : ((1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) *
      ∏ i ∈ (univ : Finset (Fin k)).erase j, ((1 + ((i : ℝ) + 1)) / ((i : ℝ) + 1))
        = (k : ℝ) + 1 := by
    have h1 := Finset.mul_prod_erase (univ : Finset (Fin k))
      (fun i : Fin k => ((1 + ((i : ℝ) + 1)) / ((i : ℝ) + 1))) (mem_univ j)
    have h2 : cOne k 1 = ∏ i : Fin k, ((1 + ((i : ℝ) + 1)) / ((i : ℝ) + 1)) := rfl
    rw [← cOne_one k, h2]
    exact h1
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
  rw [← hprod]
  field_simp
  ring

/-- **Target.** `c_1'(1) = d (H_d − 1)`, written as `(k+1) Σ_{j<k} 1/(j+2)`. -/
theorem cOne_hasDerivAt (k : ℕ) :
    HasDerivAt (cOne k) (((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) 1 := by
  have hf : ∀ j ∈ (univ : Finset (Fin k)),
      HasDerivAt (fun n : ℝ => (n + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) 1 :=
    fun j _ => cOne_factor_hasDerivAt k j
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, cOne_prod_erase k j]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
  field_simp



/-! ## The node-shift coefficients `c_m(n)` near the confluent label `n = 1` -/

section ED
variable {k : ℕ}

/-- `c_m(n) = Δ(δ+ne_m)/Δ(δ)` -/
noncomputable def cm (d : ℕ) (m : Fin d) (n : ℝ) : ℝ :=
  vand (shift (staircase d) n m) / vand (staircase d)

theorem cm_zero_eq (n : ℝ) : cm (k + 1) 0 n = cOne k n := by
  unfold cm cOne
  rw [vand_shift_div _ staircase_injective, prod_erase_zero]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [staircase, Fin.val_succ, Fin.val_zero]
  push_cast
  congr 1 <;> ring

/-- `R_i(n) = ∏_{j ∉ {i, i+1}} (δ_{i+1} + n − δ_j)/(δ_{i+1} − δ_j)`, so that `c_{i+1}(n) = (1 − n) R_i(n)` -/
noncomputable def Rfac (k : ℕ) (i : Fin k) (n : ℝ) : ℝ :=
  ∏ j ∈ (univ.erase i.succ).erase i.castSucc,
    (staircase (k + 1) i.succ + n - staircase (k + 1) j) / (staircase (k + 1) i.succ - staircase (k + 1) j)

theorem cm_succ (i : Fin k) (n : ℝ) : cm (k + 1) i.succ n = (1 - n) * Rfac k i n := by
  unfold cm Rfac
  rw [vand_shift_div _ staircase_injective]
  have hmem : i.castSucc ∈ (univ : Finset (Fin (k + 1))).erase i.succ := by
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    intro h; have := congrArg Fin.val h
    simp only [Fin.coe_castSucc, Fin.val_succ] at this; omega
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1
  simp only [staircase, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  rw [div_eq_iff (by intro h; ring_nf at h; norm_num at h)]
  ring

theorem Rfac_hasDerivAt (i : Fin k) : ∃ R', HasDerivAt (Rfac k i) R' 1 := by
  have hf : ∀ j ∈ (univ.erase i.succ).erase i.castSucc,
      HasDerivAt (fun n : ℝ => (staircase (k + 1) i.succ + n - staircase (k + 1) j)
          / (staircase (k + 1) i.succ - staircase (k + 1) j))
        (1 / (staircase (k + 1) i.succ - staircase (k + 1) j)) 1 :=
    fun j _ => (((hasDerivAt_id' (1 : ℝ)).const_add _).sub_const _).div_const _
  exact ⟨_, HasDerivAt.fun_finsetProd hf⟩

theorem Rfac_one' (i : Fin k) : Rfac k i 1 = ((k : ℝ) - i) / ((i : ℝ) + 1) := Rfac_one k i

theorem Rfac_one_ne (i : Fin k) : Rfac k i 1 ≠ 0 := by
  rw [Rfac_one']
  have : (i : ℝ) < k := by exact_mod_cast i.isLt
  exact div_ne_zero (by linarith) (by positivity)

/-- `c_{i+1}'(1) = −R_i(1) = −(d − m)/m` in 0-indexed form, `m = i + 1` -/
theorem cm_succ_hasDerivAt (i : Fin k) : HasDerivAt (cm (k + 1) i.succ) (-(Rfac k i 1)) 1 := by
  obtain ⟨R', hR⟩ := Rfac_hasDerivAt i
  have h1 : HasDerivAt (fun n : ℝ => 1 - n) (-1) 1 := (hasDerivAt_id' (1 : ℝ)).const_sub 1
  have hfun : cm (k + 1) i.succ = fun n => (1 - n) * Rfac k i n := funext (cm_succ i)
  rw [hfun]
  convert h1.mul hR using 1
  ring

end ED

end Spherical

#print axioms Spherical.master_pointwise
#print axioms Spherical.vand_shift_mul
#print axioms Spherical.cm_succ_hasDerivAt
