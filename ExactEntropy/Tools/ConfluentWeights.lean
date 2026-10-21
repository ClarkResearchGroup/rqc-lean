import RqcLean.Spectral.Alternant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The node-shift coefficients near the confluent label `n = 1`

The entropy is the derivative at `n = 1` of the master formula `tr Xⁿ = Σₘ cₘ(n) ψ_{δ+nₑₘ}(X)`
(`Rqc.Spectral.master`), so the Lagrange coefficients `cₘ(n) = Δ(δ+nₑₘ)/Δ(δ)` (`Rqc.Spherical.cm`) are differentiated at
`n = 1`:

* `cOne k n = c_1(n) = ∏_{j<k} (n + j + 1)/(j + 1)` (`d = k+1`), with `c_1(1) = d` and `c_1'(1) = d (H_d − 1)`;
* `Rfac k i n`, `c_{i+1}(n) = (1 − n) R_i(n)`, with `R_i(1) = (k − i)/(i + 1)` and `c_{i+1}'(1) = −R_i(1)`.
-/

open Matrix BigOperators Finset Rqc.Spherical

namespace Spherical

variable {d : ℕ}

/-- the factor `(l − i)/(l − i − 1)` on ℕ indices -/
noncomputable def ratioFactor (i l : ℕ) : ℝ := ((l : ℝ) - i) / ((l : ℝ) - i - 1)

lemma prod_succ_div_succ_succ (n : ℕ) :
    ∏ l ∈ range n, ((l : ℝ) + 1) / ((l : ℝ) + 2) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    push_cast
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- `∏_{l<i} (l−i)/(l−i−1) = 1/(i+1)` -/
lemma prod_rfac_range (i : ℕ) :
    ∏ l ∈ range i, ratioFactor i l = 1 / ((i : ℝ) + 1) := by
  rw [← prod_range_reflect (ratioFactor i) i, ← prod_succ_div_succ_succ i]
  refine prod_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  have hc : ((i - 1 - l : ℕ) : ℝ) = (i : ℝ) - 1 - l := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold ratioFactor
  rw [hc]
  have h1 : (i : ℝ) - 1 - l - i = -((l : ℝ) + 1) := by ring
  have h2 : (i : ℝ) - 1 - l - i - 1 = -((l : ℝ) + 2) := by ring
  rw [h2, h1, neg_div_neg_eq]

/-- `∏_{l ∈ [i+2, k]} (l−i)/(l−i−1) = k − i` -/
lemma prod_rfac_Ico (k i : ℕ) (hi : i < k) :
    ∏ l ∈ Ico (i + 2) (k + 1), ratioFactor i l = (k : ℝ) - i := by
  rw [prod_Ico_eq_prod_range]
  have : ∏ p ∈ range (k + 1 - (i + 2)), ratioFactor i (i + 2 + p)
      = ∏ p ∈ range (k + 1 - (i + 2)), ((p : ℝ) + 2) / ((p : ℝ) + 1) := by
    refine prod_congr rfl fun p _ => ?_
    unfold ratioFactor
    push_cast
    congr 1 <;> ring
  rw [this, prod_telescope, Nat.cast_sub (by omega)]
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

/-- For `k : ℕ`, `i : Fin k`, with `δ = staircase (k+1)` and `m = i.succ` (so the node `m−1 = i.castSucc`):
`∏_{j ∉ {i.castSucc, i.succ}} (δ_m + 1 − δ_j)/(δ_m − δ_j) = (k − i)/(i + 1)`. -/
theorem Rfac_one (k : ℕ) (i : Fin k) :
    ∏ j ∈ (univ.erase i.succ).erase i.castSucc,
      (staircase (k + 1) i.succ + 1 - staircase (k + 1) j) / (staircase (k + 1) i.succ - staircase (k + 1) j)
    = ((k : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) := by
  have hi := i.isLt
  have h1 : ∏ j ∈ (univ.erase i.succ).erase i.castSucc,
      (staircase (k + 1) i.succ + 1 - staircase (k + 1) j) / (staircase (k + 1) i.succ - staircase (k + 1) j)
      = ∏ j ∈ (univ.erase i.succ).erase i.castSucc, ratioFactor i (j : ℕ) := by
    refine prod_congr rfl fun j _ => ?_
    simp only [staircase, ratioFactor, Fin.val_succ]
    push_cast
    congr 1 <;> ring
  have h2 : ∏ j ∈ (univ.erase i.succ).erase i.castSucc, ratioFactor i (j : ℕ)
      = ∏ l ∈ ((univ.erase i.succ).erase i.castSucc).image (Fin.val : Fin (k + 1) → ℕ),
          ratioFactor i l := by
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



/-- `c_1(n) = ∏_{j<k} (n + j + 1)/(j + 1)` is the Lagrange coefficient `Δ(δ + n e_1)/Δ(δ)`, `d = k+1`. -/
noncomputable def cOne (k : ℕ) (n : ℝ) : ℝ := ∏ j : Fin k, ((n + ((j : ℝ) + 1)) / ((j : ℝ) + 1))

/-- The telescoping product `∏_{j<k} (j+2)/(j+1) = k+1`, over `Finset.range`. -/
lemma prod_range_ratio (k : ℕ) :
    ∏ j ∈ range k, ((1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) = (k : ℝ) + 1 := by
  rw [← prod_telescope k]
  exact prod_congr rfl fun j _ => by ring_nf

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

/-- `c_1'(1) = d (H_d − 1)`, written as `(k+1) Σ_{j<k} 1/(j+2)`. -/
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

#print axioms Spherical.cOne_hasDerivAt
#print axioms Spherical.cm_succ_hasDerivAt
#print axioms Spherical.Rfac_one'
