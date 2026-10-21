import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy of positive weight vectors

* `Rqc.sum_div_mul_log_div`: `Σᵢ (λᵢ/T) log(λᵢ/T) = (Σ λᵢ log λᵢ)/T − log T` for `T = Σ λᵢ > 0`;
* `Rqc.abs_mul_log_le`: `|x log x| ≤ x² + e⁻¹` for `x > 0`;
* `Rqc.klein_pointwise` (`r p (log s − log r) ≤ p (s − r)`) and `Rqc.gibbs` (`−ρ log ρ ≤ −ρ log r + (r − ρ)`);
* `Rqc.Sent l = −Σ lᵢ log lᵢ` (Shannon entropy of a weight vector) with `Sent_nonneg`, `Sent_le_log`, `neg_Sent_le`,
  and `Rqc.sqLogVar l = Σ lᵢ² (log lᵢ + Sent l)²`.
-/

open Real Finset BigOperators

namespace Rqc

/-- `∑ i, (λ i / T) log (λ i / T) = (∑ λ log λ)/T − log T` for `T = ∑ λ > 0`. -/
lemma sum_div_mul_log_div {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (hT : 0 < ∑ j, lam j) :
    ∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = (∑ i, lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) := by
  have h1 : ∀ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = (lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) * (lam i / (∑ j, lam j)) := by
    intro i
    rw [log_div (hlam i).ne' hT.ne']
    ring
  calc ∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = ∑ i, ((lam i * log (lam i)) / (∑ j, lam j)
          - log (∑ j, lam j) * (lam i / (∑ j, lam j))) := sum_congr rfl (fun i _ => h1 i)
    _ = (∑ i, lam i * log (lam i)) / (∑ j, lam j)
          - log (∑ j, lam j) * ((∑ i, lam i) / (∑ j, lam j)) := by
        rw [sum_sub_distrib, sum_div, sum_div, mul_sum]
    _ = (∑ i, lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) := by
        rw [div_self hT.ne', mul_one]

/-- pointwise `|λ log λ| ≤ e⁻¹` on `(0,1]` and `|λ log λ| ≤ λ²` on `[1,∞)`, hence `|λ log λ| ≤ λ² + e⁻¹` for all `λ > 0` -/
theorem abs_mul_log_le (x : ℝ) (hx : 0 < x) : |x * log x| ≤ x ^ 2 + exp (-1) := by
  have he : 0 < exp (-1) := exp_pos _
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  rcases le_or_gt x 1 with hle | hgt
  · -- `x ≤ 1`: `x log x ≤ 0` and `x log x ≥ −e⁻¹`
    have hlog : log x ≤ 0 := log_nonpos hx.le hle
    have hneg : x * log x ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hx.le, hlog⟩)
    -- `1 − 1/(e x) ≤ log (e x) = 1 + log x`
    have hu : 0 < exp 1 * x := by positivity
    have h1 := one_sub_inv_le_log_of_pos hu
    rw [log_mul (exp_pos 1).ne' hx.ne', log_exp] at h1
    have h2 : -(exp 1 * x)⁻¹ ≤ log x := by linarith
    have h3 : x * (-(exp 1 * x)⁻¹) = -exp (-1) := by
      rw [exp_neg]
      field_simp
    have h4 : -exp (-1) ≤ x * log x := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h2 hx.le
    rw [abs_le]
    constructor <;> linarith
  · -- `x ≥ 1`: `0 ≤ log x ≤ x − 1`, so `0 ≤ x log x ≤ x² − x ≤ x²`
    have hlog0 : 0 ≤ log x := log_nonneg hgt.le
    have hlog1 : log x ≤ x - 1 := log_le_sub_one_of_pos hx
    have hpos : 0 ≤ x * log x := mul_nonneg hx.le hlog0
    have hup : x * log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog1 hx.le
    rw [abs_le]
    constructor <;> nlinarith

section
open Real Finset

/-- Pointwise step: `ρ P (log σ - log ρ) ≤ P (σ - ρ)`, with `0 · log 0 = 0`. -/
lemma klein_pointwise {r s p : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hp : 0 ≤ p) :
    r * p * (Real.log s - Real.log r) ≤ p * (s - r) := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp only [zero_mul, sub_zero]; exact mul_nonneg hp hs.le
  · have hl : Real.log s - Real.log r ≤ s / r - 1 := by
      rw [← Real.log_div hs.ne' h.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hs h)
    have := mul_le_mul_of_nonneg_left hl (mul_nonneg h.le hp)
    calc r * p * (Real.log s - Real.log r) ≤ r * p * (s / r - 1) := this
      _ = p * (s - r) := by field_simp

/-- Gibbs: `-ρ log ρ ≤ -ρ log r + (r - ρ)`. -/
theorem gibbs (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    -(ρ * Real.log ρ) ≤ -(ρ * Real.log r) + (r - ρ) := by
  have h := klein_pointwise hρ.le hr zero_le_one
  nlinarith [h]

end

section
open Real Finset
variable {d : ℕ} (l : Fin d → ℝ)

/-- Shannon entropy `Sent l = -∑ l log l` of a weight vector. -/
noncomputable def Sent : ℝ := -∑ i, l i * Real.log (l i)

/-- `sqLogVar l = ∑ l² (log l + Sent l)²` (formerly `Variance.Pointwise.G`). -/
noncomputable def sqLogVar : ℝ := ∑ i, l i ^ 2 * (Real.log (l i) + Sent l) ^ 2

end

section
open Real Finset
variable {d : ℕ} {l : Fin d → ℝ}
variable (hpos : ∀ i, 0 < l i) (hsum : ∑ i, l i = 1)
include hpos hsum

theorem dim_pos_of_sum_eq_one : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hsum
  · exact h

theorem entry_le_one_of_sum_eq_one (i : Fin d) : l i ≤ 1 := by
  have := Finset.single_le_sum (f := l) (fun j _ => (hpos j).le) (Finset.mem_univ i)
  linarith

theorem Sent_nonneg : 0 ≤ Sent l := by
  unfold Sent
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonneg_of_nonpos (hpos i).le (Real.log_nonpos (hpos i).le (Rqc.entry_le_one_of_sum_eq_one hpos hsum i))

theorem Sent_le_log : Sent l ≤ Real.log d := by
  have hd := Rqc.dim_pos_of_sum_eq_one hpos hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      -(l i * Real.log (l i)) ≤ -(l i * Real.log (1 / d)) + (1 / d - l i) :=
    fun i _ => gibbs _ _ (hpos i) (by positivity)
  have := Finset.sum_le_sum h
  have e1 : ∑ i, -(l i * Real.log (1 / (d : ℝ))) = -Real.log (1 / (d : ℝ)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, one_mul]
  have e2 : ∑ i, (1 / (d : ℝ) - l i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [Finset.sum_add_distrib, e1, e2, Real.log_div one_ne_zero hd'.ne', Real.log_one,
    Finset.sum_neg_distrib] at this
  unfold Sent
  linarith

/-- Jensen: `-S ≤ log ∑ l²`. -/
theorem neg_Sent_le : -Sent l ≤ Real.log (∑ i, l i ^ 2) := by
  have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := l) (p := l)
    (fun i _ => (hpos i).le) hsum (fun i _ => Set.mem_Ioi.2 (hpos i))
  simp only [smul_eq_mul] at h
  unfold Sent
  rw [neg_neg]
  convert h using 2
  apply Finset.sum_congr rfl; intro i _; ring

end

end Rqc
