import RqcLean.Analysis.LogTaylor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Determinant floor and log-ratio bound

* `DetFloor.neg_log_det_le`: for eigenvalue deviations `c` with `|cᵢ| ≤ ε < 1` and `Σ cᵢ = 0`,
  `−Σ log(1 + cᵢ) ≤ p₂/2 + ε p₂/(3(1−ε))`;
* `DetFloor.det_floor`: the exponential form `(∏(1+cᵢ))^{−t/d} ≤ exp((t/d)(p₂/2 + ε p₂/(3(1−ε))))`;
* `LogRatioBound.logratio_bound`: `|Σ yᵢ log yᵢ| ≤ (dΛ₀ + (d−1) log(d/2)) Σ yᵢ` on the small-trace event.
-/

section DetFloorPart

open Real Finset BigOperators Set

namespace DetFloor

/-- For eigenvalue deviations `c : Fin d → ℝ` with `|c i| ≤ ε < 1` and
`Σ c i = 0`: `−Σ log(1 + c i) ≤ p₂/2 + ε p₂/(3(1−ε))`, `p₂ = Σ (c i)²`. -/
theorem neg_log_det_le {d : ℕ} (c : Fin d → ℝ) (ε : ℝ) (hε : ε < 1) (hc : ∀ i, |c i| ≤ ε)
    (htr : ∑ i, c i = 0) :
    -∑ i, log (1 + c i) ≤ (∑ i, c i ^ 2) / 2 + ε * (∑ i, c i ^ 2) / (3 * (1 - ε)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hc ⟨0, hd⟩)
  have h3ε : 0 < 3 * (1 - ε) := by linarith
  have key : ∀ i, -log (1 + c i) ≤ -c i + c i ^ 2 / 2 + ε * c i ^ 2 / (3 * (1 - ε)) := by
    intro i
    have hci : |c i| < 1 := lt_of_le_of_lt (hc i) hε
    have hlog := Rqc.log_one_add_ge_cubic (c i) hci
    have h3 : 0 < 3 * (1 - |c i|) := by linarith
    have hcube : |c i| ^ 3 = |c i| * c i ^ 2 := by
      rw [pow_succ, sq_abs]; ring
    have htail : |c i| ^ 3 / (3 * (1 - |c i|)) ≤ ε * c i ^ 2 / (3 * (1 - ε)) := by
      rw [div_le_div_iff₀ h3 h3ε, hcube]
      have h1 : |c i| * c i ^ 2 ≤ ε * c i ^ 2 :=
        mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
      have h2 : 3 * (1 - ε) ≤ 3 * (1 - |c i|) := by linarith [hc i]
      have h4 : 0 ≤ ε * c i ^ 2 := by positivity
      nlinarith
    linarith
  calc -∑ i, log (1 + c i) = ∑ i, -log (1 + c i) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (-c i + c i ^ 2 / 2 + ε * c i ^ 2 / (3 * (1 - ε))) :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = -∑ i, c i + (∑ i, c i ^ 2) / 2 + ε * (∑ i, c i ^ 2) / (3 * (1 - ε)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
          ← Finset.mul_sum]
    _ = (∑ i, c i ^ 2) / 2 + ε * (∑ i, c i ^ 2) / (3 * (1 - ε)) := by rw [htr]; ring

/-- The exponential form of the determinant floor:
`(∏(1+c i))^{-t/d} ≤ exp((t/d)(p₂/2 + ε p₂/(3(1−ε))))`. -/
theorem det_floor {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) (ε : ℝ) (hε : ε < 1) (hc : ∀ i, |c i| ≤ ε)
    (htr : ∑ i, c i = 0) (t : ℕ) :
    (∏ i, (1 + c i)) ^ (-((t : ℝ) / d))
      ≤ exp ((t : ℝ) / d * ((∑ i, c i ^ 2) / 2 + ε * (∑ i, c i ^ 2) / (3 * (1 - ε)))) := by
  have hpos : ∀ i, 0 < 1 + c i := by
    intro i
    have := hc i
    rw [abs_le] at this
    linarith [this.1]
  have hprod : 0 < ∏ i, (1 + c i) := Finset.prod_pos (fun i _ => hpos i)
  rw [Real.rpow_def_of_pos hprod, Real.log_prod (fun i _ => (hpos i).ne')]
  rw [Real.exp_le_exp]
  have h := neg_log_det_le c ε hε hc htr
  have htd : (0 : ℝ) ≤ (t : ℝ) / d := by positivity
  calc (∑ i, log (1 + c i)) * (-((t : ℝ) / d)) = (t : ℝ) / d * (-∑ i, log (1 + c i)) := by ring
    _ ≤ (t : ℝ) / d * ((∑ i, c i ^ 2) / 2 + ε * (∑ i, c i ^ 2) / (3 * (1 - ε))) :=
        mul_le_mul_of_nonneg_left h htd

end DetFloor

end DetFloorPart

section LogRatioBoundPart

open Real Finset BigOperators

namespace LogRatioBound

/-- `|Σ y_i log y_i| ≤ (d Λ₀ + (d−1) log(d/2)) · Σ y_i` when `Σ y_i < d/2` and
`Σ log y_i ≥ −d Λ₀`. -/
theorem logratio_bound {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Λ0 : ℝ) (hΛ0 : 0 ≤ Λ0) (hdet : -((d : ℝ) * Λ0) ≤ ∑ i, log (y i)) (hZ : ∑ i, y i < d / 2) :
    |∑ i, y i * log (y i)| ≤ ((d : ℝ) * Λ0 + ((d : ℝ) - 1) * log (d / 2)) * ∑ i, y i := by
  set L : ℝ := (d : ℝ) * Λ0 + ((d : ℝ) - 1) * log (d / 2) with hL
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ log ((d : ℝ) / 2) := log_nonneg (by linarith)
  have hdΛ : 0 ≤ (d : ℝ) * Λ0 := by positivity
  -- each eigenvalue is at most the whole sum
  have hle : ∀ i, y i ≤ ∑ j, y j := fun i =>
    single_le_sum (fun j _ => (hy j).le) (mem_univ i)
  -- upper bound on each log
  have hup : ∀ i, log (y i) < log ((d : ℝ) / 2) := fun i =>
    log_lt_log (hy i) (lt_of_le_of_lt (hle i) hZ)
  -- lower bound on each log from the determinant floor
  have hlow : ∀ i, -L ≤ log (y i) := by
    intro i
    have hsplit : ∑ j, log (y j) = log (y i) + ∑ j ∈ univ.erase i, log (y j) :=
      (add_sum_erase univ _ (mem_univ i)).symm
    have hcard : ((#(univ.erase i) : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_fin, Nat.cast_sub (by omega)]
      simp
    have hrest : ∑ j ∈ univ.erase i, log (y j) ≤ ((d : ℝ) - 1) * log ((d : ℝ) / 2) := by
      calc ∑ j ∈ univ.erase i, log (y j)
          ≤ ∑ j ∈ univ.erase i, log ((d : ℝ) / 2) := sum_le_sum (fun j _ => (hup j).le)
        _ = (#(univ.erase i) : ℕ) • log ((d : ℝ) / 2) := by rw [sum_const]
        _ = ((d : ℝ) - 1) * log ((d : ℝ) / 2) := by rw [nsmul_eq_mul, hcard]
    linarith
  -- `|log y_i| ≤ L`
  have habs : ∀ i, |log (y i)| ≤ L := by
    intro i
    rw [abs_le]
    refine ⟨hlow i, ?_⟩
    have h1 := hup i
    have h2 : 0 ≤ ((d : ℝ) - 2) * log ((d : ℝ) / 2) :=
      mul_nonneg (by linarith) hlogd
    linarith
  calc |∑ i, y i * log (y i)|
      ≤ ∑ i, |y i * log (y i)| := abs_sum_le_sum_abs _ _
    _ = ∑ i, y i * |log (y i)| := by
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_pos (hy i)]
    _ ≤ ∑ i, y i * L := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (habs i) (hy i).le
    _ = L * ∑ i, y i := by rw [← sum_mul, mul_comm]

end LogRatioBound

end LogRatioBoundPart

#print axioms DetFloor.neg_log_det_le
#print axioms DetFloor.det_floor
#print axioms LogRatioBound.logratio_bound
