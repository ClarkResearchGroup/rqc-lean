import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Taylor-type bounds for the logarithm

Pointwise and summed bounds for `log(1+x)` used by the determinant floor and the fluctuation
estimates.

* `Rqc.abs_r_le_sq`: `|log(1+u) − u| ≤ u²` for `u ≥ −1/2` (with the halves `abs_r_le_sq_of_nonneg`,
  `abs_r_le_sq_of_nonpos`);
* `Rqc.DetFloor.log_one_add_ge`: `log(1+x) ≥ x − x²/2 − |x|³/(3(1−|x|))` for `|x| < 1`;
  `Rqc.DetFloor.neg_log_det_le`: the summed form `−Σ log(1+cᵢ) ≤ …` (determinant floor);
* `Rqc.LogRatioBound.logratio_bound`: `|Σ yᵢ log yᵢ| ≤ (dΛ₀ + (d−1) log(d/2)) Σ yᵢ` on the small-trace
  event.
-/

section AbsRLeSq

open Real

namespace Rqc

/-- `|log(1+u) − u| ≤ u²` for `u ≥ 0`. -/
theorem abs_r_le_sq_of_nonneg (u : ℝ) (hu : 0 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  have h1 : log (1 + u) ≤ u := by
    have := log_le_sub_one_of_pos (x := 1 + u) (by linarith)
    linarith
  have h2 : u - u ^ 2 ≤ log (1 + u) := by
    have h := one_sub_inv_le_log_of_pos (x := 1 + u) (by linarith)
    -- 1 - 1/(1+u) = u/(1+u) ≥ u - u²
    have hpos : 0 < 1 + u := by linarith
    have : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [inv_eq_one_div, show (1:ℝ) - 1 / (1 + u) = u / (1 + u) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith
    linarith
  rw [abs_le]; constructor <;> nlinarith

/-- `|log(1+u) − u| ≤ u²` for `−1/2 ≤ u ≤ 0`, from the five-term Taylor estimate. -/
theorem abs_r_le_sq_of_nonpos (u : ℝ) (hu : -1/2 ≤ u) (hu0 : u ≤ 0) : |log (1 + u) - u| ≤ u ^ 2 := by
  -- Mathlib: |Σ_{i<n} x^{i+1}/(i+1) + log(1-x)| ≤ |x|^{n+1}/(1-|x|) for |x| < 1; take x = -u, n = 4
  have hx : |(-u)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := abs_log_sub_add_sum_range_le hx 4
  have hx' : |(-u)| = -u := abs_of_nonneg (by linarith)
  rw [hx'] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  -- h : |(-u + u^2/2 - u^3/3 + u^4/4 - u^5/5) + log (1 + u)| ≤ (-u)^5/(1 + u)   (up to normalisation)
  have hpos : 0 < 1 + u := by linarith
  have htail : (-u) ^ 5 / (1 + u) ≤ 2 * (-u) ^ 5 := by
    rw [div_le_iff₀ hpos]
    have : 0 ≤ (-u) ^ 5 := pow_nonneg (by linarith) 5
    nlinarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hcube : -u ^ 3 ≤ u ^ 2 / 2 := by nlinarith
  have hfour : u ^ 4 ≤ u ^ 2 / 4 := by nlinarith
  have hfive : -u ^ 5 ≤ u ^ 2 / 8 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- Combined: `|log(1+u) − u| ≤ u²` for `u ≥ −1/2`. -/
theorem abs_r_le_sq (u : ℝ) (hu : -1/2 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  rcases le_or_gt 0 u with h | h
  · exact abs_r_le_sq_of_nonneg u h
  · exact abs_r_le_sq_of_nonpos u hu h.le

end Rqc

end AbsRLeSq

section DetFloorPart

open Real Finset BigOperators Set

namespace Rqc.DetFloor

/-- Auxiliary function `F s x = log(1+x) − x + x²/2 + s·x³/(3(1 − s x))`.
`s = 1` is used on `[0,1)`, `s = -1` on `(-1,0]`. -/
noncomputable def F (s x : ℝ) : ℝ :=
  log (1 + x) - x + x ^ 2 / 2 + s * x ^ 3 / (3 * (1 - s * x))

lemma F_zero (s : ℝ) : F s 0 = 0 := by simp [F]

lemma F_hasDerivAt (s x : ℝ) (h1 : 1 + x ≠ 0) (h2 : 1 - s * x ≠ 0) :
    HasDerivAt (F s)
      (x ^ 2 / (1 + x) + (3 * s * x ^ 2 * (1 - s * x) + s ^ 2 * x ^ 3) / (3 * (1 - s * x) ^ 2)) x := by
  have hlog : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x :=
    ((hasDerivAt_id x).const_add 1).log h1
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have hcube : HasDerivAt (fun y : ℝ => s * y ^ 3) (s * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul s
  have hden : HasDerivAt (fun y : ℝ => 3 * (1 - s * y)) (3 * (-(s * 1))) x :=
    (((hasDerivAt_id x).const_mul s).const_sub 1).const_mul 3
  have hfrac := hcube.div hden (mul_ne_zero (by norm_num) h2)
  have hall := ((hlog.sub (hasDerivAt_id x)).add hsq).add hfrac
  have hfun : F s = ((fun y : ℝ => log (1 + y)) - id) + (fun y : ℝ => y ^ 2 / 2)
      + (fun y : ℝ => s * y ^ 3) / (fun y : ℝ => 3 * (1 - s * y)) := by
    funext y; simp [F]
  rw [hfun]
  refine hall.congr_deriv ?_
  push_cast
  field_simp
  ring

lemma F_one_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ F 1 x := by
  have hmono : MonotoneOn (F 1) (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun y => y ^ 2 / (1 + y) + (3 * 1 * y ^ 2 * (1 - 1 * y) + 1 ^ 2 * y ^ 3) / (3 * (1 - 1 * y) ^ 2))
      ?_ ?_ ?_
    · intro y hy
      exact (F_hasDerivAt 1 y (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro y hy
      exact (F_hasDerivAt 1 y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
    · rw [interior_Ico]
      intro y hy
      have hy0 : 0 < y := hy.1
      have hy1 : y < 1 := hy.2
      apply add_nonneg
      · exact div_nonneg (by positivity) (by linarith)
      · apply div_nonneg
        · nlinarith [sq_nonneg y, mul_pos hy0 hy0]
        · positivity
  have := hmono (left_mem_Ico.2 one_pos) ⟨hx0, hx1⟩ hx0
  rwa [F_zero] at this

lemma F_neg_one_nonneg (x : ℝ) (hx0 : x ≤ 0) (hx1 : -1 < x) : 0 ≤ F (-1) x := by
  have hanti : AntitoneOn (F (-1)) (Ioc (-1) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
      (f' := fun y => y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 - (-1) * y) + (-1) ^ 2 * y ^ 3) / (3 * (1 - (-1) * y) ^ 2))
      ?_ ?_ ?_
    · intro y hy
      exact (F_hasDerivAt (-1) y (by linarith [hy.1]) (by linarith [hy.1])).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro y hy
      exact (F_hasDerivAt (-1) y (by linarith [hy.1]) (by linarith [hy.1])).hasDerivWithinAt
    · rw [interior_Ioc]
      intro y hy
      have hy0 : y < 0 := hy.2
      have hy1 : -1 < y := hy.1
      have hpos : 0 < 1 + y := by linarith
      have hne : 1 + y ≠ 0 := hpos.ne'
      have e1 : (1 : ℝ) - (-1) * y = 1 + y := by ring
      have hEq : y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 + y) + (-1) ^ 2 * y ^ 3) / (3 * (1 + y) ^ 2)
          = y ^ 3 / (3 * (1 + y) ^ 2) := by
        field_simp
        ring
      show y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 - (-1) * y) + (-1) ^ 2 * y ^ 3) / (3 * (1 - (-1) * y) ^ 2) ≤ 0
      rw [e1, hEq]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg y]
      · positivity
  have := hanti ⟨hx1, hx0⟩ (right_mem_Ioc.2 (by norm_num)) hx0
  rwa [F_zero] at this

end Rqc.DetFloor

open Rqc.DetFloor

namespace Rqc.DetFloor

/-- pointwise: `log(1+x) ≥ x − x²/2 − |x|³/(3(1−|x|))` for `|x| < 1` -/
theorem log_one_add_ge (x : ℝ) (hx : |x| < 1) :
    x - x ^ 2 / 2 - |x| ^ 3 / (3 * (1 - |x|)) ≤ log (1 + x) := by
  rw [abs_lt] at hx
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    have hF := F_one_nonneg x h0 hx.2
    unfold F at hF
    have : (1 : ℝ) * x ^ 3 / (3 * (1 - 1 * x)) = x ^ 3 / (3 * (1 - x)) := by ring_nf
    linarith
  · rw [abs_of_neg h0]
    have hF := F_neg_one_nonneg x h0.le hx.1
    unfold F at hF
    have e1 : (1 : ℝ) - -1 * x = 1 + x := by ring
    have e2 : (1 : ℝ) - -x = 1 + x := by ring
    have h1 : (-1 : ℝ) * x ^ 3 / (3 * (1 - -1 * x)) = -(x ^ 3 / (3 * (1 + x))) := by
      rw [e1]; ring
    have h2 : (-x) ^ 3 / (3 * (1 - -x)) = -(x ^ 3 / (3 * (1 + x))) := by
      rw [e2]; ring
    rw [h2]
    linarith

/-- **Target (Lemma z0).** For eigenvalue deviations `c : Fin d → ℝ` with `|c i| ≤ ε < 1` and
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
    have hlog := log_one_add_ge (c i) hci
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

/-- the exponential form used in the paper:
`z₀⁻¹ = (∏(1+c i))^{-t/d} ≤ exp((t/d)(p₂/2 + ε p₂/(3(1−ε))))` -/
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

end Rqc.DetFloor

end DetFloorPart

section LogRatioBoundPart

open Real Finset BigOperators

namespace Rqc.LogRatioBound

/-- **Target.** `|Σ y_i log y_i| ≤ (d Λ₀ + (d−1) log(d/2)) · Σ y_i` when `Σ y_i < d/2` and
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

end Rqc.LogRatioBound

end LogRatioBoundPart
