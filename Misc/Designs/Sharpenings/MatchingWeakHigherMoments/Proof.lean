import Designs.Operational.AdditiveFromRelative
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.BurnIn
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Statement

/-!
# Weak `k`-designs from random perfect matchings, fixed `k`: the leading term in `n`

## Main results

* **`relMatchingSharp : RelMatchingSharp`**: a burn-in of `log n / (2 log (1/r)) + C` layers at the start and at the end
  (`exists_hsN_matchOut_le_two`), and `log (1/ε) / log (1/r)` layers between them, which contract at the rate `r`
  (`exists_layerAvg_norm`).
* `roundTrip_matchingSchedule`: `T` random matchings followed by the inverse of an independent copy are `2T` random matchings.
* **`addMatchingSharp : AddMatchingSharp`**: from relative error `ε²` after `2T` layers (`additiveOfRelativeRoundTrip`).
-/

open MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign MatchWeak
open ApproxDesign (IsRelativeDesign DiamondLe roundTrip scheduleLaw additiveOfRelativeRoundTrip)

/-- **Relative error**: the proof of `RelMatchingSharp`. -/
theorem relMatchingSharp : RelMatchingSharp := by
  intro q k r hq hr hr1
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hL : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  obtain ⟨C, n₀, hburn⟩ := exists_hsN_matchOut_le_two hq hr hr1 k
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hr
  refine ⟨2 * |C| + 2, max (max n₀ n₁) 1, fun n T ε hn he hε hε1 hT => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : n₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn2
  have hln : 0 ≤ Real.log n / (2 * Real.log (1 / r)) :=
    div_nonneg (Real.log_natCast_nonneg n) (by linarith only [hL])
  have hE : 0 ≤ Real.log (1 / ε) / Real.log (1 / r) :=
    div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hL.le
  -- the leading term is twice the burn-in and the middle part
  have hsplit : Real.log (n / ε) / Real.log (1 / r) =
      2 * (Real.log n / (2 * Real.log (1 / r))) + Real.log (1 / ε) / Real.log (1 / r) := by
    have h2 : 2 * (Real.log n / (2 * Real.log (1 / r))) = Real.log n / Real.log (1 / r) := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    rw [h2, Real.log_div hnR.ne' hε.ne', one_div ε, Real.log_inv, ← add_div, ← sub_eq_add_neg]
  rw [hsplit] at hT
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈Real.log n / (2 * Real.log (1 / r)) + |C|⌉₊ := ⟨_, rfl⟩
  have ha1 : Real.log n / (2 * Real.log (1 / r)) + |C| ≤ a := by
    rw [ha]
    exact Nat.le_ceil _
  have ha2 : (a : ℝ) < Real.log n / (2 * Real.log (1 / r)) + |C| + 1 := by
    rw [ha]
    exact Nat.ceil_lt_add_one (add_nonneg hln (abs_nonneg C))
  have haT : a + a ≤ T := by
    have h : ((a + a : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [ha2, hT, hE]
    exact_mod_cast h
  obtain ⟨j, rfl⟩ : ∃ j, T = a + (j + a) := ⟨T - (a + a), by omega⟩
  have hj : Real.log (1 / ε) / Real.log (1 / r) ≤ j := by
    push_cast at hT
    linarith only [ha2, hT]
  have hrj : r ^ j ≤ ε := by
    refine (Real.log_le_log_iff (pow_pos hr0 j) hε).1 ?_
    rw [div_le_iff₀ hL, one_div, one_div, Real.log_inv, Real.log_inv] at hj
    rw [Real.log_pow]
    linarith only [hj]
  have hCa : Real.log n / (2 * Real.log (1 / r)) + C ≤ a := by linarith only [ha1, le_abs_self C]
  refine isRelativeDesign_matchingSchedule_of (by omega) fun t ht => ?_
  exact matchOut_sandwich_of_rate hr0.le hrj (hnorm n hn1 t 0 (PReg n q t 0))
    (fun Y hY => hburn n a t hn0 he hCa ht (PReg n q t 0) Y hY) (posSemidef_bellOmega (PReg n q t 0))

/-! ## The round trip -/

/-- The reversed gate list gives the law of the reversed circuit. -/
theorem circuitLaw_reverse_get {n q : ℕ} (l : List (Edge n)) :
    ApproxDesign.circuitLaw q l.reverse.get = ApproxDesign.circuitLaw q (rev l.get) := by
  have h : List.ofFn (rev l.get) = l.reverse := by
    have h1 := reverse_ofFn l.get
    rw [List.ofFn_get] at h1
    exact h1.symm
  rw [← h, ApproxDesign.circuitLaw_get_ofFn]

/-- The law of two gate lists one after the other. -/
theorem circuitLaw_append_get {n q : ℕ} (l l' : List (Edge n)) :
    ApproxDesign.circuitLaw q (l ++ l').get = ApproxDesign.circuitLaw q l'.get ∗ₘ ApproxDesign.circuitLaw q l.get := by
  have h : List.ofFn (Fin.append l.get l'.get) = l ++ l' := by
    rw [List.ofFn_fin_append, List.ofFn_get, List.ofFn_get]
  rw [← h, ApproxDesign.circuitLaw_get_ofFn, ApproxDesign.circuitLaw_append]

/-- The law of `T` random matchings as a sum over the gate lists. -/
theorem scheduleLaw_matchingSchedule_eq (n q T : ℕ) : scheduleLaw q (matchingSchedule n T) =
    ∑ σ : Fin T → Equiv.Perm (Fin n), ENNReal.ofReal ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹) •
      ApproxDesign.circuitLaw q (matchSched σ).get := rfl

/-- The inverse of random matchings has the same law. -/
theorem map_inv_scheduleLaw_matchingSchedule (n q T : ℕ) :
    (scheduleLaw q (matchingSchedule n T)).map (·⁻¹) = scheduleLaw q (matchingSchedule n T) := by
  rw [scheduleLaw_matchingSchedule_eq, Rqc.map_sum_smul measurable_inv]
  refine Fintype.sum_equiv (revSched_involutive.toPerm _) _ _ fun σ => ?_
  change _ = ENNReal.ofReal ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹) •
    ApproxDesign.circuitLaw q (matchSched (revSched σ)).get
  rw [ApproxDesign.map_inv_circuitLaw, ← circuitLaw_reverse_get, reverse_matchSched]

/-- `T + T'` random matchings are `T` random matchings followed by `T'` independent ones. -/
theorem scheduleLaw_matchingSchedule_add (n q T T' : ℕ) : scheduleLaw q (matchingSchedule n (T + T')) =
    scheduleLaw q (matchingSchedule n T') ∗ₘ scheduleLaw q (matchingSchedule n T) := by
  have hfin : SFinite (∑ σ : Fin T → Equiv.Perm (Fin n),
      ENNReal.ofReal ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹) •
        ApproxDesign.circuitLaw q (matchSched σ).get) :=
    inferInstanceAs (SFinite (scheduleLaw q (matchingSchedule n T)))
  have hc : (Fintype.card (Fin (T + T') → Equiv.Perm (Fin n)) : ℝ) =
      Fintype.card (Fin T' → Equiv.Perm (Fin n)) * Fintype.card (Fin T → Equiv.Perm (Fin n)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [pow_add, mul_comm]
  have hc' : ENNReal.ofReal ((Fintype.card (Fin (T + T') → Equiv.Perm (Fin n)) : ℝ)⁻¹) =
      ENNReal.ofReal ((Fintype.card (Fin T' → Equiv.Perm (Fin n)) : ℝ)⁻¹) *
        ENNReal.ofReal ((Fintype.card (Fin T → Equiv.Perm (Fin n)) : ℝ)⁻¹) := by
    rw [hc, mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _))]
  rw [scheduleLaw_matchingSchedule_eq n q (T + T'), scheduleLaw_matchingSchedule_eq n q T',
    scheduleLaw_matchingSchedule_eq n q T, Rqc.sum_smul_mconv_sum_smul, Finset.sum_comm,
    ← (Fin.appendEquiv T T').sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  change ENNReal.ofReal ((Fintype.card (Fin (T + T') → Equiv.Perm (Fin n)) : ℝ)⁻¹) •
    ApproxDesign.circuitLaw q (matchSched (Fin.append σ τ)).get = _
  rw [hc', matchSched_append, circuitLaw_append_get]

/-- **The round trip of random matchings**: `T` layers followed by the inverse of an independent copy have the law of `2T`
layers. -/
theorem roundTrip_matchingSchedule (n q T : ℕ) :
    roundTrip (scheduleLaw q (matchingSchedule n T)) = scheduleLaw q (matchingSchedule n (T + T)) := by
  rw [ApproxDesign.roundTrip_eq_mconv, map_inv_scheduleLaw_matchingSchedule, scheduleLaw_matchingSchedule_add]

/-- **Additive error, parallel queries**: the proof of `AddMatchingSharp`. -/
theorem addMatchingSharp : AddMatchingSharp := by
  intro q k r hq hr hr1
  obtain ⟨C, n₀, h⟩ := relMatchingSharp q k r hq hr hr1
  refine ⟨|C|, max n₀ 1, fun n T ε hn he hε hε1 hT => ?_⟩
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hL : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (le_max_right n₀ 1).trans hn
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  refine additiveOfRelativeRoundTrip (Reg n q) (scheduleLaw q (matchingSchedule n T)) k ε hε.le ?_
  rw [roundTrip_matchingSchedule]
  refine h n (T + T) (ε ^ 2) ((le_max_left _ _).trans hn) he (pow_pos hε 2) (pow_le_one₀ hε.le hε1) ?_
  have e : Real.log (n / ε ^ 2) / Real.log (1 / r) =
      2 * ((Real.log n / 2 + Real.log (1 / ε)) / Real.log (1 / r)) := by
    rw [Real.log_div hnR.ne' (pow_pos hε 2).ne', Real.log_pow, one_div ε, Real.log_inv, ← mul_div_assoc]
    congr 1
    push_cast
    ring
  rw [e]
  push_cast
  linarith only [hT, le_abs_self C, abs_nonneg C]

end StrongKDesign

end
