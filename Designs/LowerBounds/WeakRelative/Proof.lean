import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.LowerBounds.WeakRelative.Tools
import Designs.Model.RandomSchedule
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Results.LowerBounds.WeakRelativeError

/-!
# Weak relative error: every circuit needs depth `log (n/ε) / log ((q² + 1)/2)`

The statements are in `Results/LowerBounds/WeakRelativeError.lean`; random pairs are in `Pairs.lean`.

## Proof

Let `P` be the sign kernel of the circuit and `+` the all-true configuration. A relative error `ε` gives
`E P(+, +) ≤ (1 + ε) Π(+, +)` for the kernel `Π` of Haar. In the basis of characters `2^n P(+, +)` is a sum of
nonnegative terms, one for each set `A` of sites. The term of `A` is at least `∏_{i ∈ A} y_i` and at least
`∏_{i ∉ A} y_i`, where the numbers `y_i ∈ [1/q, 1]` start at `1` and a gate on `i`, `j` replaces both by
`β (1 + y_i y_j)`, `β = q/(q² + 1)`. The product of the `y_i − 1/q` shrinks by at most `(2/(q² + 1))²` per gate, so
their sum is at least `n (1 − 1/q) (2/(q² + 1))^(2L/n)` after `L` gates. This sum is, up to a factor, a lower bound for
the relative error.

## Main results

* `le_sum_schedAct`: the bound for one circuit.
* `relativeGatesLowerSharp`, `relativeDepthLowerSharp`, `relativeDepthLowerCircuit`, `relativeDepthLowerMatchings`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakRelativeLower

open BlockEquilibration

variable {n : ℕ}

/-- **One circuit** in which every site has a gate, in terms of a number `x > 0` with `x^n = ((q² + 1)/2)²`. -/
theorem le_sum_schedAct {q : ℝ} (hq : 1 < q) {S : List (Edge n)} (hS : ∀ i, ∃ e ∈ S, e.1.1 = i ∨ e.1.2 = i) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ^ 2 = 1 - ((q - 1) / (q + 1)) ^ 4) {x : ℝ} (hx : 0 < x)
    (hxn : x ^ n = ((q ^ 2 + 1) / 2) ^ 2) :
    (2 - ρ ^ n) * (((q + 1) / q) ^ n * (1 + (q - 1) / (q + 1) * n * (x ^ S.length)⁻¹)) ≤
      ∑ A, schedAct q S (fun _ => 1) A := by
  have h1 := le_sum_of_le (r := ρ) (chainVal_nonneg hq S) (prod_chainVal_le hq S) (schedAct_compl q S) hρ0 fun i => by
    rw [hρ]
    exact four_mul_le hq (chainVal_nonneg hq S i) (chainVal_le_eta hq (hS i))
  have h2 : 0 ≤ 2 - ρ ^ n := by
    have h3 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1
    linarith only [h3]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h2) h1
  have hg : 0 < (q - 1) * (x ^ S.length)⁻¹ := mul_pos (by linarith only [hq]) (inv_pos.2 (pow_pos hx _))
  have hv : ((x ^ S.length)⁻¹) ^ n = ((2 / (q ^ 2 + 1)) ^ 2) ^ S.length := by
    rw [inv_pow, ← pow_mul, mul_comm S.length n, pow_mul, hxn, ← inv_pow, ← inv_pow, inv_div]
  have h4 : ((q - 1) * (x ^ S.length)⁻¹) ^ n ≤ ∏ i, (q * chainVal q S i - 1) := by
    rw [mul_pow, hv]
    exact le_prod_chainVal_sub hq S
  have h5 := card_mul_le_sum hg (fun i => sub_nonneg.2 (chainVal_bounds hq S i).1) h4
  refine le_trans (le_of_eq ?_) (le_prod_one_add hq (fun i => (chainVal_bounds hq S i).1) h5)
  ring

end StrongDesign.WeakRelativeLower

namespace StrongKDesign

open StrongDesign StrongDesign.WeakRelativeLower

/-- **Every circuit, number of gates.** -/
theorem relativeGatesLowerSharp : RelativeGatesLowerSharp := by
  intro n q k X ε hq hn hk hT hε1 hρ h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 < ε := relEps_pos hq' hρ
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_spec hq'
  set ρ := Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4)
  have hb0 : 0 < ((q : ℝ) ^ 2 + 1) / 2 := by positivity
  have hB : 0 < (((q : ℝ) + 1) / q) ^ n := pow_pos (div_pos (by linarith only [hq']) (by linarith only [hq'])) n
  have hc : 0 ≤ ((q : ℝ) - 1) / (q + 1) * n :=
    mul_nonneg (div_nonneg (by linarith only [hq']) (by linarith only [hq'])) hn'.le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (((q : ℝ) ^ 2 + 1) / 2) ^ (2 / (n : ℝ)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact Real.rpow_pos_of_pos hb0 _
  have hxn : x ^ n = (((q : ℝ) ^ 2 + 1) / 2) ^ 2 := by
    calc x ^ n = x ^ (n : ℝ) := (Real.rpow_natCast x n).symm
      _ = (((q : ℝ) ^ 2 + 1) / 2) ^ (2 / (n : ℝ) * n) := by rw [hx, ← Real.rpow_mul hb0.le]
      _ = (((q : ℝ) ^ 2 + 1) / 2) ^ ((2 : ℕ) : ℝ) := by rw [div_mul_cancel₀ _ hn'.ne', Nat.cast_ofNat]
      _ = (((q : ℝ) ^ 2 + 1) / 2) ^ 2 := Real.rpow_natCast _ 2
  have hlog : Real.log x = 2 / n * Real.log (((q : ℝ) ^ 2 + 1) / 2) := by rw [hx, Real.log_rpow hb0]
  -- Jensen's inequality
  have hJ := RandomSchedule.exp_neg_mean_mul_log_le X List.length hx0
  have hu : (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * X.mean (fun S => (S.length : ℝ)) / n) =
      Real.exp (-((X.mean fun S => (S.length : ℝ)) * Real.log x)) := by
    have hu1 : 2 / ((q : ℝ) ^ 2 + 1) = (((q : ℝ) ^ 2 + 1) / 2)⁻¹ := (inv_div _ _).symm
    rw [hu1, Real.rpow_def_of_pos (inv_pos.2 hb0), Real.log_inv, hlog]
    congr 1
    ring
  -- the mean over the schedule
  have hE0 : 0 ≤ X.mean fun S => (x ^ S.length)⁻¹ := X.mean_nonneg fun S => inv_nonneg.2 (pow_nonneg hx0.le _)
  have hL : (2 - ρ ^ n) * ((((q : ℝ) + 1) / q) ^ n * (1 + ((q : ℝ) - 1) / (q + 1) * n *
      X.mean fun S => (x ^ S.length)⁻¹)) ≤ X.mean fun S => ∑ A, schedAct (q : ℝ) S (fun _ => 1) A := by
    have e : (X.mean fun S => (2 - ρ ^ n) * ((((q : ℝ) + 1) / q) ^ n * (1 + ((q : ℝ) - 1) / (q + 1) * n *
        (x ^ S.length)⁻¹))) = (2 - ρ ^ n) * ((((q : ℝ) + 1) / q) ^ n * (1 + ((q : ℝ) - 1) / (q + 1) * n *
          X.mean fun S => (x ^ S.length)⁻¹)) := by
      rw [X.mean_const_mul, X.mean_const_mul, X.mean_add, X.mean_const, X.mean_const_mul]
    rw [← e]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : X.prob ω = 0
    · simp only [h0, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left (le_sum_schedAct hq' (fun i => ?_) hρ0.le hρ1 hρ2 hx0 hxn) (X.prob_nonneg ω)
      obtain ⟨j, hj⟩ := hT ω h0 i
      exact ⟨(X.sched ω).get j, List.get_mem _ _, hj⟩
  have hfin := le_three_mul hB hρ hε1 (mul_nonneg hc hE0) (hL.trans (mean_sum_schedAct_le hn hq hk hε0.le h))
  rw [hu]
  exact (mul_le_mul_of_nonneg_left hJ hc).trans hfin

/-- **Every circuit, depth.** -/
theorem relativeDepthLowerSharp : RelativeDepthLowerSharp := by
  intro n q k T X ε hq hn hk hT hε1 hρ h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hε0 : 0 < ε := relEps_pos hq' hρ
  have h1 := relativeGatesLowerSharp n q k X ε hq hn hk (fun ω h0 => (hT ω h0).1) hε1 hρ h
  have hc : 0 ≤ ((q : ℝ) - 1) / (q + 1) * n :=
    mul_nonneg (div_nonneg (by linarith only [hq']) (by linarith only [hq'])) hn'.le
  have hD : (2 : ℝ) < (q : ℝ) ^ 2 + 1 := by nlinarith only [hq']
  have hb : 1 < ((q : ℝ) ^ 2 + 1) / 2 := (one_lt_div two_pos).2 hD
  -- `T` layers have at most `n T / 2` gates
  have hm : 2 * X.mean (fun S => (S.length : ℝ)) / n ≤ T := by
    have e : (X.mean fun _ => (T : ℝ) * n) = (T : ℝ) * n := X.mean_const _
    rw [div_le_iff₀ hn', ← X.mean_const_mul, ← e]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h0 : X.prob ω = 0
    · simp only [h0, zero_mul, le_refl]
    · refine mul_le_mul_of_nonneg_left ?_ (X.prob_nonneg ω)
      have h2 : 2 * (X.sched ω).length ≤ T * n := by
        rw [← RelativeMixed.sum_siteGates]
        calc ∑ v, siteGates v (X.sched ω) ≤ ∑ _v : Fin n, T :=
              Finset.sum_le_sum fun v _ => siteGates_le_of_isLayered v (hT ω h0).2
          _ = T * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      change 2 * ((X.sched ω).length : ℝ) ≤ (T : ℝ) * n
      exact_mod_cast h2
  have hu0 : 0 < 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hu1 : 2 / ((q : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 hD.le
  have h3 := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hm
  have hv : (2 / ((q : ℝ) ^ 2 + 1)) ^ (T : ℝ) = ((((q : ℝ) ^ 2 + 1) / 2) ^ T)⁻¹ := by
    rw [Real.rpow_natCast, ← inv_pow, inv_div]
  rw [hv] at h3
  have h4 := log_sub_log_le hq' hn' hε0 (pow_pos (by linarith only [hb]) T)
    ((mul_le_mul_of_nonneg_left h3 hc).trans h1)
  rw [Real.log_pow] at h4
  rw [div_le_iff₀ (Real.log_pos hb)]
  exact h4

/-- **Fixed circuits.** -/
theorem relativeDepthLowerCircuit : RelativeDepthLowerCircuit := by
  intro n q k L T S ε hq hn hk hS hT hε1 hρ h
  have hS' : EveryTouched (List.ofFn S).get := (Boundary.apply_get_ofFn S fun _ R => EveryTouched R).mpr hS
  have hT' : IsLayered (List.ofFn S).get T := (Boundary.apply_get_ofFn S fun _ R => IsLayered R T).mpr hT
  refine relativeDepthLowerSharp n q k T (RandomSchedule.fixed (List.ofFn S)) ε hq hn hk (fun _ _ => ⟨hS', hT'⟩) hε1 hρ
    ((isRelativeDesign_scheduleLaw_iff (q := q) (by omega) _ k ε).2 ?_)
  rw [randLaw_fixed]
  exact (isRelativeDesign_circuitLaw_iff (q := q) (by omega) S k ε).1 h

/-- **Random perfect matchings.** -/
theorem relativeDepthLowerMatchings : RelativeDepthLowerMatchings := by
  intro n q k T ε hq hn hne hk hT hε1 hρ h
  refine relativeDepthLowerSharp n q k T (matchingSchedule n T) ε hq hn hk
    (fun σ _ => ⟨fun x => ?_, isLayered_matchSched σ⟩) hε1 hρ h
  obtain ⟨e, he, h1⟩ := exists_mem_matchLayer hne (σ ⟨0, hT⟩) x
  have hmem : e ∈ matchSched σ := List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
  exact ⟨i, by change ((matchSched σ).get i).1.1 = x ∨ ((matchSched σ).get i).1.2 = x; rw [hi]; exact h1⟩

end StrongKDesign

end
