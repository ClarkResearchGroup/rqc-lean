import Designs.LowerBounds.ChainDepth.DomainWall
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Designs.TwoCopies.Criteria.CriteriaProof
import Results.LowerBounds.ChainDepth

/-!
# Strong additive designs on the open chain: depth at least `n / v - O(√n)`

The statements are in `Results/LowerBounds/ChainDepth.lean`; `v = (q² − 1)/(q² + 1)`.

A strong design with error `ε` bounds every two-query advantage by `ε`, so by the influence criterion (`influenceLower`)
the first site influences the last one by at least `3/4 − ε`. The influence is the probability that the voter model started
at the first site contains the last site at the end. By `ChainWall.ex_le_of_isLayered` with the weight `exp ((m − n) s)` it
is at most `(p exp s + (1 − p) exp (−s))^T exp (−(n − 1) s)` for every `s ≥ 0`, and the factor of one layer is at most
`exp (v s + s²/2)`. The best `s` gives the bound.

## Main results

* **`chainDepthLower : ChainDepthLower`**, **`brickworkDepthLower : BrickworkDepthLower`**.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

namespace ChainWall

variable {n q : ℕ}

/-! ## The factor of one layer -/

theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hmono : MonotoneOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
      (f' := fun x => x * Real.sinh x) (fun x _ => ?_) fun x hx => ?_
    · have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp
    · have hx0 : 0 ≤ x := interior_subset hx
      exact mul_nonneg hx0 (Real.sinh_nonneg_iff.2 hx0)
  have := hmono Set.self_mem_Ici hu hu
  simpa using this

/-- `p = (1 + v)/2`. -/
theorem coefP_eq_half (q : ℕ) :
    coefP q = (1 + ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1)) / 2 := by
  have h1 : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 - 1 := div_mul_cancel₀ _ h1
  have h3 : coefP q * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := by
    unfold coefP
    exact div_mul_cancel₀ _ h1
  generalize ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = v at h2 ⊢
  refine mul_right_cancel₀ h1 ?_
  linear_combination h3 - h2 / 2

theorem speed_nonneg (hq : 1 ≤ q) : 0 ≤ ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by nlinarith only [hq']) (by positivity)

/-- The factor of one layer for the weight `exp (m s)`. -/
def expFactor (q : ℕ) (s : ℝ) : ℝ := coefP q * Real.exp s + (1 - coefP q) * Real.exp (-s)

theorem expFactor_nonneg (q : ℕ) (s : ℝ) : 0 ≤ expFactor q s :=
  add_nonneg (mul_nonneg (Coins.coefP_nonneg q) (Real.exp_pos _).le)
    (mul_nonneg (Coins.one_sub_coefP_nonneg q) (Real.exp_pos _).le)

theorem one_le_expFactor (hq : 1 ≤ q) {s : ℝ} (hs : 0 ≤ s) : 1 ≤ expFactor q s := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) (Coins.coefP_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Coins.one_sub_coefP_nonneg q)
  have h3 : 0 ≤ 2 * coefP q - 1 := by
    have h := speed_nonneg hq
    have h' := coefP_eq_half q
    generalize ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = v at h h'
    linarith only [h, h']
  have h4 := mul_nonneg h3 hs
  unfold expFactor
  linarith only [h1, h2, h4]

/-- `p exp s + (1 - p) exp (-s) = cosh s + v sinh s ≤ exp (v s + s²/2)`. -/
theorem expFactor_le (hq : 1 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    expFactor q s ≤ Real.exp (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * s + s ^ 2 / 2) := by
  have hv := speed_nonneg hq
  have hp := coefP_eq_half q
  generalize ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = v at hv hp ⊢
  have e1 : expFactor q s = Real.cosh s + v * Real.sinh s := by
    unfold expFactor
    rw [hp, Real.cosh_eq, Real.sinh_eq]
    ring
  have h1 : v * Real.sinh s ≤ v * (s * Real.cosh s) := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hs) hv
  have h2 : 1 + v * s ≤ Real.exp (v * s) := by
    have h := Real.add_one_le_exp (v * s)
    linarith only [h]
  have h3 : 0 ≤ 1 + v * s := by
    have h := mul_nonneg hv hs
    linarith only [h]
  calc expFactor q s = Real.cosh s + v * Real.sinh s := e1
    _ ≤ Real.cosh s + v * (s * Real.cosh s) := add_le_add le_rfl h1
    _ = Real.cosh s * (1 + v * s) := by ring
    _ ≤ Real.exp (s ^ 2 / 2) * Real.exp (v * s) :=
        mul_le_mul (Real.cosh_le_exp_half_sq s) h2 h3 (Real.exp_pos _).le
    _ = Real.exp (v * s + s ^ 2 / 2) := by rw [← Real.exp_add, add_comm (s ^ 2 / 2)]

/-! ## The exponential weight -/

/-- The weight `exp ((m - n) s)` of the wall at `m`. -/
def expWeight (n : ℕ) (s : ℝ) (m : ℕ) : ℝ := Real.exp (((m : ℝ) - n) * s)

theorem expWeight_succ (n : ℕ) (s : ℝ) (m : ℕ) : expWeight n s (m + 1) = Real.exp s * expWeight n s m := by
  unfold expWeight
  rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem expWeight_eq_succ (n : ℕ) (s : ℝ) (m : ℕ) : expWeight n s m = Real.exp (-s) * expWeight n s (m + 1) := by
  unfold expWeight
  rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- The probability that the wall started at the first bond is at the end of the chain after `T` layers. -/
theorem ex_last_le (hq : 1 ≤ q) {S : List (Edge n)} {T : ℕ} (hS : IsLayered S.get T) (hch : OnChain S) {s : ℝ}
    (hs : 0 ≤ s) {last : Fin n} (hlast : last.1 + 1 = n) :
    Coins.ex q S (leftSites n 1) (fun D => if last ∈ D then (1 : ℝ) else 0) ≤
      expFactor q s ^ T * expWeight n s 1 := by
  refine ex_le_of_isLayered q (expFactor_nonneg q s) (φ := expWeight n s) (fun m _ => ?_) (fun m hm _ => ?_)
    (fun m hm => ?_) hS hch (by omega)
  · exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_expFactor hq hs)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, expWeight_succ n s (k + 1), expWeight_eq_succ n s k]
    unfold expFactor
    exact le_of_eq (by ring)
  · show (if last ∈ leftSites n m then (1 : ℝ) else 0) ≤ expWeight n s m
    by_cases h : last ∈ leftSites n m
    · rw [ite_eq_left h]
      rw [mem_leftSites] at h
      have hmn : m = n := by omega
      refine le_of_eq ?_
      unfold expWeight
      rw [hmn, sub_self, zero_mul, Real.exp_zero]
    · rw [ite_eq_right h]
      exact (Real.exp_pos _).le

/-! ## The choice of the exponent -/

/-- If `N s ≤ T (v s + s²/2) + l` for all `s > 0`, then `v T ≥ N - √(2 N l / v)`. The proof uses `s = v r / N`. -/
theorem le_of_forall_exponent {N v l T r : ℝ} (hN : 0 < N) (hv : 0 < v) (hl : 0 < l) (hr : 0 < r)
    (hr2 : v * r ^ 2 = 2 * N * l) (h : ∀ s : ℝ, 0 < s → N * s ≤ T * (v * s + s ^ 2 / 2) + l) :
    N - r ≤ v * T := by
  have hs := h (v * r / N) (div_pos (mul_pos hv hr) hN)
  have e1 : N * (v * r / N) = v * r := mul_div_cancel₀ _ hN.ne'
  have e2 : (v * r / N) ^ 2 / 2 = v * l / N := by
    have h1 : (v * r / N) ^ 2 / 2 = v * (v * r ^ 2) / (2 * N ^ 2) := by
      rw [div_pow, div_div, mul_comm (N ^ 2) 2]
      congr 1
      ring
    rw [h1, hr2, div_eq_div_iff (by positivity) hN.ne']
    ring
  have e3 : T * (v * (v * r / N) + v * l / N) = v * T * (v * r + l) / N := by ring
  rw [e1, e2, e3] at hs
  have h3 : v * r * N ≤ v * T * (v * r + l) + l * N := by
    have h4 := mul_le_mul_of_nonneg_right hs hN.le
    rwa [add_mul, div_mul_cancel₀ _ hN.ne'] at h4
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < v * r + l := add_pos (mul_pos hv hr) hl
  have h5 : v * T * (v * r + l) < (N - r) * (v * r + l) := mul_lt_mul_of_pos_right hlt hpos
  have h6 : (N - r) * (v * r + l) = v * r * N + N * l - v * r ^ 2 - r * l := by ring
  have h7 : 0 < r * l := mul_pos hr hl
  rw [h6, hr2] at h5
  linarith only [h3, h5, h7]

/-- The influence of the first site on the last one, for every exponent `s ≥ 0`. -/
theorem voterInfluence_le (hq : 1 ≤ q) {X : RandomSchedule n} {T : ℕ}
    (hX : ∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) {first last : Fin n} (hfirst : first.1 = 0)
    (hlast : last.1 + 1 = n) {s : ℝ} (hs : 0 ≤ s) :
    X.voterInfluence q last first ≤
      Real.exp (T * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * s + s ^ 2 / 2) + (1 - (n : ℝ)) * s) := by
  have h1 : X.voterInfluence q last first ≤ expFactor q s ^ T * expWeight n s 1 := by
    refine mean_le_of_forall X (f := fun S => Coins.ex q S {first} fun D => if last ∈ D then (1 : ℝ) else 0)
      fun ω => ?_
    have h := ex_last_le hq (hX ω).1 (hX ω).2 hs hlast
    rw [leftSites_one hfirst] at h
    exact h
  refine h1.trans ?_
  have h2 := pow_le_pow_left₀ (expFactor_nonneg q s) (expFactor_le hq hs) T
  rw [← Real.exp_nat_mul] at h2
  have h3 : expWeight n s 1 = Real.exp ((1 - (n : ℝ)) * s) := by
    unfold expWeight
    rw [Nat.cast_one]
  rw [Real.exp_add, h3]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end ChainWall

open ChainWall

/-- **Additive error on the open chain** (`ChainDepthLower`). -/
theorem chainDepthLower : ChainDepthLower := by
  intro n q k T X ε hn hq hk hε0 hε hX hdes
  have : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨first, hfirst⟩ : ∃ x : Fin n, x.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨last, hlast⟩ : ∃ x : Fin n, x.1 + 1 = n := ⟨⟨n - 1, by omega⟩, Nat.sub_add_cancel (by omega)⟩
  -- the influence of the first site on the last one
  have hP : 3 / 4 - ε ≤ X.voterInfluence q last first := by
    have hS : SErrLe (randLaw q X) k ε := (ApproxDesign.isStrongDesign_scheduleLaw_iff X k ε).1 hdes
    have hS2 : SErrLe (randLaw q X) 2 ε := fun r hr w => hS r (hr.trans hk) w
    obtain ⟨a, ha⟩ := exists_notScalar hq
    obtain ⟨x, hx⟩ := influenceLower n q hq hn X a ha Query.fwd Query.adj (by decide) last first
    have h1 := hx.trans (sErrLe_randLaw_two_iff.1 hS2 Query.fwd Query.adj _ x)
    rw [X.influence_eq_voterInfluence hq ha] at h1
    have h2 := haar_ge hq hn
    linarith only [h1, h2]
  have hc0 : 0 < 3 / 4 - ε := by linarith only [hε]
  have hQ1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith only [hq']
  have hQ2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hN : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hl : 0 < Real.log (1 / (3 / 4 - ε)) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hc0]
    linarith only [hε0]
  have hv : 0 < ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) := div_pos hQ1 hQ2
  have hw : 0 < ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) := div_pos hQ2 hQ1
  have hvw : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) = 1 := by
    rw [div_mul_div_comm, mul_comm ((q : ℝ) ^ 2 + 1) ((q : ℝ) ^ 2 - 1), div_self (mul_pos hQ1 hQ2).ne']
  have hexp : ∀ s : ℝ, 0 < s → ((n : ℝ) - 1) * s ≤
      T * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * s + s ^ 2 / 2) + Real.log (1 / (3 / 4 - ε)) := by
    intro s hs
    have h1 := Real.log_le_log hc0 (hP.trans (voterInfluence_le hq1 hX hfirst hlast hs.le))
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    generalize (T : ℝ) * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * s + s ^ 2 / 2) = A at h1 ⊢
    linarith only [h1]
  have hrad : 0 < 2 * ((n : ℝ) - 1) * Real.log (1 / (3 / 4 - ε)) * (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) :=
    mul_pos (mul_pos (mul_pos two_pos hN) hl) hw
  refine le_of_forall_exponent hN hv hl (Real.sqrt_pos.2 hrad) ?_ hexp
  rw [Real.sq_sqrt hrad.le]
  generalize ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = v at hvw ⊢
  generalize ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1) = w at hvw ⊢
  linear_combination (2 * ((n : ℝ) - 1) * Real.log (1 / (3 / 4 - ε))) * hvw

/-- **Additive error, one-dimensional brickwork** (`BrickworkDepthLower`). -/
theorem brickworkDepthLower : BrickworkDepthLower := by
  intro n q k s T ε hn hq hk hε0 hε h
  have hlaw : ApproxDesign.IsStrongDesign
      (ApproxDesign.scheduleLaw q (RandomSchedule.fixed (chainBrickwork n s T))) k ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact h
  exact chainDepthLower n q k T (RandomSchedule.fixed (chainBrickwork n s T)) ε hn hq hk hε0 hε
    (fun _ => ⟨isLayered_chainBrickwork n s T, onChain_chainBrickwork n s T⟩) hlaw

end StrongKDesign

end
