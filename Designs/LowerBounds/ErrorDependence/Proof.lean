import Designs.CutBounds.ManyCuts
import Designs.LowerBounds.AdditiveInK.Proof
import Designs.LowerBounds.ErrorDependence.SwapMean
import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.RelativeDepth.MeanGates
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Model.Compose
import Designs.Model.RandomSchedule
import Designs.Operational.Strong
import Designs.TwoCopies.Criteria.ScheduleAverages
import Mathlib.Analysis.Complex.ExponentialBounds
import Results.LowerBounds.GateCount

/-!
# Weak additive error `ε` needs order `log (1/ε)` gates at every site

Statements in `Results/LowerBounds/GateCount.lean`.

## Proof

The test is the one of `Designs/LowerBounds/GateCount/`: input `|0…0⟩` on two copies, measure the swap of the two copies
of every site. The mean of the sign at the site `v` differs by at most `2 ε` between the circuit and Haar
(`tv_siteTest_le`, `sum_mul_sub_le_two_tv`). For a fixed list of gates with `t_v` gates at `v` it exceeds the Haar mean
by at least `(1/3) (q/(q²+1))^(2 t_v)` (`pow_le_pull_sub`), so `𝔼 (q + 1/q)^(−2 t_v) ≤ 6 ε`. Jensen's inequality bounds
`𝔼 t_v`, and summing over `v` bounds the number of all gates. For the dependence on `n` and `ε` together this is added
to `gateCount_of_weakErrLe`.

## Main results

* `siteGatesError_of_weakErrLe`, `depthError_of_weakErrLe`, `gateCountError_of_weakErrLe`: the bounds from the error
  against parallel queries.
* `siteGatesErrorLower : SiteGatesErrorLower`, `siteGatesErrorLowerFixed : SiteGatesErrorLowerFixed`.
* `weakDepthErrorLower : WeakDepthErrorLower`; `weakDepthError_fixed`, `weakDepthError_matching`: the cases of a fixed
  layered schedule and of random matchings.
* `gateCountErrorLower : GateCountErrorLower`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign

open ScaleChain GateCount

variable {n q : ℕ}

namespace GateCount

/-! ## The mean sign at one site -/

theorem siteDeg_eq_siteGates (v : Fin n) (S : List (Edge n)) : siteDeg S v = siteGates v S := by
  unfold siteDeg siteGates
  refine List.countP_congr fun e _ => ?_
  simp only [decide_eq_true_eq]
  exact or_congr eq_comm eq_comm

/-- The means of a function with values in `[−1, 1]` differ by at most twice the total variation distance. -/
theorem sum_mul_sub_le_two_tv {Ω : Type*} [Fintype Ω] (f P Q : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ x, f x * P x - ∑ x, f x * Q x ≤ 2 * tv P Q := by
  have h : ∑ x, (f x * P x - f x * Q x) ≤ ∑ x, |P x - Q x| := by
    refine sum_le_sum fun x _ => ?_
    calc f x * P x - f x * Q x = f x * (P x - Q x) := by ring
      _ ≤ |f x * (P x - Q x)| := le_abs_self _
      _ = |f x| * |P x - Q x| := abs_mul _ _
      _ ≤ |P x - Q x| := mul_le_of_le_one_left (abs_nonneg _) (hf x)
  rw [sum_sub_distrib] at h
  unfold tv
  linarith only [h]

/-- `(q + 1/q)⁻¹ = q/(q² + 1)`. -/
theorem inv_add_one_div (hq : 2 ≤ q) : ((q : ℝ) + 1 / q)⁻¹ = (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h1 : 1 / (q : ℝ) * q = 1 := one_div_mul_cancel hq0
  have h2 : (q : ℝ) + 1 / q = ((q : ℝ) ^ 2 + 1) / q := by
    rw [eq_div_iff hq0]
    linear_combination h1
  rw [h2, inv_div]

/-- **Gates at a site, from the two-copy error.** `𝔼 (q + 1/q)^(−2 t_v) ≤ 6 ε`. -/
theorem mean_pow_siteGates_le (hq : 2 ≤ q) (hn : 3 ≤ n) (X : RandomSchedule n) {ε : ℝ}
    (herr : ParErrLe (randLaw q X) 2 0 ε) (v : Fin n) :
    X.mean (fun S => (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) ≤ 6 * ε := by
  have : NeZero q := ⟨by omega⟩
  set P : (Fin n → Bool) → ℝ := fun s => X.mean fun l => signLaw (listState q l) s
  set Q : (Fin n → Bool) → ℝ := signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) with hQ
  have htv : tv P Q ≤ ε := tv_siteTest_le X herr
  -- the mean sign at `v` under Haar and under the circuit
  have hsumQ : ∑ s, chiB {v} (patSet s) * Q s = haarSwap n q 1 := by
    rw [hQ, haar_mean hq (by omega), card_singleton]
  have hpull : ∀ l : List (Edge n), ∑ s, chiB {v} (patSet s) * signLaw (listState q l) s =
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse {v} := by
    intro l
    have h := trace_wallOp_listState hq l.reverse {v}
    rw [List.reverse_reverse] at h
    rw [sum_chiB_signLaw]
    exact h
  have hsumP : ∑ s, chiB {v} (patSet s) * P s =
      X.mean fun l => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse {v} := by
    calc ∑ s, chiB {v} (patSet s) * P s
        = ∑ s, X.mean (fun l => chiB {v} (patSet s) * signLaw (listState q l) s) :=
          sum_congr rfl fun s _ => (X.mean_const_mul (chiB {v} (patSet s)) fun l => signLaw (listState q l) s).symm
      _ = X.mean (fun l => ∑ s, chiB {v} (patSet s) * signLaw (listState q l) s) :=
          (X.mean_sum univ fun s l => chiB {v} (patSet s) * signLaw (listState q l) s).symm
      _ = X.mean fun l => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse {v} := by simp only [hpull]
  have hchi : ∀ s : Fin n → Bool, |chiB {v} (patSet s)| ≤ 1 := by
    intro s
    rw [chiB, prod_singleton, abs_sgn]
  have h1 : ∑ s, chiB {v} (patSet s) * P s - ∑ s, chiB {v} (patSet s) * Q s ≤ 2 * tv P Q :=
    sum_mul_sub_le_two_tv (fun s => chiB {v} (patSet s)) P Q hchi
  rw [hsumP, hsumQ] at h1
  -- the lower bound for each list of gates
  have hv : ({v} : Finset (Fin n)) ≠ univ := by
    intro h
    have h2 := congrArg Finset.card h
    rw [card_singleton, card_univ, Fintype.card_fin] at h2
    omega
  have h3 : ∀ S : List (Edge n), haarSwap n q 1 + 1 / 3 * (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹ ≤
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) S.reverse {v} := by
    intro S
    have h4 := pow_le_pull_sub hq hn v S.reverse 0 {v} (mem_singleton_self v) hv (card_singleton v)
    rw [siteDeg_reverse, siteDeg_eq_siteGates, card_singleton, add_zero, ← inv_add_one_div hq, inv_pow] at h4
    rw [inv_add_one_div hq] at h4
    linarith only [h4]
  have h5 : haarSwap n q 1 + 1 / 3 * X.mean (fun S => (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) ≤
      X.mean fun S => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) S.reverse {v} := by
    calc haarSwap n q 1 + 1 / 3 * X.mean (fun S => (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹)
        = X.mean (fun _ => haarSwap n q 1) +
            X.mean (fun S => 1 / 3 * (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) := by
          rw [X.mean_const, X.mean_const_mul (1 / 3)]
      _ = X.mean (fun S => haarSwap n q 1 + 1 / 3 * (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) :=
          (X.mean_add (fun _ => haarSwap n q 1)
            fun S => 1 / 3 * (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹).symm
      _ ≤ X.mean fun S => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) S.reverse {v} := X.mean_mono h3
  linarith only [h1, h5, htv]

/-! ## Logarithms -/

theorem log_six_le : Real.log 6 ≤ 2 := by
  have h1 : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 2
  have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2] at h1
  have h3 : (6 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num) h1
  calc Real.log 6 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
    _ = 2 := Real.log_exp 2

theorem log_add_one_div_pos (hq : 2 ≤ q) : 0 < Real.log ((q : ℝ) + 1 / q) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : 0 < 1 / (q : ℝ) := one_div_pos.2 (by linarith only [hqr])
  exact Real.log_pos (by linarith only [hqr, h])

theorem log_add_one_div_le (hq : 2 ≤ q) : Real.log ((q : ℝ) + 1 / q) ≤ Real.log ((q : ℝ) ^ 2 + 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hqr]
  have h : 0 < 1 / (q : ℝ) := one_div_pos.2 hq0
  have h1 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq0).2 (by linarith only [hqr])
  exact Real.log_le_log (by linarith only [hq0, h]) (by nlinarith only [hqr, h1])

theorem log_half_le (hq : 2 ≤ q) :
    0 < Real.log (((q : ℝ) ^ 2 + 1) / 2) ∧ Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ Real.log ((q : ℝ) ^ 2 + 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hD : 0 < (q : ℝ) ^ 2 + 1 := by positivity
  exact ⟨Real.log_pos (by nlinarith only [hqr]), Real.log_le_log (half_pos hD) (half_le_self hD.le)⟩

/-- **Jensen's inequality** applied to `mean_pow_siteGates_le`. -/
theorem exp_neg_mean_siteGates_le (hq : 2 ≤ q) (hn : 3 ≤ n) (X : RandomSchedule n) {ε : ℝ}
    (herr : ParErrLe (randLaw q X) 2 0 ε) (v : Fin n) :
    Real.exp (-((X.mean fun S => (siteGates v S : ℝ)) * (2 * Real.log ((q : ℝ) + 1 / q)))) ≤ 6 * ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hx : 0 < (q : ℝ) + 1 / q := add_pos hq0 (one_div_pos.2 hq0)
  have h := RandomSchedule.exp_neg_mean_mul_log_le X (siteGates v) (pow_pos hx 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  simp only [← pow_mul] at h
  exact h.trans (mean_pow_siteGates_le hq hn X herr v)

/-- The error is positive. -/
theorem pos_of_parErrLe_two (hq : 2 ≤ q) (hn : 3 ≤ n) (X : RandomSchedule n) {ε : ℝ}
    (herr : ParErrLe (randLaw q X) 2 0 ε) : 0 < ε := by
  have h := (Real.exp_pos _).trans_le (exp_neg_mean_siteGates_le hq hn X herr ⟨0, by omega⟩)
  linarith only [h]

theorem log_le_mean_siteGates (hq : 2 ≤ q) (hn : 3 ≤ n) (X : RandomSchedule n) {ε : ℝ}
    (herr : ParErrLe (randLaw q X) 2 0 ε) (v : Fin n) :
    Real.log (1 / (6 * ε)) ≤ 2 * Real.log ((q : ℝ) + 1 / q) * X.mean fun S => (siteGates v S : ℝ) := by
  have h := Real.log_le_log (Real.exp_pos _) (exp_neg_mean_siteGates_le hq hn X herr v)
  rw [Real.log_exp] at h
  rw [one_div (6 * ε), Real.log_inv]
  linarith only [h]

end GateCount

/-! ## The bounds from the error against parallel queries -/

/-- **Gates at every site**, from the error against parallel queries: the three bounds of `SiteGatesErrorLower`. -/
theorem siteGatesError_of_weakErrLe (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hw : WeakErrLe (randLaw q X) k ε) :
    (∀ v : Fin n, X.mean (fun S => (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) ≤ 6 * ε) ∧
    (∀ v : Fin n, Real.log (1 / (6 * ε)) ≤
      2 * Real.log ((q : ℝ) + 1 / q) * X.mean fun S => (siteGates v S : ℝ)) ∧
    (n : ℝ) * Real.log (1 / (6 * ε)) ≤ 4 * Real.log ((q : ℝ) + 1 / q) * X.mean fun S => (S.length : ℝ) := by
  have herr : ParErrLe (randLaw q X) 2 0 ε := hw 2 hk
  have hsite := log_le_mean_siteGates hq hn X herr
  refine ⟨mean_pow_siteGates_le hq hn X herr, hsite, ?_⟩
  have h := sum_le_sum (s := univ) fun v _ => hsite v
  have h2 : (fun S : List (Edge n) => ∑ v, (siteGates v S : ℝ)) = fun S => 2 * (S.length : ℝ) := by
    funext S
    exact_mod_cast RelativeMixed.sum_siteGates S
  rw [← mul_sum, ← X.mean_sum, h2, X.mean_const_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- **Gate count: growth with `n` and `ε`**, from the error against parallel queries. -/
theorem gateCountError_of_weakErrLe (n q k L : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hn : 3 ≤ n)
    (hk : 2 ≤ k) (hε : ε ≤ 1 / 4) (hlen : ∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L)
    (hw : WeakErrLe (randLaw q X) k ε) :
    (n : ℝ) * (Real.log (n / ε) - 11) / (8 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ L := by
  have hε0 : 0 < ε := pos_of_parErrLe_two hq hn X (hw 2 hk)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmu0 := log_add_one_div_pos hq
  have hmu := log_add_one_div_le hq
  have h1 := (siteGatesError_of_weakErrLe n q k X ε hq hn hk hw).2.2
  have h2 := gateCount_of_weakErrLe n q k L hq hk X hlen fun p hp => parErrLe_mono (hw p hp) hε
  set lam := Real.log ((q : ℝ) ^ 2 + 1)
  set mu := Real.log ((q : ℝ) + 1 / q)
  have hlam0 : 0 < lam := hmu0.trans_le hmu
  have hhalf := mul_le_mul_of_nonneg_left (log_half_le hq).2 (Nat.cast_nonneg (α := ℝ) L)
  -- the part with `log (1/ε)`
  have hmean : X.mean (fun S => (S.length : ℝ)) ≤ L :=
    mean_le_of_prob_ne_zero X fun ω h0 => Nat.cast_le.2 (hlen ω h0)
  have h3 : 4 * mu * X.mean (fun S => (S.length : ℝ)) ≤ 4 * mu * L :=
    mul_le_mul_of_nonneg_left hmean (by linarith only [hmu0])
  have h4 : 4 * mu * (L : ℝ) ≤ 4 * lam * L :=
    mul_le_mul_of_nonneg_right (by linarith only [hmu]) (Nat.cast_nonneg L)
  have hlog : Real.log (1 / (6 * ε)) = -(Real.log 6 + Real.log ε) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hε0.ne']
  rw [hlog] at h1
  -- the part with `log n`
  rw [div_le_iff₀ (mul_pos (by norm_num) (log_half_le hq).1)] at h2
  have h5 : 0 ≤ (n : ℝ) * (2 - Real.log 6) := mul_nonneg hn0.le (sub_nonneg.2 log_six_le)
  rw [div_le_iff₀ (by linarith only [hlam0]), Real.log_div hn0.ne' hε0.ne']
  linarith only [h1, h2, h3, h4, h5, hhalf]

/-- **Depth: growth with `n` and `ε`**, from the error against parallel queries. -/
theorem depthError_of_weakErrLe (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hX : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) (hw : WeakErrLe (randLaw q X) k ε) :
    Real.log (1 / (6 * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ T ∧
      (ε ≤ 1 / 4 → (Real.log (n / ε) - 11) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T) := by
  have hε0 : 0 < ε := pos_of_parErrLe_two hq hn X (hw 2 hk)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmu0 := log_add_one_div_pos hq
  have hmu := log_add_one_div_le hq
  have hsite := (siteGatesError_of_weakErrLe n q k X ε hq hn hk hw).2.1 ⟨0, by omega⟩
  have hmean := mean_siteGates_le_of_isLayered X hX ⟨0, by omega⟩
  -- the part with `log (1/ε)`
  have h1 : Real.log (1 / (6 * ε)) ≤ 2 * Real.log ((q : ℝ) + 1 / q) * T :=
    hsite.trans (mul_le_mul_of_nonneg_left hmean (by linarith only [hmu0]))
  refine ⟨?_, fun hε => ?_⟩
  · rw [div_le_iff₀ (by linarith only [hmu0])]
    linarith only [h1]
  -- the part with `log n`: every schedule has at most `T n / 2` gates
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, 2 * L ≤ T * n ∧ ∀ m : ℕ, 2 * m ≤ T * n → m ≤ L :=
    ⟨T * n / 2, by omega, fun m hm => by omega⟩
  have h2 := gateCount_of_weakErrLe n q k L hq hk X
    (fun ω h0 => hL2 _ (OrderLower.two_mul_card_le_of_isLayered (hX ω h0)))
    fun p hp => parErrLe_mono (hw p hp) hε
  have hLr : 2 * (L : ℝ) ≤ T * n := by exact_mod_cast hL1
  set lam := Real.log ((q : ℝ) ^ 2 + 1)
  set mu := Real.log ((q : ℝ) + 1 / q)
  have hlam0 : 0 < lam := hmu0.trans_le hmu
  have hhalf := mul_le_mul_of_nonneg_left (log_half_le hq).2 (Nat.cast_nonneg (α := ℝ) L)
  rw [div_le_iff₀ (mul_pos (by norm_num) (log_half_le hq).1)] at h2
  have h3 : 2 * lam * (2 * (L : ℝ)) ≤ 2 * lam * (T * n) :=
    mul_le_mul_of_nonneg_left hLr (by linarith only [hlam0])
  have h4 : (n : ℝ) * (Real.log n - 9) ≤ n * (2 * lam * T) := by linarith only [h2, h3, hhalf]
  have h5 : Real.log n - 9 ≤ 2 * lam * T := le_of_mul_le_mul_left h4 hn0
  have h6 : 2 * mu * (T : ℝ) ≤ 2 * lam * T :=
    mul_le_mul_of_nonneg_right (by linarith only [hmu]) (Nat.cast_nonneg T)
  have hlog : Real.log (1 / (6 * ε)) = -(Real.log 6 + Real.log ε) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hε0.ne']
  rw [hlog] at h1
  rw [div_le_iff₀ (by linarith only [hlam0]), Real.log_div hn0.ne' hε0.ne']
  linarith only [h1, h5, h6, log_six_le]

/-! ## The theorems -/

/-- **Gates at every site** (`SiteGatesErrorLower`). -/
theorem siteGatesErrorLower : SiteGatesErrorLower := fun n q k X ε hq hn hk h =>
  siteGatesError_of_weakErrLe n q k X ε hq hn hk (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) h)

/-- A fixed schedule as a random schedule with one value. -/
theorem weakErrLe_fixed_of_isWeakDesign {k L : ℕ} (hq : 1 ≤ q) (S : Fin L → Edge n) {ε : ℝ}
    (h : ApproxDesign.IsWeakDesign (ApproxDesign.circuitLaw q S) k ε) :
    WeakErrLe (randLaw q (RandomSchedule.fixed (List.ofFn S))) k ε := by
  rw [randLaw_fixed]
  exact ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign hq h

/-- **Gates at every site, fixed schedules** (`SiteGatesErrorLowerFixed`). -/
theorem siteGatesErrorLowerFixed : SiteGatesErrorLowerFixed := by
  intro n q k L S ε hq hn hk h v
  have h1 := (siteGatesError_of_weakErrLe n q k (RandomSchedule.fixed (List.ofFn S)) ε hq hn hk
    (weakErrLe_fixed_of_isWeakDesign (by omega) S h)).2.1 v
  have hmean : (RandomSchedule.fixed (List.ofFn S)).mean (fun S => (siteGates v S : ℝ)) = siteGates v (List.ofFn S) :=
    RandomSchedule.mean_eq_const _ fun _ _ => rfl
  rw [hmean] at h1
  have hmu0 := log_add_one_div_pos hq
  rw [div_le_iff₀ (by linarith only [hmu0])]
  linarith only [h1]

/-- **Depth: growth with `n` and `ε`** (`WeakDepthErrorLower`). -/
theorem weakDepthErrorLower : WeakDepthErrorLower := fun n q k T X ε hq hn hk hX h =>
  depthError_of_weakErrLe n q k T X ε hq hn hk hX (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) h)

/-- **Depth, fixed schedules.** A schedule of `T` layers of disjoint gates on `n ≥ 3` sites that is a weak `k`-design,
`k ≥ 2`, with additive error `ε` has `T ≥ log(1/(6ε)) / (2 log(q + 1/q))`, and for `ε ≤ 1/4` also
`T ≥ (log(n/ε) − 11) / (4 log(q² + 1))`. -/
theorem weakDepthError_fixed (n q k L T : ℕ) (S : Fin L → Edge n) (ε : ℝ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hS : IsLayered S T) (h : ApproxDesign.IsWeakDesign (ApproxDesign.circuitLaw q S) k ε) :
    Real.log (1 / (6 * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ T ∧
      (ε ≤ 1 / 4 → (Real.log (n / ε) - 11) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T) := by
  have hS' : IsLayered (List.ofFn S).get T := by
    obtain ⟨layers, h1, h2, h3⟩ := hS
    exact ⟨layers, h1, h2, (List.ofFn_get _).trans h3⟩
  exact depthError_of_weakErrLe n q k T (RandomSchedule.fixed (List.ofFn S)) ε hq hn hk (fun _ _ => hS')
    (weakErrLe_fixed_of_isWeakDesign (by omega) S h)

/-- **Depth, random matchings.** `T` independent random maximum matchings of the complete graph on `n ≥ 3` sites that
form a weak `k`-design, `k ≥ 2`, with additive error `ε` have `T ≥ log(1/(6ε)) / (2 log(q + 1/q))`, and for `ε ≤ 1/4`
also `T ≥ (log(n/ε) − 11) / (4 log(q² + 1))`. -/
theorem weakDepthError_matching (n q k T : ℕ) (ε : ℝ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (h : ApproxDesign.IsWeakDesign (ApproxDesign.scheduleLaw q (matchingSchedule n T)) k ε) :
    Real.log (1 / (6 * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ T ∧
      (ε ≤ 1 / 4 → (Real.log (n / ε) - 11) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T) :=
  weakDepthErrorLower n q k T (matchingSchedule n T) ε hq hn hk (fun σ _ => isLayered_matchSched σ) h

/-- **Gate count: growth with `n` and `ε`** (`GateCountErrorLower`). -/
theorem gateCountErrorLower : GateCountErrorLower := fun n q k L X ε hq hn hk hε hlen h =>
  gateCountError_of_weakErrLe n q k L X ε hq hn hk hε hlen
    (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) h)

end StrongKDesign

end
