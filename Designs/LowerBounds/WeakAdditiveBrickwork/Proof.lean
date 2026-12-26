import Designs.LowerBounds.GateCount.Proof
import Designs.LowerBounds.WeakAdditiveBrickwork.Cuts
import Designs.Model.RandomSchedule
import Designs.Operational.Strong
import Designs.Strong.Relative.BrickworkNorm
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.TwoCopies.VoterReduction.MixedBound
import Results.LowerBounds.WeakAdditiveBrickwork

/-!
# Weak additive error on the open chain needs `log n / (2 log ((q² + 1)/(2q)))` layers

The statements are in `Results/LowerBounds/WeakAdditiveBrickwork.lean`.

The test is the site swap test of `Designs/LowerBounds/GateCount/` with another statistic: `F = ∑_k f_k`, the sum over
the `n - 1` cuts of the product of the signs to the left of the cut. By `Cuts.lean` its variance is at most `3 (n - 1)`
under the circuit and under Haar, its mean is at least `(n - 1) η^T` under the circuit, `η = 2q/(q²+1)`, and at most
`2` under Haar. Chebyshev's inequality gives `(1 - ε) n η^(2T) ≤ 112`.

## Main results

* `WeakChainLower.chain_finite_form`: the bound before taking logarithms.
* `chainWeakDepth_of_weakErrLe`, `brickworkWeakDepth_of_weakErrLe`: the bounds from the error against parallel queries.
* **`chainWeakDepthLower : ChainWeakDepthLower`**, **`brickworkWeakDepthLower : BrickworkWeakDepthLower`**.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain
open GateCount ChainWall

namespace WeakChainLower

variable {n q : ℕ}

/-! ## The statistic -/

/-- The sum over the `n - 1` cuts of the product of the signs to the left of the cut. -/
def cutSum (D : Finset (Fin n)) : ℝ := ∑ i : Fin (n - 1), chiB (leftSites n (i.1 + 1)) D

/-- The mean of `cutSum` under a law with the means `m` of the products of signs. -/
theorem cutSum_mean (P : (Fin n → Bool) → ℝ) (m : Finset (Fin n) → ℝ)
    (hm : ∀ B, ∑ s, chiB B (patSet s) * P s = m B) :
    ∑ s, cutSum (patSet s) * P s = ∑ i : Fin (n - 1), m (leftSites n (i.1 + 1)) := by
  simp only [cutSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hm _

/-- The variance of `cutSum` is at most `3 (n - 1)` if the covariances of the cuts decay. -/
theorem cutSum_variance_le (P : (Fin n → Bool) → ℝ) (m : Finset (Fin n) → ℝ)
    (hm : ∀ B, ∑ s, chiB B (patSet s) * P s = m B)
    (hcov : ∀ k l, k ≤ n → l ≤ n → m (between n k l) - m (leftSites n k) * m (leftSites n l) ≤
      (1 / 2 : ℝ) ^ ((k - l) + (l - k))) :
    ∑ s, cutSum (patSet s) ^ 2 * P s - (∑ i : Fin (n - 1), m (leftSites n (i.1 + 1))) ^ 2 ≤
      3 * ((n - 1 : ℕ) : ℝ) := by
  have h1 : ∑ s, cutSum (patSet s) ^ 2 * P s =
      ∑ p : Fin (n - 1) × Fin (n - 1), m (between n (p.1.1 + 1) (p.2.1 + 1)) := by
    simp only [cutSum, sq_sum_chiB, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => hm _
  rw [h1, sq, Finset.sum_mul_sum, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    hcov (i.1 + 1) (j.1 + 1) (by omega) (by omega)) ?_
  simp only [Nat.add_sub_add_right]
  refine le_trans (le_of_eq ?_) (sum_half_dist_le (n - 1))
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (n - 1), (1 / 2 : ℝ) ^ ((i - j) + (j - i))) (n - 1)]
  exact Finset.sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ ((i.1 - j) + (j - i.1))) (n - 1)

/-! ## Chebyshev's inequality for a mixture -/

/-- If `f` has variance at most `V` under `Q` and under every law `p S`, and its mean under every `p S` exceeds the one
under `Q` by at least `D > 0`, then the mixture of the `p S` is at distance at least `1 - 8 V / D²` from `Q`. -/
theorem one_sub_le_tv {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (X : RandomSchedule n) (p : List (Edge n) → Ω → ℝ)
    {Q : Ω → ℝ} (hp0 : ∀ ω x, 0 ≤ p (X.sched ω) x) (hp1 : ∀ ω, ∑ x, p (X.sched ω) x = 1) (hQ0 : ∀ x, 0 ≤ Q x)
    (hQ1 : ∑ x, Q x = 1) (f : Ω → ℝ) {V D : ℝ} (hD : 0 < D)
    (hVp : ∀ ω, ∑ x, f x ^ 2 * p (X.sched ω) x - (∑ x, f x * p (X.sched ω) x) ^ 2 ≤ V)
    (hVQ : ∑ x, f x ^ 2 * Q x - (∑ x, f x * Q x) ^ 2 ≤ V)
    (hgap : ∀ ω, ∑ x, f x * Q x + D ≤ ∑ x, f x * p (X.sched ω) x) :
    1 - 8 * V / D ^ 2 ≤ tv (fun x => X.mean fun S => p S x) Q := by
  set b := ∑ x, f x * Q x with hb
  set A : Finset Ω := univ.filter fun x => b + D / 2 ≤ f x with hA
  have hD2 : 0 < D / 2 := half_pos hD
  have hV : V / (D / 2) ^ 2 = 4 * V / D ^ 2 := by
    field_simp
    norm_num
  have h1 : ∑ x ∈ A, Q x ≤ 4 * V / D ^ 2 := by
    rw [← hV]
    refine sum_filter_le_of_variance hQ0 hQ1 f hb.symm hVQ hD2 A fun x hx => ?_
    have h := (Finset.mem_filter.1 hx).2
    exact le_trans (by linarith only [h]) (le_abs_self _)
  have h2 : ∀ ω, 1 - 4 * V / D ^ 2 ≤ ∑ x ∈ A, p (X.sched ω) x := by
    intro ω
    have h3 : ∑ x ∈ Aᶜ, p (X.sched ω) x ≤ 4 * V / D ^ 2 := by
      rw [← hV]
      refine sum_filter_le_of_variance (hp0 ω) (hp1 ω) f rfl (hVp ω) hD2 Aᶜ fun x hx => ?_
      have h : f x < b + D / 2 := by simpa [hA] using hx
      have hg := hgap ω
      rw [abs_sub_comm]
      exact le_trans (by linarith only [h, hg]) (le_abs_self _)
    have h4 := Finset.sum_add_sum_compl A (p (X.sched ω))
    rw [hp1 ω] at h4
    linarith only [h3, h4]
  have hsum : ∀ B : Finset Ω, ∑ x ∈ B, X.mean (fun S => p S x) = X.mean fun S => ∑ x ∈ B, p S x :=
    fun B => (X.mean_sum B fun x S => p S x).symm
  have h5 : 1 - 4 * V / D ^ 2 ≤ ∑ x ∈ A, X.mean fun S => p S x := by
    rw [hsum]
    exact ChainWall.le_mean_of_forall X (f := fun S => ∑ x ∈ A, p S x) h2
  have hP1 : ∑ x, X.mean (fun S => p S x) = 1 := by
    rw [hsum]
    exact le_antisymm (ChainWall.mean_le_of_forall X (f := fun S => ∑ x, p S x) fun ω => (hp1 ω).le)
      (ChainWall.le_mean_of_forall X (f := fun S => ∑ x, p S x) fun ω => (hp1 ω).ge)
  have h6 := sum_sub_le_tv hP1 hQ1 A
  have h7 : 8 * V / D ^ 2 = 4 * V / D ^ 2 + 4 * V / D ^ 2 := by ring
  linarith only [h1, h5, h6, h7]

/-! ## The bound -/

/-- **Finite form.** `(1 - ε) n (2q/(q²+1))^(2T) ≤ 112`. -/
theorem chain_finite_form (hq : 2 ≤ q) (hn : 2 ≤ n) {T : ℕ} (X : RandomSchedule n) {ε : ℝ} (hε : ε < 1)
    (hX : ∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) (herr : ParErrLe (randLaw q X) 2 0 ε) :
    (1 - ε) * n * (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (2 * T) ≤ 112 := by
  have : NeZero q := ⟨by omega⟩
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have ha : (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hqr]
  have hη0 : 0 ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have hη1 : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg ((q : ℝ) - 1)]
  have htv := tv_siteTest_le X herr
  have hε0 : 0 ≤ ε := (tv_nonneg _ _).trans htv
  -- the means of the products of signs
  have hmP : ∀ (l : List (Edge n)) (B : Finset (Fin n)), ∑ s, chiB B (patSet s) * signLaw (listState q l) s =
      pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse B := by
    intro l B
    have h := trace_wallOp_listState hq l.reverse B
    rw [List.reverse_reverse] at h
    rw [sum_chiB_signLaw]
    exact h
  have hmQ : ∀ B : Finset (Fin n), ∑ s, chiB B (patSet s) * signLaw (haarCE 2 0 Unit (pure (zeroTwo n q))) s =
      haarSwap n q B.card := haar_mean hq (by omega)
  have hVQ := cutSum_variance_le _ (fun B => haarSwap n q B.card) hmQ fun k l hk hl => haar_cov_le hq hk hl
  rw [← cutSum_mean _ (fun B => haarSwap n q B.card) hmQ] at hVQ
  have hVP : ∀ ω, _ := fun ω => cutSum_variance_le _ _ (hmP (X.sched ω)) fun k l _ _ =>
    pull_cov_le ha0 ha (fun e he => (hX ω).2 e (List.mem_reverse.1 he)) k l
  simp only [← cutSum_mean _ _ (hmP _)] at hVP
  have hbQ := sum_haar_cut_le (n := n) hq
  rw [← cutSum_mean _ (fun B => haarSwap n q B.card) hmQ] at hbQ
  have hgap : ∀ ω, ((n - 1 : ℕ) : ℝ) * (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T ≤
      ∑ s, cutSum (patSet s) * signLaw (listState q (X.sched ω)) s := by
    intro ω
    rw [cutSum_mean _ _ (hmP (X.sched ω))]
    have h := Finset.sum_le_sum fun (i : Fin (n - 1)) (_ : i ∈ univ) =>
      pow_le_pull_cut hq (hX ω).1 (hX ω).2 (show i.1 + 1 ≤ n by omega)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  -- the numbers
  rw [mul_comm 2 T, pow_mul]
  have hy0 : 0 ≤ (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T := pow_nonneg hη0 T
  have hy1 : (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T ≤ 1 := pow_le_one₀ hη0 hη1
  have hN1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  have hnN : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
  have htv' := one_sub_le_tv X (fun l => signLaw (listState q l))
    (fun ω => signLaw_nonneg (posSemidef_listState _)) (fun ω => sum_signLaw (trace_listState _))
    (signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))))
    (sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])) (fun s => cutSum (patSet s))
    (V := 3 * ((n - 1 : ℕ) : ℝ))
    (D := ((n - 1 : ℕ) : ℝ) * (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T - 2)
  generalize (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ T = y at *
  generalize ((n - 1 : ℕ) : ℝ) = N at *
  have hN0 : 0 < N := by linarith only [hN1]
  have hc : 0 < 1 - ε := sub_pos.2 hε
  have key : (1 - ε) * (N * y) ^ 2 ≤ 56 * N := by
    by_cases hD : 0 < N * y - 2
    · have h1 := (htv' hD hVP hVQ fun ω => by linarith only [hgap ω, hbQ]).trans htv
      have h2 : (1 - ε) * (N * y - 2) ^ 2 ≤ 24 * N := by
        have h3 : 1 - ε ≤ 8 * (3 * N) / (N * y - 2) ^ 2 := by linarith only [h1]
        rw [le_div_iff₀ (by positivity)] at h3
        linarith only [h3]
      have h4 : (N * y) ^ 2 ≤ 2 * (N * y - 2) ^ 2 + 8 := by nlinarith only [sq_nonneg (N * y - 4)]
      have h5 := mul_le_mul_of_nonneg_left h4 hc.le
      linarith only [h2, h5, hε0, hN1]
    · have h1 : N * y ≤ 2 := by linarith only [hD]
      have h2 : (N * y) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (mul_nonneg hN0.le hy0) h1 2
      have h3 := mul_le_mul (show 1 - ε ≤ 1 by linarith only [hε0]) h2 (sq_nonneg _) zero_le_one
      linarith only [h3, hN1]
  have h6 : (1 - ε) * N * y ^ 2 ≤ 56 := by
    refine le_of_mul_le_mul_right ?_ hN0
    linarith only [key]
  have h7 := mul_le_mul_of_nonneg_left hnN (mul_nonneg hc.le (sq_nonneg y))
  linarith only [h6, h7]

end WeakChainLower

open WeakChainLower

/-- **Weak additive error on the open chain**, from the error against parallel queries. -/
theorem chainWeakDepth_of_weakErrLe (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : ε < 1)
    (hX : ∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) (hw : WeakErrLe (randLaw q X) k ε) :
    (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : 0 < 1 - ε := sub_pos.2 hε
  have hℓ : 0 < Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hqr]
  have hinv : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = (((q : ℝ) ^ 2 + 1) / (2 * q))⁻¹ := (inv_div _ _).symm
  have : NeZero q := ⟨by omega⟩
  have hε0 : 0 ≤ ε := (tv_nonneg _ _).trans (tv_siteTest_le X (hw 2 hk))
  have h112 : 112 ≤ 112 / (1 - ε) := by
    rw [le_div_iff₀ hc]
    linarith only [hε0]
  have hlog112 : 0 ≤ Real.log (112 / (1 - ε)) := Real.log_nonneg (by linarith only [h112])
  rw [div_le_iff₀ (by linarith only [hℓ])]
  by_cases hn : 2 ≤ n
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := chain_finite_form hq hn X hε hX (hw 2 hk)
    have hx : 0 < ((q : ℝ) ^ 2 + 1) / (2 * q) := by positivity
    rw [hinv, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hx _)] at h
    have h1 : (n : ℝ) ≤ 112 / (1 - ε) * (((q : ℝ) ^ 2 + 1) / (2 * q)) ^ (2 * T) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [h]
    have h2 := Real.log_le_log hn0 h1
    rw [Real.log_mul (by positivity) (pow_pos hx _).ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
    linarith only [h2]
  · have hn1 : Real.log n = 0 := by
      have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp
    have h1 : 0 ≤ (T : ℝ) * (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) :=
      mul_nonneg (Nat.cast_nonneg T) (by linarith only [hℓ])
    linarith only [hn1, h1, hlog112]

/-- **Weak additive error on the open chain** (`ChainWeakDepthLower`). -/
theorem chainWeakDepthLower : ChainWeakDepthLower := fun n q k T X ε hq hk hε hX h =>
  chainWeakDepth_of_weakErrLe n q k T X ε hq hk hε hX (ApproxDesign.weakErrLe_randLaw_of_isWeakDesign (by omega) h)

/-- **Weak additive error, one-dimensional brickwork**, from the error against parallel queries. The upper bound
`BrickworkWeakParallel` has the same hypothesis on the error and the same coefficient of `log n`. -/
theorem brickworkWeakDepth_of_weakErrLe (n q k s T : ℕ) (ε : ℝ) (hq : 2 ≤ q) (hk : 2 ≤ k) (hε : ε < 1)
    (hw : WeakErrLe (lawAvg (q := q) (chainBrickwork n s T).get) k ε) :
    (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T := by
  refine chainWeakDepth_of_weakErrLe n q k T (RandomSchedule.fixed (chainBrickwork n s T)) ε hq hk hε
    (fun _ => ⟨isLayered_chainBrickwork n s T, onChain_chainBrickwork n s T⟩) ?_
  have h := randLaw_fixed (q := q) (chainBrickwork n s T).get
  rw [List.ofFn_get] at h
  rwa [h]

/-- **Weak additive error, one-dimensional brickwork** (`BrickworkWeakDepthLower`). -/
theorem brickworkWeakDepthLower : BrickworkWeakDepthLower := fun n q k s T ε hq hk hε h =>
  brickworkWeakDepth_of_weakErrLe n q k s T ε hq hk hε (ApproxDesign.weakErrLe_lawAvg_of_isWeakDesign (by omega) h)

end StrongKDesign

end
