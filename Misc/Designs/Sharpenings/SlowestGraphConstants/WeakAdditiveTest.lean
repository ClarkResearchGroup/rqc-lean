import Designs.LowerBounds.WeakAdditiveBrickwork.Proof
import Designs.Strong.Relative.FromTwoDesigns.AdditiveProof
import Misc.Designs.Sharpenings.SlowestGraphConstants.WallMeans

/-!
# The site swap test on a lollipop

The test measures the swaps of the two copies at every site. Its statistic is the sum over the first `L` walls of the
product of the signs to the left of the wall. After few gates its mean is much larger than its standard deviation, and
under Haar the mean is at most `2`.

## Main results

* `tv_siteTest_le_of_diamondLe`: the diamond norm for two parallel queries to `U` bounds the test.
* `pathSum_variance_le`: the variance of the statistic is at most `5 L` if the covariances of the walls decay.
* `lollipop_test_finite`: the bound that the test gives, before the choice of the number of gates.
-/

open Finset

noncomputable section

namespace StrongKDesign.SlowestGraphConstants

open StrongDesign
open BlockEquilibration (cWall)
open ApproxDesign (DiamondLe scheduleLaw)
open GateCount ChainWall WeakChainLower

variable {n q L : ℕ}

/-! ## The test and the diamond norm -/

/-- The outcome law of the site swap test after a random circuit is within `a/2` of its law under Haar if the diamond
norm for two parallel queries to `U` is at most `a`. -/
theorem tv_siteTest_le_of_diamondLe [NeZero q] (X : RandomSchedule n) {a : ℝ}
    (h : DiamondLe (scheduleLaw q X) (fun _ : Fin 2 => .fwd) a) :
    tv (fun s => X.mean fun l => signLaw (listState q l) s)
      (signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q)))) ≤ a / 2 := by
  obtain ⟨hH, hle⟩ := traceBound_schedDiff h (StrongKDesign.pure (zeroTwo n q)) (posSemidef_pure _) (trace_pure _)
  have h1 := (ApproxDesign.sum_abs_trace_le_traceNorm hH (M := Rqc.patProj (siteAnti q)) posSemidef_patProj
    (Rqc.sum_patProj _)).trans hle
  have h2 : ∀ s : Fin n → Bool,
      (Rqc.patProj (siteAnti q) s * schedDiff (q := q) 2 0 Unit X (StrongKDesign.pure (zeroTwo n q))).trace.re =
        (X.mean fun l => signLaw (listState q l) s) -
          signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q))) s := by
    intro s
    have h3 : (Rqc.patProj (siteAnti q) s * schedCE (q := q) 2 0 Unit X (StrongKDesign.pure (zeroTwo n q))).trace.re =
        X.mean fun l => signLaw (listState q l) s := by
      change _ = ∑ ω, X.prob ω * signLaw (listState q (X.sched ω)) s
      rw [schedCE_apply, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rfl
    have h4 : schedDiff (q := q) 2 0 Unit X (StrongKDesign.pure (zeroTwo n q)) =
        schedCE (q := q) 2 0 Unit X (StrongKDesign.pure (zeroTwo n q)) -
          haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q)) := by
      rw [schedDiff, LinearMap.sub_apply]
    rw [h4, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h3]
    rfl
  have h5 : ∑ s : Fin n → Bool, |(X.mean fun l => signLaw (listState q l) s) -
      signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q))) s| ≤ a :=
    (Finset.sum_congr rfl fun s _ => congrArg abs (h2 s).symm).trans_le h1
  change (1 / 2 : ℝ) * ∑ s : Fin n → Bool, |(X.mean fun l => signLaw (listState q l) s) -
      signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q))) s| ≤ a / 2
  linarith only [h5]

/-- The means of the products of signs under the outcome law of the test, averaged over the edges. -/
theorem sum_chiB_mean_signLaw [NeZero q] (hq : 2 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ)
    (B : Finset (Fin n)) :
    ∑ s, ScaleChain.chiB B (patSet s) * ((iidSchedule w h0 h1 T).mean fun l => signLaw (listState q l) s) =
      annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) w T B := by
  calc ∑ s, ScaleChain.chiB B (patSet s) * ((iidSchedule w h0 h1 T).mean fun l => signLaw (listState q l) s)
      = ∑ s, (iidSchedule w h0 h1 T).mean fun l => ScaleChain.chiB B (patSet s) * signLaw (listState q l) s :=
        Finset.sum_congr rfl fun s _ => ((iidSchedule w h0 h1 T).mean_const_mul (ScaleChain.chiB B (patSet s))
          fun l => signLaw (listState q l) s).symm
    _ = (iidSchedule w h0 h1 T).mean fun l => ∑ s, ScaleChain.chiB B (patSet s) * signLaw (listState q l) s :=
        ((iidSchedule w h0 h1 T).mean_sum Finset.univ
          fun (s : Fin n → Bool) l => ScaleChain.chiB B (patSet s) * signLaw (listState q l) s).symm
    _ = (iidSchedule w h0 h1 T).mean fun l => pull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) l.reverse B :=
        congrArg (iidSchedule w h0 h1 T).mean (funext fun l => sum_chiB_listState hq l B)
    _ = annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) w T B := mean_iid_pull _ h0 h1 T B

/-! ## The statistic -/

/-- The sum over the first `L` walls of the product of the signs to the left of the wall. -/
def pathSum (n L : ℕ) (D : Finset (Fin n)) : ℝ := ∑ i : Fin L, ScaleChain.chiB (leftSites n (i.1 + 1)) D

/-- The mean of `pathSum` under a law with the means `m` of the products of signs. -/
theorem pathSum_mean (P : (Fin n → Bool) → ℝ) (m : Finset (Fin n) → ℝ)
    (hm : ∀ B, ∑ s, ScaleChain.chiB B (patSet s) * P s = m B) :
    ∑ s, pathSum n L (patSet s) * P s = ∑ i : Fin L, m (leftSites n (i.1 + 1)) := by
  simp only [pathSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hm _

/-- The bounds for the covariances of all pairs of walls add up to at most `5 L`. -/
theorem sum_cov_bound_le (L : ℕ) :
    ∑ i : Fin L, ∑ j : Fin L, ((1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) + (1 / 2) ^ (L - i.1) + (1 / 2) ^ (L - j.1)) ≤
      5 * (L : ℝ) := by
  have e1 : ∑ i : Fin L, ∑ j : Fin L, (1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) ≤ 3 * (L : ℝ) := by
    refine le_trans (le_of_eq ?_) (sum_half_dist_le L)
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range L, (1 / 2 : ℝ) ^ ((i - j) + (j - i))) L]
    exact Finset.sum_congr rfl fun i _ =>
      Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ ((i.1 - j) + (j - i.1))) L
  have e2 : ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - i.1) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (L - i)) L]
    exact sum_half_reflect_le L
  have e3 : ∑ i : Fin L, ∑ j : Fin L,
      ((1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) + (1 / 2) ^ (L - i.1) + (1 / 2) ^ (L - j.1)) =
        ∑ i : Fin L, ∑ j : Fin L, (1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) +
          (L : ℝ) * ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - i.1) + (L : ℝ) * ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - i.1) := by
    have h : ∀ i : Fin L, ∑ j : Fin L,
        ((1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) + (1 / 2) ^ (L - i.1) + (1 / 2) ^ (L - j.1)) =
          ∑ j : Fin L, (1 / 2 : ℝ) ^ ((i.1 - j.1) + (j.1 - i.1)) + (L : ℝ) * (1 / 2 : ℝ) ^ (L - i.1) +
            ∑ j : Fin L, (1 / 2 : ℝ) ^ (L - j.1) := fun i => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e4 := mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) L)
  rw [e3]
  linarith only [e1, e4]

/-- The variance of `pathSum` is at most `5 L` if the covariances of the walls decay. -/
theorem pathSum_variance_le (P : (Fin n → Bool) → ℝ) (m : Finset (Fin n) → ℝ)
    (hm : ∀ B, ∑ s, ScaleChain.chiB B (patSet s) * P s = m B)
    (hcov : ∀ k l, k ≤ L → l ≤ L → m (between n k l) - m (leftSites n k) * m (leftSites n l) ≤
      (1 / 2 : ℝ) ^ ((k - l) + (l - k)) + (1 / 2) ^ (L + 1 - k) + (1 / 2) ^ (L + 1 - l)) :
    ∑ s, pathSum n L (patSet s) ^ 2 * P s - (∑ s, pathSum n L (patSet s) * P s) ^ 2 ≤ 5 * (L : ℝ) := by
  have h1 : ∑ s, pathSum n L (patSet s) ^ 2 * P s =
      ∑ p : Fin L × Fin L, m (between n (p.1.1 + 1) (p.2.1 + 1)) := by
    simp only [pathSum, sq_sum_chiB, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => hm _
  rw [pathSum_mean P m hm, h1, sq, Finset.sum_mul_sum, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (sum_cov_bound_le L)
  have h2 := hcov (i.1 + 1) (j.1 + 1) (Nat.succ_le_of_lt i.2) (Nat.succ_le_of_lt j.2)
  have e1 : i.1 + 1 - (j.1 + 1) = i.1 - j.1 := by omega
  have e2 : j.1 + 1 - (i.1 + 1) = j.1 - i.1 := by omega
  have e3 : L + 1 - (i.1 + 1) = L - i.1 := by omega
  have e4 : L + 1 - (j.1 + 1) = L - j.1 := by omega
  rw [e1, e2, e3, e4] at h2
  exact h2

/-- The Haar means of the first `L` walls add up to at most `2`. -/
theorem sum_haar_path_le (hq : 2 ≤ q) (hL : L < n) :
    ∑ i : Fin L, haarSwap n q (leftSites n (i.1 + 1)).card ≤ 2 := by
  have h0 : ∀ b, 0 ≤ haarSwap n q b := fun b => by
    unfold haarSwap
    positivity
  have h1 := sum_haar_cut_le (n := n) hq
  rw [Fin.sum_univ_eq_sum_range (fun i => haarSwap n q (leftSites n (i + 1)).card) (n - 1)] at h1
  rw [Fin.sum_univ_eq_sum_range (fun i => haarSwap n q (leftSites n (i + 1)).card) L]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => h0 _).trans h1

/-- The walls at distance at least `m` from both ends of the path have a large mean, and the others are not negative. -/
theorem le_sum_annPull_wall (hq : 2 ≤ q) (hL : L < n) {m : ℕ} (hm : 1 ≤ m) (hE : 2 ≤ reE (lollipop n L)) (T : ℕ) :
    ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T ≤
      ∑ i : Fin L, annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T (leftSites n (i.1 + 1)) := by
  have ha0 : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have hsub : Finset.Ico m (L - m) ⊆ Finset.range L := fun i hi => by
    have hi' := Finset.mem_Ico.1 hi
    exact Finset.mem_range.2 (by omega)
  have hcard : (Finset.Ico m (L - m)).card = L - 2 * m := by
    rw [Nat.card_Ico]
    omega
  rw [Fin.sum_univ_eq_sum_range
    (fun i => annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T (leftSites n (i + 1))) L]
  calc ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T
      = ∑ _i ∈ Finset.Ico m (L - m), (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Ico m (L - m),
          annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T (leftSites n (i + 1)) :=
        Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_Ico.1 hi
          exact pow_le_annPull_wall hq hL hm hE T hi'.1 (by omega)
    _ ≤ ∑ i ∈ Finset.range L,
          annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T (leftSites n (i + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => annPull_nonneg ha0 (reW_nonneg (lollipop n L)) T _

/-! ## The bound -/

/-- **What the test gives.** If the outcome law of the test after `T` gates on random edges of the lollipop is within `ε`
of its law under Haar, then the mean `(L - 2 m) λ^T` of the statistic cannot be much larger than `√L`. -/
theorem lollipop_test_finite [NeZero q] (hq : 2 ≤ q) (hL : L < n) {m T : ℕ} (hm : 1 ≤ m)
    (hE : 2 ≤ reE (lollipop n L)) (h0 : ∀ e, 0 ≤ reW (lollipop n L) e) (h1 : ∑ e, reW (lollipop n L) e = 1) {ε : ℝ}
    (htv : tv (fun s => (iidSchedule (reW (lollipop n L)) h0 h1 T).mean fun l => signLaw (listState q l) s)
      (signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q)))) ≤ ε)
    (hD : 2 < ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T) :
    (1 - ε) * (((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T - 2) ^ 2 ≤
      40 * L := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : 1 ≤ n := by omega
  have ha0 : 0 ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
  have ha : (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hqr]
  have hhalf : ∀ i : ℕ, (0 : ℝ) ≤ (1 / 2) ^ i := fun i => by positivity
  -- the law `P` after the circuit
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → Bool) → ℝ,
      P = fun s => (iidSchedule (reW (lollipop n L)) h0 h1 T).mean fun l => signLaw (listState q l) s := ⟨_, rfl⟩
  have hmP : ∀ B, ∑ s, ScaleChain.chiB B (patSet s) * P s =
      annPull ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) (reW (lollipop n L)) T B := fun B => by
    rw [hP]
    exact sum_chiB_mean_signLaw hq h0 h1 T B
  have hP0 : ∀ s, 0 ≤ P s := fun s => by
    rw [hP]
    exact RandomSchedule.mean_nonneg _ fun l => signLaw_nonneg (posSemidef_listState l) s
  have hP1 : ∑ s, P s = 1 := by
    have h := hmP ∅
    rw [annPull_empty _ h1 T] at h
    simpa [ScaleChain.chiB] using h
  -- the law `Q` under Haar
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin n → Bool) → ℝ,
      Q = signLaw (haarCE 2 0 Unit (StrongKDesign.pure (zeroTwo n q))) := ⟨_, rfl⟩
  have hmQ : ∀ B : Finset (Fin n), ∑ s, ScaleChain.chiB B (patSet s) * Q s = haarSwap n q B.card := fun B => by
    rw [hQ]
    exact haar_mean hq hn B
  have hQ0 : ∀ s, 0 ≤ Q s := fun s => by
    rw [hQ]
    exact signLaw_nonneg ((isCondExp_haarCE 2 0 Unit).posSemidef _ (posSemidef_pure (zeroTwo n q))) s
  have hQ1 : ∑ s, Q s = 1 := by
    rw [hQ]
    exact sum_signLaw (by rw [(isCondExp_haarCE 2 0 Unit).trace, trace_pure])
  have htv' : tv P Q ≤ ε := by
    rw [hP, hQ]
    exact htv
  -- the variances and the means
  have hVP := pathSum_variance_le (L := L) P _ hmP fun k l hk hl =>
    annPull_cov_le ha0 ha hL hE T (hk.trans (Nat.le_succ L)) (hl.trans (Nat.le_succ L))
  have hVQ := pathSum_variance_le (L := L) Q (fun B => haarSwap n q B.card) hmQ fun k l hk hl =>
    (haar_cov_le hq (hk.trans hL.le) (hl.trans hL.le)).trans (by
      linarith only [hhalf (L + 1 - k), hhalf (L + 1 - l)])
  have hbQ : ∑ s, pathSum n L (patSet s) * Q s ≤ 2 := by
    rw [pathSum_mean Q (fun B => haarSwap n q B.card) hmQ]
    exact sum_haar_path_le hq hL
  have hbP := le_sum_annPull_wall hq hL hm hE T
  rw [← pathSum_mean P _ hmP] at hbP
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M =
      ((L - 2 * m : ℕ) : ℝ) * (1 - (1 - cWall (2 * m) (q : ℝ)) / (reE (lollipop n L) : ℝ)) ^ T := ⟨_, rfl⟩
  rw [← hM] at hbP hD ⊢
  have hD0 : 0 < M - 2 := sub_pos.2 hD
  have hgap : ∑ s, pathSum n L (patSet s) * Q s + (M - 2) ≤ ∑ s, pathSum n L (patSet s) * P s := by
    linarith only [hbQ, hbP]
  -- Chebyshev's inequality for the two laws
  have h2 := one_sub_le_tv (RandomSchedule.fixed [] : RandomSchedule n) (fun _ => P) (Q := Q) (fun _ => hP0)
    (fun _ => hP1) hQ0 hQ1 (fun s => pathSum n L (patSet s)) (V := 5 * (L : ℝ)) (D := M - 2) hD0 (fun _ => hVP) hVQ
    fun _ => hgap
  simp only [RandomSchedule.mean_const] at h2
  have h3 : 1 - ε ≤ 8 * (5 * (L : ℝ)) / (M - 2) ^ 2 := by
    have h4 : 1 - 8 * (5 * (L : ℝ)) / (M - 2) ^ 2 ≤ ε := h2.trans htv'
    linarith only [h4]
  rw [le_div_iff₀ (pow_pos hD0 2)] at h3
  linarith only [h3]

end StrongKDesign.SlowestGraphConstants

end
