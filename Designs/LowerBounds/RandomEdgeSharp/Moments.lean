import Designs.LowerBounds.RandomEdgeSharp.SiteMatrix
import Designs.LowerBounds.WeakRelative.Pairs
import Designs.TwoCopies.Criteria.ScheduleAverages
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement

/-!
# The product of the site matrices of independent random pairs

Let `S` be a list of `T` independent pairs with probabilities `w`, and `A_S` the product of their site matrices
(`SiteMatrix.lean`). This file has the first two moments of `⟨1, A_S 1⟩` and the comparison with the numbers `chainVal`
of `WeakRelative/Characters.lean`.

## Main results

* `mean_siteSum`: `E ⟨1, A_S 1⟩ = ⟨1, A^T 1⟩`.
* `mean_sq_siteSum_le`: the variance of `⟨1, A_S 1⟩` is at most `4T`, for every `w`. One pair changes the conditional
  mean by at most `2`, because all vectors that occur have entries in `[0, 1]`.
* `mul_siteAct_le`: `(q − 1) (A_S 1)_i ≤ q y_i − 1` for the numbers `y_i = chainVal q S i`, with `u = 1/(q² + 1)`.
* `pow_rate_le_siteMass`: `n (1 − 2 (q² − 1)/((q² + 1) n))^T ≤ ⟨1, A^T 1⟩`, for every `w`.
-/

open StrongDesign Finset

noncomputable section

namespace StrongKDesign.RandomEdgeSharp

variable {n : ℕ}

/-! ## Two elementary bounds -/

/-- A mean of squares and the square of the mean. -/
theorem sum_mul_sq_le (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {x : Edge n → ℝ} {c : ℝ}
    (hx : ∀ e, (x e - c) ^ 2 ≤ 4) : ∑ e, w e * x e ^ 2 ≤ (∑ e, w e * x e) ^ 2 + 4 := by
  have e1 : ∑ e, w e * (x e - c) ^ 2 = ∑ e, w e * x e ^ 2 - 2 * c * ∑ e, w e * x e + c ^ 2 * ∑ e, w e := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have e2 : ∑ e, w e * (x e - c) ^ 2 ≤ ∑ e, w e * 4 :=
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hx e) (h0 e)
  have e3 : ∑ e, w e * (4 : ℝ) = 4 := by rw [← Finset.sum_mul, h1, one_mul]
  rw [e3] at e2
  rw [h1, mul_one] at e1
  nlinarith only [e1, e2, sq_nonneg (∑ e, w e * x e - c)]

/-- The change of the bilinear form by one pair, for numbers in `[0, 1]`. -/
theorem dev_sq_le {u a b c d : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) : (u * (a + b) * (c + d) - (a * c + b * d)) ^ 2 ≤ 4 := by
  have h1 : 0 ≤ a + b := add_nonneg ha.1 hb.1
  have h2 : 0 ≤ c + d := add_nonneg hc.1 hd.1
  have h3 : u * (a + b) ≤ 1 / 2 * 2 := mul_le_mul hu (by linarith only [ha.2, hb.2]) h1 (by norm_num)
  have h4 : u * (a + b) * (c + d) ≤ 1 / 2 * 2 * 2 :=
    mul_le_mul h3 (by linarith only [hc.2, hd.2]) h2 (by norm_num)
  have h5 : 0 ≤ u * (a + b) * (c + d) := mul_nonneg (mul_nonneg hu0 h1) h2
  have h6 : a * c ≤ 1 := (mul_le_mul ha.2 hc.2 hc.1 zero_le_one).trans_eq (one_mul 1)
  have h7 : b * d ≤ 1 := (mul_le_mul hb.2 hd.2 hd.1 zero_le_one).trans_eq (one_mul 1)
  have h8 : 0 ≤ a * c := mul_nonneg ha.1 hc.1
  have h9 : 0 ≤ b * d := mul_nonneg hb.1 hd.1
  obtain ⟨z, hz⟩ : ∃ z, z = u * (a + b) * (c + d) - (a * c + b * d) := ⟨_, rfl⟩
  have h10 : z ≤ 2 := by
    rw [hz]
    linarith only [h4, h8, h9]
  have h11 : -2 ≤ z := by
    rw [hz]
    linarith only [h5, h6, h7]
  rw [← hz]
  have h12 : 0 ≤ (2 - z) * (z + 2) := mul_nonneg (by linarith only [h10]) (by linarith only [h11])
  linarith only [h12, show (2 - z) * (z + 2) = 4 - z ^ 2 by ring]

/-! ## Means over random pairs -/

section Mean

variable {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)

theorem mean_zero (f : List (Edge n) → ℝ) : (randomEdges w h0 h1 0).mean f = f [] :=
  StrongDesign.RandomSchedule.mean_concat_nil f

/-- The first pair of the list is split off. -/
theorem mean_succ (T : ℕ) (f : List (Edge n) → ℝ) :
    (randomEdges w h0 h1 (T + 1)).mean f = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S) := by
  calc (randomEdges w h0 h1 (T + 1)).mean f
      = (edgeBlock w h0 h1).mean fun S =>
          (StrongDesign.RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))).mean fun S' => f (S ++ S') :=
        StrongDesign.RandomSchedule.mean_concat_cons (edgeBlock w h0 h1) (List.replicate T (edgeBlock w h0 h1)) f
    _ = ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => f (e :: S) := rfl

/-- The mean of a linear form of `A_S 1`. -/
theorem mean_siteForm (u : ℝ) (T : ℕ) (v : Fin n → ℝ) :
    (randomEdges w h0 h1 T).mean (fun S => ∑ i, v i * siteAct u S (fun _ => 1) i) =
      ∑ i, v i * (avgOp u w)^[T] (fun _ => 1) i := by
  induction T generalizing v with
  | zero => exact mean_zero h0 h1 fun S => ∑ i, v i * siteAct u S (fun _ => 1) i
  | succ T ih =>
    have h2 : ∀ e : Edge n, ((randomEdges w h0 h1 T).mean fun S => ∑ i, v i * siteAct u (e :: S) (fun _ => 1) i) =
        ∑ i, siteOp u e v i * (avgOp u w)^[T] (fun _ => 1) i := fun e =>
      (congrArg (randomEdges w h0 h1 T).mean
        (funext fun S => sum_mul_siteOp u e v (siteAct u S fun _ => 1))).trans (ih (siteOp u e v))
    rw [mean_succ, Function.iterate_succ_apply', sum_mul_avgOp u w v]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [h2 e, sum_mul_siteOp u e v]

/-- **The variance of a linear form of `A_S 1` is at most `4T`**, for coefficients in `[0, 1]` and every `w`. -/
theorem mean_sq_siteForm_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (T : ℕ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    (randomEdges w h0 h1 T).mean (fun S => (∑ i, v i * siteAct u S (fun _ => 1) i) ^ 2) ≤
      (∑ i, v i * (avgOp u w)^[T] (fun _ => 1) i) ^ 2 + 4 * (T : ℝ) := by
  induction T generalizing v with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact (mean_zero h0 h1 fun S => (∑ i, v i * siteAct u S (fun _ => 1) i) ^ 2).le
  | succ T ih =>
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (avgOp u w)^[T] (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
    have hYm : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1 := fun i => by
      rw [hY]
      exact iterate_mem hu0 hu h0 h1 T i
    have h2 : ∀ e : Edge n, ((randomEdges w h0 h1 T).mean fun S =>
        (∑ i, v i * siteAct u (e :: S) (fun _ => 1) i) ^ 2) ≤ (∑ i, siteOp u e v i * Y i) ^ 2 + 4 * (T : ℝ) :=
      fun e => by
        rw [hY]
        refine le_trans (le_of_eq ?_) (ih (siteOp u e v) fun i => siteOp_mem hu0 hu e hv i)
        exact congrArg (randomEdges w h0 h1 T).mean (funext fun S => by rw [siteAct_cons, sum_mul_siteOp u e v])
    have h3 : ∀ e : Edge n, (∑ i, siteOp u e v i * Y i - ∑ i, v i * Y i) ^ 2 ≤ 4 := fun e => by
      have a := sum_siteOp_mul u e v Y
      have b : ∑ i, v i * Y i = v e.1.1 * Y e.1.1 + v e.1.2 * Y e.1.2 +
          ∑ i ∈ ((univ : Finset (Fin n)).erase e.1.1).erase e.1.2, v i * Y i :=
        sum_eq_pair_add e fun i => v i * Y i
      have c := dev_sq_le hu0 hu (hv e.1.1) (hv e.1.2) (hYm e.1.1) (hYm e.1.2)
      rw [a, b]
      refine le_trans (le_of_eq ?_) c
      ring
    have h4 : ∑ e, w e * ∑ i, siteOp u e v i * Y i = ∑ i, v i * (avgOp u w)^[T + 1] (fun _ => 1) i := by
      rw [Function.iterate_succ_apply', ← hY, sum_mul_avgOp u w v]
      exact Finset.sum_congr rfl fun e _ => by rw [sum_mul_siteOp u e v]
    have h5 : ∑ e, w e * (∑ i, siteOp u e v i * Y i) ^ 2 ≤ (∑ e, w e * ∑ i, siteOp u e v i * Y i) ^ 2 + 4 :=
      sum_mul_sq_le w h0 h1 h3
    rw [h4] at h5
    have h6 : ∑ e, w e * ((∑ i, siteOp u e v i * Y i) ^ 2 + 4 * (T : ℝ)) =
        ∑ e, w e * (∑ i, siteOp u e v i * Y i) ^ 2 + 4 * (T : ℝ) := by
      have h7 : ∀ e : Edge n, w e * ((∑ i, siteOp u e v i * Y i) ^ 2 + 4 * (T : ℝ)) =
          w e * (∑ i, siteOp u e v i * Y i) ^ 2 + w e * (4 * (T : ℝ)) := fun e => mul_add _ _ _
      rw [Finset.sum_congr rfl fun e _ => h7 e, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
    have h8 : ∑ e, w e * ((randomEdges w h0 h1 T).mean fun S =>
        (∑ i, v i * siteAct u (e :: S) (fun _ => 1) i) ^ 2) ≤
          ∑ e, w e * ((∑ i, siteOp u e v i * Y i) ^ 2 + 4 * (T : ℝ)) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h2 e) (h0 e)
    rw [mean_succ, Nat.cast_succ]
    linarith only [h5, h6, h8]

/-- The mean of the sum of all entries. -/
theorem mean_siteSum (u : ℝ) (T : ℕ) :
    (randomEdges w h0 h1 T).mean (fun S => ∑ i, siteAct u S (fun _ => 1) i) = siteMass u w T := by
  have h := mean_siteForm h0 h1 u T fun _ => 1
  simp only [one_mul] at h
  exact h

/-- **The variance of the sum of all entries is at most `4T`.** -/
theorem mean_sq_siteSum_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (T : ℕ) :
    (randomEdges w h0 h1 T).mean (fun S => (∑ i, siteAct u S (fun _ => 1) i) ^ 2) ≤
      siteMass u w T ^ 2 + 4 * (T : ℝ) := by
  have h := mean_sq_siteForm_le h0 h1 hu0 hu T (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at h
  exact h

end Mean

/-! ## The numbers of the sign chain -/

section Chain

open StrongDesign.WeakRelativeLower BlockEquilibration

/-- **Comparison with the sign chain**: the numbers `q y_i − 1` after the gates of `S` are at least `(q − 1) A_S 1`. -/
theorem mul_siteAct_le {q : ℝ} (hq : 1 < q) (S : List (Edge n)) (i : Fin n) :
    (q - 1) * siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) i ≤ q * chainVal q S i - 1 := by
  have hD : 0 < q ^ 2 + 1 := by positivity
  induction S generalizing i with
  | nil =>
    change (q - 1) * 1 ≤ q * 1 - 1
    exact le_of_eq (by ring)
  | cons e S ih =>
    rw [siteAct_cons, chainVal_cons]
    by_cases h : i = e.1.1 ∨ i = e.1.2
    · have hval : q * (eta q / 2 * (1 + chainVal q S e.1.1 * chainVal q S e.1.2)) - 1 =
          ((q * chainVal q S e.1.1 - 1) + (q * chainVal q S e.1.2 - 1) +
            (q * chainVal q S e.1.1 - 1) * (q * chainVal q S e.1.2 - 1)) / (q ^ 2 + 1) := by
        have h' := div_mul_cancel₀ (q * (1 + chainVal q S e.1.1 * chainVal q S e.1.2)) hD.ne'
        rw [half_eta_mul, eq_div_iff hD.ne']
        linear_combination q * h'
      rw [siteOp, gateUpd, ite_eq_left h, ite_eq_left h, hval]
      have h1 := ih e.1.1
      have h2 := ih e.1.2
      have h3 : 0 ≤ (q * chainVal q S e.1.1 - 1) * (q * chainVal q S e.1.2 - 1) :=
        mul_nonneg (sub_nonneg.2 (chainVal_bounds hq S _).1) (sub_nonneg.2 (chainVal_bounds hq S _).1)
      calc (q - 1) * (1 / (q ^ 2 + 1) * (siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.1 +
            siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.2))
          = ((q - 1) * siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.1 +
              (q - 1) * siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.2) / (q ^ 2 + 1) := by
            generalize siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.1 = s₁
            generalize siteAct (1 / (q ^ 2 + 1)) S (fun _ => 1) e.1.2 = s₂
            ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h1, h2, h3]) hD.le
    · rw [siteOp, gateUpd, ite_eq_right h, ite_eq_right h]
      exact ih i

/-- **The mass for `u = 1/(q² + 1)`**, for every `w`. -/
theorem pow_rate_le_siteMass {q : ℝ} (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) :
    (n : ℝ) * (1 - 2 * (q ^ 2 - 1) / ((q ^ 2 + 1) * n)) ^ T ≤ siteMass (1 / (q ^ 2 + 1)) w T := by
  have hD : q ^ 2 + 1 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : n ≠ 0 := by omega
    exact_mod_cast h
  refine pow_mul_le_siteMass (by positivity) h0 h1 (rate_nonneg hn) ?_ T
  have a : (q ^ 2 + 1) * (q ^ 2 + 1)⁻¹ = 1 := mul_inv_cancel₀ hD
  have b : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn0
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  linear_combination (-2) * a - 2 * (q ^ 2 - 1) * (q ^ 2 + 1)⁻¹ * b

/-- `1/(q² + 1)` is in `[0, 1/2]`. -/
theorem weight_mem {q : ℝ} (hq : 1 < q) : 0 ≤ 1 / (q ^ 2 + 1) ∧ 1 / (q ^ 2 + 1) ≤ 1 / 2 :=
  ⟨by positivity, one_div_le_one_div_of_le two_pos (by nlinarith only [hq])⟩

end Chain

end StrongKDesign.RandomEdgeSharp

end
