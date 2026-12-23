import StrongKDesign.RandomEdge.Matched.CutLowerNorm
import StrongKDesign.RandomEdge.Exp.Graph
import StrongKDesign.Tools.SetChain.Basic

/-!
# Lower bound for `k = 2` designs from random edges: the cut bound

Paper: `Notes/14_12_tree_packing_lift.tex`, Theorem `t:lower` and section `s:lower`. The test is the domain wall
`w = wallOp S` across the cut `(S, Sᶜ)`: the input state is proportional to `1 − w` and the measurement is
`{(1 − w)/2, (1 + w)/2}`. With `D = q^n` the normalization is `tr (1 − w) = D² − D q^|S| ≤ D²`, which gives the
paper's constant `3/10` for the total variation distance (half diamond norm). (With `1 + w` in place of `1 − w` the
constant would be `1/5`.)

## Main results

* `cut_lower_of_parErrLe`: for gates on i.i.d. edges of law `w`, sector-`(2, 0)` error at most `ε` after `t` gates
  forces `(3/10) (1 − cutW w S)^t ≤ ε`, for every nonempty proper `S`.
* `graph_cut_lower_of_parErrLe`: for uniformly random edges of `G`, `(3/10) (1 − c/E)^t ≤ ε` if `S` has `c` boundary
  edges.
* `one_le_of_parErrLe`: error `ε < 3/10` needs at least one gate.
* `log_le_of_parErrLe`: for `n ≥ 3` and `ε ≤ 1/4`, `log (1/ε) ≤ 24 · cutW w S · t`.
* `graph_log_lower_of_parErrLe`: for `n ≥ 3` and `ε ≤ 1/4`, `t ≥ (1/24) (E/c) log (1/ε)`, for any cut with `c`
  boundary edges, also if every edge crosses it (`c = E`).
* `graph_log_lower_of_parErrLe_of_le`: the same on any number of sites if `3 c ≤ 2 E`.

The logarithmic form needs `n ≥ 3` (or `3 c ≤ 2 E`): on two sites joined by one edge, `c = E = 1` and a single gate is
Haar on the whole system, so `t = 1` has error `0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The averaged gate channel as a positive self-adjoint map -/

section Avg

variable (w : Edge n → ℝ)

private theorem ce_adj {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hF : Rqc.IsCondExp F) (X Y : Matrix ι ι ℂ) : hsForm F X Y = hsForm LinearMap.id (F X) Y := by
  rw [hsForm_apply, hsForm_apply, LinearMap.id_apply, ← hF.map_conjTranspose, hF.trace_mul]

private theorem ce_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hF : Rqc.IsCondExp F) (X : Matrix ι ι ℂ) : 0 ≤ hsForm F X X := by
  have h : hsForm F X X = hsForm LinearMap.id (F X) (F X) := by
    rw [← ce_adj hF, hsForm_apply, hsForm_apply, hF.idem]
  rw [h]
  exact hsForm_id_self_nonneg _

/-- The form of the averaged gate channel is the average of the forms of the gate twirls. -/
theorem hsForm_avgGateCEw (X Y : Matrix (Two n q) (Two n q) ℂ) :
    hsForm (avgGateCEw 2 0 Unit w) X Y = ∑ e, w e * hsForm (gateCE 2 0 Unit e) X Y := by
  simp only [hsForm_apply]
  rw [avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem hsForm_avgGateCEw_adj (X Y : Matrix (Two n q) (Two n q) ℂ) :
    hsForm (avgGateCEw 2 0 Unit w) X Y = hsForm LinearMap.id (avgGateCEw 2 0 Unit w X) Y := by
  rw [hsForm_id_comm]
  change _ = hsForm (avgGateCEw 2 0 Unit w) Y X
  rw [hsForm_avgGateCEw, hsForm_avgGateCEw]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ce_adj (isCondExp_gateCE 2 0 Unit e), hsForm_id_comm]
  rfl

variable {w}

/-- **Survival of the domain wall**: if `d` is fixed by the gates that do not cross the cut, then
`⟨d, Φ^t d⟩ ≥ (1 − cutW w S)^t ⟨d, d⟩`. -/
theorem survival_le (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (S : Finset (Fin n))
    {d : Matrix (Two n q) (Two n q) ℂ} (hd : ∀ e, ¬ IsConflict S e → gateCE 2 0 Unit e d = d) (t : ℕ) :
    (1 - cutW w S) ^ t * hsForm LinearMap.id d d ≤ hsForm LinearMap.id d (annChanW 2 0 Unit w t d) := by
  classical
  have hc : 1 - cutW w S = ∑ e, if IsConflict S e then 0 else w e := by
    rw [← hw1, cutW, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  refine pow_mul_le_moment (fun X => ?_) (hsForm_avgGateCEw_adj w) d ?_ ?_ t
  · rw [hsForm_avgGateCEw]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (ce_nonneg (isCondExp_gateCE 2 0 Unit e) X)
  · rw [hc]
    exact Finset.sum_nonneg fun e _ => by split_ifs; exacts [le_rfl, hw0 e]
  · rw [hsForm_avgGateCEw, hc, Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h
    · rw [zero_mul]
      exact mul_nonneg (hw0 e) (ce_nonneg (isCondExp_gateCE 2 0 Unit e) d)
    · refine le_of_eq (congrArg (w e * ·) ?_)
      rw [hsForm_apply, hsForm_apply, hd e h, LinearMap.id_apply]

end Avg

/-! ## The test -/

/-- The part of the domain wall orthogonal to the commutant of `U ⊗ U`. -/
def wallDev (q : ℕ) (S : Finset (Fin n)) : Matrix (Two n q) (Two n q) ℂ :=
  wallOp S - haarCE 2 0 Unit (wallOp S)

theorem haarCE_wallDev (S : Finset (Fin n)) : haarCE 2 0 Unit (wallDev q S) = 0 := by
  rw [wallDev, map_sub, (isCondExp_haarCE 2 0 Unit).idem, sub_self]

theorem gateCE_wallDev (S : Finset (Fin n)) (e : Edge n) (he : ¬ IsConflict S e) :
    gateCE 2 0 Unit e (wallDev q S) = wallDev q S := by
  rw [wallDev, map_sub, gateCE_wallOp S e he, gateCE_haarCE]

/-- `⟨d, X⟩ = tr (w X)` for `d = w − Π(w)` and `Π(X) = 0`. -/
theorem hsForm_wallDev (S : Finset (Fin n)) {X : Matrix (Two n q) (Two n q) ℂ} (hX : haarCE 2 0 Unit X = 0) :
    hsForm LinearMap.id (wallDev q S) X = (wallOp S * X).trace.re := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  rw [hsForm_apply, LinearMap.id_apply, wallDev, conjTranspose_sub, ← hE.map_conjTranspose, wallOp_conjTranspose,
    Matrix.sub_mul, trace_sub, hE.trace_mul, hX, Matrix.mul_zero, trace_zero, sub_zero]

theorem wallDev_norm_ge (hq : 2 ≤ q) {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    3 / 5 * ((q : ℝ) ^ n * (q : ℝ) ^ n) ≤ hsForm LinearMap.id (wallDev q S) (wallDev q S) := by
  have h1 : (1 : Matrix (Two n q) (Two n q) ℂ).trace.re = (q : ℝ) ^ n * (q : ℝ) ^ n := by
    rw [trace_one_two, ← Complex.ofReal_re ((q : ℝ) ^ n * (q : ℝ) ^ n)]
    push_cast
    rfl
  have h2 := wall_proj_le hq hS hS'
  rw [hsForm_wallDev S (haarCE_wallDev S), wallDev, Matrix.mul_sub, wallOp_mul_self, trace_sub, Complex.sub_re, h1]
  linarith

private theorem posSemidef_of_sq {A : Matrix (Two n q) (Two n q) ℂ} (hA : Aᴴ = A) (h2 : A * A = (2 : ℂ) • A) :
    A.PosSemidef := by
  have h : A = ((1 / 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hA, h2, smul_smul]
    norm_num
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (Complex.zero_le_real.mpr (by norm_num))

theorem posSemidef_one_sub_wallOp (S : Finset (Fin n)) : (1 - wallOp (q := q) S).PosSemidef := by
  refine posSemidef_of_sq (by rw [conjTranspose_sub, conjTranspose_one, wallOp_conjTranspose]) ?_
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, wallOp_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    two_smul]
  abel

theorem posSemidef_one_add_wallOp (S : Finset (Fin n)) : (1 + wallOp (q := q) S).PosSemidef := by
  refine posSemidef_of_sq (by rw [conjTranspose_add, conjTranspose_one, wallOp_conjTranspose]) ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, wallOp_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    two_smul]
  abel

/-- `tr (1 − w) = q^{2n} − q^{n+|S|}`. -/
def wallZ (q : ℕ) (S : Finset (Fin n)) : ℝ := (q : ℝ) ^ n * (q : ℝ) ^ n - (q : ℝ) ^ n * (q : ℝ) ^ S.card

theorem wallZ_pos (hq : 2 ≤ q) {S : Finset (Fin n)} (hS' : S ≠ Finset.univ) : 0 < wallZ q S := by
  have hcS' : S.card < n := by simpa using (Finset.card_lt_iff_ne_univ S).2 hS'
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have h := pow_lt_pow_right₀ hqr hcS'
  have h0 : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  unfold wallZ
  nlinarith [mul_lt_mul_of_pos_left h h0]

theorem wallZ_le (S : Finset (Fin n)) : wallZ q S ≤ (q : ℝ) ^ n * (q : ℝ) ^ n := by
  unfold wallZ
  have : (0 : ℝ) ≤ (q : ℝ) ^ n * (q : ℝ) ^ S.card := by positivity
  linarith

theorem trace_one_sub_wallOp (S : Finset (Fin n)) : (1 - wallOp (q := q) S).trace = ((wallZ q S : ℝ) : ℂ) := by
  rw [trace_sub, trace_one_two, trace_wallOp, wallZ]
  push_cast
  rfl

/-- The domain wall test: input `(1 − w)/tr(1 − w)`, measurement `{(1 − w)/2, (1 + w)/2}`. -/
def wallTest (hq : 2 ≤ q) (S : Finset (Fin n)) (hS' : S ≠ Finset.univ) : ParTest n q 2 0 Unit Bool where
  ρ := (((wallZ q S)⁻¹ : ℝ) : ℂ) • (1 - wallOp S)
  ρ_psd := (posSemidef_one_sub_wallOp S).smul (Complex.zero_le_real.mpr (inv_nonneg.2 (wallZ_pos hq hS').le))
  ρ_trace := by
    rw [trace_smul, trace_one_sub_wallOp, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (wallZ_pos hq hS').ne',
      Complex.ofReal_one]
  M b := ((1 / 2 : ℝ) : ℂ) • (bif b then 1 - wallOp S else 1 + wallOp S)
  M_psd b := by
    refine PosSemidef.smul ?_ (Complex.zero_le_real.mpr (by norm_num))
    cases b
    · exact posSemidef_one_add_wallOp S
    · exact posSemidef_one_sub_wallOp S
  M_sum := by
    rw [Fintype.sum_bool, ← smul_add]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [show (1 - wallOp S + (1 + wallOp S) : Matrix (Two n q) (Two n q) ℂ) = (2 : ℂ) • 1 by rw [two_smul]; abel,
      smul_smul]
    norm_num

/-- For a two-outcome test, `|P(true) − Q(true)|` is at most the error. -/
theorem abs_true_le_parErr {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {p p' : ℕ} (T : ParTest n q p p' Unit Bool) (t : ℕ) :
    |(T.M true * (annChanW p p' Unit w t T.ρ - haarCE p p' Unit T.ρ)).trace.re| ≤ parErr (iidLawW n q w t) T := by
  have hsum : (T.M true * (annChanW p p' Unit w t T.ρ - haarCE p p' Unit T.ρ)).trace.re +
      (T.M false * (annChanW p p' Unit w t T.ρ - haarCE p p' Unit T.ρ)).trace.re = 0 := by
    have h := T.M_sum
    rw [Fintype.sum_bool] at h
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, h, Matrix.one_mul, trace_sub, trace_annChanW p p' Unit w hw1,
      (isCondExp_haarCE p p' Unit).trace, sub_self, Complex.zero_re]
  unfold parErr tv
  simp only [iidLawW_parProb, haarLaw_parProb, Fintype.sum_bool]
  simp only [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  rw [show (T.M false * (annChanW p p' Unit w t T.ρ - haarCE p p' Unit T.ρ)).trace.re =
    -(T.M true * (annChanW p p' Unit w t T.ρ - haarCE p p' Unit T.ρ)).trace.re by linarith, abs_neg]
  linarith

/-- The advantage of the domain wall test is `⟨d, Φ^t d⟩ / (2 tr(1 − w))`. -/
theorem wallTest_adv (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {S : Finset (Fin n)}
    (hS' : S ≠ Finset.univ) (t : ℕ) :
    ((wallTest hq S hS').M true * (annChanW 2 0 Unit w t (wallTest hq S hS').ρ -
      haarCE 2 0 Unit (wallTest hq S hS').ρ)).trace.re =
      1 / 2 * ((wallZ q S)⁻¹ * hsForm LinearMap.id (wallDev q S) (annChanW 2 0 Unit w t (wallDev q S))) := by
  have hE := isCondExp_haarCE (n := n) (q := q) 2 0 Unit
  have hone : annChanW 2 0 Unit w t (1 : Matrix (Two n q) (Two n q) ℂ) = 1 := by
    have h := annChanW_haarCE 2 0 Unit w hw1 t (1 : Matrix (Two n q) (Two n q) ℂ)
    rwa [hE.map_one] at h
  have hdev : annChanW 2 0 Unit w t (wallDev q S) =
      annChanW 2 0 Unit w t (wallOp S) - haarCE 2 0 Unit (wallOp S) := by
    rw [wallDev, map_sub, annChanW_haarCE 2 0 Unit w hw1]
  have hX : haarCE 2 0 Unit (annChanW 2 0 Unit w t (wallDev q S)) = 0 := by
    rw [haarCE_annChanW 2 0 Unit w hw1, haarCE_wallDev]
  have htr : (annChanW 2 0 Unit w t (wallDev q S)).trace = 0 := by
    rw [← hE.trace, hX, trace_zero]
  have hdiff : annChanW 2 0 Unit w t (wallTest hq S hS').ρ - haarCE 2 0 Unit (wallTest hq S hS').ρ =
      (((wallZ q S)⁻¹ : ℝ) : ℂ) • (-(annChanW 2 0 Unit w t (wallDev q S))) := by
    change annChanW 2 0 Unit w t ((((wallZ q S)⁻¹ : ℝ) : ℂ) • (1 - wallOp S)) -
      haarCE 2 0 Unit ((((wallZ q S)⁻¹ : ℝ) : ℂ) • (1 - wallOp S)) = _
    rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_sub, map_sub, map_sub, hone, hE.map_one, hdev]
    congr 1
    abel
  rw [hdiff, hsForm_wallDev S hX]
  change ((((1 / 2 : ℝ) : ℂ) • (1 - wallOp S)) * _).trace.re = _
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, trace_neg, trace_sub, htr, zero_sub,
    neg_neg]

/-! ## The cut bound -/

theorem cutW_le_one {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (S : Finset (Fin n)) :
    cutW w S ≤ 1 := by
  rw [← hw1, cutW]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hw0 e

theorem cutW_nonneg' {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) : 0 ≤ cutW w S :=
  Finset.sum_nonneg fun e _ => hw0 e

/-- **Cut lower bound for `k = 2`.** Let the edges be i.i.d. with law `w` and the gates Haar. If after `t` gates the
sector `(2, 0)` has error at most `ε` (half diamond norm), then `(3/10) (1 − cutW w S)^t ≤ ε` for every nonempty
proper subset `S` of the sites, where `cutW w S` is the probability that a gate crosses the cut. -/
theorem cut_lower_of_parErrLe (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) {t : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q w t) 2 0 ε) : 3 / 10 * (1 - cutW w S) ^ t ≤ ε := by
  refine le_trans ?_ (h Unit Bool (wallTest hq S hS'))
  refine le_trans ?_ ((le_abs_self _).trans (abs_true_le_parErr hw1 (wallTest hq S hS') t))
  rw [wallTest_adv hq hw1 hS' t]
  have hZ := wallZ_pos hq hS'
  have hZ' := wallZ_le (q := q) S
  have hr : 0 ≤ (1 - cutW w S) ^ t := pow_nonneg (sub_nonneg.2 (cutW_le_one hw0 hw1 S)) t
  have h1 := survival_le hw0 hw1 S (fun e he => gateCE_wallDev (q := q) S e he) t
  have h2 := mul_le_mul_of_nonneg_left (wallDev_norm_ge hq hS hS') hr
  have h3 : 3 / 5 * (1 - cutW w S) ^ t * wallZ q S ≤
      hsForm LinearMap.id (wallDev q S) (annChanW 2 0 Unit w t (wallDev q S)) :=
    calc 3 / 5 * (1 - cutW w S) ^ t * wallZ q S
        ≤ 3 / 5 * (1 - cutW w S) ^ t * ((q : ℝ) ^ n * (q : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hZ' (by positivity)
      _ = (1 - cutW w S) ^ t * (3 / 5 * ((q : ℝ) ^ n * (q : ℝ) ^ n)) := by ring
      _ ≤ _ := h2.trans h1
  have h4 := (le_div_iff₀ hZ).2 h3
  rw [← div_eq_inv_mul]
  linarith

/-- Error below `3/10` in the sector `(2, 0)` needs at least one gate. -/
theorem one_le_of_parErrLe (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {t : ℕ} {ε : ℝ} (hε : ε < 3 / 10) (h : ParErrLe (iidLawW n q w t) 2 0 ε) : 1 ≤ t := by
  by_contra h0
  obtain rfl : t = 0 := by omega
  have hne : ({⟨0, by omega⟩} : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have := congrArg Finset.card h
    simp at this
    omega
  have := cut_lower_of_parErrLe hq hw0 hw1 (Finset.singleton_nonempty _) hne h
  rw [pow_zero] at this
  linarith

/-! ## The logarithmic form -/

/-- `(3/10) (1 − p)^t ≤ ε ≤ 1/4` with `p ≤ 2/3` gives `log (1/ε) ≤ 24 p t`. -/
theorem log_le_of_pow_le {p ε : ℝ} {t : ℕ} (hp : p ≤ 2 / 3) (hε : ε ≤ 1 / 4) (hp0 : 0 ≤ p)
    (h : 3 / 10 * (1 - p) ^ t ≤ ε) : Real.log (1 / ε) ≤ 24 * p * t := by
  have h1p : 0 < 1 - p := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  -- `log (1 − p) ≥ −3p`
  have h2 : -(3 * p) ≤ Real.log (1 - p) := by
    have h3 := Real.one_sub_inv_le_log_of_pos h1p
    have h4 : (1 - p)⁻¹ ≤ 1 + 3 * p := by
      rw [inv_le_iff_one_le_mul₀ h1p]
      nlinarith
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t)
  -- `−log (3/10) ≤ (7/8) log 4 ≤ (7/8) log (1/ε)`
  have h6 : 4 * Real.log (10 / 3) ≤ 7 * Real.log 2 := by
    have : Real.log ((10 / 3 : ℝ) ^ 4) ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at this
    exact_mod_cast this
  have h7 : Real.log (3 / 10) = -Real.log (10 / 3) := by rw [← Real.log_inv]; norm_num
  have h8 : Real.log ε ≤ -(2 * Real.log 2) := by
    have h9 := Real.log_le_log hε0 hε
    have h10 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [h10] at h9
  rw [one_div, Real.log_inv]
  nlinarith

/-- The cut weights of the single sites sum to at most `2`. -/
theorem sum_cutW_singleton_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    ∑ x : Fin n, cutW w {x} ≤ 2 := by
  classical
  have h : ∀ (e : Edge n) (x : Fin n), (if IsConflict {x} e then w e else 0) ≤
      (if e.1.1 = x then w e else 0) + (if e.1.2 = x then w e else 0) := by
    intro e x
    have := hw0 e
    by_cases h1 : e.1.1 = x <;> by_cases h2 : e.1.2 = x <;> simp [IsConflict, h1, h2, this]
  calc ∑ x : Fin n, cutW w {x} = ∑ e, ∑ x : Fin n, if IsConflict {x} e then w e else 0 := by
        simp only [cutW, Finset.sum_filter]
        exact Finset.sum_comm
    _ ≤ ∑ e, ∑ x : Fin n, ((if e.1.1 = x then w e else 0) + (if e.1.2 = x then w e else 0)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun x _ => h e x
    _ = ∑ e, (w e + w e) := by simp [Finset.sum_add_distrib]
    _ = 2 := by rw [Finset.sum_add_distrib, hw1]; norm_num

/-- On `n ≥ 3` sites some site is hit by a gate with probability at most `2/3`. -/
theorem exists_cutW_singleton_le (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    ∃ x : Fin n, cutW w {x} ≤ 2 / 3 := by
  by_contra hcon
  push Not at hcon
  have h1 := sum_cutW_singleton_le hw0 hw1
  have h2 : ∑ _x : Fin n, (2 / 3 : ℝ) < ∑ x : Fin n, cutW w {x} :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun x _ => hcon x
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **Cut lower bound for `k = 2`, logarithmic form.** On `n ≥ 3` sites, if `t` i.i.d. gates of edge law `w` have
sector-`(2, 0)` error at most `ε ≤ 1/4`, then `log (1/ε) ≤ 24 · cutW w S · t` for every nonempty proper `S`. If
`cutW w S > 2/3` the bound comes from a single site, which a gate hits with probability at most `2/3`. -/
theorem log_le_of_parErrLe (hq : 2 ≤ q) (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) {t : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q w t) 2 0 ε) : Real.log (1 / ε) ≤ 24 * cutW w S * t := by
  rcases le_or_gt (cutW w S) (2 / 3) with hp | hp
  · exact log_le_of_pow_le hp hε (cutW_nonneg' hw0 S) (cut_lower_of_parErrLe hq hw0 hw1 hS hS' h)
  · obtain ⟨x, hx⟩ := exists_cutW_singleton_le hn hw0 hw1
    have hne : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h
      simp at this
      omega
    have h1 := log_le_of_pow_le hx hε (cutW_nonneg' hw0 _)
      (cut_lower_of_parErrLe hq hw0 hw1 (Finset.singleton_nonempty x) hne h)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg t))
    linarith

/-! ## Uniformly random edges of a graph -/

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The probability that a uniformly random edge of `G` crosses the cut `S` is `|∂S| / E`. -/
theorem cutW_reW_eq_bd (S : Finset (Fin n)) :
    cutW (reW G) S = ((SetChain.bd G S).card : ℝ) / (reE G : ℝ) := cutW_reW G S

/-- A graph with a crossing edge has an edge. -/
theorem reE_pos_of_bd {S : Finset (Fin n)} (h : 0 < (SetChain.bd G S).card) : 0 < reE G := by
  obtain ⟨p, hp⟩ := Finset.card_pos.1 h
  obtain ⟨e, he, -⟩ := exists_gEdge_of_adj (SetChain.mem_bd.1 hp).2.2
  exact Finset.card_pos.2 ⟨e, he⟩

/-- **Cut lower bound for `k = 2`, uniformly random edges of `G`.** If the cut `S` has `c` boundary edges and `t`
gates have sector-`(2, 0)` error at most `ε`, then `(3/10) (1 − c/E)^t ≤ ε`. -/
theorem graph_cut_lower_of_parErrLe (hq : 2 ≤ q) (hE : 0 < reE G) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) {t : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) : 3 / 10 * (1 - (c : ℝ) / reE G) ^ t ≤ ε := by
  have h1 := cut_lower_of_parErrLe hq (reW_nonneg G) (sum_reW hE) hS hS' h
  rwa [cutW_reW_eq_bd, hc] at h1

private theorem graph_log_arith {E c L t : ℝ} (hE : 0 < E) (hc : 0 < c) (h : L ≤ 24 * (c / E) * t) :
    1 / 24 * (E / c) * L ≤ t := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / 24 * (E / c) by positivity)
  have h2 : 1 / 24 * (E / c) * (24 * (c / E) * t) = t := by field_simp
  rwa [h2] at h1

/-- **Logarithmic form for uniformly random edges of `G`**: on `n ≥ 3` sites, sector-`(2, 0)` error at most
`ε ≤ 1/4` needs `t ≥ (1/24) (E/c) log (1/ε)` gates, for every cut with `c` boundary edges. (For `c = 0` the right
side is `0` by the convention `E/0 = 0`.) -/
theorem graph_log_lower_of_parErrLe (hq : 2 ≤ q) (hn : 3 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) {t : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) :
    1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / ε) ≤ t := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp
  have hE : 0 < reE G := reE_pos_of_bd (S := S) (by omega)
  have h1 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW hE) hS hS' hε h
  rw [cutW_reW_eq_bd, hc] at h1
  exact graph_log_arith (by exact_mod_cast hE) (by exact_mod_cast h0) h1

/-- The logarithmic form on any number of sites, for a cut crossed by at most two thirds of the edges. -/
theorem graph_log_lower_of_parErrLe_of_le (hq : 2 ≤ q) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) (hcE : 3 * c ≤ 2 * reE G) {t : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 4) (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) :
    1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / ε) ≤ t := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp
  have hE : 0 < reE G := reE_pos_of_bd (S := S) (by omega)
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hle : (c : ℝ) / reE G ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hEr (by norm_num)]
    have : (3 : ℝ) * c ≤ 2 * reE G := by exact_mod_cast hcE
    linarith
  exact graph_log_arith hEr (by exact_mod_cast h0)
    (log_le_of_pow_le hle hε (by positivity) (graph_cut_lower_of_parErrLe hq hE hS hS' hc h))

end Graph

end StrongKDesign

end
