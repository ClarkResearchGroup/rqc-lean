import Designs.CutBounds.SwapOperators
import Designs.Graphs.EdgeWeight
import RqcLean.Graph.EdgeBoundary

/-!
# Lower bound for `k = 2` designs from random edges: the cut bound

Paper: `Notes/14_12_tree_packing_lift.tex`, Theorem `t:lower` and section `s:lower`. Let `W` be the swap of the two
copies of the sites of `S` (`wallOp Sᶜ`) and `F` the swap of all sites. The test measures `{(1 − W)/2, (1 + W)/2}` on
two inputs: `|0…0⟩` on both copies, for which every swap has mean `1`, and the normalized projection onto `W = −1`,
`F = 1`. Both have trace `1` and `F`-mean `1`, so `W` has the same Haar mean for both. The difference of the swap means
is nonnegative for every set of sites, a random gate keeps it nonnegative, and gates that do not cross the cut keep its
initial value `2` at `S`. So after `t` gates the two means of `W` differ by at least `2 (1 − cutW w S)^t`, while an
error `ε` allows a difference of at most `4 ε`.

## Main results

* `cut_lower_of_parErrLe`: for gates on i.i.d. edges of law `w`, sector-`(2, 0)` error at most `ε` after `t` gates
  forces `(1/2) (1 − cutW w S)^t ≤ ε`, for every nonempty proper `S`.
* `graph_cut_lower_of_parErrLe`: for uniformly random edges of `G`, `(1/2) (1 − c/E)^t ≤ ε` if `S` has `c` boundary
  edges.
* `one_le_of_parErrLe`: error `ε < 1/2` needs at least one gate.
* `log_le_of_parErrLe`: for `n ≥ 3` and `ε ≤ 1/4`, `log (1/ε) ≤ 4 · cutW w S · t`.
* `graph_log_lower_quarter`: for `n ≥ 3` and `ε ≤ 1/4`, `t ≥ (1/4) (E/c) log (1/ε)`, for any cut with `c`
  boundary edges, also if every edge crosses it (`c = E`); `graph_log_lower_of_parErrLe` is the weaker form with
  constant `1/24`, for proofs whose own constants are fitted to it.
* `graph_log_lower_of_parErrLe_of_le`: the bound with constant `1/4` on any number of sites if `3 c ≤ 2 E`.

The logarithmic form needs `n ≥ 3` (or `3 c ≤ 2 E`): on two sites joined by one edge, `c = E = 1` and a single gate is
Haar on the whole system, so `t = 1` has error `0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Nonnegative swap means under random gates -/

theorem cutW_le_one {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (S : Finset (Fin n)) :
    cutW w S ≤ 1 := by
  rw [← hw1, cutW]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hw0 e

theorem cutW_nonneg' {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) : 0 ≤ cutW w S :=
  Finset.sum_nonneg fun e _ => hw0 e

/-- One random gate keeps the fraction `1 − cutW w B` of the mean of the swap on `B`, if all swap means are
nonnegative. -/
theorem one_sub_cutW_mul_trace_le (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {X : Matrix (Two n q) (Two n q) ℂ} (hX : ∀ A : Finset (Fin n), 0 ≤ (wallOp Aᶜ * X).trace.re)
    (B : Finset (Fin n)) :
    (1 - cutW w B) * (wallOp Bᶜ * X).trace.re ≤ (wallOp Bᶜ * avgGateCEw 2 0 Unit w X).trace.re := by
  have h1 : (wallOp Bᶜ * avgGateCEw 2 0 Unit w X).trace.re =
      ∑ e, w e * (wallOp Bᶜ * gateCE 2 0 Unit e X).trace.re := by
    rw [avgGateCEw_apply, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hc : 1 - cutW w B = ∑ e, if IsConflict B e then 0 else w e := by
    rw [← hw1, cutW, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [h1, hc, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [trace_mul_gateCE_wallOp hq]
  split_ifs with h
  · rw [zero_mul]
    exact mul_nonneg (hw0 e) (mul_nonneg (by positivity) (add_nonneg (hX _) (hX _)))
  · exact le_rfl

/-- **Survival of a swap mean**: if all swap means of `X` are nonnegative, then `t` random gates keep at least the
fraction `(1 − cutW w B)^t` of the mean of the swap on `B`. -/
theorem pow_mul_le_trace_annChanW (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {X : Matrix (Two n q) (Two n q) ℂ} (hX : ∀ A : Finset (Fin n), 0 ≤ (wallOp Aᶜ * X).trace.re) (t : ℕ)
    (B : Finset (Fin n)) :
    (1 - cutW w B) ^ t * (wallOp Bᶜ * X).trace.re ≤ (wallOp Bᶜ * annChanW 2 0 Unit w t X).trace.re := by
  have hr : ∀ A : Finset (Fin n), 0 ≤ 1 - cutW w A := fun A => sub_nonneg.2 (cutW_le_one hw0 hw1 A)
  induction t generalizing B with
  | zero => exact le_of_eq (by rw [pow_zero, one_mul, annChanW_zero])
  | succ t ih =>
    have h1 : ∀ A : Finset (Fin n), 0 ≤ (wallOp Aᶜ * annChanW 2 0 Unit w t X).trace.re := fun A =>
      (mul_nonneg (pow_nonneg (hr A) t) (hX A)).trans (ih A)
    have h2 := one_sub_cutW_mul_trace_le hq hw0 hw1 h1 B
    rw [annChanW_succ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih B) (hr B)).trans h2

/-! ## The test -/

private theorem posSemidef_of_sq {A : Matrix (Two n q) (Two n q) ℂ} (hA : Aᴴ = A) (h2 : A * A = (2 : ℂ) • A) :
    A.PosSemidef := by
  have h : A = ((1 / 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hA, h2, smul_smul]
    norm_num
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (Complex.zero_le_real.mpr (by norm_num))

theorem one_sub_wallOp_mul_self (S : Finset (Fin n)) :
    (1 - wallOp (q := q) S) * (1 - wallOp S) = (2 : ℂ) • (1 - wallOp S) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, wallOp_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    two_smul]
  abel

theorem posSemidef_one_sub_wallOp (S : Finset (Fin n)) : (1 - wallOp (q := q) S).PosSemidef :=
  posSemidef_of_sq (by rw [conjTranspose_sub, conjTranspose_one, wallOp_conjTranspose]) (one_sub_wallOp_mul_self S)

theorem posSemidef_one_add_wallOp (S : Finset (Fin n)) : (1 + wallOp (q := q) S).PosSemidef := by
  refine posSemidef_of_sq (by rw [conjTranspose_add, conjTranspose_one, wallOp_conjTranspose]) ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, wallOp_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    two_smul]
  abel

/-- The measurement `{(1 − w)/2, (1 + w)/2}`, `w = wallOp S`, on the input `ρ`. -/
def wallTest (S : Finset (Fin n)) (ρ : Matrix (Two n q) (Two n q) ℂ) (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    ParTest n q 2 0 Unit Bool where
  ρ := ρ
  ρ_psd := hρ
  ρ_trace := h1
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

/-- If the sector-`(2, 0)` error is at most `ε`, a swap mean after the gates is within `2 ε` of its Haar value. -/
theorem abs_trace_wallOp_sub_haar_le {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {t : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q w t) 2 0 ε) (S : Finset (Fin n)) {ρ : Matrix (Two n q) (Two n q) ℂ}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    |(wallOp S * annChanW 2 0 Unit w t ρ).trace.re - (wallOp S * haarCE 2 0 Unit ρ).trace.re| ≤ 2 * ε := by
  have h2 := (abs_true_le_parErr hw1 (wallTest S ρ hρ h1) t).trans (h Unit Bool (wallTest S ρ hρ h1))
  have htr : (annChanW 2 0 Unit w t ρ - haarCE 2 0 Unit ρ).trace = 0 := by
    rw [trace_sub, trace_annChanW 2 0 Unit w hw1, (isCondExp_haarCE 2 0 Unit).trace, sub_self]
  have h3 : ((wallTest S ρ hρ h1).M true * (annChanW 2 0 Unit w t (wallTest S ρ hρ h1).ρ -
      haarCE 2 0 Unit (wallTest S ρ hρ h1).ρ)).trace.re =
      -(1 / 2 * ((wallOp S * annChanW 2 0 Unit w t ρ).trace.re - (wallOp S * haarCE 2 0 Unit ρ).trace.re)) := by
    change ((((1 / 2 : ℝ) : ℂ) • (1 - wallOp S)) * (annChanW 2 0 Unit w t ρ - haarCE 2 0 Unit ρ)).trace.re = _
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      htr, zero_sub, Complex.neg_re, Matrix.mul_sub, trace_sub, Complex.sub_re]
    ring
  rw [h3, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  linarith

/-! ## The second input -/

/-- A state with `W = −1` for the swap `W` of the sites of `S` and `F = 1` for the swap `F` of all sites: the
normalization of `(1 − W) (1 + F) (1 − W)`, whose trace is `2 q^n (q^|S| − 1) (q^(n−|S|) − 1)`. -/
theorem exists_antisymm_input (hq : 2 ≤ q) {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    ∃ σ : Matrix (Two n q) (Two n q) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ wallOp ∅ * σ = σ ∧ wallOp Sᶜ * σ = -σ := by
  have hWF : wallOp (q := q) Sᶜ * wallOp ∅ = wallOp S := by rw [wallOp_mul_empty, compl_compl]
  have hFW : wallOp (q := q) ∅ * wallOp Sᶜ = wallOp Sᶜ * wallOp ∅ := by
    have h : (wallOp (q := q) Sᶜ * wallOp ∅)ᴴ = wallOp Sᶜ * wallOp ∅ := by rw [hWF, wallOp_conjTranspose]
    rwa [conjTranspose_mul, wallOp_conjTranspose, wallOp_conjTranspose] at h
  have hA : (1 - wallOp (q := q) Sᶜ)ᴴ = 1 - wallOp Sᶜ := by
    rw [conjTranspose_sub, conjTranspose_one, wallOp_conjTranspose]
  have hpsd := (posSemidef_one_add_wallOp (q := q) (∅ : Finset (Fin n))).mul_mul_conjTranspose_same
    (1 - wallOp (q := q) Sᶜ)
  rw [hA] at hpsd
  set X : Matrix (Two n q) (Two n q) ℂ := (1 - wallOp Sᶜ) * (1 + wallOp ∅) * (1 - wallOp Sᶜ) with hX
  have hFX : wallOp ∅ * X = X := by
    have e1 : wallOp (q := q) ∅ * (1 - wallOp Sᶜ) = (1 - wallOp Sᶜ) * wallOp ∅ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hFW]
    have e2 : wallOp (q := q) (∅ : Finset (Fin n)) * (1 + wallOp ∅) = 1 + wallOp ∅ := by
      rw [Matrix.mul_add, Matrix.mul_one, wallOp_mul_self, add_comm]
    calc wallOp ∅ * X = (wallOp ∅ * (1 - wallOp Sᶜ)) * (1 + wallOp ∅) * (1 - wallOp Sᶜ) := by
          simp only [hX, Matrix.mul_assoc]
      _ = (1 - wallOp Sᶜ) * (wallOp ∅ * (1 + wallOp ∅)) * (1 - wallOp Sᶜ) := by
          rw [e1]
          simp only [Matrix.mul_assoc]
      _ = X := by simp only [e2, hX]
  have hWX : wallOp Sᶜ * X = -X := by
    have e3 : wallOp (q := q) Sᶜ * (1 - wallOp Sᶜ) = -(1 - wallOp Sᶜ) := by
      rw [Matrix.mul_sub, Matrix.mul_one, wallOp_mul_self, neg_sub]
    calc wallOp Sᶜ * X = (wallOp Sᶜ * (1 - wallOp Sᶜ)) * (1 + wallOp ∅) * (1 - wallOp Sᶜ) := by
          simp only [hX, Matrix.mul_assoc]
      _ = -X := by simp only [e3, hX, Matrix.neg_mul]
  -- the trace
  have hb := hS.card_pos
  have hbn : S.card < n := by simpa using (Finset.card_lt_iff_ne_univ S).2 hS'
  have hcc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hc : 0 < Sᶜ.card := by omega
  have hbc : (q : ℝ) ^ n = (q : ℝ) ^ S.card * (q : ℝ) ^ Sᶜ.card := by
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨z, hz, hXz⟩ : ∃ z : ℝ, 0 < z ∧ X.trace = (z : ℂ) := by
    refine ⟨2 * ((q : ℝ) ^ n * (q : ℝ) ^ n + (q : ℝ) ^ n -
      ((q : ℝ) ^ n * (q : ℝ) ^ Sᶜ.card + (q : ℝ) ^ n * (q : ℝ) ^ S.card)), ?_, ?_⟩
    · have hqr : (1 : ℝ) < q := by exact_mod_cast hq
      have hu : 1 < (q : ℝ) ^ S.card := one_lt_pow₀ hqr hb.ne'
      have hv : 1 < (q : ℝ) ^ Sᶜ.card := one_lt_pow₀ hqr hc.ne'
      have h1 := mul_pos (sub_pos.2 hu) (sub_pos.2 hv)
      have h2 : 0 < (q : ℝ) ^ n := by positivity
      have h3 := mul_pos (mul_pos two_pos h2) h1
      refine h3.trans_eq ?_
      rw [hbc]
      ring
    · rw [hX, trace_mul_comm, ← Matrix.mul_assoc, one_sub_wallOp_mul_self, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Matrix.sub_mul, Matrix.one_mul, trace_sub, Matrix.mul_add, Matrix.mul_one, hWF, trace_add, trace_add,
        trace_one_two, trace_wallOp, trace_wallOp, trace_wallOp, Finset.card_empty, pow_zero, mul_one]
      push_cast
      ring
  refine ⟨((z⁻¹ : ℝ) : ℂ) • X, hpsd.smul (Complex.zero_le_real.mpr (inv_nonneg.2 hz.le)), ?_, ?_, ?_⟩
  · rw [trace_smul, hXz, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.ofReal_one]
  · rw [Matrix.mul_smul, hFX]
  · rw [Matrix.mul_smul, hWX, smul_neg]

/-! ## The cut bound -/

/-- **Cut lower bound for `k = 2`.** Let the edges be i.i.d. with law `w` and the gates Haar. If after `t` gates the
sector `(2, 0)` has error at most `ε` (half diamond norm), then `(1/2) (1 − cutW w S)^t ≤ ε` for every nonempty
proper subset `S` of the sites, where `cutW w S` is the probability that a gate crosses the cut. -/
theorem cut_lower_of_parErrLe (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) {t : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q w t) 2 0 ε) : 1 / 2 * (1 - cutW w S) ^ t ≤ ε := by
  have : NeZero q := ⟨by omega⟩
  have hn : 1 ≤ n := by
    obtain ⟨x, -⟩ := hS
    exact Fin.pos x
  obtain ⟨σ, hσ, hσ1, hσF, hσS⟩ := exists_antisymm_input hq hS hS'
  have h0 : ∀ A : Finset (Fin n), 0 ≤ (wallOp Aᶜ * (pure (zeroTwo n q) - σ)).trace.re := by
    intro A
    have h1 := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_wallOp Aᶜ) hσ
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hσ1, Complex.sub_re] at h1
    rw [Matrix.mul_sub, trace_sub, trace_wallOp_zero, Complex.sub_re]
    exact h1
  have h2 : (wallOp Sᶜ * (pure (zeroTwo n q) - σ)).trace.re = 2 := by
    rw [Matrix.mul_sub, trace_sub, trace_wallOp_zero, hσS, trace_neg, hσ1, Complex.sub_re, Complex.neg_re,
      Complex.one_re]
    norm_num
  have h3 := pow_mul_le_trace_annChanW hq hw0 hw1 h0 t S
  rw [h2, map_sub, Matrix.mul_sub, trace_sub, Complex.sub_re] at h3
  have h4 := (abs_le.1 (abs_trace_wallOp_sub_haar_le hw1 h Sᶜ (posSemidef_pure (zeroTwo n q)) (trace_pure _))).2
  have h5 := (abs_le.1 (abs_trace_wallOp_sub_haar_le hw1 h Sᶜ hσ hσ1)).1
  rw [trace_wallOp_haarCE hq hn S _ (trace_pure _) (trace_wallOp_zero _)] at h4
  rw [trace_wallOp_haarCE hq hn S σ hσ1 (by rw [hσF, hσ1])] at h5
  linarith

/-- Error below `1/2` in the sector `(2, 0)` needs at least one gate. -/
theorem one_le_of_parErrLe (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {t : ℕ} {ε : ℝ} (hε : ε < 1 / 2) (h : ParErrLe (iidLawW n q w t) 2 0 ε) : 1 ≤ t := by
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

/-- `(1/2) (1 − p)^t ≤ ε ≤ 1/4` with `p ≤ 2/3` gives `log (1/ε) ≤ 4 p t`. -/
theorem log_le_of_pow_le {p ε : ℝ} {t : ℕ} (hp : p ≤ 2 / 3) (hε : ε ≤ 1 / 4) (hp0 : 0 ≤ p)
    (h : 1 / 2 * (1 - p) ^ t ≤ ε) : Real.log (1 / ε) ≤ 4 * p * t := by
  have h1p : 0 < 1 - p := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  -- `log (1 − p) ≥ −2p`, from `(1 − p) (1 + 2p + 2p²) = 1 + p (1 − 2p²) ≥ 1`
  have h2 : -(2 * p) ≤ Real.log (1 - p) := by
    have h3 : 1 ≤ (1 - p) * Real.exp (2 * p) := by
      have h4 := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * p)) h1p.le
      have h5 : 0 ≤ p * (1 - 2 * p ^ 2) :=
        mul_nonneg hp0 (by nlinarith only [mul_nonneg hp0 (sub_nonneg.2 hp), hp])
      have h6 : (1 - p) * (1 + 2 * p + (2 * p) ^ 2 / 2) = 1 + p * (1 - 2 * p ^ 2) := by ring
      linarith
    have h7 := Real.log_nonneg h3
    rw [Real.log_mul h1p.ne' (Real.exp_pos _).ne', Real.log_exp] at h7
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t)
  have h6 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  -- `log 2 ≤ (1/2) log (1/ε)`
  have h8 : Real.log ε ≤ -(2 * Real.log 2) := by
    have h9 := Real.log_le_log hε0 hε
    have h10 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [h10] at h9
  rw [h6] at hlog
  rw [one_div, Real.log_inv]
  linarith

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

/-- Some site is hit by a gate with probability at most `2/n`. -/
theorem exists_mul_cutW_singleton_le (hn : 1 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    ∃ v : Fin n, (n : ℝ) * cutW w {v} ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 := mul_le_mul_of_nonneg_left (sum_cutW_singleton_le hw0 hw1) (Nat.cast_nonneg (α := ℝ) n)
  have h2 : ∑ _x : Fin n, (2 : ℝ) < ∑ x : Fin n, (n : ℝ) * cutW w {x} :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun x _ => hcon x
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h2
  exact absurd h2 h1.not_gt

/-- On `n ≥ 3` sites some site is hit by a gate with probability at most `2/3`. -/
theorem exists_cutW_singleton_le (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) :
    ∃ x : Fin n, cutW w {x} ≤ 2 / 3 := by
  obtain ⟨x, hx⟩ := exists_mul_cutW_singleton_le (by omega) hw0 hw1
  have hx0 : 0 ≤ cutW w {x} := Finset.sum_nonneg fun e _ => hw0 e
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨x, by linarith only [hx, mul_le_mul_of_nonneg_right h3 hx0]⟩

/-- **Cut lower bound for `k = 2`, logarithmic form.** On `n ≥ 3` sites, if `t` i.i.d. gates of edge law `w` have
sector-`(2, 0)` error at most `ε ≤ 1/4`, then `log (1/ε) ≤ 4 · cutW w S · t` for every nonempty proper `S`. If
`cutW w S > 2/3` the bound comes from a single site, which a gate hits with probability at most `2/3`. -/
theorem log_le_of_parErrLe (hq : 2 ≤ q) (hn : 3 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) {t : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q w t) 2 0 ε) : Real.log (1 / ε) ≤ 4 * cutW w S * t := by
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
gates have sector-`(2, 0)` error at most `ε`, then `(1/2) (1 − c/E)^t ≤ ε`. -/
theorem graph_cut_lower_of_parErrLe (hq : 2 ≤ q) (hE : 0 < reE G) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) {t : ℕ} {ε : ℝ}
    (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) : 1 / 2 * (1 - (c : ℝ) / reE G) ^ t ≤ ε := by
  have h1 := cut_lower_of_parErrLe hq (reW_nonneg G) (sum_reW hE) hS hS' h
  rwa [cutW_reW_eq_bd, hc] at h1

private theorem graph_log_arith {E c L t : ℝ} (hE : 0 < E) (hc : 0 < c) (h : L ≤ 4 * (c / E) * t) :
    1 / 4 * (E / c) * L ≤ t := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / 4 * (E / c) by positivity)
  have h2 : 1 / 4 * (E / c) * (4 * (c / E) * t) = t := by field_simp
  rwa [h2] at h1

/-- **Logarithmic form for uniformly random edges of `G`**: on `n ≥ 3` sites, sector-`(2, 0)` error at most
`ε ≤ 1/4` needs `t ≥ (1/4) (E/c) log (1/ε)` gates, for every cut with `c` boundary edges. (For `c = 0` the right
side is `0` by the convention `E/0 = 0`.) -/
theorem graph_log_lower_quarter (hq : 2 ≤ q) (hn : 3 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) {t : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) :
    1 / 4 * ((reE G : ℝ) / c) * Real.log (1 / ε) ≤ t := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp
  have hE : 0 < reE G := reE_pos_of_bd (S := S) (by omega)
  have h1 := log_le_of_parErrLe hq hn (reW_nonneg G) (sum_reW hE) hS hS' hε h
  rw [cutW_reW_eq_bd, hc] at h1
  exact graph_log_arith (by exact_mod_cast hE) (by exact_mod_cast h0) h1

/-- `graph_log_lower_quarter` with the constant `1/24`. -/
theorem graph_log_lower_of_parErrLe (hq : 2 ≤ q) (hn : 3 ≤ n) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) {t : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) :
    1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / ε) ≤ t := by
  have h1 := graph_log_lower_quarter hq hn hS hS' hc hε h
  have h2 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

/-- The logarithmic form on any number of sites, for a cut crossed by at most two thirds of the edges. -/
theorem graph_log_lower_of_parErrLe_of_le (hq : 2 ≤ q) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {c : ℕ} (hc : (SetChain.bd G S).card = c) (hcE : 3 * c ≤ 2 * reE G) {t : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 4) (h : ParErrLe (iidLawW n q (reW G) t) 2 0 ε) :
    1 / 4 * ((reE G : ℝ) / c) * Real.log (1 / ε) ≤ t := by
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
