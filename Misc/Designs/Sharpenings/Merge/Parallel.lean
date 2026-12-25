import Designs.KCopies.Averages.EntropyToError
import Misc.Designs.Sharpenings.Merge.ParallelStatement
import Misc.Designs.Sharpenings.Sharp1D.Proof

/-!
# Additive error for parallel queries from the squared norm of the whole circuit

## Main results

* `re_trace_effect_sub_le_of_hsN`: let `M` be bimodular over the range of the conditional expectation `F`, and let
  `‖M Y‖² ≤ (1 + δ) ‖F Y‖²` for all positive semidefinite `Y`. Then `re tr(P (M σ)) − re tr(P (F σ)) ≤ √δ` for every
  state `σ ≻ 0` and every effect `0 ≤ P ≤ 1`.
* **`weakErrLe_of_hsN`**: the norm bound for all gates of a circuit gives `WeakErrLe` with the error `√δ`. For relative
  error the same bound is needed for each half of the circuit (`relDesignLe_of_hsN`).
* **`brickworkWeakParallel`**: the proof of `BrickworkWeakParallel`.

## Proof

Let `a = (F σ) ^ (1/4)`, which lies in the range of `F`, and `Y = a⁻¹ σ a⁻¹`. Then `F Y = a²` has norm `1`, and
`(M − F) σ = a W a` with `W = (M − F) Y`, `‖W‖ ≤ √δ`. So `tr(P (M − F) σ) = tr((a P a) W) ≤ ‖a P a‖ √δ`, and
`‖a P a‖² = tr(P a² P a²) ≤ tr(a⁴) = 1`. The norm bound with `δ = ε²` needs a depth proportional to
`log (n / ε²) / 2 = log n / 2 + log (1/ε)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `re tr(P X) ≤ re tr X` for `P ≤ 1` and `X ⪰ 0`. -/
theorem re_trace_mul_le_of_le_one {P X : Matrix ι ι ℂ} (hP1 : (1 - P).PosSemidef) (hX : X.PosSemidef) :
    (P * X).trace.re ≤ X.trace.re := by
  have h := Rqc.re_trace_mul_nonneg hP1 hX
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h
  linarith only [h]

/-- **From the squared norm to effects.** If `‖M Y‖² ≤ (1 + δ) ‖F Y‖²` for all `Y ⪰ 0` and `M` is bimodular over the
range of `F`, then an effect `P` distinguishes `M σ` from `F σ` by at most `√δ`, for every state `σ ≻ 0`. -/
theorem re_trace_effect_sub_le_of_hsN {F M : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hFM : ∀ X, F (M X) = F X) (hbi : ∀ A B X, F A = A → F B = B → M (A * X * B) = A * M X * B) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ Y, Y.PosSemidef → hsN (M Y) ≤ (1 + δ) * hsN (F Y)) {P σ : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) (hσ : σ.PosDef) (hσ1 : σ.trace.re = 1) :
    (P * M σ).trace.re - (P * F σ).trace.re ≤ √δ := by
  -- `r = √(F σ)` and `a = √r`
  have hT := hF.posDef hσ
  obtain ⟨r, hr, hrr, hFr⟩ : ∃ r : Matrix ι ι ℂ, r.PosDef ∧ r * r = F σ ∧ F r = r :=
    ⟨Rqc.msqrt (F σ), relSandwich_posDef_msqrt hT, Rqc.msqrt_mul_msqrt_of_posSemidef hT.posSemidef,
      hF.cfc_mem_fixed (hF.idem σ) _⟩
  obtain ⟨a, ha, haa, hFa⟩ : ∃ a : Matrix ι ι ℂ, a.PosDef ∧ a * a = r ∧ F a = a :=
    ⟨Rqc.msqrt r, relSandwich_posDef_msqrt hr, Rqc.msqrt_mul_msqrt_of_posSemidef hr.posSemidef,
      hF.cfc_mem_fixed hFr _⟩
  have had := (Matrix.isUnit_iff_isUnit_det a).mp ha.isUnit
  have hai : a⁻¹ᴴ = a⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, ha.1.eq]
  have hFi := hF.inv_fixed ha hFa
  have hac := Matrix.mul_nonsing_inv a had
  have hca := Matrix.nonsing_inv_mul a had
  generalize a⁻¹ = c at hai hFi hac hca
  have htr : (r * r).trace.re = 1 := by rw [hrr, hF.trace, hσ1]
  have hY : (c * σ * c).PosSemidef := by
    have := hσ.posSemidef.mul_mul_conjTranspose_same c
    rwa [hai] at this
  have hFY : F (c * σ * c) = r := by
    rw [hF.map_mul_mul_of_fixed hFi hFi, ← hrr, ← haa]
    calc c * (a * a * (a * a)) * c = c * a * (a * a) * (a * c) := by simp only [Matrix.mul_assoc]
      _ = a * a := by rw [hca, hac, Matrix.one_mul, Matrix.mul_one]
  have hσY : a * (c * σ * c) * a = σ := by
    calc a * (c * σ * c) * a = a * c * σ * (c * a) := by simp only [Matrix.mul_assoc]
      _ = σ := by rw [hac, hca, Matrix.one_mul, Matrix.mul_one]
  have h1 := relSandwich_hsNorm_sub_le hF hFM hδ (h _ hY)
  have hr1 : hsNorm r = 1 := by rw [hsNorm, hsN, hr.1.eq, htr, Real.sqrt_one]
  -- `‖a P a‖ ≤ 1`
  have hrPr : (r * P * r).PosSemidef := by
    have := hP.mul_mul_conjTranspose_same r
    rwa [hr.1.eq] at this
  have hrr0 : (r * r).PosSemidef := hrr ▸ hT.posSemidef
  have h2 : hsNorm (a * P * a) ≤ 1 := by
    rw [hsNorm]
    refine Real.sqrt_le_one.2 ?_
    have e : ((a * P * a)ᴴ * (a * P * a)).trace = (P * (r * P * r)).trace := by
      rw [conjTranspose_mul, conjTranspose_mul, ha.1.eq, hP.1.eq, ← haa]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : (r * P * r).trace = (P * (r * r)).trace := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [hsN, e]
    refine (re_trace_mul_le_of_le_one hP1 hrPr).trans ?_
    rw [e2]
    exact (re_trace_mul_le_of_le_one hP1 hrr0).trans htr.le
  have e : (P * M σ).trace.re - (P * F σ).trace.re =
      ((a * P * a)ᴴ * (M (c * σ * c) - F (c * σ * c))).trace.re := by
    have k : ∀ X, (P * (a * X * a)).trace = (a * P * a * X).trace := fun X => by
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [conjTranspose_mul, conjTranspose_mul, ha.1.eq, hP.1.eq, ← Matrix.mul_assoc a P a, Matrix.mul_sub, trace_sub,
      Complex.sub_re, ← k, ← k, ← hbi a a _ hFa hFa, ← hF.map_mul_mul_of_fixed hFa hFa, hσY]
  rw [e]
  refine (le_abs_self _).trans ((abs_re_trace_le _ _).trans ?_)
  rw [hFY, hr1, mul_one] at h1
  rw [hFY]
  exact (mul_le_mul h2 h1 (hsNorm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The total variation distance of the outcomes of a measurement is attained on an effect. -/
theorem half_sum_abs_le_of_effect {Ω : Type*} [Fintype Ω] (M : Ω → Matrix ι ι ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {A B : Matrix ι ι ℂ} (hAB : A.trace.re = B.trace.re) {θ : ℝ}
    (h : ∀ P : Matrix ι ι ℂ, P.PosSemidef → (1 - P).PosSemidef → (P * A).trace.re - (P * B).trace.re ≤ θ) :
    (1 / 2 : ℝ) * ∑ o, |(M o * A).trace.re - (M o * B).trace.re| ≤ θ := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Ω → ℝ, d = fun o => (M o * A).trace.re - (M o * B).trace.re := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset Ω, S = Finset.univ.filter fun o => 0 ≤ d o := ⟨_, rfl⟩
  have hsub : ∀ S : Finset Ω,
      ∑ o ∈ S, d o = ((∑ o ∈ S, M o) * A).trace.re - ((∑ o ∈ S, M o) * B).trace.re := fun S => by
    simp only [hd, Finset.sum_sub_distrib, Finset.sum_mul, trace_sum, Complex.re_sum]
  have h0 : ∑ o, d o = 0 := by rw [hsub, hsum, Matrix.one_mul, Matrix.one_mul, hAB, sub_self]
  have h1 : (1 - ∑ o ∈ S, M o).PosSemidef := by
    rw [← hsum, ← Finset.sum_compl_add_sum S, add_sub_cancel_right]
    exact posSemidef_sum _ fun o _ => hM o
  have h2 := h _ (posSemidef_sum S fun o _ => hM o) h1
  have h3 : ∑ o, |d o| = 2 * ∑ o ∈ S, d o := by
    have h4 : ∀ o, |d o| = 2 * (if 0 ≤ d o then d o else 0) - d o := fun o => by
      split_ifs with h5
      · rw [abs_of_nonneg h5]; ring
      · rw [abs_of_neg (not_le.1 h5)]; ring
    rw [Finset.sum_congr rfl fun o _ => h4 o, Finset.sum_sub_distrib, h0, sub_zero, ← Finset.mul_sum, hS,
      Finset.sum_filter]
  rw [← hsub] at h2
  have h4 : ∑ o, |(M o * A).trace.re - (M o * B).trace.re| = 2 * ∑ o ∈ S, d o := by rw [← h3, hd]
  rw [h4]
  linarith only [h2]

end Norm

open StrongDesign

/-- **Additive error for parallel queries from the squared norm.** If the gate twirls of a circuit bring the squared
norm of every positive semidefinite matrix within the factor `1 + δ` of its value after the global Haar twirl, for every
number `t ≤ k` of copies and every reference system, then `WeakErrLe` holds with the error `√δ`. -/
theorem weakErrLe_of_hsN {n q k L : ℕ} (S : Fin L → Edge n) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ≤ k, ∀ (α : Type) [Fintype α] [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
      Y.PosSemidef → hsN (chanList t 0 α (List.ofFn S) Y) ≤ (1 + δ) * hsN (haarCE t 0 α Y)) :
    WeakErrLe (lawAvg (q := q) S) k √δ := by
  intro p hp α Ω _ _ _ t
  have hF := isCondExp_haarCE (n := n) (q := q) p 0 α
  have hΦc := (chanList (q := q) p 0 α (List.ofFn S)).continuous_of_finiteDimensional
  have hEc := (haarCE (n := n) (q := q) p 0 α).continuous_of_finiteDimensional
  have hc : Continuous fun σ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ =>
      (1 / 2 : ℝ) * ∑ o, |(t.M o * chanList p 0 α (List.ofFn S) σ).trace.re - (t.M o * haarCE p 0 α σ).trace.re| :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      ((Complex.continuous_re.comp (continuous_const.matrix_mul hΦc).matrix_trace).sub
        (Complex.continuous_re.comp (continuous_const.matrix_mul hEc).matrix_trace)).abs)
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p 0 × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have key := Rqc.le_of_le_on_posDef (g := fun _ => √δ) hρ hc.continuousWithinAt continuousWithinAt_const
    fun σ hσ hσpd => half_sum_abs_le_of_effect t.M t.M_psd t.M_sum
      (by rw [← hF.trace, haarCE_chanList]) fun P hP hP1 =>
        re_trace_effect_sub_le_of_hsN hF (haarCE_chanList p 0 α _)
          (fun A B X hA hB => chanList_mul_mul_of_fixed p α _ hA hB X) hδ (h p hp α) hP hP1 hσpd hσ.2
  change (1 / 2 : ℝ) * ∑ o, |lawAvg S (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ √δ
  simp only [lawAvg_parProb, circChan_eq_chanList, haarLaw_parProb]
  exact key

/-- **Weak `k`-designs from one-dimensional brickwork, additive error for parallel queries**: the proof of
`BrickworkWeakParallel`. -/
theorem brickworkWeakParallel : BrickworkWeakParallel := by
  intro n q k s T ε hq hn hk hε hε1 hT
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hrate := brickRate_pos hq
  change _ / brickRate q + _ + _ ≤ _ at hT
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have e1 : Real.log (n / ε) = Real.log n + Real.log (1 / ε) := by
    rw [← Real.log_mul hn0.ne' (by positivity), mul_one_div]
  have e2 : Real.log (n / ε ^ 2) = Real.log n + 2 * Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, ← _root_.one_div_pow, Real.log_mul hn0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  have h1 : Real.log (1 + Real.log (n / ε ^ 2)) ≤ 1 + Real.log (1 + Real.log (n / ε)) := by
    rw [e1, e2]
    have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have h3 := Real.log_le_log (by positivity : 0 < 1 + (Real.log n + 2 * Real.log (1 / ε)))
      (by linarith only [hlogn] : _ ≤ 2 * (1 + (Real.log n + Real.log (1 / ε))))
    rw [Real.log_mul two_ne_zero (by positivity)] at h3
    linarith only [h2, h3]
  have hP : 9 / 100 ≤ (k * Real.log (2 * k) * Real.log q) ^ 2 := by
    have hlog2 := Real.log_two_gt_d9
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 6 / 10 ≤ Real.log q := (by linarith only [hlog2] : 6 / 10 ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by exact_mod_cast hq))
    have h2 : 6 / 10 ≤ Real.log (2 * k) := (by linarith only [hlog2] : 6 / 10 ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by linarith only [hk1]))
    have h3 : 1 * (6 / 10) * (6 / 10) ≤ k * Real.log (2 * k) * Real.log q := by gcongr
    exact (by norm_num : (9 / 100 : ℝ) ≤ (1 * (6 / 10) * (6 / 10)) ^ 2).trans (pow_le_pow_left₀ (by norm_num) h3 2)
  have key := weakErrLe_of_hsN (q := q) (k := k) (chainBrickwork n s T).get (sq_nonneg ε) fun t ht α _ _ Y hY => by
    rw [List.ofFn_get]
    refine BrickWalls.hsN_chainBrickwork_half hq hn hk (pow_pos hε 2) hε2 ?_ ht α hY
    have e3 : Real.log (n / ε ^ 2) / (2 * brickRate q) = (Real.log n / 2 + Real.log (1 / ε)) / brickRate q := by
      rw [e2]
      field_simp
    rw [e3]
    linarith only [hT, h1, hP]
  rwa [Real.sqrt_sq hε.le] at key

end StrongKDesign

end
