import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.AllToAll.OneState
import Designs.Strong.Relative.BurnIn.General
import Designs.Strong.Relative.Matchings.LayerNorm
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Results.Strong.Relative

/-!
# Strong relative-error `k`-designs from uniformly random pairs of sites

`T` gates on independent uniformly random pairs of sites. The first gates are a weak `k`-design with relative error `1`
(`relRandomEdge`). For the others one needs the norm of one random gate `Φ = E_e P_e` on the matrices with `E X = 0`.

A random matching is a sequence of about `n/2` disjoint uniformly random pairs. The loss `‖X‖² − ‖L X‖²` of a matching `L` is
at most the sum of the losses of its pairs (`sum_defect_le`), and the average loss of a matching is at least
`(1 − r) ‖X‖²` for every `r > 2 / (q² + 1)` and many sites (`exists_avgLe_regionOp`). So the average loss of one pair is at
least `(2/n) (1 − r) ‖X‖²`. As `Φ` is an average of orthogonal projections, its norm is at most `1 − (2/n) (1 − r)`.

## Main results

* `hsN_annChanW_sub_haarCE_le_of`: `T` random gates of any weight, from the average of `‖P_e X‖²`;
* `exists_sum_reW_top_hsN_le`: this average for uniformly random pairs;
* **`randomPairsRelDesign : RandomPairsRelDesign`**.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (vecE norm_sq_vecE)
open ApproxDesign (IsRelativeDesign randomEdgeLaw)

variable {n q : ℕ}

/-- The Choi matrix of `T` random edges is the image of the entangled state under their averaged channel. -/
theorem measChoi_randomEdgeLaw (p p' : ℕ) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (T : ℕ) :
    measChoi p p' (randomEdgeLaw q w T) = annChanW p p' (PReg n q p p') w T (bellOmega (PReg n q p p')) := by
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hw hw1 T
  rw [← (isLawOf_randomEdgeLaw hw T).secChoi_eq p p', annChanW_eq_sum]
  ext s s'
  refine (cAvg_iidLawW w T _).trans ?_
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun S _ => ?_
  have h := congrFun (congrFun (circChan_eq_chanList p p' (PReg n q p p') S (bellOmega (PReg n q p p'))) s) s'
  rw [Matrix.smul_apply, smul_eq_mul, ← h, cAvg_lawAvg S (continuous_secChoi_entry p p' s s')]
  simp only [circChan, Matrix.of_apply, bellOmega_conj_apply]

section Chain

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {w : Edge n → ℝ}

/-- An average of orthogonal projections: a bound `κ` on the average of `‖P_e V‖² / ‖V‖²` bounds the norm by `κ`. -/
theorem hsN_avgGateCEw_le_of (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α V = 0 →
      ∑ e, w e * hsN (gateCE p p' α e V) ≤ κ * hsN V)
    {Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hZ : haarCE p p' α Z = 0) :
    hsN (avgGateCEw p p' α w Z) ≤ κ ^ 2 * hsN Z := by
  have hA0 : haarCE p p' α (avgGateCEw p p' α w Z) = 0 := by rw [haarCE_avgGateCEw p p' α w hw1, hZ]
  have h1 : hsN (avgGateCEw p p' α w Z) =
      ∑ e, w e * ((gateCE p p' α e (avgGateCEw p p' α w Z))ᴴ * gateCE p p' α e Z).trace.re := by
    rw [hsN]
    nth_rewrite 2 [avgGateCEw_apply]
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, re_trace_conjTranspose_gateCE,
      (isCondExp_gateCE (q := q) p p' α e).idem]
  generalize avgGateCEw p p' α w Z = A at h1 hA0 ⊢
  have h2 : 2 * hsN A ≤ ∑ e, w e * (κ⁻¹ * hsN (gateCE p p' α e A) + κ * hsN (gateCE p p' α e Z)) := by
    rw [h1, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (two_mul_re_trace_le hκ0 _ _) (hw0 e)
  have h3 : ∑ e, w e * (κ⁻¹ * hsN (gateCE p p' α e A) + κ * hsN (gateCE p p' α e Z)) =
      κ⁻¹ * ∑ e, w e * hsN (gateCE p p' α e A) + κ * ∑ e, w e * hsN (gateCE p p' α e Z) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  have h4 := mul_le_mul_of_nonneg_left (hκ A hA0) (inv_nonneg.2 hκ0.le)
  have h5 := mul_le_mul_of_nonneg_left (hκ Z hZ) hκ0.le
  rw [inv_mul_cancel_left₀ hκ0.ne'] at h4
  linarith only [h2, h3, h4, h5]

/-- **Contraction of `T` random gates** from the average of `‖P_e V‖²`. -/
theorem hsN_annChanW_sub_haarCE_le_of (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α V = 0 →
      ∑ e, w e * hsN (gateCE p p' α e V) ≤ κ * hsN V) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (annChanW p p' α w T X - haarCE p p' α X) ≤ (κ ^ T) ^ 2 * hsN X := by
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  induction T with
  | zero => rw [annChanW_zero, pow_zero, one_pow, one_mul]; exact hsN_sub_map_le hE X
  | succ T ih =>
    have h0 : haarCE p p' α (annChanW p p' α w T X - haarCE p p' α X) = 0 := by
      rw [map_sub, haarCE_annChanW p p' α _ hw1, hE.idem, sub_self]
    have hfix : avgGateCEw p p' α w (haarCE p p' α X) = haarCE p p' α X := by
      have h := annChanW_haarCE p p' α w hw1 1 X
      rwa [annChanW_succ, annChanW_zero] at h
    have h := hsN_avgGateCEw_le_of hw0 hw1 hκ0 hκ h0
    rw [map_sub, hfix, ← annChanW_succ] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    ring

end Chain

/-! ## One uniformly random pair -/

/-- **The average of the squared norm after one uniformly random pair**, for many sites. -/
theorem exists_sum_reW_top_hsN_le (hq : 2 ≤ q) {r : ℝ} (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), haarCE p p' α V = 0 →
        ∑ e, reW (⊤ : SimpleGraph (Fin n)) e * hsN (gateCE p p' α e V) ≤ (1 - 2 / n * (1 - r)) * hsN V := by
  obtain ⟨n₀, h⟩ := exists_avgLe_regionOp hq hr
  refine ⟨n₀ + 2, by omega, fun n hn p p' α _ _ V hV => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := h (m + 2) (by omega) p p' α (Function.Embedding.refl _) (vecE V)
  have h0 : regionOp p p' α (univ.map (Function.Embedding.refl (Fin (m + 2)))) (vecE V) = 0 := by
    rw [map_refl, regionOp_vecE, ← haarCE_eq_regionCE_univ, hV, map_zero]
  have h2 := sum_defect_le (regionProj_regionOp (n := m + 2) p p' α hq) (Function.Embedding.refl _) (vecE V)
  rw [h0, norm_zero] at h1
  have hf : (0 : ℝ) < (m + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  let g : Edge (m + 2) := ⟨(0, 1), by simp⟩
  have h3 : ∀ π : Equiv.Perm (Fin (m + 2)), ‖regionOp p p' α {(Function.Embedding.refl (Fin (m + 2))) (π 0),
      (Function.Embedding.refl (Fin (m + 2))) (π 1)} (vecE V)‖ ^ 2 = hsN (gateCE p p' α (posEdge π g) V) := fun π => by
    rw [regionOp_vecE, norm_sq_vecE, gateCE_eq_regionCE_pair]
    rfl
  simp only [h3] at h2
  have h4 : ((m + 2).factorial : ℝ) * ∑ e, reW (⊤ : SimpleGraph (Fin (m + 2))) e * hsN (gateCE p p' α e V) =
      ∑ π : Equiv.Perm (Fin (m + 2)), hsN (gateCE p p' α (posEdge π g) V) := by
    rw [← permAvg_posEdge_eq (by omega) (fun e => hsN (gateCE p p' α e V)) g, permAvg, mul_inv_cancel_left₀ hf.ne']
  have h5 : ‖vecE V‖ ^ 2 = hsN V := norm_sq_vecE V
  rw [← h4, h5] at h2
  rw [h5] at h1
  refine le_of_mul_le_mul_left ?_ hf
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left (h2.trans' (sub_le_sub_left h1 _)) (show 0 ≤ 2 / ((m : ℝ) + 2) by positivity)
  rw [← mul_assoc (2 / ((m : ℝ) + 2)), div_mul_div_comm, mul_comm (2 : ℝ), div_self (by positivity), one_mul] at h6
  push_cast
  linarith only [h6]

/-! ## The design -/

/-- **Strong relative-error `k`-designs from uniformly random pairs of sites**, with the first gates as a burn-in. -/
theorem randomPairsRelDesign : RandomPairsRelDesign := by
  intro q γ₀ hq hγ₀ hγ₀1
  -- a larger rate `γ ≥ 1/2`
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨γ, hγm, hγ1⟩ := exists_between (max_lt hγ₀1 (show (1 : ℝ) / 2 < ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) by
    rw [div_lt_div_iff₀ two_pos hq1]
    nlinarith only [hq2]))
  have hγγ : γ₀ < γ := (le_max_left _ _).trans_lt hγm
  have hγh : 1 / 2 < γ := (le_max_right _ _).trans_lt hγm
  have hγ : 0 < γ := hγ₀.trans hγγ
  have hr : 2 / ((q : ℝ) ^ 2 + 1) < 1 - γ := by
    have e : ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = 1 - 2 / ((q : ℝ) ^ 2 + 1) := by field_simp; ring
    rw [e] at hγ1
    linarith only [hγ1]
  have hγ2 : γ < 1 := by linarith only [hr, div_pos two_pos hq1]
  obtain ⟨n₀, hn₀, hgap⟩ := exists_sum_reW_top_hsN_le hq hr
  refine ⟨n₀, fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hW := one_le_log_mul_relCount hq hk (by omega : 1 ≤ n)
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  -- the weight
  rw [← me_reW_top hn2]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcut := isCutBoundE_reW hn2 (SimpleGraph.connected_top (V := Fin n)) (isEdgeConnected_top hn2)
  have hc : ((n - 1 : ℕ) : ℝ) / reE (⊤ : SimpleGraph (Fin n)) = 2 / n := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith only [hnR]
    rw [reE_top, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  rw [hc] at hcut
  set w := reW (⊤ : SimpleGraph (Fin n)) with hw
  -- the burn-in
  set T₀ := ⌈2 * 10 ^ 12 * Real.log q / (2 / n) * relCount k n 1⌉₊ with hT₀
  have hburn : IsRelativeDesign (randomEdgeLaw q w T₀) k 1 :=
    relRandomEdge q k n w (2 / n) T₀ 1 hq hk hn2 one_pos le_rfl (by positivity) hcut (Nat.le_ceil _)
  rw [show 2 * 10 ^ 12 * Real.log q / (2 / (n : ℝ)) * relCount k n 1 = n * (10 ^ 12 * (Real.log q * relCount k n 1)) by
    field_simp] at hT₀
  rw [mul_assoc (2 * 10 ^ 12)] at hT
  set W := Real.log q * relCount k n 1 with hWdef
  have hT₀1 : (T₀ : ℝ) < n * (10 ^ 12 * W) + 1 :=
    hT₀ ▸ Nat.ceil_lt_add_one (mul_nonneg hn0.le (by linarith only [hW]))
  have hmain : n * ((n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (2 * γ)) + T₀ ≤ T := by
    refine le_trans ?_ hT
    have h1 : 1 ≤ n * (6 * W) := one_le_mul_of_one_le_of_one_le (by linarith only [hnR]) hW
    have h2 : (n * k * Real.log q + Real.log (1 / ε)) / (2 * γ) ≤ (n * k * Real.log q + Real.log (1 / ε)) / (2 * γ₀) :=
      div_le_div_of_nonneg_left (add_nonneg hQ hE) (by positivity) (by linarith only [hγγ])
    have h3 : 6 * W / (2 * γ) ≤ 6 * W := div_le_self (by linarith only [hW]) (by linarith only [hγh])
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hn0.le
    rw [add_div]
    linarith only [hT₀1, h1, h4]
  have h0 : 0 ≤ n * ((n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (2 * γ)) :=
    mul_nonneg hn0.le (div_nonneg (by linarith only [hQ, hE, hW]) (by positivity))
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - T₀, by omega⟩
  have := nonempty_reg (n := n) (show 1 ≤ q by omega)
  have := hburn.1
  have := ApproxDesign.isProbabilityMeasure_randomEdgeLaw (q := q) hcut.1 hcut.2.1 (T₀ + T₁)
  have hκ0 : 0 < 1 - 2 / (n : ℝ) * (1 - (1 - γ)) := by
    have h1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn0).2 hnR
    have h2 := mul_le_mul_of_nonneg_right h1 hγ.le
    linarith only [h2, hγ2]
  refine isStrongRelativeDesign_of_burnIn_count (D := T₁ * (2 / n * γ)) hq hk hε (fun p p' hp V =>
    (formAvg_sectorVec_le hburn hp V).trans (by linarith only [(Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)])) (fun p p' _ => ?_) ?_
  · have h := hsN_annChanW_sub_haarCE_le_of hcut.1 hcut.2.1 hκ0 (hgap n hn p p' (PReg n q p p')) T₁
      (measChoi p p' (randomEdgeLaw q w T₀))
    rw [measChoi_randomEdgeLaw p p' hcut.1 hcut.2.1 T₀, ← annChanW_add, haarCE_annChanW _ _ _ _ hcut.2.1, ← measChoi_haar,
      ← measChoi_randomEdgeLaw p p' hcut.1 hcut.2.1, ← measChoi_randomEdgeLaw p p' hcut.1 hcut.2.1] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos hκ0 _).le ?_ 2) (hsN_nonneg _))
    rw [← mul_neg, Real.exp_nat_mul]
    refine pow_le_pow_left₀ hκ0.le ?_ T₁
    have h1 := Real.add_one_le_exp (-(2 / (n : ℝ) * γ))
    linarith only [h1]
  · push_cast at hmain
    have h1 : n * ((n * k * Real.log q + Real.log (1 / ε) + 6 * W) / (2 * γ)) ≤ T₁ := by
      linarith only [hmain]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    have e : (T₁ : ℝ) * (2 / n * γ) = T₁ * (2 * γ) / n := by ring
    rw [e, le_div_iff₀ hn0]
    linarith only [h1]

end StrongKDesign

end
