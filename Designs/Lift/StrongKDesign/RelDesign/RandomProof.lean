import StrongKDesign.RelDesign.Proof
import StrongKDesign.RelDesign.RandomChoi
import StrongKDesign.RelDesign.RandomStep
import StrongKDesign.RelDesign.RandomTouch

/-!
# Weak relative-error `k`-designs from random edges

This file assembles the proofs of the two statements of `StrongKDesign/RelDesignRandomStatement.lean`.

## Main results

* `relRandomEdge`: `(C / c) log (n/ε)` random gates give relative error `ε`, if all cuts have weight at least `c`.
* `relRandomEdgeAdaptive`: the same number of gates gives error at most `ε` in every adaptive experiment with at most
  `k` queries of one direction.
* `hsN_annChanW_le`: `(C / c) log (n/ε)` random gates bring the squared norm of every PSD matrix within the factor
  `1 + ε` of its value after the global Haar twirl.
* `annK_singlesP_le`: the factor `1 + ε / 3` for the random gates followed by the twirls of all single sites.

**Proof idea.** Each random gate improves exponential bounds on the squared norm at the rate `c / 2` (`stepGain_annK`),
so the iteration `exists_step_count` gives `annK_singlesP_le` for a first part of the circuit. A second part of the
circuit replaces the twirls of the single sites (`hsN_annChanW_le_singles`). The norm bound for each of two parts of
the circuit gives the PSD inequalities (`relIidDesignLe_of_hsN`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Counting gates -/

/-- If `T ≥ ((A + B + 1 / log 2) / c) L` with `L ≥ log 2` and `0 < c ≤ 1`, then `T = a + b` with `a ≥ (A / c) L` and
`b ≥ (B / c) L`. -/
private theorem exists_split_count {A B c L : ℝ} {T : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hc1 : c ≤ 1)
    (hL : Real.log 2 ≤ L) (hT : (A + B + 1 / Real.log 2) / c * L ≤ T) :
    ∃ a b : ℕ, T = a + b ∧ A / c * L ≤ a ∧ B / c * L ≤ b := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := hl2.trans_le hL
  have h1 : 1 ≤ 1 / Real.log 2 / c * L := by
    rw [div_div, div_mul_eq_mul_div, one_mul, one_le_div (by positivity)]
    exact (mul_le_of_le_one_right hl2.le hc1).trans hL
  have h2 : (⌈A / c * L⌉₊ : ℝ) < A / c * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : B / c * L ≤ T - ⌈A / c * L⌉₊ := by
    have : (A + B + 1 / Real.log 2) / c * L = A / c * L + B / c * L + 1 / Real.log 2 / c * L := by ring
    linarith
  have h4 : ⌈A / c * L⌉₊ ≤ T := by
    have h5 : (0 : ℝ) ≤ B / c * L := by positivity
    have : (⌈A / c * L⌉₊ : ℝ) ≤ T := by linarith
    exact_mod_cast this
  exact ⟨⌈A / c * L⌉₊, T - ⌈A / c * L⌉₊, by omega, Nat.le_ceil _, by rwa [Nat.cast_sub h4]⟩

/-- For `n ≥ 2` and `0 < ε ≤ 1` the logarithm of `n / ε` is at least `log 2`. -/
private theorem log_two_le_log_div {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log 2 ≤ Real.log (n / ε) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; nlinarith only [hn', hε1])

/-- After `s ≥ (2 (log (4 R) / log 2 + 1) / c) log (n/ε)` steps the factor `(1 + R (1 - c / 2) ^ s) ^ n` is at most
`1 + ε / 3`. -/
private theorem one_add_mul_pow_pow_le {n s : ℕ} (hn : 2 ≤ n) {ε c R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (hR : 1 ≤ R)
    (hs : 2 * (Real.log (4 * R) / Real.log 2 + 1) / c * Real.log (n / ε) ≤ s) :
    (1 + R * (1 - c / 2) ^ s) ^ n ≤ 1 + ε / 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := log_two_le_log_div hn hε hε1
  have hlogR : 0 ≤ Real.log (4 * R) := Real.log_nonneg (by linarith)
  have h1 : Real.log (4 * R) ≤ Real.log (4 * R) / Real.log 2 * Real.log (n / ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL hlogR
  have h2 : Real.log (4 * R * (n / ε)) ≤ c / 2 * s := by
    rw [Real.log_mul (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c / 2)
    have h4 : c / 2 * (2 * (Real.log (4 * R) / Real.log 2 + 1) / c * Real.log (n / ε)) =
        Real.log (4 * R) / Real.log 2 * Real.log (n / ε) + Real.log (n / ε) := by field_simp
    linarith
  have h5 : (1 - c / 2) ^ s ≤ (4 * R * (n / ε))⁻¹ := by
    calc (1 - c / 2) ^ s ≤ Real.exp (-(c / 2)) ^ s :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) s
      _ = Real.exp (-(c / 2 * s)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (4 * R * (n / ε))) := Real.exp_le_exp.2 (neg_le_neg h2)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have h6 : R * (1 - c / 2) ^ s ≤ ε / 4 / n := by
    refine (mul_le_mul_of_nonneg_left h5 (by linarith)).trans (le_of_eq ?_)
    field_simp
  have h7 : 0 ≤ R * (1 - c / 2) ^ s := mul_nonneg (by linarith) (pow_nonneg (by linarith) s)
  calc (1 + R * (1 - c / 2) ^ s) ^ n ≤ Real.exp (ε / 4 / n) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (ε / 4 / n)]) n
    _ = Real.exp (ε / 4) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 1 + ε / 3 := by
        have h8 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε / 4) (by rw [abs_of_pos] <;> linarith))).2
        nlinarith only [h8, hε, hε1]

/-! ## The norm bound -/

/-- After `(C / c) log (n/ε)` random gates and the twirls of all single sites the squared norm of a PSD matrix is at
most `1 + ε / 3` times the squared norm after the global Haar twirl. -/
theorem annK_singlesP_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → ∀ t ≤ k, ∀ (α : Type*) [Fintype α] [DecidableEq α],
        ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
        Y.PosSemidef → annK t α w Y T (singlesP n) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  have hp : 0 < min (pathGap q k) (18 / 100) := lt_min (pathGap_pos hq hk) (by norm_num)
  obtain ⟨C, hC, H⟩ := exists_step_count hp (min_le_right _ _) (b₀ := 100 * k.factorial + 3) (by omega)
    (one_le_relKappa (q := q) (k := k) (by omega))
  refine ⟨6 * C, by positivity, fun n w c T ε hn hε hε1 hc hw hT t ht α _ _ Y hY => ?_⟩
  have hidx : ∀ s P, ValidP P → annK t α w Y s P ≤ relKappa q k ^ (nBlocks P - 1) * hsN (haarCE t 0 _ Y) := by
    intro s P hP
    have h := hsN_partCE_le α hq ht hP (posSemidef_annChanW t 0 _ w hw.1 s hY)
    rwa [haarCE_annChanW t 0 _ w hw.2.1] at h
  rcases (hsN_nonneg (haarCE t 0 α Y)).eq_or_lt with h0 | h0
  · have h := hidx T _ (validP_singlesP n)
    rwa [← h0, mul_zero] at h ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log (n / (ε / 3)) ≤ 3 * Real.log (n / ε) := by
    have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [show (n : ℝ) / (ε / 3) = 3 * (n / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    linarith [log_two_le_log_div hn hε hε1]
  have hcount : C * Real.log (n / (ε / 3)) ≤ c / 2 * T := by
    have h1 := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ c / 2)
    have h2 : c / 2 * (6 * C / c * Real.log (n / ε)) = C * (3 * Real.log (n / ε)) := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hlog hC.le]
  have h := H n hn (c / 2) (by positivity) (by linarith [hw.le_one hn])
    (fun s P => (hsN (haarCE t 0 α Y))⁻¹ * annK t α w Y s P) T
    (fun s P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact hidx s P hP)
    (fun s _ => by
      simpa only [add_zero] using (stepGain_annK t α hw hp (min_le_right _ _) (by omega)
        (fun _ _ _ hAB h₁ h₂ => pairGapAt_mergeP α hq ht hAB h₁ h₂) Y s).affine (inv_nonneg.2 h0.le) 0)
    (ε / 3) (by positivity) (by linarith) hcount
  rwa [inv_mul_le_iff₀ h0, mul_comm] at h

/-- **Norm bound after `(C / c) log (n/ε)` random gates.** For every `t ≤ k` and every PSD matrix the squared norm after
the random gates is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_annChanW_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ) (T : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c →
      C / c * Real.log (n / ε) ≤ T → ∀ t ≤ k,
        ∀ Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ,
        Y.PosSemidef → hsN (annChanW t 0 _ w T Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  obtain ⟨C, hC, H⟩ := annK_singlesP_le hq hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : (1 : ℝ) ≤ (q : ℝ) ^ (2 * k) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogR : 0 ≤ Real.log (4 * (q : ℝ) ^ (2 * k)) := Real.log_nonneg (by linarith)
  refine ⟨C + 2 * (Real.log (4 * (q : ℝ) ^ (2 * k)) / Real.log 2 + 1) + 1 / Real.log 2, by positivity,
    fun n w c T ε hn hε hε1 hc hw hT t ht Y hY => ?_⟩
  have hc1 := hw.le_one hn
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count hC.le (by positivity) hc hc1 (log_two_le_log_div hn hε hε1) hT
  have h1 := H n w c a ε hn hε hε1 hc hw ha t ht _ Y hY
  have h2 := hsN_annChanW_le_singles hn _ hq ht hw (posSemidef_annChanW t 0 _ w hw.1 a hY) b
  have hH := hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)
  rw [annChanW_add]
  calc _ ≤ _ := h2
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * hsN (haarCE t 0 _ Y)) :=
        mul_le_mul (one_add_mul_pow_pow_le hn hε hε1 hc hc1 hR hb) h1 (hsN_nonneg _) (by positivity)
    _ ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hε, hε1]) hH

/-! ## The two statements -/

/-- **Weak relative-error `k`-designs from random edges**: the proof of `RelRandomEdge`. The gates are divided into two
parts, and `hsN_annChanW_le` is applied to both. -/
theorem relRandomEdge : RelRandomEdge := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := hsN_annChanW_le hq hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + C + 1 / Real.log 2, by positivity, fun n w c T ε hn hε hε1 hc hw hT t ht => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count hC.le hC.le hc (hw.le_one hn)
    (log_two_le_log_div hn hε hε1) hT
  refine relIidDesignLe_of_hsN hw.1 hw.2.1 hε.le fun s hs Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact H n w c _ ε hn hε hε1 hc hw ha t ht Y hY
  · exact H n w c _ ε hn hε hε1 hc hw hb t ht Y hY

/-- **Adaptive experiments with queries of one direction**: the proof of `RelRandomEdgeAdaptive`, from the lower PSD
inequality of `relRandomEdge`. -/
theorem relRandomEdgeAdaptive : RelRandomEdgeAdaptive := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := relRandomEdge q k hq hk
  refine ⟨C, hC, fun n w c T ε hn hε hε1 hc hw hT => ⟨fun r hr v hv => ?_, fun r hr v hv => ?_⟩⟩
  · exact wordErrLe_iidLawW_of_choi_lower hw.1 hw.2.1 T true v hv hε.le (H n w c T ε hn hε hε1 hc hw hT r hr).1
  · exact wordErrLe_iidLawW_of_choi_lower hw.1 hw.2.1 T false v hv hε.le (H n w c T ε hn hε hε1 hc hw hT r hr).1

end StrongKDesign

end
