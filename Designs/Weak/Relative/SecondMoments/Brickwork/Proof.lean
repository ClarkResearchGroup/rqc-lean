import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.TwoCopies.FlipRatio.CircuitBound
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.Brickwork.Layers
import Results.Weak.Relative.SecondMoments

/-!
# One-dimensional brickwork is a weak 2-design with relative error in depth `log (n/ε) / log ((q² + 1)/(2q)) + 30`

`r = eta q = 2q/(q² + 1) ≤ 4/5`. Let `w_T` be the bound for one pair flip after `T` layers (`BrickFlip`,
`Layers.lean`). It satisfies `w_1 = 0` and `w_(T+1) = (1 - r (1 - w_T)/(1 + w_T))²`.

* `brickFlip_start`: 28 steps of the recursion with rounded values, at the worst case `r = 4/5`, give `w_29 ≥ 0.7674`;
* `brickFlip_tail`: from there on `1 - w_(29+j) ≤ r^j / (5/2 r^j + 9/5)`, so the rate is exactly `r`;
* `relativeDesignBrickwork1D`: at most `n - 1` flips connect two labels of equal parity, so the ratio of the chain to its
  stationary law is within a factor `w_T^(n-1)` of `1`.
-/

open Finset Real

noncomputable section

namespace BlockEquilibration

open StrongDesign (toGate toGateList toGateList_get)
open StrongKDesign (chainBrickwork)

variable {n : ℕ} {q : ℝ}

theorem eta_pos' (hq : 2 ≤ q) : 0 < eta q := by
  unfold eta
  positivity

theorem eta_le_four_fifths (hq : 2 ≤ q) : eta q ≤ 4 / 5 := by
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hq]

/-! ## The recursion -/

/-- One step of the recursion at `r = 4/5`. -/
theorem le_flipGain_sq {r a b : ℝ} (hr : r ≤ 4 / 5) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hb : b * (5 * (1 + a)) ^ 2 ≤ (1 + 9 * a) ^ 2) : b ≤ flipGain r a ^ 2 := by
  have h2 : (1 + 9 * a) / (5 * (1 + a)) ≤ flipGain r a := by
    have h3 : 0 ≤ (1 - a) / (1 + a) := div_nonneg (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right hr h3
    have h5 : (1 + 9 * a) / (5 * (1 + a)) = 1 - 4 / 5 * ((1 - a) / (1 + a)) := by
      have : 1 + a ≠ 0 := by positivity
      field_simp
      ring
    rw [h5, flipGain]
    linarith only [h4]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h2 2)
  rwa [div_pow, le_div_iff₀ (by positivity)]

theorem brickFlip_start (hq : 2 ≤ q) (s : ℕ) (τ : Config n) : BrickFlip q n s 29 τ 0.7674 := by
  have hq1 : 1 < q := by linarith
  have hs : ∀ {T : ℕ} {a : ℝ}, BrickFlip q n s T τ a → ∀ b : ℝ,
      0 ≤ a ∧ a ≤ 1 ∧ b * (5 * (1 + a)) ^ 2 ≤ (1 + 9 * a) ^ 2 → BrickFlip q n s (T + 1) τ b :=
    fun h b hb => brickFlip_succ hq1 h hb.1 hb.2.1 (le_flipGain_sq (eta_le_four_fifths hq) hb.1 hb.2.1 hb.2.2)
  have h := brickFlip_one hq1 s τ
  have h := hs h 0.04 (by norm_num)
  have h := hs h 0.0684 (by norm_num)
  have h := hs h 0.0914 (by norm_num)
  have h := hs h 0.1115 (by norm_num)
  have h := hs h 0.1299 (by norm_num)
  have h := hs h 0.1474 (by norm_num)
  have h := hs h 0.1644 (by norm_num)
  have h := hs h 0.1813 (by norm_num)
  have h := hs h 0.1985 (by norm_num)
  have h := hs h 0.2162 (by norm_num)
  have h := hs h 0.2346 (by norm_num)
  have h := hs h 0.254 (by norm_num)
  have h := hs h 0.2746 (by norm_num)
  have h := hs h 0.2967 (by norm_num)
  have h := hs h 0.3204 (by norm_num)
  have h := hs h 0.346 (by norm_num)
  have h := hs h 0.3736 (by norm_num)
  have h := hs h 0.4034 (by norm_num)
  have h := hs h 0.4354 (by norm_num)
  have h := hs h 0.4696 (by norm_num)
  have h := hs h 0.5059 (by norm_num)
  have h := hs h 0.5439 (by norm_num)
  have h := hs h 0.5831 (by norm_num)
  have h := hs h 0.623 (by norm_num)
  have h := hs h 0.6628 (by norm_num)
  have h := hs h 0.7018 (by norm_num)
  have h := hs h 0.7392 (by norm_num)
  have h := hs h 0.7674 (by norm_num)
  exact h

/-- The bound on `1 - w` is a fixed point family of the linearized recursion. -/
theorem tail_step {r x : ℝ} (hr0 : 0 < r) (hr : r ≤ 4 / 5) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - r * x / (5 / 2 * (r * x) + 9 / 5) ≤ flipGain r (1 - x / (5 / 2 * x + 9 / 5)) ^ 2 := by
  have hd : 0 < 5 / 2 * x + 9 / 5 := by positivity
  have e : (1 - (1 - x / (5 / 2 * x + 9 / 5))) / (1 + (1 - x / (5 / 2 * x + 9 / 5))) = x / (4 * x + 18 / 5) := by
    have h1 : 1 + (1 - x / (5 / 2 * x + 9 / 5)) = (4 * x + 18 / 5) / (5 / 2 * x + 9 / 5) := by
      field_simp
      ring
    rw [h1, sub_sub_cancel, div_div_div_cancel_right₀ hd.ne']
  rw [flipGain, e]
  have h2 : r * x / (5 / 2 * (r * x) + 9 / 5) ≥ 2 * (r * (x / (4 * x + 18 / 5))) := by
    have h3 : 2 * (r * (x / (4 * x + 18 / 5))) = r * x / (2 * x + 9 / 5) := by
      field_simp
      ring
    rw [h3, ge_iff_le]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    linarith only [mul_le_mul_of_nonneg_right hr hx0.le]
  nlinarith only [h2, sq_nonneg (r * (x / (4 * x + 18 / 5)))]

theorem tail_mem {x : ℝ} (hx0 : 0 < x) : 0 ≤ 1 - x / (5 / 2 * x + 9 / 5) ∧ 1 - x / (5 / 2 * x + 9 / 5) ≤ 1 := by
  have h1 : 0 ≤ x / (5 / 2 * x + 9 / 5) := by positivity
  have h2 : x / (5 / 2 * x + 9 / 5) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  constructor <;> linarith

theorem brickFlip_tail (hq : 2 ≤ q) (s : ℕ) (τ : Config n) (j : ℕ) :
    BrickFlip q n s (29 + j) τ (1 - eta q ^ j / (5 / 2 * eta q ^ j + 9 / 5)) := by
  have hq1 : 1 < q := by linarith
  have hr0 := eta_pos' hq
  induction j with
  | zero =>
    obtain ⟨h1, h2⟩ := brickFlip_start (n := n) hq s τ
    exact ⟨h1, fun i => (h2 i).mono (brickCol_nonneg hq1 s 29 τ) (by norm_num)⟩
  | succ j ih =>
    have hx : 0 < eta q ^ j := pow_pos hr0 j
    obtain ⟨h0, h1⟩ := tail_mem hx
    refine brickFlip_succ hq1 ih h0 h1 ?_
    rw [pow_succ']
    exact tail_step hr0 (eta_le_four_fifths hq) hx (pow_le_one₀ hr0.le (eta_le_one hq1))

/-! ## Depth -/

/-- The depth of the theorem makes `n r^j` small, where `j = T - 29`. -/
theorem eta_pow_le (hq : 2 ≤ q) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {j : ℕ}
    (hj : (log n + log (1 / ε)) / log ((q ^ 2 + 1) / (2 * q)) + 1 ≤ j) : n * eta q ^ j ≤ 4 / 5 * ε := by
  have hr0 := eta_pos' hq
  have hr := eta_le_four_fifths hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (q ^ 2 + 1) / (2 * q) = (eta q)⁻¹ := by rw [eta, inv_div]
  have hL : 0 < -log (eta q) := neg_pos.2 (log_neg hr0 (by linarith))
  rw [e, log_inv, one_div, log_inv, ← le_sub_iff_add_le, div_le_iff₀ hL] at hj
  have h1 : log (eta q ^ j) ≤ log (eta q * (ε / n)) := by
    rw [log_pow, log_mul hr0.ne' (by positivity), log_div hε.ne' hn0.ne']
    linarith only [hj]
  have h2 := (log_le_log_iff (pow_pos hr0 j) (by positivity)).1 h1
  calc n * eta q ^ j ≤ n * (eta q * (ε / n)) := mul_le_mul_of_nonneg_left h2 hn0.le
    _ = eta q * ε := by field_simp
    _ ≤ 4 / 5 * ε := mul_le_mul_of_nonneg_right hr hε.le

/-- Two layers touch every site. -/
theorem covers_chainBrickwork (hn : 2 ≤ n) (s : ℕ) {T : ℕ} (hT : 2 ≤ T) (k : Fin n) :
    ∃ e ∈ toGateList (chainBrickwork n s T).get, k = e.fst ∨ k = e.snd := by
  have key : ∀ i : Fin (n - 1), pathGate n i ∈ toGateList (chainBrickwork n s T).get := by
    intro i
    rw [toGateList_get, List.mem_reverse]
    refine List.mem_map.2 ⟨StrongKDesign.pathEdge n i, ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨(s + i.1) % 2, List.mem_range.2 (by omega), ?_⟩
    refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq]
    omega
  have hk := k.isLt
  by_cases h : k.1 < n - 1
  · exact ⟨_, key ⟨k.1, h⟩, Or.inl (Fin.ext (pathGate_fst _).symm)⟩
  · refine ⟨_, key ⟨k.1 - 1, by omega⟩, Or.inr (Fin.ext ?_)⟩
    rw [pathGate_snd]
    simp only
    omega

theorem momentBetween_chainBrickwork {q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {T : ℕ} (hT : (log n + log (1 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 30 ≤ T) :
    MomentBetween (q := q) (toGateList (chainBrickwork n s T).get) (1 - ε) (1 + ε) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hT30 : 30 ≤ T := by
    have h1 : 0 ≤ (log n + log (1 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
      refine div_nonneg (add_nonneg (log_nonneg hn1) (log_nonneg ((one_le_div hε).2 hε1))) (log_nonneg ?_)
      rw [one_le_div (by positivity)]
      nlinarith only [sq_nonneg ((q : ℝ) - 1)]
    have : (30 : ℝ) ≤ T := by linarith only [h1, hT]
    exact_mod_cast this
  obtain ⟨j, rfl⟩ : ∃ j, T = 29 + j := ⟨T - 29, by omega⟩
  have hj := eta_pow_le hq2 (by omega : 1 ≤ n) hε (j := j) (by push_cast at hT; linarith only [hT])
  have hx : 0 < eta (q : ℝ) ^ j := pow_pos (eta_pos' hq2) j
  obtain ⟨h0, h1⟩ := tail_mem hx
  -- the factor for all flips together
  have hc : 1 - ε / 2 ≤ (1 - eta (q : ℝ) ^ j / (5 / 2 * eta (q : ℝ) ^ j + 9 / 5)) ^ (n - 1) := by
    have hD : eta (q : ℝ) ^ j / (5 / 2 * eta (q : ℝ) ^ j + 9 / 5) ≤ 5 / 9 * eta (q : ℝ) ^ j := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hx, mul_pos hx hx]
    have hB := one_add_mul_le_pow (a := -(eta (q : ℝ) ^ j / (5 / 2 * eta (q : ℝ) ^ j + 9 / 5)))
      (by linarith only [h0]) (n - 1)
    rw [← sub_eq_add_neg] at hB
    refine le_trans ?_ hB
    have hn' : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have h2 := mul_le_mul hn' hD (by positivity) (by positivity)
    linarith only [h2, hj, hε]
  have hcpos : 0 < 1 - ε / 2 := by linarith only [hε1]
  refine momentBetween_of_kernel_ratio (by omega) hq (covers_chainBrickwork hn s (by omega)) fun σ τ hστ => ?_
  obtain ⟨h2, h3⟩ := ratio_of_compare hq1 hcpos (S := toGateList (chainBrickwork n s (29 + j)).get) (τ := τ)
    (fun σ σ' h h' => (mul_le_mul_of_nonneg_right hc (brickCol_nonneg hq1 s (29 + j) τ σ)).trans
      (brickFlip_compare hq1 (brickFlip_tail hq2 s τ j) h0 h1 (h.trans h'.symm))) σ hστ
  refine ⟨by linarith only [h2, hε], h3.trans ?_⟩
  rw [div_le_iff₀ hcpos]
  nlinarith only [hε, hε1]

end BlockEquilibration

namespace StrongDesign

/-- **One-dimensional brickwork**: the proof of `RelativeDesignBrickwork1D`. -/
theorem relativeDesignBrickwork1D : RelativeDesignBrickwork1D := by
  intro n q s T ε hq hn hε hε1 hT
  exact (ApproxDesign.isRelativeDesign_circuitLaw_iff (by omega) _ 2 ε).2
    ((relErr_iff_weakRelLe (q := q) (by omega) _ ε).1
      (relErr_of_momentBetween (BlockEquilibration.momentBetween_chainBrickwork hq hn s hε hε1 hT)))

end StrongDesign

end
