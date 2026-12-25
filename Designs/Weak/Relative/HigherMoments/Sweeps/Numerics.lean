import Designs.Weak.Relative.HigherMoments.Sweeps.NormBound

/-!
# The choice of the parameters

Elementary estimates for the parameters of `op_bound_large` and `op_bound_small`: block length `b`, power `m` of the weight, number
`l` of smoothing sweeps and number `s` of contracting sweeps. With `L = log (2k)` the choices satisfy `L ≤ b ≤ 9 L`, `m = O(k L)`,
`l = O(m log (1 + n / L))`, with constants that depend only on `q` and on the contraction rate and smoothing constant of the sweep.

## Main results

* `exists_block`, `exists_power`: the choice of `b` and of `m`;
* `large_num`, `small_num`: the hypotheses of the two operator-norm bounds, from inequalities between exponents;
* `exists_count_large`: `C (k L log (1 + n / L) + log (1/ε))` sweeps suffice for `n ≥ b`; `count_small`: the case `n ≤ 9 L`.
-/

open Real

noncomputable section

namespace StrongKDesign

namespace IntervalProj

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

theorem log_two_le_log {k : ℕ} (hk : 1 ≤ k) : Real.log 2 ≤ Real.log (2 * k) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_le_log (by norm_num) (by linarith)

theorem log_one_div (x : ℝ) : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]

/-- The block length. -/
theorem exists_block {k : ℕ} (hk : 1 ≤ k) :
    ∃ b : ℕ, 1 ≤ b ∧ 24 * k ^ 2 ≤ 2 ^ b ∧ Real.log (2 * k) ≤ b ∧ (b : ℝ) ≤ 9 * Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := log_two_le_log hk
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  set b := Nat.clog 2 (24 * k ^ 2) with hb
  have hb1 : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  have hup : 24 * k ^ 2 ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) _
  have hlo : 2 ^ (b - 1) < 24 * k ^ 2 := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  refine ⟨b, hb1, hup, ?_, ?_⟩
  · have h3 : (2 * k : ℝ) ≤ 2 ^ b := by
      have : ((24 * k ^ 2 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hup
      push_cast at this
      nlinarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h4
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    nlinarith
  · have h3 : (2 : ℝ) ^ (b - 1) ≤ 2 ^ 3 * (2 * k) ^ 2 := by
      have : ((2 ^ (b - 1) : ℕ) : ℝ) ≤ ((24 * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlo.le
      push_cast at this
      nlinarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub hb1] at h4
    push_cast at h4
    by_contra hcon
    push Not at hcon
    nlinarith

/-- The constant of the power `m`. -/
def cPow (lam σ : ℝ) : ℝ := (27 + 288 * lam) / (4 * σ) + 4

/-- The power of the weight. -/
theorem exists_power {q k b : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hb : (b : ℝ) ≤ 9 * Real.log (2 * k)) {s : ℝ} (hs : 1 < s) :
    ∃ m : ℕ, 1 ≤ m ∧ 4 * glueG q k b ^ 2 * k.factorial ≤ s ^ (4 * m) ∧
      (m : ℝ) ≤ cPow (Real.log q) (Real.log s) * (k * Real.log (2 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL := log_two_le_log hk
  have h2 := half_le_log_two
  have h2' := Real.log_two_lt_d9
  have hσ : 0 < Real.log s := Real.log_pos hs
  have hlam : 0 ≤ Real.log q := Real.log_nonneg hq1
  set x := (k : ℝ) * Real.log (2 * k) with hx
  have hx1 : 1 / 2 ≤ x := by rw [hx]; nlinarith
  set A := (27 + 288 * Real.log q) * x with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨⌈A / (4 * Real.log s)⌉₊ + 1, by omega, ?_, ?_⟩
  · have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hle : 4 * glueG q k b ^ 2 * k.factorial ≤ 4 * glueG q k b ^ 2 * (k : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    refine hle.trans ?_
    have hG0 : 0 < glueG q k b := by unfold glueG; positivity
    have h4log : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, glueG, Real.log_pow,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, h4log]
    push_cast
    have h3 : A ≤ 4 * ((⌈A / (4 * Real.log s)⌉₊ : ℝ) + 1) * Real.log s := by
      have h4 := Nat.le_ceil (A / (4 * Real.log s))
      rw [div_le_iff₀ (by positivity)] at h4
      nlinarith
    refine le_trans ?_ h3
    have h5 : (k : ℝ) * Real.log k ≤ x := by
      rw [hx]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
    have h6 : (b : ℝ) * k * Real.log q ≤ 9 * x * Real.log q := by
      refine mul_le_mul_of_nonneg_right ?_ hlam
      rw [hx]
      nlinarith
    rw [hA]
    nlinarith
  · have h4 := (Nat.ceil_lt_add_one (show 0 ≤ A / (4 * Real.log s) by positivity)).le
    push_cast
    rw [cPow]
    have h5 : ((27 + 288 * Real.log q) / (4 * Real.log s) + 4) * x = A / (4 * Real.log s) + 4 * x := by
      rw [hA]; ring
    rw [h5]
    linarith

/-- The hypothesis of `op_bound_large`. -/
theorem large_num {s₀ κ h ε : ℝ} (hs : 1 < s₀) (hκ : 0 < κ) (hh : 0 < h) (hε : 0 < ε) {m l s : ℕ}
    (hexp : 8 * m * Real.log (stepK s₀) + 4 * ((1 - 1 / (4 * m : ℝ)) ^ l * Real.log h) + 2 * Real.log (1 / ε) ≤
      s * Real.log (1 / κ)) :
    smK s₀ m l (h ^ 2) * (κ ^ s * (smK s₀ m l (h ^ 2) * h ^ 2)) ≤ (ε / h) ^ 2 := by
  have hK : 0 < stepK s₀ := lt_of_lt_of_le one_pos (one_le_stepK hs)
  have hr : 0 < (h ^ 2) ^ ((1 - 1 / (4 * m : ℝ)) ^ l - 1) := Real.rpow_pos_of_pos (by positivity) _
  have hsm : 0 < smK s₀ m l (h ^ 2) := mul_pos (by positivity) hr
  have hlog : Real.log (smK s₀ m l (h ^ 2)) =
      4 * m * Real.log (stepK s₀) + ((1 - 1 / (4 * m : ℝ)) ^ l - 1) * (2 * Real.log h) := by
    rw [smK, Real.log_mul (by positivity) hr.ne', Real.log_pow, Real.log_rpow (by positivity), Real.log_pow]
    push_cast
    ring
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hsm.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hsm.ne' (by positivity), hlog, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_div hε.ne' hh.ne']
  rw [log_one_div ε, log_one_div κ] at hexp
  push_cast
  linarith

/-- The hypothesis of `op_bound_small`. -/
theorem small_num {κ h ε : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hε : 0 < ε) {t : ℕ}
    (hexp : 4 * Real.log h + 2 * Real.log (1 / ε) ≤ t * Real.log (1 / κ)) : κ ^ t * h ^ 2 ≤ (ε / h) ^ 2 := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_div hε.ne' hh.ne']
  rw [log_one_div ε, log_one_div κ] at hexp
  push_cast
  linarith

/-- The constant of the main theorem: `lam = log q`, `σ = log s₀`, `τ = log (stepK s₀)`, `μ = log (1/κ)`. -/
def cRel (lam σ τ μ : ℝ) : ℝ := 16 * cPow lam σ + 16 + (16 * τ * cPow lam σ + 48 * lam + 2) / μ

theorem cPow_pos {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) : 0 < cPow lam σ := by unfold cPow; positivity

theorem cRel_pos {lam σ τ μ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hμ : 0 < μ) : 0 < cRel lam σ τ μ := by
  have := cPow_pos hlam hσ
  unfold cRel
  positivity

/-- **The count for large systems.** `x = k L`, `Y = log (1 + n / L)`, `E = log (1/ε)`. -/
theorem exists_count_large {lam σ τ μ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hμ : 0 < μ) {k n m t : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hmx : (m : ℝ) ≤ cPow lam σ * (k * Real.log (2 * k))) (hn : Real.log (2 * k) ≤ n) {E : ℝ} (hE : 0 ≤ E)
    (ht : cRel lam σ τ μ * (k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + E) ≤ t) :
    ∃ l s : ℕ, 4 * l + s = t ∧
      8 * m * τ + 4 * ((1 - 1 / (4 * m : ℝ)) ^ l * (k * n * lam)) + 2 * E ≤ s * μ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := half_le_log_two
  have hL := h2.trans (log_two_le_log hk)
  set L := Real.log (2 * k) with hLdef
  have hL0 : 0 < L := by linarith
  set x := (k : ℝ) * L with hx
  have hx1 : 1 / 2 ≤ x := by rw [hx]; nlinarith
  have hnL : 1 ≤ (n : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
  set Y := Real.log (1 + n / L) with hY
  have hY1 : 1 / 2 ≤ Y := h2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hc := cPow_pos hlam hσ
  set c := cPow lam σ with hcdef
  have hxY : x ≤ 2 * (x * Y) := by nlinarith
  have hxY1 : 1 / 4 ≤ x * Y := by nlinarith
  set l := ⌈4 * m * Y⌉₊ with hl
  have hl1 : 4 * m * Y ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) ≤ 4 * m * Y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hmY : (m : ℝ) * Y ≤ c * (x * Y) := by
    have := mul_le_mul_of_nonneg_right hmx (by linarith : (0 : ℝ) ≤ Y)
    linarith
  set B := 16 * τ * c + 48 * lam + 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have ht' : (16 * c + 16) * (x * Y + E) + B / μ * (x * Y + E) ≤ t := by
    rw [cRel, ← hcdef, ← hB, add_mul] at ht
    exact ht
  have hBμ : 0 ≤ B / μ * (x * Y + E) := by positivity
  have h4l : (4 * l : ℝ) ≤ (16 * c + 16) * (x * Y + E) := by nlinarith [mul_nonneg hc.le hE]
  have hlt : 4 * l ≤ t := by
    have : ((4 * l : ℕ) : ℝ) ≤ t := by push_cast; linarith
    exact_mod_cast this
  refine ⟨l, t - 4 * l, by omega, ?_⟩
  have hs1 : B / μ * (x * Y + E) ≤ ((t - 4 * l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt]
    push_cast
    linarith
  have hs2 : B * (x * Y + E) ≤ ((t - 4 * l : ℕ) : ℝ) * μ := by
    have := mul_le_mul_of_nonneg_right hs1 hμ.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hμ.ne'] at this
  refine le_trans ?_ hs2
  -- the decay of the exponent
  have hρ0 : 0 ≤ 1 - 1 / (4 * m : ℝ) := by
    have : 1 / (4 * m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hρ : (1 - 1 / (4 * m : ℝ)) ^ l ≤ Real.exp (-Y) := by
    calc (1 - 1 / (4 * m : ℝ)) ^ l ≤ (Real.exp (-(1 / (4 * m : ℝ)))) ^ l :=
          pow_le_pow_left₀ hρ0 (Real.one_sub_le_exp_neg _) l
      _ = Real.exp (l * -(1 / (4 * m : ℝ))) := (Real.exp_nat_mul _ l).symm
      _ ≤ Real.exp (-Y) := by
          refine Real.exp_le_exp.2 ?_
          have : Y ≤ l * (1 / (4 * m : ℝ)) := by
            rw [mul_one_div, le_div_iff₀ (by positivity)]
            linarith
          linarith
  have hexpY : Real.exp (-Y) * n ≤ L := by
    rw [Real.exp_neg, hY, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity)]
    have : (1 + (n : ℝ) / L) * L = L + n := by field_simp
    linarith
  have h5 : (1 - 1 / (4 * m : ℝ)) ^ l * (k * n * lam) ≤ x * lam := by
    calc (1 - 1 / (4 * m : ℝ)) ^ l * (k * n * lam) ≤ Real.exp (-Y) * (k * n * lam) :=
          mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = (Real.exp (-Y) * n) * (k * lam) := by ring
      _ ≤ L * (k * lam) := mul_le_mul_of_nonneg_right hexpY (by positivity)
      _ = x * lam := by rw [hx]; ring
  have h6 : (m : ℝ) * τ ≤ c * τ * (2 * (x * Y)) := by
    calc (m : ℝ) * τ ≤ c * x * τ := mul_le_mul_of_nonneg_right hmx hτ
      _ = c * τ * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxY (by positivity)
  have h7 : x * lam ≤ 2 * (x * Y) * lam := mul_le_mul_of_nonneg_right hxY hlam
  have h8 : 0 ≤ (16 * τ * c + 48 * lam) * E := by positivity
  have h9 : 0 ≤ lam * (x * Y) := by positivity
  have h10 : 0 ≤ x * Y := by linarith
  rw [hB]
  linarith

/-- **The count for small systems**, `n ≤ 9 L`. -/
theorem count_small {lam σ τ μ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hμ : 0 < μ) {k n t : ℕ} (hk : 1 ≤ k)
    (hn : (n : ℝ) ≤ 9 * Real.log (2 * k)) {E : ℝ} (hE : 0 ≤ E)
    (ht : cRel lam σ τ μ * (k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + E) ≤ t) :
    4 * (k * n * lam) + 2 * E ≤ t * μ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := half_le_log_two.trans (log_two_le_log hk)
  set L := Real.log (2 * k) with hLdef
  have hL0 : 0 < L := by linarith
  set u := (n : ℝ) / L with hu
  have hu0 : 0 ≤ u := by positivity
  have hu9 : u ≤ 9 := by rw [hu, div_le_iff₀ hL0]; exact hn
  have hnu : (n : ℝ) = u * L := by rw [hu]; field_simp
  set Y := Real.log (1 + u) with hY
  have hYu : u ≤ 10 * Y := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + u by linarith)
    have h2 : u / 10 ≤ 1 - (1 + u)⁻¹ := by
      have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      rw [h3]
      exact div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)
    linarith
  have hY0 : 0 ≤ Y := by linarith
  have hc := cPow_pos hlam hσ
  set c := cPow lam σ with hcdef
  set x := (k : ℝ) * L with hx
  have hx0 : 0 < x := by positivity
  have hZ : 0 ≤ x * Y + E := by positivity
  have h1 : (48 * lam + 2) / μ * (x * Y + E) ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hZ) ht
    rw [cRel, ← hcdef]
    have h2 : (48 * lam + 2) / μ ≤ (16 * τ * c + 48 * lam + 2) / μ := by
      refine div_le_div_of_nonneg_right ?_ hμ.le
      have : 0 ≤ 16 * τ * c := by positivity
      linarith
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hμ.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hμ.ne'] at h2
  refine le_trans ?_ h2
  have h3 : (k : ℝ) * n * lam ≤ 10 * (x * Y) * lam := by
    refine mul_le_mul_of_nonneg_right ?_ hlam
    rw [hnu]
    calc (k : ℝ) * (u * L) = x * u := by rw [hx]; ring
      _ ≤ x * (10 * Y) := mul_le_mul_of_nonneg_left hYu hx0.le
      _ = _ := by ring
  have h4 : 0 ≤ lam * (x * Y) := by positivity
  have h5 : 0 ≤ lam * E := by positivity
  have h6 : 0 ≤ x * Y := by positivity
  nlinarith

end IntervalProj

end StrongKDesign

end
