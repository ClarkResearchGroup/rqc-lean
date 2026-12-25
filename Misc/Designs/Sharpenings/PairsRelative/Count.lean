import Misc.Designs.Sharpenings.PairsRelative.Process

/-!
# The number of gates that leaves one part

`c n log (n/ε)` gates on random pairs bring the mean of `(1 + a)^(parts - 1)` below `1 + ε`, for every
`c > (q² + 1)/(2 (q² - 1))` and `n ≥ n₀(q, c, a)`.

## Main results

* `exists_powParts_le_of_poly`: the case `ε ≥ n^{-m}`, from `exists_iterate_le`.
* `PartsDev.add`: the deviations of two successive circuits multiply.
* `exists_powParts_le`: the general case.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign Finset Filter Real

variable {n : ℕ} {q : ℝ}

/-- After `T` gates the mean of `(1 + a)^(parts - 1)` is at most `1 + ε`, from every start. -/
def PartsDev (q a : ℝ) (n T : ℕ) (ε : ℝ) : Prop :=
  ∀ X : SLab n, (pairMean q)^[T] (powParts q a) X ≤ (1 + ε) * X.h q

/-- The deviations of two successive circuits multiply. -/
theorem PartsDev.add (hn : 2 ≤ n) (hq : 2 ≤ q) {a : ℝ} (ha : 1 ≤ a) {T₁ T₂ : ℕ} {ε₁ ε₂ : ℝ} (h1 : PartsDev q a n T₁ ε₁)
    (h2 : PartsDev q a n T₂ ε₂) (hε : 0 ≤ ε₂) : PartsDev q a n (T₁ + T₂) (ε₁ * ε₂) := by
  have hq1 : 1 < q := by linarith only [hq]
  intro X
  have key : ∀ Y : SLab n, (pairMean q)^[T₂] (powParts q a) Y ≤ (1 - ε₂) * Y.h q + ε₂ * powParts q a Y := by
    intro Y
    have hY := Y.h_nonneg hq1
    have hp := Y.one_le_parts (show 1 ≤ n by omega)
    rcases Nat.lt_or_ge 1 Y.parts with h | h
    · have h3 : (2 : ℝ) ≤ (1 + a) ^ (Y.parts - 1) := by
        calc (2 : ℝ) ≤ (1 + a) ^ 1 := by linarith only [ha]
          _ ≤ (1 + a) ^ (Y.parts - 1) := pow_le_pow_right₀ (by linarith only [ha]) (by omega)
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hY) hε
      have h5 := h2 Y
      unfold powParts at h5 ⊢
      linarith only [h4, h5]
    · have hp1 : Y.parts - 1 = 0 := by omega
      have h3 := iterate_powParts_le hn hq (by linarith only [ha] : 0 ≤ a) T₂ Y
      have h4 : ∀ b, powParts q b Y = Y.h q := fun b => by unfold powParts; rw [hp1, pow_zero, one_mul]
      rw [h4] at h3 ⊢
      linarith only [h3]
  rw [Function.iterate_add_apply]
  refine ((pairMean_monotone hq).iterate T₁ key X).trans ?_
  rw [iterate_add_mul, iterate_h hn hq]
  have := mul_le_mul_of_nonneg_left (h1 X) hε
  linarith only [this]

/-- `c > (q² + 1)/(2 (q² - 1))` in terms of the rate. -/
theorem one_lt_mul_rate (hq : 2 ≤ q) {c : ℝ} (hc : (q ^ 2 + 1) / (2 * (q ^ 2 - 1)) < c) :
    0 < c ∧ 1 / c < 2 * (q ^ 2 - 1) / (q ^ 2 + 1) := by
  have h1 : 0 < q ^ 2 - 1 := by nlinarith only [hq]
  have h2 : 0 < (q ^ 2 + 1) / (2 * (q ^ 2 - 1)) := by positivity
  have hc0 := h2.trans hc
  refine ⟨hc0, ?_⟩
  have h3 := one_div_lt_one_div_of_lt h2 hc
  rwa [one_div_div] at h3

/-- **Errors that are not smaller than a power of `n`.** -/
theorem exists_powParts_le_of_poly (hq : 2 ≤ q) {c a : ℝ} (hc : (q ^ 2 + 1) / (2 * (q ^ 2 - 1)) < c) (ha : 0 ≤ a)
    (m : ℕ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (ε : ℝ) (T : ℕ), 1 / (n : ℝ) ^ m ≤ ε → ε ≤ 1 → c * n * log (n / ε) ≤ T →
      PartsDev q a n T ε := by
  obtain ⟨hc0, hcG⟩ := one_lt_mul_rate hq hc
  obtain ⟨κ, hκ1, hκ⟩ := exists_between hcG
  have hκ0 : 0 < κ := (one_div_pos.2 hc0).trans hκ1
  have hs : 0 < κ * c - 1 := by
    rw [div_lt_iff₀ hc0] at hκ1
    linarith only [hκ1]
  obtain ⟨C, η, C₁, hC, hη, H⟩ := exists_iterate_le hq hκ0 hκ ha
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the conditions on the number of sites
  have e1 : ∀ᶠ n : ℕ in atTop, (C₁ : ℝ) / c ≤ log (n : ℝ) := hlog.eventually_ge_atTop _
  have e2 : ∀ᶠ n : ℕ in atTop, C * exp (κ * C₁) * exp (-((κ * c - 1) * log (n : ℝ))) ≤ 1 / 4 := by
    have h1 : Tendsto (fun n : ℕ => C * exp (κ * C₁) * exp (-((κ * c - 1) * log (n : ℝ)))) atTop
        (nhds (C * exp (κ * C₁) * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hs)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by norm_num))
  have e3 : ∀ᶠ n : ℕ in atTop, C / η ^ m * ((η * n) ^ m * exp (-(η * n))) ≤ 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ => C / η ^ m * ((η * n) ^ m * exp (-(η * n)))) atTop (nhds (C / η ^ m * 0)) :=
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hη)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((e1.and e2).and (e3.and (eventually_ge_atTop 2)))
  refine ⟨n₀, fun n hn ε T hε hε1 hT X => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, hn2⟩ := hn₀ n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hε0 : 0 < ε := (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ m).trans_le hε
  have hL : log (n : ℝ) ≤ log (n / ε) := log_le_log hn0 (le_div_self hn0.le hε0 hε1)
  have hκ2 : κ ≤ 2 := hκ.le.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith only)
  -- the first gates
  obtain ⟨T', rfl⟩ : ∃ T', T = C₁ * n + T' := by
    refine Nat.exists_eq_add_of_le ?_
    have h4 : (C₁ : ℝ) * n ≤ T := by
      rw [div_le_iff₀ hc0] at h1
      have h5 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hL hc0.le)) hn0.le
      linarith only [h5, hT]
    exact_mod_cast h4
  refine (H n hn2 T' X).trans (mul_le_mul_of_nonneg_right ?_ (X.h_nonneg (by linarith only [hq])))
  -- the main term
  have h4 : (1 - κ / n) ^ T' ≤ exp (κ * C₁) * exp (-((κ * c - 1) * log (n : ℝ))) * (ε / n) := by
    have hr : 0 ≤ 1 - κ / n := by
      rw [sub_nonneg, div_le_one hn0]
      linarith only [hκ2, hn']
    have h5 : ε / n = exp (-log (n / ε)) := by
      rw [exp_neg, exp_log (by positivity), inv_div]
    calc (1 - κ / n) ^ T' ≤ exp (-(κ / n)) ^ T' :=
          pow_le_pow_left₀ hr (by linarith only [add_one_le_exp (-(κ / n))]) _
      _ = exp (-(κ / n * T')) := by rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          rw [h5, ← exp_add, ← exp_add, exp_le_exp]
          push_cast at hT
          have h6 := mul_le_mul_of_nonneg_left hT (div_nonneg hκ0.le hn0.le)
          have h7 : κ / n * (c * n * log (n / ε)) = κ * c * log (n / ε) := by field_simp
          have h8 : κ / n * (C₁ * n + T') = κ * C₁ + κ / n * T' := by field_simp
          have h9 := mul_le_mul_of_nonneg_left hL hs.le
          linarith only [h6, h7, h8, h9]
  have h5 : C * n * (1 - κ / n) ^ T' ≤ ε / 4 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hn0.le)
    have h7 := mul_le_mul_of_nonneg_right h2 hε0.le
    have h8 : C * n * (exp (κ * C₁) * exp (-((κ * c - 1) * log (n : ℝ))) * (ε / n)) =
        C * exp (κ * C₁) * exp (-((κ * c - 1) * log (n : ℝ))) * ε := by field_simp
    linarith only [h6, h7, h8]
  have h6 : exp (C * n * (1 - κ / n) ^ T') ≤ 1 + ε / 2 := by
    have h7 := abs_exp_sub_one_le (x := ε / 4) (by rw [abs_of_pos (by positivity)]; linarith only [hε1])
    rw [abs_of_pos (by positivity : 0 < ε / 4)] at h7
    linarith only [exp_le_exp.2 h5, (abs_le.1 h7).2]
  -- the bad event
  have h7 : C * exp (-(η * n)) ≤ ε / 2 := by
    have h8 : C * exp (-(η * n)) = C / η ^ m * ((η * n) ^ m * exp (-(η * n))) * (1 / (n : ℝ) ^ m) := by
      rw [mul_pow]
      field_simp
    have h9 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ m)
    linarith only [h8, h9, hε]
  linarith only [h6, h7]

/-- **`c n log (n/ε)` gates leave one part**, up to an error `ε`. -/
theorem exists_powParts_le (hq : 2 ≤ q) {c a : ℝ} (hc : (q ^ 2 + 1) / (2 * (q ^ 2 - 1)) < c) (ha : 1 ≤ a) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (ε : ℝ) (T : ℕ), 0 < ε → ε ≤ 1 → c * n * log (n / ε) ≤ T → PartsDev q a n T ε := by
  obtain ⟨c', hc', hcc⟩ := exists_between hc
  have hc'0 := (one_lt_mul_rate hq hc').1
  have hd : 0 < c - c' := sub_pos.2 hcc
  -- blocks with the error `n^{-m}`
  obtain ⟨m, hm⟩ := exists_nat_gt (c' / (c - c'))
  rw [div_lt_iff₀ hd] at hm
  obtain ⟨n₁, H⟩ := exists_powParts_le_of_poly hq hc' (zero_le_one.trans ha) m
  have hgap : 0 < c * m - c' * (m + 1) := by linarith only [hm]
  have e1 : ∀ᶠ n : ℕ in atTop, 1 / (c * m - c' * (m + 1)) ≤ log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 e1
  refine ⟨max (max n₁ n₂) 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hlog := hn₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hlog0 : 0 < log (n : ℝ) := log_pos (by linarith only [hn'])
  rw [div_le_iff₀ hgap] at hlog
  intro ε T
  induction T using Nat.strong_induction_on generalizing ε with
  | _ T ih =>
  intro hε hε1 hT
  have hL0 : 0 ≤ log (n / ε) := hlog0.le.trans (log_le_log hn0 (le_div_self hn0.le hε hε1))
  rcases le_or_gt (1 / (n : ℝ) ^ m) ε with h | h
  · refine H n hn1 ε T h hε1 (le_trans ?_ hT)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc.le hn0.le) hL0
  have hp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  set T₁ := ⌈c' * n * ((m + 1) * log n)⌉₊ with hT₁
  have hT₁0 : 0 < T₁ := Nat.ceil_pos.2 (by positivity)
  have hT₁le : (T₁ : ℝ) ≤ c * n * (m * log n) := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ c' * n * ((m + 1) * log n) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog hn0.le
    linarith only [h1, h2, hn']
  have hε' : 0 < ε * (n : ℝ) ^ m := by positivity
  have hlogε : log (n / ε) = log (n / (ε * (n : ℝ) ^ m)) + m * log n := by
    rw [log_div hn0.ne' hε.ne', log_div hn0.ne' hε'.ne', log_mul hε.ne' hp.ne', log_pow]
    ring
  have hε'1 : ε * (n : ℝ) ^ m ≤ 1 := by
    rw [lt_div_iff₀ hp] at h
    exact h.le
  have hL' : 0 ≤ log (n / (ε * (n : ℝ) ^ m)) :=
    hlog0.le.trans (log_le_log hn0 (le_div_self hn0.le hε' hε'1))
  have hTge : c * n * log (n / (ε * (n : ℝ) ^ m)) + T₁ ≤ T := by
    rw [hlogε] at hT
    linarith only [hT, hT₁le]
  have hle : T₁ ≤ T := by
    have h1 : 0 ≤ c * n * log (n / (ε * (n : ℝ) ^ m)) := by
      have := hc'0.trans hcc
      positivity
    exact_mod_cast (by linarith only [h1, hTge] : (T₁ : ℝ) ≤ T)
  obtain ⟨T₂, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h1 : PartsDev q a n T₁ (1 / (n : ℝ) ^ m) := by
    refine H n hn1 _ T₁ le_rfl ?_ ?_
    · rw [div_le_one hp]
      exact one_le_pow₀ (by linarith only [hn'])
    · refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      rw [div_div_eq_mul_div, div_one, ← pow_succ', log_pow]
      push_cast
      ring
  have h2 := ih T₂ (by omega) _ hε' hε'1 (by
    push_cast at hTge
    linarith only [hTge])
  have h3 := h1.add hn2 hq ha h2 hε'.le
  have e : 1 / (n : ℝ) ^ m * (ε * (n : ℝ) ^ m) = ε := by field_simp
  rwa [e] at h3

end StrongDesign

end
