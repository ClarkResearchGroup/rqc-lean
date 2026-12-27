import Misc.Designs.Sharpenings.SlowestGraphWeak.Potential

/-!
# The number of gates that leaves one block

`(1 + δ) E log (n/ε) / (1 - eta q)` gates on random edges bring the mean of `(1 + b)^(N - 1)`, `N` the number of blocks,
below `1 + ε`, for every edge law with `IsEdgeLaw w E` and `n ≥ n₀(q, δ, b)`, from every signed partition.

## Main results

* `iterate_powParts_le_one_add`: an explicit count, for every `n ≥ 2`.
* `exists_iterate_powParts_le_one_add`: the leading term.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign

variable {n : ℕ} {q : ℝ}

/-! ## An explicit number of gates -/

/-- `log (1 + t) ≥ t / (1 + t)` for `t = θ/E`, with `θ ≤ 1`. -/
private theorem log_rate_le {θ E : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hE : 0 < E) :
    θ / (E + 1) ≤ Real.log (1 + θ / E) := by
  have hs : 0 < E + θ := add_pos hE hθ0
  have h1 : 0 < 1 + θ / E := add_pos one_pos (div_pos hθ0 hE)
  have h2 : 1 + θ / E = (E + θ) / E := by rw [add_div, div_self hE.ne']
  have h3 : 1 - (1 + θ / E)⁻¹ = θ / (E + θ) := by
    rw [h2, inv_div, eq_div_iff hs.ne', sub_mul, div_mul_cancel₀ _ hs.ne']
    ring
  have h4 : θ / (E + 1) ≤ θ / (E + θ) := by
    rw [div_le_div_iff₀ (add_pos hE one_pos) hs]
    exact mul_le_mul_of_nonneg_left (by linarith only [hθ1]) hθ0.le
  exact h4.trans (h3.symm.le.trans (Real.one_sub_inv_le_log_of_pos h1))

/-- The first gates: `(1 + θ/E)^(-T) ≤ 1/y` for `T ≥ (E + 1) log y / θ`. -/
private theorem inv_pow_rate_le {θ E y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hE : 0 < E) (hy : 0 < y) {T : ℕ}
    (hT : (E + 1) / θ * Real.log y ≤ T) : ((1 + θ / E) ^ T)⁻¹ ≤ y⁻¹ := by
  have h1 : 0 < 1 + θ / E := add_pos one_pos (div_pos hθ0 hE)
  have hE1 : 0 < E + 1 := add_pos hE one_pos
  have h2 := mul_le_mul_of_nonneg_left hT (div_pos hθ0 hE1).le
  have h3 : θ / (E + 1) * ((E + 1) / θ * Real.log y) = Real.log y := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm θ (E + 1), div_self (mul_pos hE1 hθ0).ne', one_mul]
  have h4 := mul_le_mul_of_nonneg_right (log_rate_le hθ0 hθ1 hE) (Nat.cast_nonneg (α := ℝ) T)
  have h5 : Real.log y ≤ T * Real.log (1 + θ / E) := by linarith only [h2, h3, h4]
  refine inv_anti₀ hy ?_
  calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
    _ ≤ Real.exp (T * Real.log (1 + θ / E)) := Real.exp_le_exp.2 h5
    _ = (1 + θ / E) ^ T := by rw [Real.exp_nat_mul, Real.exp_log h1]

/-- The last gates: `b (1 - p/E)^S ≤ c` for `S ≥ E log (b/c) / p`. -/
private theorem mul_pow_rate_le {p E b c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hE : 1 ≤ E) (hb : 0 < b) (hc : 0 < c)
    {S : ℕ} (hS : E / p * Real.log (b / c) ≤ S) : b * (1 - p / E) ^ S ≤ c := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hr : 0 ≤ 1 - p / E := by
    rw [sub_nonneg, div_le_one hE0]
    exact hp1.trans hE
  have h1 := mul_le_mul_of_nonneg_left hS (div_pos hp0 hE0).le
  have h2 : p / E * (E / p * Real.log (b / c)) = Real.log (b / c) := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm p E, div_self (mul_pos hE0 hp0).ne', one_mul]
  rw [h2] at h1
  have h3 : (1 - p / E) ^ S ≤ c / b := by
    calc (1 - p / E) ^ S ≤ Real.exp (-(p / E)) ^ S :=
          pow_le_pow_left₀ hr (by linarith only [Real.add_one_le_exp (-(p / E))]) S
      _ = Real.exp (-(p / E * S)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (b / c)) := Real.exp_le_exp.2 (neg_le_neg h1)
      _ = c / b := by rw [Real.exp_neg, Real.exp_log (div_pos hb hc), inv_div]
  have h4 := mul_le_mul_of_nonneg_left h3 hb.le
  rwa [mul_div_cancel₀ _ hb.ne'] at h4

/-- `(1 + x)^(N - 1) ≤ exp (c (N - 1))` for `0 ≤ x ≤ c`. -/
private theorem powParts_le_exp (hn : 2 ≤ n) (hq : 2 ≤ q) {x c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ c) (Y : SLab n) :
    powParts q x Y ≤ Real.exp (c * ((Y.parts : ℝ) - 1)) * Y.h q := by
  have hp : 1 ≤ Y.parts := Y.one_le_parts (by omega)
  have h1 : (1 + x) ^ (Y.parts - 1) ≤ Real.exp (c * ((Y.parts : ℝ) - 1)) := by
    calc (1 + x) ^ (Y.parts - 1) ≤ Real.exp c ^ (Y.parts - 1) :=
          pow_le_pow_left₀ (by linarith only [hx0]) (by linarith only [hx, Real.add_one_le_exp c]) _
      _ = Real.exp (c * ((Y.parts : ℝ) - 1)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hp, Nat.cast_one, mul_comm]
  unfold powParts
  exact mul_le_mul_of_nonneg_right h1 (Y.h_nonneg (by linarith only [hq]))

/-- **An explicit number of gates.** The last `S` gates lower `b` to `b (1 - p₀/E)^S ≤ expC q d`
(`iterate_powParts_le`), and `(1 + x)^(N - 1) ≤ exp (x (N - 1))`. For the first `T₁` gates use
`edgeMean_iterate_exp_le`. From `log (1 + t) ≥ t/(1 + t)` with `t = θ/E` one has
`(1 + θ/E)^(-T₁) ≤ ε / (2 sizeC n)`, so with `expC ≤ 1` the exponent is at most `ε/2`, and `exp y ≤ 1 + 2 y` for
`0 ≤ y ≤ 1`. -/
theorem iterate_powParts_le_one_add (hn : 2 ≤ n) (hq : 2 ≤ q) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) {w : Edge n → ℝ}
    {E : ℝ} (h : IsEdgeLaw w E) {b ε : ℝ} (hb : 1 ≤ b) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {T₁ S : ℕ}
    (hT : (E + 1) / rateC q d * Real.log (2 * sizeC q d * n / ε) ≤ T₁)
    (hS : E / pPrime q * Real.log (b / expC q d) ≤ S) (X : SLab n) :
    (edgeMean q w)^[T₁ + S] (powParts q b) X ≤ (1 + ε) * X.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  have hE1 : 1 ≤ E := h.one_le hn
  have hE0 : 0 < E := zero_lt_one.trans_le hE1
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hp0 : 0 < pPrime q := pow_pos (div_pos (by linarith only [hq]) (by linarith only [hq])) 2
  have hp1 : pPrime q ≤ 1 := pPrime_le_one hq1
  have hr : 0 ≤ 1 - pPrime q / E := by
    rw [sub_nonneg, div_le_one hE0]
    exact hp1.trans hE1
  have hz0 := expC_pos hq hd0
  have hz1 := expC_le_one hq hd0 hd1
  -- the last gates
  have hend : ∀ Y : SLab n, (edgeMean q w)^[S] (powParts q b) Y ≤
      Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q := fun Y =>
    (iterate_powParts_le hn hq h hb0.le S Y).trans
      (powParts_le_exp hn hq (mul_nonneg hb0.le (pow_nonneg hr S)) (mul_pow_rate_le hp0 hp1 hE1 hb0 hz0 hS) Y)
  -- the first gates
  have h1 : (edgeMean q w)^[T₁] ((edgeMean q w)^[S] (powParts q b)) X ≤
      (edgeMean q w)^[T₁] (fun Y => Real.exp (expC q d * ((Y.parts : ℝ) - 1)) * Y.h q) X :=
    (edgeMean_monotone hq h.nonneg).iterate T₁ hend X
  have h2 := edgeMean_iterate_exp_le hn hq hd0 hd1 h T₁ X
  -- the exponent
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hC0 : 0 < sizeC q d := zero_lt_one.trans_le (one_le_sizeC hq hd0)
  have hM : 0 < 2 * sizeC q d * n := mul_pos (mul_pos two_pos hC0) hn0
  have hi := inv_pow_rate_le (rateC_pos hq hd1) (rateC_le_one hq hd0 hd1) hE0 (div_pos hM hε0) hT
  rw [inv_div, le_div_iff₀ hM] at hi
  have ha : 0 ≤ 1 + rateC q d / E := (add_pos one_pos (div_pos (rateC_pos hq hd1) hE0)).le
  have hi0 : 0 ≤ ((1 + rateC q d / E) ^ T₁)⁻¹ := inv_nonneg.2 (pow_nonneg ha T₁)
  have h3 : sizeC q d * expC q d * n * ((1 + rateC q d / E) ^ T₁)⁻¹ ≤ ε / 2 := by
    have h4 := mul_le_mul_of_nonneg_right hz1 (mul_nonneg (mul_nonneg hC0.le hn0.le) hi0)
    linarith only [h4, hi]
  have h5 : Real.exp (ε / 2) ≤ 1 + ε := by
    have h6 := Real.abs_exp_sub_one_le (x := ε / 2) (by rw [abs_of_pos (half_pos hε0)]; linarith only [hε1])
    rw [abs_of_pos (half_pos hε0)] at h6
    linarith only [(abs_le.1 h6).2]
  have h7 := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 h3).trans h5) (X.h_nonneg hq1)
  rw [Function.iterate_add_apply]
  exact h1.trans (h2.trans h7)

/-! ## The leading term -/

/-- The two counts of `iterate_powParts_le_one_add` together are at most `(1 + δ) E Λ / g`, if `E` and `Λ` are large.
`l` stands for `log (2 sizeC)`, `k` for `log (b / expC) / p₀`. -/
private theorem count_arith {δ g θ E Λ l k : ℝ} (hδ : 0 < δ) (hg : 0 < g) (hθ : 0 < θ) (hθg : θ * (2 + δ) = 2 * g)
    (hE1 : 1 ≤ E) (hl : 0 ≤ l) (hΛ : 0 ≤ Λ) (h1 : 4 * g / (δ * θ) ≤ E) (h2 : 4 * g * (2 * (l / θ) + k + 1) / δ ≤ Λ) :
    (E + 1) / θ * (l + Λ) + (E * k + 1) ≤ (1 + δ) * (E * Λ / g) := by
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have h4g : 0 < 4 * g := mul_pos four_pos hg
  -- `1 / θ` and `1 / g`
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / θ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / g := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by
    rw [hi]
    exact (one_div_pos.2 hθ).le
  have hir : i = (1 + δ / 2) * r := by
    rw [hi, hr, mul_one_div, div_eq_div_iff hθ.ne' hg.ne']
    linarith only [hθg]
  have a1 : i ≤ δ * E * (r / 4) := by
    have e : δ * E * (r / 4) = δ * E / (4 * g) := by
      rw [hr]
      ring
    rw [e, hi, div_le_div_iff₀ hθ h4g]
    rw [div_le_iff₀ (mul_pos hδ hθ)] at h1
    linarith only [h1]
  have a2 : 2 * (l * i) + k + 1 ≤ δ * Λ * (r / 4) := by
    have e1 : δ * Λ * (r / 4) = δ * Λ / (4 * g) := by
      rw [hr]
      ring
    have e2 : l * i = l / θ := by rw [hi, mul_one_div]
    rw [e1, e2, le_div_iff₀ h4g]
    rw [div_le_iff₀ hδ] at h2
    linarith only [h2]
  have b1 := mul_le_mul_of_nonneg_right a1 hΛ
  have b2 := mul_le_mul_of_nonneg_left a2 hE0
  have b3 : (E + 1) * (l * i) ≤ 2 * E * (l * i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hE1]) (mul_nonneg hl hi0)
  have b4 : E * Λ * i = E * Λ * ((1 + δ / 2) * r) := by rw [← hir]
  have e3 : (E + 1) / θ * (l + Λ) = (E + 1) * i * (l + Λ) := by rw [hi, mul_one_div]
  have e4 : E * Λ / g = E * Λ * r := by rw [hr, mul_one_div]
  rw [e3, e4]
  linarith only [b1, b2, b3, b4, hE1]

/-- **The leading term.** Take `d = δ / (2 + δ)`, so `1 / rateC q d = (1 + δ/2) / (1 - eta q)`, the last
`S = ⌈E log (b/expC) / p₀⌉₊` gates and the first `T₁ = T - S` gates in `iterate_powParts_le_one_add`. The remaining part
`δ E Λ / (2 (1 - eta q))`, `Λ = log (n/ε)`, of the count pays for all terms of lower order, because `E ≥ n - 1`
(`IsEdgeLaw.sub_one_le`) and `Λ ≥ log n`. -/
theorem exists_iterate_powParts_le_one_add (hq : 2 ≤ q) {δ b : ℝ} (hδ : 0 < δ) (hb : 1 ≤ b) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (w : Edge n → ℝ) (E : ℝ), IsEdgeLaw w E → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, (1 + δ) * (E * Real.log (n / ε) / (1 - eta q)) ≤ T →
        ∀ X : SLab n, (edgeMean q w)^[T] (powParts q b) X ≤ (1 + ε) * X.h q := by
  have hg : 0 < 1 - eta q := sub_pos.2 (eta_bounds hq).2
  have h2δ : 0 < 2 + δ := by linarith only [hδ]
  obtain ⟨d, hd⟩ : ∃ d, d = δ / (2 + δ) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact div_pos hδ h2δ
  have hd1 : d < 1 := by
    rw [hd, div_lt_one h2δ]
    linarith only
  have hθ : 0 < rateC q d := rateC_pos hq hd1
  have hθg : rateC q d * (2 + δ) = 2 * (1 - eta q) := by
    have h1 : d * (2 + δ) = δ := by
      rw [hd]
      exact div_mul_cancel₀ _ h2δ.ne'
    unfold rateC
    linear_combination -(1 - eta q) * h1
  have hz0 := expC_pos hq hd0
  have hz1 := expC_le_one hq hd0 hd1
  have hC1 := one_le_sizeC hq hd0
  have h2C : 0 < 2 * sizeC q d := by linarith only [hC1]
  have hl : 0 ≤ Real.log (2 * sizeC q d) := Real.log_nonneg (by linarith only [hC1])
  have hlb : 0 ≤ Real.log (b / expC q d) := Real.log_nonneg ((one_le_div hz0).2 (hz1.trans hb))
  have hp0 : 0 < pPrime q := pow_pos (div_pos (by linarith only [hq]) (by linarith only [hq])) 2
  -- the conditions on the number of sites
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * (1 - eta q) / (δ * rateC q d) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (1 - eta q) *
      (2 * (Real.log (2 * sizeC q d) / rateC q d) + Real.log (b / expC q d) / pPrime q + 1) / δ := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max 2 (max (A + 1) (Real.exp K)))
  refine ⟨n₀, fun n hn w E h ε hε0 hε1 T hT X => ?_⟩
  have hnR : max 2 (max (A + 1) (Real.exp K)) ≤ (n : ℝ) := hn₀.trans (Nat.cast_le.2 hn)
  have hn2R : (2 : ℝ) ≤ n := (le_max_left _ _).trans hnR
  have hnA : A + 1 ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hnR
  have hnK : Real.exp K ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hnR
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R
  have hn0 : (0 : ℝ) < n := by linarith only [hn2R]
  have hE1 : 1 ≤ E := h.one_le hn2
  have hE0 : 0 < E := zero_lt_one.trans_le hE1
  have hEA : A ≤ E := by linarith only [h.sub_one_le, hnA]
  have hnε : 0 < (n : ℝ) / ε := div_pos hn0 hε0
  have hΛK : K ≤ Real.log (n / ε) := by
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos K) hnK
      _ ≤ Real.log (n / ε) := Real.log_le_log hn0 (le_div_self hn0.le hε0 hε1)
  have hΛ0 : 0 ≤ Real.log (n / ε) := by
    refine Real.log_nonneg ((one_le_div hε0).2 ?_)
    linarith only [hε1, hn2R]
  rw [hA] at hEA
  rw [hK] at hΛK
  have key := count_arith hδ hg hθ hθg hE1 hl hΛ0 hEA hΛK
  -- the last gates
  have hS0 : 0 ≤ E / pPrime q * Real.log (b / expC q d) := mul_nonneg (div_pos hE0 hp0).le hlb
  obtain ⟨S, hS1, hS2⟩ : ∃ S : ℕ, E / pPrime q * Real.log (b / expC q d) ≤ S ∧
      (S : ℝ) ≤ E / pPrime q * Real.log (b / expC q d) + 1 :=
    ⟨⌈E / pPrime q * Real.log (b / expC q d)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hS0).le⟩
  have e1 : E * (Real.log (b / expC q d) / pPrime q) = E / pPrime q * Real.log (b / expC q d) := by ring
  have e2 : Real.log (2 * sizeC q d * n / ε) = Real.log (2 * sizeC q d) + Real.log (n / ε) := by
    rw [mul_div_assoc, Real.log_mul h2C.ne' hnε.ne']
  rw [e1, ← e2] at key
  have hsum : (E + 1) / rateC q d * Real.log (2 * sizeC q d * n / ε) + S ≤ T := by
    linarith only [key, hS2, hT]
  have hfirst : 0 ≤ (E + 1) / rateC q d * Real.log (2 * sizeC q d * n / ε) := by
    rw [e2]
    exact mul_nonneg (div_pos (by linarith only [hE0]) hθ).le (add_nonneg hl hΛ0)
  have hST : S ≤ T := by
    have h3 : (S : ℝ) ≤ T := by linarith only [hsum, hfirst]
    exact_mod_cast h3
  obtain ⟨T₁, hT₁⟩ := Nat.exists_eq_add_of_le hST
  have hTc : (T : ℝ) = S + T₁ := by
    rw [hT₁]
    exact Nat.cast_add S T₁
  have hT1 : (E + 1) / rateC q d * Real.log (2 * sizeC q d * n / ε) ≤ T₁ := by linarith only [hsum, hTc]
  rw [hT₁, Nat.add_comm S T₁]
  exact iterate_powParts_le_one_add hn2 hq hd0 hd1 h hb hε0 hε1 hT1 hS1 X

end StrongDesign.SlowestGraphWeak

end
