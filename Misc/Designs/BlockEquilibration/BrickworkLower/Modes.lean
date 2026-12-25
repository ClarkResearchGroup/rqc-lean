import Misc.Designs.BlockEquilibration.BrickworkLowerStatement
import Misc.Designs.BlockEquilibration.BrickworkLower.Layer
import Misc.Designs.BlockEquilibration.BrickworkLower.Rayleigh

/-!
# The single-wall modes of brickwork

`n = 2 (M+1)` sites, `A` and `B` the kernels of the two brickwork layers, `X_k = pX n k`.

* `evenW q`: the weight of `π` on the even-parity sector; `evenW_pX`: its moments
  `⟨X_a, X_b⟩ = (q^{-(b-a)} + q^{-(n-(b-a))}) / 2`.
* `wallMode n M q θ = ∑_{k=1}^{M} sin(kθ) X_{2k} + (w/2) (1 + X_n)`, `w = wallShift q θ`. If `cos((M+1)θ) = -1`:
  `wallMode_A : A u = u`, `wallMode_AB : A B u = 2 β² (1 + cos θ) u`.
* `wallMode_norm`: the norm of `u`. The function `g_k = ⟨X_{2k}, u⟩` vanishes at both ends (`u` is orthogonal to
  constants), and `(1 + r²) g_k - r (g_{k-1} + g_{k+1})` is a multiple of `sin(kθ)`, `r = q^{-2}`; so
  `⟨u, u⟩ = ∑ sin(kθ) g_k` follows by summation by parts.
* `wallMode_wallState`: the value of `u` at the label `- + ⋯ + -`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## The weight of the even sector -/

/-- `π(x)` on the even-parity sector, `0` on the other one. -/
def evenW (q : ℝ) (x : Config n) : ℝ := piWeight q x * ((1 + parity x) / 2)

theorem evenW_nonneg {q : ℝ} (hq : 1 < q) (x : Config n) : 0 ≤ evenW q x := by
  refine mul_nonneg (piWeight_pos hq x).le ?_
  rcases wc_parity_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num

theorem evenW_adj {q : ℝ} (hq : 1 < q) (par : ℕ) :
    WAdj (evenW q) (schedKernel q (brickLayer n par)) := by
  intro x y
  by_cases h : parity x = parity y
  · have h1 := wc_sched_detailed hq (brickLayer n par) x y
    rw [schedKernel_brickLayer_reverse hq] at h1
    unfold evenW
    rw [h]
    linear_combination ((1 + parity y) / 2) * h1
  · rw [sched_parity hq _ h, sched_parity hq _ (Ne.symm h)]; ring

theorem evenW_mul_pX_full (q : ℝ) (x : Config n) : evenW q x * pX n n x = evenW q x * pX n 0 x := by
  rw [pX_full, pX_zero, evenW]
  rcases wc_parity_eq_one_or_neg_one x with h | h
  · rw [h]
  · rw [h]; ring

private theorem card_preSet {k : ℕ} (hk : k ≤ n) : (preSet n k).card = k := by
  unfold preSet
  rw [Fin.card_filter_val_lt]
  exact min_eq_right hk

private theorem parity_mul_charF (U : Finset (Fin n)) (x : Config n) :
    parity x * charF U x = charF Uᶜ x := by
  have h1 : charF U x * charF Uᶜ x = parity x := Finset.prod_mul_prod_compl U fun i => spin (x i)
  have h2 : charF U x * charF U x = 1 := by
    unfold charF
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num [spin]
  rw [← h1]
  linear_combination charF Uᶜ x * h2

private theorem piInner_charF_card {q : ℝ} (hq : 1 < q) (T U : Finset (Fin n)) :
    piInner q (charF T) (charF U) = q⁻¹ ^ (univ.filter fun i => ¬ (i ∈ T ↔ i ∈ U)).card := by
  rw [wc_piInner_charF hq, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

theorem evenW_pX {q : ℝ} (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    wInner (evenW q) (pX n a) (pX n b) = (q⁻¹ ^ (b - a) + q⁻¹ ^ (n - (b - a))) / 2 := by
  have h1 : wInner (evenW q) (pX n a) (pX n b) =
      (piInner q (charF (preSet n a)) (charF (preSet n b)) +
        piInner q (charF (preSet n a)) (charF (preSet n b)ᶜ)) / 2 := by
    simp only [wInner, piInner, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← parity_mul_charF, evenW, pX, pX]
    ring
  have hsub : preSet n a ⊆ preSet n b := fun i hi => by
    rw [mem_preSet] at hi ⊢; omega
  have hcard : (preSet n b \ preSet n a).card = b - a := by
    rw [Finset.card_sdiff_of_subset hsub, card_preSet hb, card_preSet (hab.trans hb)]
  have e1 : (univ.filter fun i => ¬ (i ∈ preSet n a ↔ i ∈ preSet n b)) = preSet n b \ preSet n a := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_preSet]
    omega
  have e2 : (univ.filter fun i => ¬ (i ∈ preSet n a ↔ i ∈ (preSet n b)ᶜ)) =
      (preSet n b \ preSet n a)ᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_sdiff, mem_preSet]
    omega
  rw [h1, piInner_charF_card hq, piInner_charF_card hq, e1, e2, Finset.card_compl, hcard, Fintype.card_fin]

/-! ## Finite sums -/

/-- Summation by parts. -/
private theorem green (s y : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range M, s (i + 1) * (y i + y (i + 2)) =
      ∑ i ∈ range M, (s i + s (i + 2)) * y (i + 1) + (s 1 * y 0 - s 0 * y 1) -
        (s (M + 1) * y M - s M * y (M + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private theorem sin_rec (θ : ℝ) (i : ℕ) :
    Real.sin ((i : ℕ) * θ) + Real.sin ((i + 2 : ℕ) * θ) = 2 * Real.cos θ * Real.sin ((i + 1 : ℕ) * θ) := by
  have h1 : ((i : ℕ) : ℝ) * θ = (i + 1 : ℕ) * θ - θ := by push_cast; ring
  have h2 : ((i + 2 : ℕ) : ℝ) * θ = (i + 1 : ℕ) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]; ring

private theorem sin_end {M : ℕ} {θ : ℝ} (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) :
    Real.sin ((M + 1 : ℕ) * θ) = 0 := by
  have := Real.sin_sq_add_cos_sq ((M + 1 : ℕ) * θ)
  rw [hc] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)

private theorem sin_last {M : ℕ} {θ : ℝ} (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) :
    Real.sin ((M : ℕ) * θ) = Real.sin θ := by
  have h1 : ((M : ℕ) : ℝ) * θ = (M + 1 : ℕ) * θ - θ := by push_cast; ring
  rw [h1, Real.sin_sub, sin_end hc, hc]; ring

private theorem sum_sin_sq {M : ℕ} {θ : ℝ} (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) (hs : Real.sin θ ≠ 0) :
    ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) ^ 2 = (M + 1 : ℝ) / 2 := by
  have key : ∀ N : ℕ, 4 * Real.sin θ * ∑ i ∈ range N, Real.sin ((i + 1 : ℕ) * θ) ^ 2 =
      2 * N * Real.sin θ - (Real.sin ((N + 1 : ℕ) * θ + (N : ℕ) * θ) - Real.sin θ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : ((N + 1 : ℕ) : ℝ) * θ + (N : ℕ) * θ = 2 * ((N + 1 : ℕ) * θ) - θ := by push_cast; ring
      have h2 : ((N + 1 + 1 : ℕ) : ℝ) * θ + (N + 1 : ℕ) * θ = 2 * ((N + 1 : ℕ) * θ) + θ := by push_cast; ring
      rw [h1, h2, Real.sin_sub, Real.sin_add, Real.cos_two_mul', Real.cos_sq']
      push_cast
      ring
  have h := key M
  rw [Real.sin_add, sin_end hc, hc, sin_last hc] at h
  have h4 : 4 * Real.sin θ ≠ 0 := mul_ne_zero (by norm_num) hs
  refine mul_left_cancel₀ h4 ?_
  rw [h]; ring

private theorem sum_sin {M : ℕ} {t : ℝ} (hc : Real.cos ((M + 1 : ℕ) * (2 * t)) = -1) (hs : Real.sin t ≠ 0) :
    ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * (2 * t)) = Real.cos t / Real.sin t := by
  have key : ∀ N : ℕ, 2 * Real.sin t * ∑ i ∈ range N, Real.sin ((i + 1 : ℕ) * (2 * t)) =
      Real.cos t - Real.cos ((N + 1 : ℕ) * (2 * t) - t) := by
    intro N
    induction N with
    | zero => simp; ring_nf
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h2 : ((N + 1 + 1 : ℕ) : ℝ) * (2 * t) - t = (N + 1 : ℕ) * (2 * t) + t := by push_cast; ring
      rw [h2, Real.cos_sub, Real.cos_add]
      ring
  have h := key M
  rw [Real.cos_sub, sin_end hc, hc] at h
  rw [eq_div_iff hs]
  linarith

/-! ## The modes -/

/-- `w = -2q² sin θ / (q⁴ - 2q² cos θ + 1)`. -/
def wallShift (q θ : ℝ) : ℝ := -(2 * q ^ 2 * Real.sin θ) / (q ^ 4 - 2 * q ^ 2 * Real.cos θ + 1)

/-- The single-wall mode `∑_{k=1}^{M} sin(kθ) X_{2k} + (w/2) (X_0 + X_n)`. -/
def wallMode (n M : ℕ) (q θ : ℝ) : Config n → ℝ :=
  ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) • pX n (2 * (i + 1)) + (wallShift q θ / 2) • (pX n 0 + pX n n)

theorem wallDen_pos {q : ℝ} (hq : 1 < q) (θ : ℝ) : 0 < q ^ 4 - 2 * q ^ 2 * Real.cos θ + 1 := by
  have h1 := Real.cos_le_one θ
  have h2 : 0 < q ^ 2 := by positivity
  have h3 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.le, sq_pos_of_pos (sub_pos.2 h3)]

theorem wallMode_A {M : ℕ} {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    (schedKernel q (brickLayer n 0)).mulVec (wallMode n M q θ) = wallMode n M q θ := by
  unfold wallMode
  rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_add,
    layer_pX_fix hq (Or.inr (Or.inl rfl)), layer_pX_fix hq (Or.inr (Or.inr le_rfl))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, layer_pX_fix hq (Or.inl (by omega))]

private theorem AB_pX {M : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) {i : ℕ} (hi : i < M) :
    (schedKernel q (brickLayer n 0)).mulVec ((schedKernel q (brickLayer n 1)).mulVec (pX n (2 * (i + 1)))) =
      (beta q ^ 2) • (pX n (2 * i) + (2 : ℝ) • pX n (2 * (i + 1)) + pX n (2 * (i + 2))) := by
  rw [layer_pX_move hq (by omega) (by omega) (by omega), Matrix.mulVec_smul, Matrix.mulVec_add,
    layer_pX_move hq (by omega) (by omega) (by omega), layer_pX_move hq (by omega) (by omega) (by omega),
    show 2 * (i + 1) - 1 - 1 = 2 * i by omega, show 2 * (i + 1) - 1 + 1 = 2 * (i + 1) by omega,
    show 2 * (i + 1) + 1 - 1 = 2 * (i + 1) by omega, show 2 * (i + 1) + 1 + 1 = 2 * (i + 2) by omega]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The eigenvalue equation for two layers. -/
theorem wallMode_AB {M : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) {θ : ℝ}
    (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) :
    (schedKernel q (brickLayer n 0)).mulVec ((schedKernel q (brickLayer n 1)).mulVec (wallMode n M q θ)) =
      (beta q ^ 2 * (2 + 2 * Real.cos θ)) • wallMode n M q θ := by
  have hD := (wallDen_pos hq θ).ne'
  have hw : wallShift q θ / 2 + beta q ^ 2 * Real.sin θ =
      beta q ^ 2 * (2 + 2 * Real.cos θ) * (wallShift q θ / 2) := by
    have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
    have h1 : wallShift q θ * (q ^ 4 - 2 * q ^ 2 * Real.cos θ + 1) = -(2 * q ^ 2 * Real.sin θ) :=
      div_mul_cancel₀ _ hD
    have h2 : beta q ^ 2 * (q ^ 2 + 1) ^ 2 = q ^ 2 := by
      rw [← mul_pow, beta, div_mul_cancel₀ _ hq1]
    refine mul_left_cancel₀ (mul_ne_zero hD (pow_ne_zero 2 hq1)) ?_
    linear_combination ((q ^ 2 + 1) ^ 2 / 2 - beta q ^ 2 * (q ^ 2 + 1) ^ 2 * (1 + Real.cos θ)) * h1 +
      ((q ^ 4 - 2 * q ^ 2 * Real.cos θ + 1) * Real.sin θ +
        2 * (1 + Real.cos θ) * q ^ 2 * Real.sin θ) * h2
  have hL : (schedKernel q (brickLayer n 0)).mulVec
      ((schedKernel q (brickLayer n 1)).mulVec (wallMode n M q θ)) =
      ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) •
        ((beta q ^ 2) • (pX n (2 * i) + (2 : ℝ) • pX n (2 * (i + 1)) + pX n (2 * (i + 2)))) +
        (wallShift q θ / 2) • (pX n 0 + pX n n) := by
    have f0 : ∀ par, (schedKernel q (brickLayer n par)).mulVec (pX n 0) = pX n 0 :=
      fun par => layer_pX_fix hq (Or.inr (Or.inl rfl))
    have f1 : ∀ par, (schedKernel q (brickLayer n par)).mulVec (pX n n) = pX n n :=
      fun par => layer_pX_fix hq (Or.inr (Or.inr le_rfl))
    simp only [wallMode, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, f0, f1]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [AB_pX hq hn (Finset.mem_range.1 hi)]
  rw [hL]
  funext x
  have hg := green (fun i => Real.sin ((i : ℕ) * θ)) (fun i => pX n (2 * i) x) M
  simp only [sin_rec, sin_end hc, sin_last hc, Nat.cast_zero, zero_mul, Real.sin_zero, Nat.cast_one,
    one_mul, mul_zero, sub_zero, zero_sub, sub_neg_eq_add] at hg
  rw [← hn] at hg
  simp only [wallMode, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) *
      (beta q ^ 2 * (pX n (2 * i) x + 2 * pX n (2 * (i + 1)) x + pX n (2 * (i + 2)) x)) =
      beta q ^ 2 * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (pX n (2 * i) x + pX n (2 * (i + 2)) x) +
        2 * beta q ^ 2 * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * pX n (2 * (i + 1)) x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ range M, 2 * Real.cos θ * Real.sin ((i + 1 : ℕ) * θ) * pX n (2 * (i + 1)) x =
      2 * Real.cos θ * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * pX n (2 * (i + 1)) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2] at hg
  rw [e1, hg]
  linear_combination (pX n 0 x + pX n n x) * hw

/-! ## Orthogonality and norms -/

/-- `r^{|a-k|} + r^{m-|a-k|}`. -/
private def cycG (r : ℝ) (m a k : ℕ) : ℝ := r ^ ((k - a) + (a - k)) + r ^ (m - ((k - a) + (a - k)))

private theorem cycG_green (r : ℝ) {m a l : ℕ} (ha : a ≤ m) (hl : l + 2 ≤ m) :
    (1 + r ^ 2) * cycG r m a (l + 1) - r * (cycG r m a l + cycG r m a (l + 2)) =
      if a = l + 1 then (1 - r ^ 2) * (1 - r ^ m) else 0 := by
  unfold cycG
  rcases lt_trichotomy a (l + 1) with h | h | h
  · obtain ⟨d, rfl⟩ : ∃ d, l = a + d := ⟨l - a, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, m = a + d + 2 + e := ⟨m - (a + d + 2), by omega⟩
    rw [ite_eq_right (by omega), show a + d + 1 - a + (a - (a + d + 1)) = d + 1 by omega,
      show a + d - a + (a - (a + d)) = d by omega, show a + d + 2 - a + (a - (a + d + 2)) = d + 2 by omega,
      show a + d + 2 + e - (d + 1) = a + e + 1 by omega, show a + d + 2 + e - d = a + e + 2 by omega,
      show a + d + 2 + e - (d + 2) = a + e by omega]
    ring
  · subst h
    obtain ⟨e, rfl⟩ : ∃ e, m = l + 2 + e := ⟨m - (l + 2), by omega⟩
    rw [ite_eq_left rfl, show l + 1 - (l + 1) + (l + 1 - (l + 1)) = 0 by omega,
      show l - (l + 1) + (l + 1 - l) = 1 by omega, show l + 2 - (l + 1) + (l + 1 - (l + 2)) = 1 by omega,
      show l + 2 + e - 0 = l + e + 2 by omega, show l + 2 + e - 1 = l + e + 1 by omega,
      show l + 2 + e = l + e + 2 by omega]
    ring
  · obtain ⟨d, rfl⟩ : ∃ d, a = l + 2 + d := ⟨a - (l + 2), by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, m = l + 2 + d + e := ⟨m - (l + 2 + d), by omega⟩
    rw [ite_eq_right (by omega), show l + 1 - (l + 2 + d) + (l + 2 + d - (l + 1)) = d + 1 by omega,
      show l - (l + 2 + d) + (l + 2 + d - l) = d + 2 by omega,
      show l + 2 - (l + 2 + d) + (l + 2 + d - (l + 2)) = d by omega,
      show l + 2 + d + e - (d + 1) = l + e + 1 by omega, show l + 2 + d + e - (d + 2) = l + e by omega,
      show l + 2 + d + e - d = l + e + 2 by omega]
    ring

private theorem evenW_pX_even {q : ℝ} (hq : 1 < q) {m a k : ℕ} (hn : n = 2 * m) (ha : a ≤ m) (hk : k ≤ m) :
    wInner (evenW q) (pX n (2 * k)) (pX n (2 * a)) = cycG (q⁻¹ ^ 2) m a k / 2 := by
  unfold cycG
  rcases le_total a k with h | h
  · rw [wInner_comm, evenW_pX hq (by omega) (by omega), ← pow_mul, ← pow_mul]
    congr 3 <;> omega
  · rw [evenW_pX hq (by omega) (by omega), ← pow_mul, ← pow_mul]
    congr 3 <;> omega

theorem beta_sq_lt {q : ℝ} (hq : 1 < q) (θ : ℝ) : beta q ^ 2 * (2 + 2 * Real.cos θ) < 1 := by
  have h1 := Real.cos_le_one θ
  have hb0 : 0 < beta q := div_pos (by linarith) (by positivity)
  have hb : beta q < 1 / 2 := by
    unfold beta
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos (sub_pos.2 hq)]
  have hb2 : beta q ^ 2 < 1 / 4 := by nlinarith
  nlinarith [sq_nonneg (beta q)]

/-- `u` is an eigenfunction of the three-layer kernel `A B A`. -/
theorem wallMode_ABA {M : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) {θ : ℝ}
    (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) :
    (schedKernel q (brickLayer n 0) * schedKernel q (brickLayer n 1) *
      schedKernel q (brickLayer n 0)).mulVec (wallMode n M q θ) =
      (beta q ^ 2 * (2 + 2 * Real.cos θ)) • wallMode n M q θ := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, wallMode_A hq, wallMode_AB hq hn hc]

theorem one_ABA {q : ℝ} (hq : 1 < q) :
    (schedKernel q (brickLayer n 0) * schedKernel q (brickLayer n 1) *
      schedKernel q (brickLayer n 0)).mulVec (pX n 0) = (1 : ℝ) • pX n 0 := by
  have h : ∀ par, (schedKernel q (brickLayer n par)).mulVec (pX n 0) = pX n 0 :=
    fun par => layer_pX_fix hq (Or.inr (Or.inl rfl))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, h, h, one_smul]

theorem ABA_adj {q : ℝ} (hq : 1 < q) :
    WAdj (evenW (n := n) q) (schedKernel q (brickLayer n 0) * schedKernel q (brickLayer n 1) *
      schedKernel q (brickLayer n 0)) :=
  wAdj_sandwich (evenW_adj hq 0) (evenW_adj hq 1)

/-- `u` is orthogonal to the constants. -/
theorem wallMode_orth_one {M : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) {θ : ℝ}
    (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) : wInner (evenW q) (pX n 0) (wallMode n M q θ) = 0 :=
  wInner_eq_zero_of_eigen (ABA_adj hq) (one_ABA hq) (wallMode_ABA hq hn hc) (beta_sq_lt hq θ).ne'

/-- `⟨u, u⟩ = (M+1) (1 - r²) (1 - r^{M+1}) / (4 (1 + r² - 2 r cos θ))` with `r = q^{-2}`. -/
theorem wallMode_norm {M : ℕ} {q : ℝ} (hq : 1 < q) (hn : n = 2 * (M + 1)) {θ : ℝ}
    (hc : Real.cos ((M + 1 : ℕ) * θ) = -1) (hs : Real.sin θ ≠ 0) :
    (1 + (q⁻¹ ^ 2) ^ 2 - 2 * q⁻¹ ^ 2 * Real.cos θ) *
        wInner (evenW q) (wallMode n M q θ) (wallMode n M q θ) =
      (M + 1) * ((1 - (q⁻¹ ^ 2) ^ 2) * (1 - (q⁻¹ ^ 2) ^ (M + 1))) / 4 := by
  set r : ℝ := q⁻¹ ^ 2 with hr
  set u := wallMode n M q θ with hu
  set g : ℕ → ℝ := fun k => wInner (evenW q) (pX n (2 * k)) u with hg
  have hn0 : pX n 0 = pX n (2 * 0) := rfl
  have hg0 : g 0 = 0 := wallMode_orth_one hq hn hc
  have hgM : g (M + 1) = 0 := by
    rw [← hg0]
    simp only [hg, ← hn, wInner, evenW_mul_pX_full, mul_zero]
  -- pairing with `u`
  have hpair : ∀ f : Config n → ℝ, wInner (evenW q) f u =
      ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * wInner (evenW q) f (pX n (2 * (i + 1))) +
        wallShift q θ / 2 * (wInner (evenW q) f (pX n (2 * 0)) +
          wInner (evenW q) f (pX n (2 * (M + 1)))) := by
    intro f
    rw [hu, wallMode, wInner_add_right, wInner_sum_right, wInner_smul_right, wInner_add_right, ← hn]
    simp only [wInner_smul_right, mul_zero]
  have hnorm : wInner (evenW q) u u = ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * g (i + 1) := by
    rw [hpair u]
    have a0 : wInner (evenW q) u (pX n (2 * 0)) = 0 := by rw [wInner_comm]; exact hg0
    have a1 : wInner (evenW q) u (pX n (2 * (M + 1))) = 0 := by rw [wInner_comm]; exact hgM
    rw [a0, a1, add_zero, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [wInner_comm]
  have hLg : ∀ l < M, (1 + r ^ 2) * g (l + 1) - r * (g l + g (l + 2)) =
      (1 - r ^ 2) * (1 - r ^ (M + 1)) / 2 * Real.sin ((l + 1 : ℕ) * θ) := by
    intro l hl
    have hG : ∀ k ≤ M + 1, g k = ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (cycG r (M + 1) (i + 1) k / 2) +
        wallShift q θ / 2 * (cycG r (M + 1) 0 k / 2 + cycG r (M + 1) (M + 1) k / 2) := by
      intro k hk
      simp only [hg]
      rw [hpair, evenW_pX_even hq hn (Nat.zero_le _) hk, evenW_pX_even hq hn le_rfl hk]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [evenW_pX_even hq hn (by have := Finset.mem_range.1 hi; omega) hk]
    have c0 := cycG_green r (m := M + 1) (a := 0) (l := l) (by omega) (by omega)
    have cM := cycG_green r (m := M + 1) (a := M + 1) (l := l) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at c0 cM
    rw [hG (l + 1) (by omega), hG l (by omega), hG (l + 2) (by omega)]
    have hsum : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) *
        ((1 + r ^ 2) * cycG r (M + 1) (i + 1) (l + 1) -
          r * (cycG r (M + 1) (i + 1) l + cycG r (M + 1) (i + 1) (l + 2))) =
        Real.sin ((l + 1 : ℕ) * θ) * ((1 - r ^ 2) * (1 - r ^ (M + 1))) := by
      rw [Finset.sum_eq_single l]
      · rw [cycG_green r (by omega) (by omega), ite_eq_left rfl]
      · intro i hi hil
        have := Finset.mem_range.1 hi
        rw [cycG_green r (by omega) (by omega), ite_eq_right (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hl) h
    have hsplit : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) *
        ((1 + r ^ 2) * cycG r (M + 1) (i + 1) (l + 1) -
          r * (cycG r (M + 1) (i + 1) l + cycG r (M + 1) (i + 1) (l + 2))) =
        2 * ((1 + r ^ 2) * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (cycG r (M + 1) (i + 1) (l + 1) / 2) -
          r * (∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (cycG r (M + 1) (i + 1) l / 2) +
            ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (cycG r (M + 1) (i + 1) (l + 2) / 2))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at hsum
    linear_combination hsum / 2 + wallShift q θ / 4 * c0 + wallShift q θ / 4 * cM
  have hgr := green (fun i => Real.sin ((i : ℕ) * θ)) g M
  simp only [sin_rec, sin_end hc, Nat.cast_zero, zero_mul, Real.sin_zero, hg0, hgM, mul_zero, sub_zero,
    add_zero] at hgr
  have hsq := sum_sin_sq hc hs
  have e1 : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) *
      ((1 + r ^ 2) * g (i + 1) - r * (g i + g (i + 2))) =
      (1 + r ^ 2) * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * g (i + 1) -
        r * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * (g i + g (i + 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) *
      ((1 + r ^ 2) * g (i + 1) - r * (g i + g (i + 2))) =
      (1 - r ^ 2) * (1 - r ^ (M + 1)) / 2 * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hLg i (Finset.mem_range.1 hi)]; ring
  have e3 : ∑ i ∈ range M, 2 * Real.cos θ * Real.sin ((i + 1 : ℕ) * θ) * g (i + 1) =
      2 * Real.cos θ * ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * θ) * g (i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3] at hgr
  rw [e1, hgr, hsq] at e2
  rw [hnorm]
  linear_combination e2

/-! ## The label `- + ⋯ + -` -/

private theorem pX_wallState {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : pX n k (wallState n) = -1 := by
  have hn : 0 < n := by omega
  unfold pX charF
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [wallState, spin]
  · intro i hi hne
    rw [mem_preSet] at hi
    have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
    have h1 : i.val + 1 ≠ n := by omega
    simp [wallState, spin, h0, h1]
  · intro h; exact absurd (mem_preSet.2 (by simpa using Nat.pos_of_ne_zero (by omega : k ≠ 0))) h

theorem parity_wallState (hn : 2 ≤ n) : parity (wallState n) = 1 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  unfold parity
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hmid : ∏ i : Fin N, spin (wallState (N + 2) (Fin.castSucc i.succ)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have := i.isLt
    have h1 : ((Fin.castSucc i.succ : Fin (N + 2)) : ℕ) = i.val + 1 := by simp
    simp only [wallState, h1, spin]
    simp
    omega
  rw [hmid]
  simp [wallState, spin]

theorem wallMode_wallState {M : ℕ} {q : ℝ} (hn : n = 2 * (M + 1)) {t : ℝ}
    (hc : Real.cos ((M + 1 : ℕ) * (2 * t)) = -1) (hs : Real.sin t ≠ 0) :
    wallMode n M q (2 * t) (wallState n) = wallShift q (2 * t) - Real.cos t / Real.sin t := by
  have h1 : ∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * (2 * t)) * pX n (2 * (i + 1)) (wallState n) =
      -∑ i ∈ range M, Real.sin ((i + 1 : ℕ) * (2 * t)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [pX_wallState (by omega) (by omega)]; ring
  simp only [wallMode, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, sum_sin hc hs, pX_full, parity_wallState (by omega), pX_zero]
  ring

end BlockEquilibration
