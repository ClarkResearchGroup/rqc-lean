import Misc.Designs.Sharpenings.GridWeakThird.JumpWeight

/-!
# The choice of the parameters

Let `n = L ^ D` and `Λ₀ = 1 + log (n/ε)`. The jump has `2 D (P + 1)` layers with
`2 D P ≈ log n / (2 log ((q² + 1)/(2q)))`. The number `N` of the periods of the last phase and the number `v` of the periods of
a group of the first phase are of order `log Λ₀`, the number `h` of order `Λ₀`, and the radius `2 h w` of the boxes of order
`Λ₀²`.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open BlockEquilibration (eta zero_lt_eta)

/-- The parameters: `2 N` periods in the last phase, `P + 1` in the jump, `v` in each of the `4 ^ D` groups of the first
phase; cells of side `ℓ`, and `2 h` rings of width `w`. -/
structure Params where
  N : ℕ
  P : ℕ
  v : ℕ
  ℓ : ℕ
  h : ℕ
  w : ℕ

/-- The conditions of the proof. -/
structure Params.Good (p : Params) (q D L a : ℕ) (Λ ε : ℝ) : Prop where
  side : 2 ≤ L
  depth : 2 * p.N + (p.P + 1) + 4 ^ D * p.v ≤ a
  cell : (4 ^ D + 1) * (2 * D * p.v) + 2 ≤ p.ℓ
  rings : 1 ≤ p.h
  width_jump : 4 * (2 * D * (p.P + 1)) ≤ p.w
  width_cell : 2 * p.ℓ + 1 ≤ p.w
  room : 2 * (2 * p.h * p.w + 2 * (2 * D * (p.P + 1))) + 2 ≤ L
  rest_jump : restLoss D Λ p.N (2 * D * (p.P + 1)) *
    (2 * (((2 * p.h * p.w : ℕ) : ℝ) + 2 * (2 * D * (p.P + 1)) + 1) + 1) ^ D ≤ 1 / 2
  rest_cell : restLoss D Λ p.N (2 * D * (p.P + 1)) *
    (((2 * (2 * p.h * p.w + p.ℓ) + 1) ^ D : ℕ) * ((2 * (2 * p.h * p.w + p.ℓ) + 1) ^ D : ℕ)) ≤ 1
  cluster : 3 * (L : ℝ) ^ D * (((2 * (2 * p.h * p.w + p.ℓ) + 1) ^ D : ℕ) * eta q ^ p.v) ^ p.h ≤ ε / 8
  jump : ∑ x : Fin (L ^ D), siteLoss q D p.P (2 * p.h * p.w + 2 * (2 * D * (p.P + 1))) x ≤ ε / 8

/-! ## Bounds for the choice -/

private theorem exists_nat_near {a : ℝ} (ha : 0 ≤ a) : ∃ k : ℕ, a ≤ k ∧ (k : ℝ) ≤ a + 1 :=
  ⟨⌈a⌉₊, Nat.le_ceil a, (Nat.ceil_lt_add_one ha).le⟩

private theorem log_le_nat {a : ℝ} (ha : 0 < a) (k : ℕ) (h : a ≤ 2.7 ^ k) : Real.log a ≤ k := by
  rw [Real.log_le_iff_le_exp ha, ← mul_one (k : ℝ), Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k)

private theorem exp_neg_le {a b x : ℝ} (hx : 0 < x) (h : a ≤ Real.log x - b) : Real.exp a * Real.exp b ≤ x := by
  rw [← Real.exp_add, ← Real.exp_log hx, Real.exp_le_exp]
  linarith only [h]

/-- After enough periods `restLoss` is smaller than the square of the volume of a box of side `exp X`. -/
private theorem restLoss_mul_le {D N s : ℕ} {Λ g i X : ℝ} (hD : 1 ≤ D) (hΛ : 1 ≤ Λ) (hg : g = 1 / (1600 * Λ))
    (hi0 : 0 < i) (hi : i * g = 1) (hX : 2 * (s : ℝ) + 1 ≤ Real.exp X)
    (hN : 2 * i * (Real.log (2 * (1 + Λ)) + D * Real.log (1 + 16 * (D : ℝ) ^ 2 * i) + 3 * D * X) ≤ N) :
    restLoss D Λ N s * Real.exp X ^ (2 * D) ≤ 1 / 2 := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ≤ 1 := by
    rw [hg, div_le_one (by positivity)]
    linarith only [hΛ]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 16 * (D : ℝ) ^ 2 * i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.log (2 * (1 + Λ)) := ⟨_, rfl⟩
  rw [← hM, ← hm] at hN
  have hDi : 0 ≤ 16 * (D : ℝ) ^ 2 * i := by positivity
  have hM0 : 0 < M := by linarith only [hM, hDi]
  -- the number of periods against the exponents
  have hN' : m + D * Real.log M + 3 * D * X ≤ N * g / 2 := by
    have h := mul_le_mul_of_nonneg_right hN (by linarith only [hg0] : 0 ≤ g / 2)
    have e : 2 * i * (m + D * Real.log M + 3 * D * X) * (g / 2) = i * g * (m + D * Real.log M + 3 * D * X) := by ring
    rw [e, hi, one_mul] at h
    linarith only [h]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = N * g / 2 / D := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hDt : (D : ℝ) * t = N * g / 2 := by
    rw [ht]
    exact mul_div_cancel₀ _ hD0.ne'
  have h8 : 16 * (D : ℝ) ^ 2 * i * t = 8 * D * N := by
    have e1 : 16 * (D : ℝ) ^ 2 * i * t = 16 * D * i * (D * t) := by ring
    have e2 : 16 * (D : ℝ) * i * (N * g / 2) = 8 * D * N * (i * g) := by ring
    rw [e1, hDt, e2, hi, mul_one]
  have h3 : 8 * (D : ℝ) * N + 1 ≤ M * Real.exp t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hM0.le
    have h' : 8 * (D : ℝ) * N + 1 ≤ M * (t + 1) := by
      rw [hM]
      linarith only [h8, hDi, ht0]
    exact h'.trans h
  have h4 : 2 * (4 * (D : ℝ) * N + s) + 1 ≤ M * Real.exp t * Real.exp X := by
    have h := mul_le_mul h3 hX (by positivity) (by positivity)
    have h' : (0 : ℝ) ≤ 16 * D * N * s := by positivity
    linarith only [h, h']
  have hMe : M ^ D = Real.exp (D * Real.log M) := by rw [Real.exp_nat_mul, Real.exp_log hM0]
  have h5 : (2 * (4 * (D : ℝ) * N + s) + 1) ^ D ≤ Real.exp (D * Real.log M + N * g / 2 + D * X) := by
    refine (pow_le_pow_left₀ (by positivity) h4 D).trans_eq ?_
    rw [mul_pow, mul_pow, hMe, ← Real.exp_nat_mul, ← Real.exp_nat_mul, hDt, ← Real.exp_add, ← Real.exp_add]
  have h6 : (1 - g) ^ N ≤ Real.exp (-(N * g)) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [hg1]) (by linarith only [Real.add_one_le_exp (-g)]) N
  have h7 : 2 * (1 + Λ) = Real.exp m := by rw [hm, Real.exp_log (by positivity)]
  have h9 : Real.exp X ^ (2 * D) = Real.exp (2 * D * X) := by
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h10 := mul_le_mul h6 h5 (by positivity) (Real.exp_pos _).le
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 2 * (1 + Λ))
  have h12 := mul_le_mul_of_nonneg_right h11 (Real.exp_pos (2 * D * X)).le
  have h13 : 2 * (1 + Λ) * (Real.exp (-(N * g)) * Real.exp (D * Real.log M + N * g / 2 + D * X)) *
      Real.exp (2 * D * X) ≤ 1 := by
    rw [h7, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans_eq Real.exp_zero
    linarith only [hN']
  have h14 := h12.trans h13
  unfold restLoss
  rw [← hg, h9]
  generalize (1 - g) ^ N = a at h14 ⊢
  generalize (2 * (4 * (D : ℝ) * N + s) + 1) ^ D = b at h14 ⊢
  generalize Real.exp (2 * D * X) = c at h14 ⊢
  linarith only [h14]

/-- The boxes have radius of order `x ^ 2`. -/
private theorem size_le {D F x K W s v ℓ h w : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) (hx : 1 ≤ x)
    (hK : K = 88 * D + 44 * D * (F + 1) + 5) (hW : W = 22 * K + 100 * D + 10) (hs0 : 0 ≤ s) (hs : s ≤ 22 * D * x)
    (hv : v ≤ 11 * x) (hℓ : ℓ = (F + 1) * (2 * D * v) + 2) (hh : h ≤ 5 * x) (hw0 : 0 ≤ w) (hw : w = 4 * s + 2 * ℓ + 1) :
    2 * (2 * h * w + 2 * s) + 3 ≤ W * x ^ 2 ∧ 2 * (2 * h * w + ℓ) + 1 ≤ W * x ^ 2 := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hℓ1 : ℓ ≤ (22 * D * (F + 1) + 2) * x := by
    have h1 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (F + 1) * (2 * D))
    linarith only [hℓ, h1, hx]
  have hw1 : w ≤ K * x := by
    rw [hK]
    linarith only [hw, hs, hℓ1, hx]
  have hxx : x ≤ x ^ 2 := by nlinarith only [hx]
  have hhw : h * w ≤ 5 * x * (K * x) := mul_le_mul hh hw1 hw0 (by linarith only [hx])
  have h1 := mul_le_mul_of_nonneg_left hxx hD
  have h2 := mul_le_mul_of_nonneg_left hxx hK0
  have h3 : 0 ≤ K * x ^ 2 := by positivity
  have h4 : 0 ≤ D * x ^ 2 := by positivity
  rw [hW]
  constructor
  · linarith only [hhw, hs, h1, h3, h4, hx, hxx]
  · linarith only [hhw, hw, hw1, hs0, h2, h3, h4, hx, hxx]

/-- The number of periods. -/
private theorem depth_le {D F u e z j i c l X P N v C a : ℝ} (hD : 0 < D) (hF : 0 ≤ F) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hj : j ≤ 5) (hi : 0 ≤ i) (hc : 0 ≤ c) (hl : 0 ≤ l) (hX : X = l + 2 * z)
    (hP : P ≤ u * j / 4 + (e + 3 + D * X) * j / 2 + 1) (hN : N ≤ 2 * i * (c + 3 * D * X) + 1)
    (hv : v ≤ 5 * (D * X + 1) + 1)
    (hC : 5 * D + (23 * D + 8 * D * i * c + 12 * D * F) + (5 * D ^ 2 + 24 * D ^ 2 * i + 10 * D ^ 2 * F) * (l + 2) ≤ C)
    (h : D * u * j / 2 + C * (1 + e + z) ≤ 2 * D * a) : 2 * N + (P + 1) + F * v ≤ a := by
  obtain ⟨α, hα⟩ : ∃ α, α = 23 * D + 8 * D * i * c + 12 * D * F := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 5 * D ^ 2 + 24 * D ^ 2 * i + 10 * D ^ 2 * F := ⟨_, rfl⟩
  rw [← hα, ← hβ] at hC
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hX0 : 0 ≤ X := by linarith only [hX, hl, hz]
  have p1 : (e + 3 + D * X) * j ≤ (e + 3 + D * X) * 5 := mul_le_mul_of_nonneg_left hj (by positivity)
  have p2 := mul_le_mul_of_nonneg_left hv hF
  have p3 : 2 * N + (P + 1) + F * v ≤
      u * j / 4 + (4 * i * (c + 3 * D * X) + 4 + 5 / 2 * (e + 3 + D * X) + F * (5 * (D * X + 1) + 1)) := by
    linarith only [hP, hN, p1, p2]
  have p4 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ 2 * D)
  have p5 : 2 * D *
      (u * j / 4 + (4 * i * (c + 3 * D * X) + 4 + 5 / 2 * (e + 3 + D * X) + F * (5 * (D * X + 1) + 1))) =
      D * u * j / 2 + 5 * D * e + α + β * X := by
    rw [hα, hβ]
    ring
  rw [p5] at p4
  have p6 : 5 * D * e + α + β * X ≤ C * (1 + e + z) := by
    have q1 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + e + z)
    have a1 := mul_nonneg hD.le hz
    have a2 := mul_nonneg hα0 he
    have a3 := mul_nonneg hα0 hz
    have a4 := mul_nonneg (mul_nonneg hβ0 hl) he
    have a5 := mul_nonneg (mul_nonneg hβ0 hl) hz
    have a6 := mul_nonneg hβ0 he
    rw [hX]
    linarith only [q1, a1, a2, a3, a4, a5, a6, hβ0, hD]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * D)
  linarith only [p4, p6, h]

/-! ## The choice -/

/-- **The parameters exist.** `a` is the number of periods of one half of the circuit. -/
theorem exists_params (q D : ℕ) (Λ : ℝ) (hq : 2 ≤ q) (hD : 2 ≤ D) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L a : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → C * (1 + Real.log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
      Real.log ((L : ℝ) ^ D) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) +
          C * (1 + Real.log (1 / ε) + Real.log (1 + Real.log ((L : ℝ) ^ D / ε))) ≤ 2 * D * a →
        ∃ p : Params, p.Good q D L a Λ ε := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith only [hD2]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq2]
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hr0 : 0 < eta q := zero_lt_eta hq1
  have hr45 : eta q ≤ 4 / 5 := by
    unfold eta
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (0 : ℝ) ≤ q - 2 := by linarith only [hq2]
    have h2 : (0 : ℝ) ≤ 2 * q - 1 := by linarith only [hq2]
    linarith only [mul_nonneg h1 h2]
  -- the rate of the conflicts
  obtain ⟨R, hR⟩ : ∃ R, R = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have hRr : Real.log (eta q) = -R := by rw [hR, ← Real.log_inv, inv_div, eta]
  have hR5 : 1 / 5 ≤ R := by
    have h := Real.log_le_sub_one_of_pos hr0
    linarith only [h, hRr, hr45]
  have hR0 : 0 < R := by linarith only [hR5]
  have hrpow : ∀ k : ℕ, eta q ^ k = Real.exp (-(k * R)) := fun k => by
    rw [← mul_neg, ← hRr, Real.exp_nat_mul, Real.exp_log hr0]
  obtain ⟨j, hj⟩ : ∃ j, j = 1 / R := ⟨_, rfl⟩
  have hj5 : j ≤ 5 := by
    rw [hj, div_le_iff₀ hR0]
    linarith only [hR5]
  -- the rate of the partition process
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / (1600 * Λ) := ⟨_, rfl⟩
  have hi : 1600 * Λ * g = 1 := by
    rw [hg]
    exact mul_one_div_cancel (by positivity)
  obtain ⟨i, hi'⟩ : ∃ i : ℝ, i = 1600 * Λ := ⟨_, rfl⟩
  rw [← hi'] at hi
  have hi0 : 0 < i := by rw [hi']; positivity
  -- the constants
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (2 * (1 + Λ)) + D * Real.log (1 + 16 * (D : ℝ) ^ 2 * i) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log (2 * (1 + Λ)) := Real.log_nonneg (by linarith only [hΛ])
    have h2 : 0 ≤ 16 * (D : ℝ) ^ 2 * i := by positivity
    have h3 : 0 ≤ Real.log (1 + 16 * (D : ℝ) ^ 2 * i) := Real.log_nonneg (by linarith only [h2])
    rw [hc]
    exact add_nonneg h1 (mul_nonneg hD0.le h3)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 ^ D := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 88 * D + 44 * D * (F + 1) + 5 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 22 * K + 100 * D + 10 := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by linarith only [hW, hK0, hD0]
  have hW0 : 0 < W := by linarith only [hW1]
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log W := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ Real.log_nonneg hW1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 5 * D + (23 * D + 8 * D * i * c + 12 * D * F) +
    (5 * (D : ℝ) ^ 2 + 24 * (D : ℝ) ^ 2 * i + 10 * (D : ℝ) ^ 2 * F) * (l + 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨W + A, by linarith only [hW0, hA0], fun L a ε hε hε1 hL ha => ?_⟩
  -- `L` is positive, as the logarithm is not `-1`
  have hL0 : (0 : ℝ) < L := by
    rcases (Nat.cast_nonneg L : (0 : ℝ) ≤ L).eq_or_lt with h | h
    · rw [← h, zero_pow (by omega), zero_div, Real.log_zero, add_zero, one_pow, mul_one] at hL
      linarith only [hL, hW0, hA0]
    · exact h
  have hL1 : 1 ≤ L := Nat.succ_le_of_lt (Nat.cast_pos.1 hL0)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log L := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.log (1 / ε) := ⟨_, rfl⟩
  have he' : Real.log ε = -e := by rw [he, one_div, Real.log_inv, neg_neg]
  have he0 : 0 ≤ e := he ▸ Real.log_nonneg ((one_le_div hε).2 hε1)
  have hu0 : 0 ≤ u := hu ▸ Real.log_nonneg hL1'
  have hlogn : Real.log ((L : ℝ) ^ D / ε) = D * u + e := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_pow, he', hu, sub_neg_eq_add]
  rw [hlogn] at hL ha
  rw [Real.log_pow, ← hu, ← he, ← hR] at ha
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + (D * u + e) := ⟨_, rfl⟩
  rw [← hx] at hL ha
  have hDu : u ≤ D * u := by
    have h := mul_le_mul_of_nonneg_right hD2 hu0
    linarith only [h, hu0]
  have hx1 : 1 ≤ x := by linarith only [hx, hDu, hu0, he0]
  have hx0 : 0 < x := by linarith only [hx1]
  obtain ⟨z, hz⟩ : ∃ z, z = Real.log x := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hz ▸ Real.log_nonneg hx1
  rw [← hz] at ha
  -- the side of the boxes
  obtain ⟨B, hB⟩ : ∃ B, B = W * x ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBL : B ≤ L := by
    have h := mul_nonneg hA0 (sq_nonneg x)
    linarith only [hB, h, hL]
  obtain ⟨X, hX⟩ : ∃ X, X = Real.log B := ⟨_, rfl⟩
  have hBX : B = Real.exp X := by rw [hX, Real.exp_log hB0]
  have hXz : X = l + 2 * z := by
    rw [hX, hB, Real.log_mul hW0.ne' (pow_pos hx0 2).ne', Real.log_pow x 2, Nat.cast_ofNat, hz, hl]
  have hX0 : 0 ≤ X := by linarith only [hXz, hl0, hz0]
  have hXu : X ≤ u := by
    rw [hX, hu]
    exact Real.log_le_log hB0 hBL
  have hB1 : 1 ≤ B := by
    rw [hBX]
    linarith only [Real.add_one_le_exp X, hX0]
  have hBD : B ^ D = Real.exp (D * X) := by rw [hBX, Real.exp_nat_mul]
  have hBD1 : 1 ≤ B ^ D := one_le_pow₀ hB1
  have hBD0 : 0 < B ^ D := by linarith only [hBD1]
  have hDX0 : 0 ≤ D * X := mul_nonneg hD0.le hX0
  have hDXu : D * X ≤ D * u := mul_le_mul_of_nonneg_left hXu hD0.le
  -- the numbers
  obtain ⟨P, hP1, hP2⟩ := exists_nat_near (by positivity : 0 ≤ u / (4 * R) + (e + 3 + D * X) / (2 * R))
  obtain ⟨v, hv1, hv2⟩ := exists_nat_near (by positivity : 0 ≤ 5 * (D * X + 1))
  obtain ⟨h, hh1, hh2⟩ := exists_nat_near (by positivity : 0 ≤ 4 + (D * u + e))
  obtain ⟨N, hN1, hN2⟩ := exists_nat_near (by positivity : 0 ≤ 2 * i * (c + 3 * D * X))
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 2 * D * (P + 1) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = (4 ^ D + 1) * (2 * D * v) + 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 4 * s + 2 * ℓ + 1 := ⟨_, rfl⟩
  have hs' : (s : ℝ) = 2 * D * (P + 1) := by exact_mod_cast hs
  have hℓ' : (ℓ : ℝ) = (F + 1) * (2 * D * v) + 2 := by
    rw [hF]
    exact_mod_cast hℓ
  have hw' : (w : ℝ) = 4 * s + 2 * ℓ + 1 := by exact_mod_cast hw
  have ej1 : u / (4 * R) = u * j / 4 := by
    rw [hj]
    ring
  have ej2 : (e + 3 + D * X) / (2 * R) = (e + 3 + D * X) * j / 2 := by
    rw [hj]
    ring
  have hP2' : (P : ℝ) ≤ u * j / 4 + (e + 3 + D * X) * j / 2 + 1 := by
    rw [← ej1, ← ej2]
    exact hP2
  have hP3 : (P : ℝ) + 1 ≤ 11 * x := by
    have h1 := mul_le_mul_of_nonneg_left hj5 hu0
    have h2 := mul_le_mul_of_nonneg_left hj5 (by positivity : 0 ≤ e + 3 + D * X)
    linarith only [hP2', h1, h2, hDXu, hDu, hx, he0, hu0]
  have hsx : (s : ℝ) ≤ 22 * D * x := by
    have h1 := mul_le_mul_of_nonneg_left hP3 (by positivity : 0 ≤ 2 * (D : ℝ))
    linarith only [hs', h1]
  obtain ⟨S1, S2⟩ := size_le hD0.le hF0 hx1 hK hW (Nat.cast_nonneg s) hsx
    (by linarith only [hv2, hDXu, hx, he0, hx1] : (v : ℝ) ≤ 11 * x) hℓ'
    (by linarith only [hh2, hx, hx1] : (h : ℝ) ≤ 5 * x) (Nat.cast_nonneg w) hw'
  rw [← hB] at S1 S2
  have hhw0 : (0 : ℝ) ≤ h * w := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  -- the last phase
  have hrest : restLoss D Λ N (2 * D * (P + 1)) * B ^ (2 * D) ≤ 1 / 2 := by
    rw [← hs, hBX]
    refine restLoss_mul_le (by omega) hΛ hg hi0 hi ?_ ?_
    · rw [← hBX]
      linarith only [S1, hhw0, hs0]
    · rw [← hc]
      exact hN1
  have hrest0 : 0 ≤ restLoss D Λ N (2 * D * (P + 1)) := by
    have h1 : 0 ≤ 1 - 1 / (1600 * Λ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith only [hΛ]
    unfold restLoss
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h1 N)) (by positivity)
  have hJ : 2 * (((2 * h * w : ℕ) : ℝ) + 2 * (2 * D * (P + 1)) + 1) + 1 ≤ B := by
    push_cast
    linarith only [S1, hs']
  have hY : (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) : ℝ) ≤ B ^ D := by
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ D
    push_cast
    linarith only [S2]
  -- the conditions
  have f2 : 2 * N + (P + 1) + 4 ^ D * v ≤ a := by
    have ea : D * u / (2 * R) = D * u * j / 2 := by
      rw [hj]
      ring
    rw [ea] at ha
    have h1 := depth_le (F := F) (C := W + A) (a := (a : ℝ)) hD0 hF0 he0 hz0 hj5 hi0.le hc0 hl0 hXz hP2' hN2 hv2
      (by linarith only [hA, hW0]) ha
    rw [hF] at h1
    exact_mod_cast h1
  have f7 : 2 * (2 * h * w + 2 * (2 * D * (P + 1))) + 2 ≤ L := by
    have h1 : ((2 * (2 * h * w + 2 * s) + 2 : ℕ) : ℝ) ≤ L := by
      push_cast
      linarith only [S1, hBL]
    have h2 := Nat.cast_le.1 h1
    rwa [hs] at h2
  have f1 : 2 ≤ L := (Nat.le_add_left 2 _).trans f7
  have f4 : 1 ≤ h := by
    have h1 : (1 : ℝ) ≤ h := by linarith only [hh1, hx, hx1]
    exact_mod_cast h1
  have f5 : 4 * (2 * D * (P + 1)) ≤ w := by
    rw [← hs]
    omega
  have f6 : 2 * ℓ + 1 ≤ w := by omega
  have f8 : restLoss D Λ N (2 * D * (P + 1)) *
      (2 * (((2 * h * w : ℕ) : ℝ) + 2 * (2 * D * (P + 1)) + 1) + 1) ^ D ≤ 1 / 2 := by
    have h1 := (pow_le_pow_left₀ (by positivity) hJ D).trans (pow_le_pow_right₀ hB1 (by omega : D ≤ 2 * D))
    exact (mul_le_mul_of_nonneg_left h1 hrest0).trans hrest
  have f9 : restLoss D Λ N (2 * D * (P + 1)) *
      (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) * ((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ)) ≤ 1 := by
    have h1 := mul_le_mul hY hY (Nat.cast_nonneg _) hBD0.le
    have e1 : B ^ D * B ^ D = B ^ (2 * D) := by rw [two_mul, pow_add]
    rw [e1] at h1
    have h2 := (mul_le_mul_of_nonneg_left h1 hrest0).trans hrest
    exact h2.trans (by norm_num)
  have f10 : 3 * (L : ℝ) ^ D * (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) * eta q ^ v) ^ h ≤ ε / 8 := by
    have h1 : (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) : ℝ) * eta q ^ v ≤ Real.exp (-1) := by
      refine (mul_le_mul_of_nonneg_right hY (pow_nonneg hr0.le v)).trans ?_
      rw [hBD, hrpow, ← Real.exp_add, Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left hR5 (Nat.cast_nonneg v : (0 : ℝ) ≤ v)
      linarith only [h2, hv1]
    have h2 : ((((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) : ℝ) * eta q ^ v) ^ h ≤ Real.exp (h * (-1)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le v)) h1 h
    have h3 : (L : ℝ) ^ D = Real.exp (D * u) := by rw [hu, Real.exp_nat_mul, Real.exp_log hL0]
    have h24 : Real.log 24 ≤ 4 := by exact_mod_cast log_le_nat (a := 24) (by norm_num) 4 (by norm_num)
    have h4 : Real.exp (h * (-1)) * Real.exp (D * u) ≤ ε / 24 := by
      refine exp_neg_le (by positivity) ?_
      rw [Real.log_div hε.ne' (by norm_num), he']
      linarith only [hh1, h24]
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * (L : ℝ) ^ D)
    refine h5.trans ?_
    rw [h3]
    linarith only [h4]
  have f11 : ∑ y : Fin (L ^ D), siteLoss q D P (2 * h * w + 2 * (2 * D * (P + 1))) y ≤ ε / 8 := by
    have hδ : -e - 3 - D * X ≤ Real.log (ε / (8 * Real.exp (D * X))) := by
      have h1 : Real.log 8 ≤ 3 := by exact_mod_cast log_le_nat (a := 8) (by norm_num) 3 (by norm_num)
      rw [Real.log_div hε.ne' (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, he']
      linarith only [h1]
    have h3 : u + 2 * (e + 3 + D * X) ≤ 4 * P * R := by
      have h1 := mul_le_mul_of_nonneg_right hP1 (by positivity : 0 ≤ 4 * R)
      have e1 : j * R = 1 := by rw [hj, one_div_mul_cancel hR0.ne']
      have e2 : (u / (4 * R) + (e + 3 + D * X) / (2 * R)) * (4 * R) = (u + 2 * (e + 3 + D * X)) * (j * R) := by
        rw [ej1, ej2]
        ring
      rw [e2, e1, mul_one] at h1
      linarith only [h1]
    have hsum := StrongDesign.GridWeak.sum_sites_le (L := L) (D := D) (δ := ε / (8 * B ^ D)) (B := B)
      (ρ := 2 * h * w + 2 * (2 * D * (P + 1))) (P := P) (r := eta q) (by positivity)
      (by
        rw [div_le_one (by positivity)]
        linarith only [hBD1, hε1]) hL1 hr0.le
      (by
        rw [hBD, hrpow, mul_comm]
        conv_lhs => rw [← Real.exp_log hL0, ← hu]
        refine exp_neg_le (by positivity) ?_
        push_cast
        linarith only [hδ, h3, he0, hDX0])
      (by
        rw [hBD, hrpow, ← mul_one (Real.exp _), ← Real.exp_zero]
        refine exp_neg_le (by positivity) ?_
        push_cast
        have h1 := mul_le_mul_of_nonneg_right hD2 (by positivity : 0 ≤ (P : ℝ) * R)
        linarith only [hδ, h3, hu0, h1])
      (by
        push_cast
        linarith only [S1, hs'])
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hBD0.ne'] at hsum
    simp only [siteLoss]
    exact hsum
  exact ⟨⟨N, P, v, ℓ, h, w⟩, ⟨f1, f2, hℓ.ge, f4, f5, f6, f7, f8, f9, f10, f11⟩⟩

end StrongKDesign.GridK

end
