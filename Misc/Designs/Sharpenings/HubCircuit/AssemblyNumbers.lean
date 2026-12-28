import Misc.Designs.Sharpenings.HubCircuit.Defs

/-!
# A strong 2-design with few gates: the choice of the parameters

Proof plan: `Misc/Designs/Sharpenings/HubCircuit/BLUEPRINT.md`, Section 6 (AS6–AS9).

For `D` with `2^j ≤ D < 2^(j+1)` the cells have `2^(2ℓ)` sites, `ℓ = 2 (j + 1)`, the hub meets each cell in `2^ℓ > D²` sites,
and the middle has `T = ⌈(1 + η/2) D log 2 / (2 log ((q² + 1)/2))⌉` layers.

## Main results

* `rho_lt_kap`, `kap_le_half`: the decay rate `kap q η` is admissible in `MidTheorem`.
* `exists_params`: for large `D`, the parameters with the bounds on the error of the middle, on the probability that the hub
  is empty in some cell, and on the number of gates.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Assembly

/-! ## The rate -/

/-- `log ((q² + 1)/2)`. -/
def logRate (q : ℕ) : ℝ := Real.log (((q : ℝ) ^ 2 + 1) / 2)

/-- The decay rate per layer of the middle part, slightly larger than `((q² + 1)/2)^(-2)`. -/
def kap (q : ℕ) (η : ℝ) : ℝ := Real.exp (-(2 * logRate q / (1 + η / 4)))

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem log_two_le_logRate {q : ℕ} (hq : 2 ≤ q) : Real.log 2 ≤ logRate q := by
  unfold logRate
  exact Real.log_le_log two_pos (by nlinarith only [two_le_cast hq])

theorem logRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < logRate q := log_two_pos'.trans_le (log_two_le_logRate hq)

theorem kap_pos (q : ℕ) (η : ℝ) : 0 < kap q η := Real.exp_pos _

theorem two_mul_inv_eq (q : ℕ) : 2 * (1 / ((q : ℝ) ^ 2 + 1)) = Real.exp (-logRate q) := by
  have h : 0 < ((q : ℝ) ^ 2 + 1) / 2 := by positivity
  unfold logRate
  rw [Real.exp_neg, Real.exp_log h, inv_div, mul_one_div]

theorem rho_lt_kap {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : x = 1 / ((q : ℝ) ^ 2 + 1)) :
    (2 * x) ^ 2 < kap q η := by
  have hL := logRate_pos hq
  have hE : 0 < 1 + η / 4 := by linarith only [hη]
  have h1 : 2 * logRate q / (1 + η / 4) < 2 * logRate q := by
    rw [div_lt_iff₀ hE]
    have h2 := mul_pos hL hη
    linarith only [h2]
  have h3 : Real.exp (-logRate q) ^ 2 = Real.exp (2 * -logRate q) := by
    rw [two_mul, Real.exp_add, sq]
  rw [hx, two_mul_inv_eq, h3]
  unfold kap
  exact Real.exp_lt_exp.2 (by linarith only [h1])

theorem kap_le_half {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : kap q η ≤ 1 / 2 := by
  have hl := log_two_pos'
  have hlL := log_two_le_logRate hq
  have hE : 0 < 1 + η / 4 := by linarith only [hη]
  have h1 : Real.log 2 ≤ 2 * logRate q / (1 + η / 4) := by
    rw [le_div_iff₀ hE]
    have h2 := mul_le_mul_of_nonneg_left hη1 hl.le
    linarith only [h2, hl, hlL]
  have h3 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [← h3]
  unfold kap
  exact Real.exp_le_exp.2 (neg_le_neg h1)

/-- The arithmetic of the exponents. -/
theorem rate_aux {d l L η t c g : ℝ} (hη : 0 < η) (hc : c * (1 + η / 4) = l * (η / 4))
    (hg : g * (1 + η / 4) = 2 * L) (h : (1 + η / 2) * (d * l) ≤ t * (2 * L)) : d * l + t * -g ≤ d * -c := by
  have h1 : (d * l + d * c) * (1 + η / 4) ≤ t * g * (1 + η / 4) := by
    have e1 : (d * l + d * c) * (1 + η / 4) = (1 + η / 2) * (d * l) := by linear_combination d * hc
    have e2 : t * g * (1 + η / 4) = t * (2 * L) := by linear_combination t * hg
    rw [e1, e2]
    exact h
  have h2 := le_of_mul_le_mul_right h1 (by linarith only [hη])
  linarith only [h2]

/-- The factor per layer that is left after the union over the lines. -/
def gain (η : ℝ) : ℝ := Real.exp (-(Real.log 2 * (η / 4) / (1 + η / 4)))

theorem gain_pos (η : ℝ) : 0 < gain η := Real.exp_pos _

theorem gain_lt_one {η : ℝ} (hη : 0 < η) : gain η < 1 := by
  have hl := log_two_pos'
  have h : 0 < Real.log 2 * (η / 4) / (1 + η / 4) :=
    div_pos (mul_pos hl (by linarith only [hη])) (by linarith only [hη])
  exact Real.exp_lt_one (neg_lt_zero.2 h)

theorem two_pow_mul_kap_le {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) {T m D : ℕ} (hTD : T + m ≤ D)
    (hT : (1 + η / 2) * (D * Real.log 2) / (2 * logRate q) ≤ T) : (2 : ℝ) ^ (T + m) * kap q η ^ T ≤ gain η ^ D := by
  have hL := logRate_pos hq
  have hE : 0 < 1 + η / 4 := by linarith only [hη]
  have h1 : (2 : ℝ) ^ (T + m) ≤ 2 ^ D := pow_le_pow_right₀ one_le_two hTD
  have h2 : (2 : ℝ) ^ D = Real.exp (D * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have h3 : kap q η ^ T = Real.exp (T * -(2 * logRate q / (1 + η / 4))) := by
    unfold kap
    rw [← Real.exp_nat_mul]
  have h4 : gain η ^ D = Real.exp (D * -(Real.log 2 * (η / 4) / (1 + η / 4))) := by
    unfold gain
    rw [← Real.exp_nat_mul]
  have h5 : (1 + η / 2) * (D * Real.log 2) ≤ T * (2 * logRate q) :=
    (div_le_iff₀ (mul_pos two_pos hL)).1 hT
  have h6 := rate_aux (d := (D : ℝ)) (l := Real.log 2) (L := logRate q) (t := (T : ℝ)) hη
    (div_mul_cancel₀ (Real.log 2 * (η / 4)) hE.ne') (div_mul_cancel₀ (2 * logRate q) hE.ne') h5
  calc (2 : ℝ) ^ (T + m) * kap q η ^ T ≤ 2 ^ D * kap q η ^ T :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (kap_pos q η).le T)
    _ = Real.exp (D * Real.log 2 + T * -(2 * logRate q / (1 + η / 4))) := by rw [h2, h3, ← Real.exp_add]
    _ ≤ Real.exp (D * -(Real.log 2 * (η / 4) / (1 + η / 4))) := Real.exp_le_exp.2 h6
    _ = gain η ^ D := h4.symm

/-! ## The error of the middle -/

theorem one_add_pow_sub_one_le {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (h : (k : ℝ) * x ≤ 1) :
    (1 + x) ^ k - 1 ≤ 2 * ((k : ℝ) * x) := by
  have h0 : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
  have h1 : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [Real.add_one_le_exp x]) k
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (k : ℝ) * x) (by rwa [abs_of_nonneg h0]))).2
  have h3 : ((k : ℝ) * x) ^ 2 ≤ (k : ℝ) * x := by
    have h4 := mul_le_mul_of_nonneg_left h h0
    rw [mul_one] at h4
    rw [sq]
    exact h4
  linarith only [h1, h2, h3]

theorem mid_le {Λ Λ' κ r δ : ℝ} {N P T m D : ℕ} (hΛ' : 0 ≤ Λ') (hΛ : Λ' ≤ Λ) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (hN : N ≤ P) (hP : 1 ≤ P) (hr : (2 : ℝ) ^ (T + m) * κ ^ T ≤ r ^ D) (hs : Λ * r ^ D ≤ 1)
    (hb : (P : ℝ) ^ 2 * (2 * (Λ * r ^ D)) ≤ δ ^ 2) :
    (N : ℝ) * √((1 + Λ' * (2 * κ) ^ T) ^ 2 ^ m - 1) ≤ δ := by
  have h0 : 0 ≤ Λ' * (2 * κ) ^ T := mul_nonneg hΛ' (pow_nonneg (mul_nonneg two_pos.le hκ) T)
  have h1 : ((2 ^ m : ℕ) : ℝ) * (Λ' * (2 * κ) ^ T) ≤ Λ * r ^ D := by
    have e : ((2 ^ m : ℕ) : ℝ) * (Λ' * (2 * κ) ^ T) = Λ' * ((2 : ℝ) ^ (T + m) * κ ^ T) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_add]
      ring
    rw [e]
    exact mul_le_mul hΛ hr (mul_nonneg (pow_nonneg two_pos.le _) (pow_nonneg hκ T)) (hΛ'.trans hΛ)
  have h2 := one_add_pow_sub_one_le (k := 2 ^ m) h0 (h1.trans hs)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P from hP)
  have h3 : (1 + Λ' * (2 * κ) ^ T) ^ 2 ^ m - 1 ≤ 2 * (Λ * r ^ D) := by linarith only [h1, h2]
  have h4 : √((1 + Λ' * (2 * κ) ^ T) ^ 2 ^ m - 1) ≤ δ / P := by
    refine Real.sqrt_le_iff.2 ⟨div_nonneg hδ hP0.le, ?_⟩
    rw [div_pow, le_div_iff₀ (pow_pos hP0 2)]
    exact (mul_le_mul_of_nonneg_right h3 (pow_pos hP0 2).le).trans ((mul_comm _ _).le.trans hb)
  have hNP : (N : ℝ) ≤ P := by exact_mod_cast hN
  calc (N : ℝ) * √((1 + Λ' * (2 * κ) ^ T) ^ 2 ^ m - 1) ≤ P * (δ / P) :=
        mul_le_mul hNP h4 (Real.sqrt_nonneg _) hP0.le
    _ = δ / P * P := mul_comm _ _
    _ = δ := div_mul_cancel₀ δ hP0.ne'

/-! ## The number of gates -/

theorem gates_ring (C J u v s w b : ℕ) :
    8 * (u * (C * (2 * (2 * J)) * (2 * (2 * J) * v))) + 8 * (C * s * (s * w)) + b =
      128 * C * J ^ 2 * (u * v) + 8 * C * (s ^ 2 * w) + b := by ring

theorem gates_nat {C T m J D : ℕ} (hD : T + m + 2 * (2 * J) = D) (hJ : D < 2 ^ J) :
    8 * (2 ^ (T + m) * (C * (2 * (2 * J)) * (2 * (2 * J) * 2 ^ (2 * (2 * J))))) +
        8 * (C * (T + m + 2 * J) * ((T + m + 2 * J) * 2 ^ (T + m + 2 * J))) + T * 2 ^ D ≤
      (128 * C * J ^ 2 + 8 * C + T) * 2 ^ D := by
  have e1 : 2 ^ (T + m) * 2 ^ (2 * (2 * J)) = 2 ^ D := by rw [← pow_add, hD]
  have h1 : T + m + 2 * J ≤ 2 ^ J := (show T + m + 2 * J ≤ D by omega).trans hJ.le
  have e2 : (T + m + 2 * J) ^ 2 * 2 ^ (T + m + 2 * J) ≤ 2 ^ D := by
    have h2 : J * 2 + (T + m + 2 * J) = D := by omega
    calc (T + m + 2 * J) ^ 2 * 2 ^ (T + m + 2 * J) ≤ (2 ^ J) ^ 2 * 2 ^ (T + m + 2 * J) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ = 2 ^ D := by rw [← pow_mul, ← pow_add, h2]
  rw [gates_ring C J (2 ^ (T + m)) (2 ^ (2 * (2 * J))) (T + m + 2 * J) (2 ^ (T + m + 2 * J)) (T * 2 ^ D), e1]
  calc 128 * C * J ^ 2 * 2 ^ D + 8 * C * ((T + m + 2 * J) ^ 2 * 2 ^ (T + m + 2 * J)) + T * 2 ^ D ≤
        128 * C * J ^ 2 * 2 ^ D + 8 * C * 2 ^ D + T * 2 ^ D :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ e2) _) _
    _ = (128 * C * J ^ 2 + 8 * C + T) * 2 ^ D := by ring

theorem gates_aux {C x t w v : ℝ} (h1 : C ≤ C * x) (hx : 1 ≤ x) (ht : t ≤ w + 1) (h : (136 * C + 1) * x ≤ v) :
    128 * C * x + 8 * C + t ≤ w + v := by linarith only [h1, hx, ht, h]

/-- The number of gates against the allowed number; `n` is the number of sites and `x = J²`. -/
theorem gates_real {η d l L C x t n : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hx : 1 ≤ x)
    (ht : t ≤ (1 + η / 2) * (d * l) / (2 * L) + 1) (h : (136 * C + 1) * x ≤ η / 2 * l / (2 * L) * d) :
    (128 * C * x + 8 * C + t) * n ≤ 2 * ((1 + η) * (n * (d * l) / (4 * L))) := by
  have h2 : 128 * C * x + 8 * C + t ≤ (1 + η / 2) * (d * l) / (2 * L) + η / 2 * l / (2 * L) * d :=
    gates_aux (le_mul_of_one_le_right hC hx) hx ht h
  have h3 : 2 * ((1 + η) * (n * (d * l) / (4 * L))) =
      ((1 + η / 2) * (d * l) / (2 * L) + η / 2 * l / (2 * L) * d) * n := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 hn

/-! ## Inequalities for large `D` -/

theorem exists_sq_le {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → A * ((j : ℝ) + 1) ^ 2 ≤ β * 2 ^ j := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1 : ℝ) < 2)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 / 2 ^ n < β / (2 * A) :=
    h0.eventually_lt_const (div_pos hβ (mul_pos two_pos hA))
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 h1
  refine ⟨J, fun j hj => ?_⟩
  have h2 := hJ (j + 1) (hj.trans (Nat.le_succ j))
  have p1 : (0 : ℝ) < 2 ^ (j + 1) := pow_pos two_pos _
  have p2 : 0 < 2 * A := mul_pos two_pos hA
  rw [div_lt_div_iff₀ p1 p2, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) j] at h2
  linarith only [h2]

theorem exists_decay (B : ℝ) {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 < t) :
    ∃ D₁ : ℕ, ∀ D : ℕ, D₁ ≤ D → B * ((D : ℝ) ^ 8 * r ^ D) ≤ t := by
  have h0 : |r| < 1 := by rwa [abs_of_pos hr0]
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 h0).const_mul B
  rw [mul_zero] at h1
  exact Filter.eventually_atTop.1 (h1.eventually_le_const ht)

theorem exists_half_pow_le {t : ℝ} (ht : 0 < t) : ∃ D₁ : ℕ, ∀ D : ℕ, D₁ ≤ D → (1 / 2 : ℝ) ^ D ≤ t := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact Filter.eventually_atTop.1 (h1.eventually_le_const ht)

/-- The dyadic scale of a large number. -/
theorem exists_scale {J D : ℕ} (h : 2 ^ J ≤ D) : ∃ j : ℕ, J ≤ j ∧ 2 ^ j ≤ D ∧ D < 2 ^ (j + 1) := by
  have h0 : D ≠ 0 := by
    have h1 : 0 < 2 ^ J := pow_pos two_pos J
    omega
  have h2 : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self one_lt_two D
  refine ⟨Nat.log 2 D, ?_, Nat.pow_log_le_self 2 h0, h2⟩
  by_contra h3
  have h4 : 2 ^ (Nat.log 2 D + 1) ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (not_le.1 h3)
  exact absurd (h2.trans_le (h4.trans h)) (lt_irrefl D)

/-- The number of layers in the middle leaves room for the cells. -/
theorem layers_le {η l L d : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hl : 0 < l) (hlL : l ≤ L) (hd : 0 ≤ d) :
    (1 + η / 2) * (d * l) / (2 * L) ≤ 3 / 4 * d := by
  rw [div_le_iff₀ (mul_pos two_pos (hl.trans_le hlL))]
  have h1 := mul_le_mul_of_nonneg_left hlL hd
  have h2 := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hd hl.le)
  linarith only [h1, h2]

/-- The probability that the hub part of some cell is empty. -/
theorem tail_le {T m J D : ℕ} (hTD : T + m ≤ D) (hJ : D < 2 ^ J) :
    (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ (2 * J) ≤ (1 / 2) ^ D := by
  have h1 : D + D ≤ 2 ^ (2 * J) := by
    have h2 : (D + 1) ^ 2 ≤ (2 ^ J) ^ 2 := Nat.pow_le_pow_left hJ 2
    have h3 : 2 ^ (2 * J) = (2 ^ J) ^ 2 := by rw [← pow_mul, mul_comm]
    have h4 : (D + 1) ^ 2 = D * D + 1 + (D + D) := by ring
    rw [h3]
    exact (Nat.le_add_left (D + D) (D * D + 1)).trans (h4.symm.le.trans h2)
  have h5 : (2 : ℝ) ^ (T + m) ≤ 2 ^ D := pow_le_pow_right₀ one_le_two hTD
  have h6 : (1 / 2 : ℝ) ^ 2 ^ (2 * J) ≤ (1 / 2) ^ (D + D) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
  have h7 : (2 : ℝ) ^ D * (1 / 2) ^ D = 1 := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]
  calc (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ (2 * J) ≤ 2 ^ D * (1 / 2) ^ (D + D) :=
        mul_le_mul h5 h6 (pow_nonneg (by norm_num) _) (pow_nonneg two_pos.le _)
    _ = 2 ^ D * (1 / 2) ^ D * (1 / 2) ^ D := by rw [pow_add, mul_assoc]
    _ = (1 / 2) ^ D := by rw [h7, one_mul]

/-- **The parameters.** For large `D`: the number `T` of layers in the middle, `m` and `ℓ` with `T + m + 2 ℓ = D`, such that the
error of the middle is at most `δ`, the hub part of some cell is empty with probability at most `t`, and the number of gates
is the allowed one. -/
theorem exists_params {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (C : ℕ) {Λ δ t : ℝ} (hΛ : 0 < Λ)
    (hδ : 0 < δ) (ht : 0 < t) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∃ T m ℓ : ℕ, 1 ≤ T ∧ 1 ≤ ℓ ∧ T + m + 2 * ℓ = D ∧
      (∀ (N : ℕ) (Λ' : ℝ), N ≤ 2 ^ (2 * ℓ) → 0 ≤ Λ' → Λ' ≤ Λ →
        (N : ℝ) * √((1 + Λ' * (2 * kap q η) ^ T) ^ 2 ^ m - 1) ≤ δ) ∧
      (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ ℓ ≤ t ∧
      ((8 * (2 ^ (T + m) * (C * (2 * ℓ) * (2 * ℓ * 2 ^ (2 * ℓ)))) +
          8 * (C * (T + m + ℓ) * ((T + m + ℓ) * 2 ^ (T + m + ℓ))) + T * 2 ^ D : ℕ) : ℝ) ≤
        2 * ((1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q))) := by
  have hl := log_two_pos'
  have hlL := log_two_le_logRate hq
  have hL := logRate_pos hq
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hβ : 0 < η / 2 * Real.log 2 / (2 * logRate q) :=
    div_pos (mul_pos (by linarith only [hη]) hl) (mul_pos two_pos hL)
  obtain ⟨J₁, hJ₁⟩ := exists_sq_le (A := 20) (β := 1) (by norm_num) one_pos
  obtain ⟨J₂, hJ₂⟩ := exists_sq_le (A := 136 * (C : ℝ) + 1) (by linarith only [hC0]) hβ
  obtain ⟨D₁, hD₁⟩ := exists_decay (512 * Λ) (gain_pos η) (gain_lt_one hη) (lt_min (pow_pos hδ 2) one_pos)
  obtain ⟨D₂, hD₂⟩ := exists_half_pow_le ht
  refine ⟨max (2 ^ max J₁ J₂) (max D₁ D₂), fun D hD => ?_⟩
  obtain ⟨j, hj, hjD, hDj⟩ := exists_scale ((le_max_left _ _).trans hD)
  have h1 := hJ₁ j ((le_max_left _ _).trans hj)
  have h2 := hJ₂ j ((le_max_right _ _).trans hj)
  have h3 := hD₁ D (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have h4 := hD₂ D (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  have hjD' : (2 : ℝ) ^ j ≤ D := by exact_mod_cast hjD
  have hD1 : 1 ≤ D := (Nat.one_le_two_pow (n := j)).trans hjD
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0' : (0 : ℝ) < D := one_pos.trans_le hD1'
  -- the number of layers in the middle
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 + η / 2) * (D * Real.log 2) / (2 * logRate q) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact div_pos (mul_pos (by linarith only [hη]) (mul_pos hD0' hl)) (mul_pos two_pos hL)
  have hw1 : w ≤ 3 / 4 * D := by
    rw [hw]
    exact layers_le hη hη1 hl hlL hD0'.le
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈w⌉₊ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hT]
    exact Nat.ceil_pos.2 hw0
  have hT2 : w ≤ T := by
    rw [hT]
    exact Nat.le_ceil w
  have hT3 : (T : ℝ) ≤ w + 1 := by
    rw [hT]
    exact (Nat.ceil_lt_add_one hw0.le).le
  -- room for the cells
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx1 : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith only [hj0]
  have hroom : T + 2 * (2 * (j + 1)) ≤ D := by
    have h5 : ((T + 2 * (2 * (j + 1)) : ℕ) : ℝ) ≤ (D : ℝ) := by
      push_cast
      linarith only [h1, hjD', hw1, hT3, hx1, hj0]
    exact_mod_cast h5
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T + m + 2 * (2 * (j + 1)) = D := ⟨D - T - 2 * (2 * (j + 1)), by omega⟩
  have hTmD : T + m ≤ D := by omega
  -- the size of the cells
  have hP : ((2 ^ (2 * (2 * (j + 1))) : ℕ) : ℝ) ^ 2 ≤ 256 * (D : ℝ) ^ 8 := by
    have h5 : (2 : ℝ) ^ (j + 1) ≤ 2 * D := by
      rw [pow_succ]
      linarith only [hjD']
    have h6 : ((2 ^ (2 * (2 * (j + 1))) : ℕ) : ℝ) ^ 2 = ((2 : ℝ) ^ (j + 1)) ^ 8 := by
      have e : 2 * (2 * (j + 1)) * 2 = (j + 1) * 8 := by ring
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, e]
    rw [h6]
    refine (pow_le_pow_left₀ (pow_nonneg two_pos.le _) h5 8).trans_eq ?_
    rw [mul_pow]
    norm_num
  have hr0 : 0 ≤ Λ * gain η ^ D := mul_nonneg hΛ.le (pow_nonneg (gain_pos η).le D)
  have h7 : 512 * ((D : ℝ) ^ 8 * (Λ * gain η ^ D)) ≤ min (δ ^ 2) 1 := by
    have h8 : 512 * ((D : ℝ) ^ 8 * (Λ * gain η ^ D)) = 512 * Λ * ((D : ℝ) ^ 8 * gain η ^ D) := by ring
    rw [h8]
    exact h3
  have hs : Λ * gain η ^ D ≤ 1 := by
    have h8 : Λ * gain η ^ D ≤ (D : ℝ) ^ 8 * (Λ * gain η ^ D) := le_mul_of_one_le_left hr0 (one_le_pow₀ hD1')
    have h9 := h7.trans (min_le_right _ _)
    linarith only [h8, h9, hr0]
  have hb : ((2 ^ (2 * (2 * (j + 1))) : ℕ) : ℝ) ^ 2 * (2 * (Λ * gain η ^ D)) ≤ δ ^ 2 := by
    have h8 := mul_le_mul_of_nonneg_right hP (mul_nonneg two_pos.le hr0)
    have h9 := h7.trans (min_le_left _ _)
    have h10 : 256 * (D : ℝ) ^ 8 * (2 * (Λ * gain η ^ D)) = 512 * ((D : ℝ) ^ 8 * (Λ * gain η ^ D)) := by ring
    exact h8.trans (h10.le.trans h9)
  refine ⟨T, m, 2 * (j + 1), hT1, by omega, hm, fun N Λ' hN h0 hΛ' => ?_, (tail_le hTmD hDj).trans h4, ?_⟩
  · exact mid_le h0 hΛ' (kap_pos q η).le hδ.le hN Nat.one_le_two_pow
      (two_pow_mul_kap_le hq hη hTmD (hw.symm.trans_le hT2)) hs hb
  · have hT4 : (T : ℝ) ≤ (1 + η / 2) * (D * Real.log 2) / (2 * logRate q) + 1 := by
      rw [← hw]
      exact hT3
    refine le_trans (b := (((128 * C * (j + 1) ^ 2 + 8 * C + T) * 2 ^ D : ℕ) : ℝ))
      (Nat.cast_le.2 (gates_nat hm hDj)) ?_
    rw [Real.log_pow]
    push_cast
    refine gates_real (pow_nonneg two_pos.le D) hC0 ?_ hT4 ?_
    · linarith only [hx1, hj0]
    · exact h2.trans (mul_le_mul_of_nonneg_left hjD' hβ.le)

end Assembly

end HubCircuit

end StrongDesign

end
