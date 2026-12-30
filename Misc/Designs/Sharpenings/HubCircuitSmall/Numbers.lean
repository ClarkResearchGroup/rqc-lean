import Misc.Designs.Sharpenings.HubCircuit.AssemblyNumbers
import Misc.Designs.Sharpenings.HubCircuitSmall.Statement

/-!
# The hub circuit: the parameters for large `n`

For `n = 2^D` and `h = hubBits D` we have `D ≤ 2^h ≤ 2 D`: the hub has `2^(D - h)` sites and meets each cell of `2^(3h)` sites in
`2^(2h) ≥ D²` sites.

## Main results

* `hub_card`: the hub has between `n / (2 log₂ n)` and `n / log₂ n` sites.
* `exists_small_params`: for large `D` there is room for the cells, the error of the middle and the probability of an empty hub
  part are small, and the number of gates is the allowed one.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit.Assembly (logRate)

theorem le_two_pow_hubBits (D : ℕ) : D ≤ 2 ^ hubBits D := Nat.le_pow_clog one_lt_two D

theorem hubBits_eq_zero {D : ℕ} (hD : D < 2) : hubBits D = 0 := by
  unfold hubBits
  obtain h | h : D = 0 ∨ D = 1 := by omega
  · rw [h]
    first | exact Nat.clog_zero_right 2 | simp
  · rw [h]
    first | exact Nat.clog_one_right 2 | simp

theorem hubBits_eq_succ {D : ℕ} (hD : 2 ≤ D) : ∃ j : ℕ, hubBits D = j + 1 ∧ 2 ^ j < D := by
  have h0 : 0 < Nat.clog 2 D := Nat.clog_pos one_lt_two hD
  have h1 : 2 ^ (Nat.clog 2 D - 1) < D := Nat.pow_pred_clog_lt_self one_lt_two (by omega)
  refine ⟨Nat.clog 2 D - 1, ?_, h1⟩
  unfold hubBits
  omega

theorem two_pow_hubBits_le {D : ℕ} (hD : 1 ≤ D) : 2 ^ hubBits D ≤ 2 * D := by
  rcases Nat.lt_or_ge D 2 with h | h
  · rw [hubBits_eq_zero h, pow_zero]
    omega
  · obtain ⟨j, hj, hlt⟩ := hubBits_eq_succ h
    rw [hj, pow_succ]
    linarith only [hlt]

theorem hubBits_le (D : ℕ) : hubBits D ≤ D := by
  rcases Nat.lt_or_ge D 2 with h | h
  · rw [hubBits_eq_zero h]
    exact Nat.zero_le D
  · obtain ⟨j, hj, hlt⟩ := hubBits_eq_succ h
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    rw [hj]
    exact h1.trans hlt

/-- The number of bits of the hub for large `D`. -/
theorem exists_hubBits {J D : ℕ} (h : 2 ^ (J + 1) ≤ D) :
    ∃ j : ℕ, hubBits D = j + 1 ∧ J ≤ j ∧ 2 ^ j < D ∧ D ≤ 2 ^ (j + 1) := by
  have h0 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have h1 : 2 ^ J * 2 ≤ D := by
    rw [← pow_succ]
    exact h
  obtain ⟨j, hj, hlt⟩ := hubBits_eq_succ (D := D) (by linarith only [h0, h1])
  have h2 := le_two_pow_hubBits D
  rw [hj] at h2
  refine ⟨j, hj, ?_, hlt, h2⟩
  by_contra h3
  have h4 : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right two_pos (not_le.1 h3)
  linarith only [h0, h1, h2, h4]

/-- The size of the hub. -/
theorem hub_card {D : ℕ} (hD : 1 ≤ D) :
    (2 : ℝ) ^ D / (2 * D) ≤ (2 : ℝ) ^ (D - hubBits D) ∧ (2 : ℝ) ^ (D - hubBits D) ≤ (2 : ℝ) ^ D / D := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have e : (2 : ℝ) ^ (D - hubBits D) * 2 ^ hubBits D = 2 ^ D := by
    rw [← pow_add, Nat.sub_add_cancel (hubBits_le D)]
  have h0 : (0 : ℝ) ≤ 2 ^ (D - hubBits D) := pow_nonneg two_pos.le _
  have h1 : (D : ℝ) ≤ 2 ^ hubBits D := by exact_mod_cast le_two_pow_hubBits D
  have h2 : (2 : ℝ) ^ hubBits D ≤ 2 * D := by exact_mod_cast two_pow_hubBits_le hD
  constructor
  · rw [div_le_iff₀ (mul_pos two_pos hD0)]
    exact e.symm.le.trans (mul_le_mul_of_nonneg_left h2 h0)
  · rw [le_div_iff₀ hD0]
    exact (mul_le_mul_of_nonneg_left h1 h0).trans e.le

/-! ## The estimates -/

/-- The probability that the hub part of some cell is empty. -/
theorem empty_part_le {T m h D : ℕ} (hTD : T + m ≤ D) (hD : D ≤ 2 ^ h) (hD2 : 2 ≤ D) :
    (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ (2 * h) ≤ (1 / 2) ^ D := by
  have h1 : D + D ≤ 2 ^ (2 * h) := by
    calc D + D = 2 * D := (two_mul D).symm
      _ ≤ D * D := Nat.mul_le_mul_right D hD2
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hD hD
      _ = 2 ^ (2 * h) := by rw [two_mul, pow_add]
  have h5 : (2 : ℝ) ^ (T + m) ≤ 2 ^ D := pow_le_pow_right₀ one_le_two hTD
  have h6 : (1 / 2 : ℝ) ^ 2 ^ (2 * h) ≤ (1 / 2) ^ (D + D) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
  have h7 : (2 : ℝ) ^ D * (1 / 2) ^ D = 1 := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]
  calc (2 : ℝ) ^ (T + m) * (1 / 2) ^ 2 ^ (2 * h) ≤ 2 ^ D * (1 / 2) ^ (D + D) :=
        mul_le_mul h5 h6 (pow_nonneg (by norm_num) _) (pow_nonneg two_pos.le _)
    _ = 2 ^ D * (1 / 2) ^ D * (1 / 2) ^ D := by rw [pow_add, mul_assoc]
    _ = (1 / 2) ^ D := by rw [h7, one_mul]

/-- The square of the number of sites of a cell. -/
theorem cell_sq_le {j D : ℕ} (hD : 1 ≤ D) (hj : 2 ^ j < D) :
    ((2 ^ (3 * (j + 1)) : ℕ) : ℝ) ^ 2 ≤ 64 * (D : ℝ) ^ 8 := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 : (2 : ℝ) ^ j ≤ D := by exact_mod_cast hj.le
  have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 * D := by
    rw [pow_succ]
    linarith only [h1]
  have h3 : ((2 ^ (3 * (j + 1)) : ℕ) : ℝ) ^ 2 = ((2 : ℝ) ^ (j + 1)) ^ 6 := by
    have e : 3 * (j + 1) * 2 = (j + 1) * 6 := by ring
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, e]
  have h4 : (2 * (D : ℝ)) ^ 6 = 64 * (D : ℝ) ^ 6 := by ring
  have h5 : (D : ℝ) ^ 6 ≤ (D : ℝ) ^ 8 := pow_le_pow_right₀ hD1 (by norm_num)
  calc ((2 ^ (3 * (j + 1)) : ℕ) : ℝ) ^ 2 = ((2 : ℝ) ^ (j + 1)) ^ 6 := h3
    _ ≤ (2 * (D : ℝ)) ^ 6 := pow_le_pow_left₀ (pow_nonneg two_pos.le _) h2 6
    _ = 64 * (D : ℝ) ^ 6 := h4
    _ ≤ 64 * (D : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h5 (by norm_num)

theorem small_gates_ring (c h T D u v : ℕ) :
    (4 * (c * (3 * h) * (3 * h)) + T) * v + 4 * (c * D * u) = (36 * c * h ^ 2 + T) * v + 4 * c * (D * u) := by ring

theorem small_gates_nat {c T h D : ℕ} (hD : D ≤ 2 ^ h) (hh : h ≤ D) :
    (4 * (c * (3 * h) * (3 * h)) + T) * 2 ^ D + 4 * (c * D * 2 ^ (D - h)) ≤
      (36 * c * h ^ 2 + 4 * c + T) * 2 ^ D := by
  have e : D * 2 ^ (D - h) ≤ 2 ^ D := by
    have h1 : h + (D - h) = D := by omega
    calc D * 2 ^ (D - h) ≤ 2 ^ h * 2 ^ (D - h) := Nat.mul_le_mul_right _ hD
      _ = 2 ^ D := by rw [← pow_add, h1]
  rw [small_gates_ring c h T D (2 ^ (D - h)) (2 ^ D)]
  calc (36 * c * h ^ 2 + T) * 2 ^ D + 4 * c * (D * 2 ^ (D - h)) ≤
        (36 * c * h ^ 2 + T) * 2 ^ D + 4 * c * 2 ^ D := Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _
    _ = (36 * c * h ^ 2 + 4 * c + T) * 2 ^ D := by ring

theorem small_gates_aux {C x t w v : ℝ} (h1 : C ≤ C * x) (hx : 1 ≤ x) (ht : t ≤ w + 1) (h : (40 * C + 1) * x ≤ v) :
    36 * C * x + 4 * C + t ≤ w + v := by linarith only [h1, hx, ht, h]

/-- The number of gates against the allowed number; `n` is the number of sites and `x = h²`. -/
theorem small_gates_real {η d l L C x t n : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hx : 1 ≤ x)
    (ht : t ≤ (1 + η / 2) * (d * l) / (2 * L) + 1) (h : (40 * C + 1) * x ≤ η / 2 * l / (2 * L) * d) :
    (36 * C * x + 4 * C + t) * n ≤ 2 * ((1 + η) * (n * (d * l) / (4 * L))) := by
  have h2 : 36 * C * x + 4 * C + t ≤ (1 + η / 2) * (d * l) / (2 * L) + η / 2 * l / (2 * L) * d :=
    small_gates_aux (le_mul_of_one_le_right hC hx) hx ht h
  have h3 : 2 * ((1 + η) * (n * (d * l) / (4 * L))) =
      ((1 + η / 2) * (d * l) / (2 * L) + η / 2 * l / (2 * L) * d) * n := by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 hn

/-- The number of layers in the middle, with `log (2^D) = D log 2`. -/
theorem midLayers_eq (q : ℕ) (η : ℝ) (D : ℕ) :
    midLayers q η D = ⌈(1 + η / 2) * (D * Real.log 2) / (2 * logRate q)⌉₊ := by
  unfold midLayers HubCircuit.Assembly.logRate
  rw [Real.log_pow]

/-- **The parameters.** -/
theorem exists_small_params {q : ℕ} (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (c : ℕ) {Λ δ t : ℝ} (hΛ : 0 < Λ)
    (hδ : 0 < δ) (ht : 0 < t) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      1 ≤ midLayers q η D ∧ 1 ≤ hubBits D ∧ midLayers q η D + 3 * hubBits D ≤ D ∧
      (∀ (m N : ℕ) (Λ' : ℝ), midLayers q η D + m + 3 * hubBits D = D → N ≤ 2 ^ (3 * hubBits D) → 0 ≤ Λ' → Λ' ≤ Λ →
        (N : ℝ) * √((1 + Λ' * (2 * HubCircuit.Assembly.kap q η) ^ midLayers q η D) ^ 2 ^ m - 1) ≤ δ) ∧
      (∀ m : ℕ, midLayers q η D + m + 3 * hubBits D = D →
        (2 : ℝ) ^ (midLayers q η D + m) * (1 / 2) ^ 2 ^ (2 * hubBits D) ≤ t) ∧
      (((4 * (c * (3 * hubBits D) * (3 * hubBits D)) + midLayers q η D) * 2 ^ D +
          4 * (c * D * 2 ^ (D - hubBits D)) : ℕ) : ℝ) ≤
        2 * ((1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * logRate q))) := by
  have hl := HubCircuit.Assembly.log_two_pos'
  have hlL := HubCircuit.Assembly.log_two_le_logRate hq
  have hL := HubCircuit.Assembly.logRate_pos hq
  have hC0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hg0 := HubCircuit.Assembly.gain_pos η
  have hβ : 0 < η / 2 * Real.log 2 / (2 * logRate q) :=
    div_pos (mul_pos (by linarith only [hη]) hl) (mul_pos two_pos hL)
  obtain ⟨J₁, hJ₁⟩ := HubCircuit.Assembly.exists_sq_le (A := 16) (β := 1) (by norm_num) one_pos
  obtain ⟨J₂, hJ₂⟩ := HubCircuit.Assembly.exists_sq_le (A := 40 * (c : ℝ) + 1) (by linarith only [hC0]) hβ
  obtain ⟨D₁, hD₁⟩ := HubCircuit.Assembly.exists_decay (128 * Λ) hg0 (HubCircuit.Assembly.gain_lt_one hη)
    (lt_min (pow_pos hδ 2) one_pos)
  obtain ⟨D₂, hD₂⟩ := HubCircuit.Assembly.exists_half_pow_le ht
  refine ⟨max (2 ^ (max J₁ J₂ + 1)) (max D₁ D₂), fun D hD => ?_⟩
  obtain ⟨j, hj, hJj, hjD, hDj⟩ := exists_hubBits ((le_max_left _ _).trans hD)
  have h1 := hJ₁ j ((le_max_left _ _).trans hJj)
  have h2 := hJ₂ j ((le_max_right _ _).trans hJj)
  have h3 := hD₁ D (((le_max_left _ _).trans (le_max_right _ _)).trans hD)
  have h4 := hD₂ D (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
  have hjD' : (2 : ℝ) ^ j ≤ D := by exact_mod_cast hjD.le
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hD2 : 2 ≤ D := by linarith only [hj1, hjD]
  have hD1 : 1 ≤ D := by omega
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hD0' : (0 : ℝ) < D := one_pos.trans_le hD1'
  -- the number of layers in the middle
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 + η / 2) * (D * Real.log 2) / (2 * logRate q) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact div_pos (mul_pos (by linarith only [hη]) (mul_pos hD0' hl)) (mul_pos two_pos hL)
  have hw1 : w ≤ 3 / 4 * D := by
    rw [hw]
    exact HubCircuit.Assembly.layers_le hη1 hl hlL hD0'.le
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = midLayers q η D := ⟨_, rfl⟩
  have hTw : T = ⌈w⌉₊ := by rw [hT, midLayers_eq, hw]
  have hT1 : 1 ≤ T := by
    rw [hTw]
    exact Nat.ceil_pos.2 hw0
  have hT2 : w ≤ T := by
    rw [hTw]
    exact Nat.le_ceil w
  have hT3 : (T : ℝ) ≤ w + 1 := by
    rw [hTw]
    exact (Nat.ceil_lt_add_one hw0.le).le
  -- room for the cells
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx1 : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith only [hj0]
  have hroom : T + 3 * (j + 1) ≤ D := by
    have h5 : ((T + 3 * (j + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
      push_cast
      linarith only [h1, hjD', hw1, hT3, hx1, hj0]
    exact_mod_cast h5
  -- the error of the middle
  have hP := cell_sq_le hD1 hjD
  have hr0 : 0 ≤ Λ * HubCircuit.Assembly.gain η ^ D := mul_nonneg hΛ.le (pow_nonneg hg0.le D)
  have h7 : 128 * ((D : ℝ) ^ 8 * (Λ * HubCircuit.Assembly.gain η ^ D)) ≤ min (δ ^ 2) 1 := by
    have h8 : 128 * ((D : ℝ) ^ 8 * (Λ * HubCircuit.Assembly.gain η ^ D)) =
        128 * Λ * ((D : ℝ) ^ 8 * HubCircuit.Assembly.gain η ^ D) := by ring
    rw [h8]
    exact h3
  have hs : Λ * HubCircuit.Assembly.gain η ^ D ≤ 1 := by
    have h8 : Λ * HubCircuit.Assembly.gain η ^ D ≤ (D : ℝ) ^ 8 * (Λ * HubCircuit.Assembly.gain η ^ D) :=
      le_mul_of_one_le_left hr0 (one_le_pow₀ hD1')
    have h9 := h7.trans (min_le_right _ _)
    linarith only [h8, h9, hr0]
  have hb : ((2 ^ (3 * (j + 1)) : ℕ) : ℝ) ^ 2 * (2 * (Λ * HubCircuit.Assembly.gain η ^ D)) ≤ δ ^ 2 := by
    have h8 := mul_le_mul_of_nonneg_right hP (mul_nonneg two_pos.le hr0)
    have h9 := h7.trans (min_le_left _ _)
    have h10 : 64 * (D : ℝ) ^ 8 * (2 * (Λ * HubCircuit.Assembly.gain η ^ D)) =
        128 * ((D : ℝ) ^ 8 * (Λ * HubCircuit.Assembly.gain η ^ D)) := by ring
    exact h8.trans (h10.le.trans h9)
  rw [← hT, hj]
  refine ⟨hT1, Nat.le_add_left 1 j, hroom, fun m N Λ' hm hN h0 hΛ' => ?_, fun m hm => ?_, ?_⟩
  · have hTmD : T + m ≤ D := by omega
    exact HubCircuit.Assembly.mid_le h0 hΛ' (HubCircuit.Assembly.kap_pos q η).le hδ.le hN Nat.one_le_two_pow
      (HubCircuit.Assembly.two_pow_mul_kap_le hq hη hTmD (hw.symm.trans_le hT2)) hs hb
  · have hTmD : T + m ≤ D := by omega
    exact (empty_part_le hTmD hDj hD2).trans h4
  · have hT4 : (T : ℝ) ≤ (1 + η / 2) * (D * Real.log 2) / (2 * logRate q) + 1 := by
      rw [← hw]
      exact hT3
    have hjD1 : j + 1 ≤ D := by omega
    refine le_trans (b := (((36 * c * (j + 1) ^ 2 + 4 * c + T) * 2 ^ D : ℕ) : ℝ))
      (Nat.cast_le.2 (small_gates_nat hDj hjD1)) ?_
    rw [Real.log_pow]
    push_cast
    refine small_gates_real (pow_nonneg two_pos.le D) hC0 ?_ hT4 ?_
    · linarith only [hx1, hj0]
    · exact h2.trans (mul_le_mul_of_nonneg_left hjD' hβ.le)

end HubCircuitSmall

end StrongDesign

end
