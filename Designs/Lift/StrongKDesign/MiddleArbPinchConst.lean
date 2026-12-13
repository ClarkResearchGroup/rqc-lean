import StrongKDesign.MiddleArbPinchStatement
import StrongKDesign.MiddleArbRoute
import StrongKDesign.Witness.Const
import StrongKDesign.RandomEdge.Annealed.Const

/-!
# Constants of the middle theorem with pinched levels

Arithmetic facts about the constants of `StrongKDesign/MiddleArbPinchStatement.lean` (`lvlM`, `lvlS`, `lvlK`,
`lvlAc`, `lvlA`, `lvlN`, `arbNlvlP`, `NarbP`, `etaLvl`, `etaArbP`). No operators appear in this file.

## Main results

* `lvlM_eq_witM1 : lvlM = witM1` (by `rfl`), `two_le_lvlM`, `lvlM_spec_pairs : (32 π)^π ≤ q^(2 lvlM)` and
  `two_mul_pairs_le_pow_lvlM : 2 (p + p') ≤ q^lvlM` for a sector `(p, p') = (r + 1, r' + 1)` with `p + p' ≤ k`;
* `lvlK_nonneg`, `lvlAc_nonneg`, `lvlA_nonneg`, `lvlA_le_arbA0R`, `lvlA_cases`;
* `log_two_div_tmin_nonneg`, `log_two_div_tmin_le_arbLam : log (2 / tmin) ≤ Λ`;
* `le_lvlN`, `lvlN_mono`, `lvlN_le_arbNqG`; `arbNordR_eq_G` (by `rfl`), `arbNordR_le_NarbP`;
* **`NarbP_le_NarbR`**: `NarbP ≤ NarbR` for `q ≥ 2`, `k ≥ 1`, `n ≥ 2`, `0 < θ ≤ 1/2`, `Δ > 0`, and
  `NarbP_pathGap_le_NarbR` at `Δ = pathGap q k`;
* `le_sixteen_pow_lvlS : 8 / tmin² ≤ 16^lvlS`; `etaLvl_nonneg`, `etaLvl_pos`;
* **`lvl_weight_le`**: the budget of the cell weight, `16^{-s} + (2 π)^s etaLvl ≤ tmin²/4` with `s = lvlS`;
* `etaArbP_le_etaArb`, `etaArbP_le_etaLvl`, `etaArbP_eq_etaArb`, `etaArbP_pos`, `etaArbP_kTheta_pos`;
* `kEpsL_136_arbP : kEpsL 136 ε k (etaArbP n q k) = etaArbP n q k (kTheta 136 ε k)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ ε : ℝ}

/-! ## The cell size `lvlM` -/

theorem lvlM_eq_witM1 : lvlM q k = witM1 q k := rfl

theorem two_le_lvlM : 2 ≤ lvlM q k := le_max_left _ _

/-- `(32 π)^π ≤ q^(2 lvlM)` for the number `π = (r + 1)(r' + 1)` of pairs of a sector with `r + 1 + (r' + 1) ≤ k`. -/
theorem lvlM_spec_pairs (hq : 2 ≤ q) {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    (32 * ((r + 1) * (r' + 1))) ^ ((r + 1) * (r' + 1)) ≤ q ^ (2 * lvlM q k) :=
  witM1_spec_pairs hq h

/-- `2 (p + p') ≤ q^lvlM` for a sector with `p + p' ≤ k`. -/
theorem two_mul_pairs_le_pow_lvlM (hq : 2 ≤ q) {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    2 * (r + 1 + (r' + 1)) ≤ q ^ lvlM q k :=
  two_mul_pairs_le_pow_witM1 hq h

/-! ## The rates -/

theorem lvlK_nonneg (hΔ : 0 < Δ) : 0 ≤ lvlK q k Δ := by
  unfold lvlK
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have h1 : 0 ≤ 2 * Real.log 4 + 4 * ((lvlM q k * k : ℕ) : ℝ) * Real.log q :=
    add_nonneg (mul_nonneg (by norm_num) hl4) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlq)
  have h2 : 0 ≤ 4 / ((lvlM q k - 1 : ℕ) : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact add_nonneg (div_nonneg h1 hΔ.le) h2

theorem lvlAc_nonneg (hΔ : 0 < Δ) : 0 ≤ lvlAc q k g Δ := by
  unfold lvlAc
  exact mul_nonneg (mul_nonneg (by norm_num) (lvlK_nonneg hΔ)) arbPsweep_nonneg

theorem lvlA_cases : (lvlS k θ * lvlM q k ≤ n ∧ lvlA n q k g Δ θ = lvlAc q k g Δ) ∨
    lvlA n q k g Δ θ = arbA0R n q k g Δ θ := by
  unfold lvlA
  split_ifs with h
  · rcases le_total (lvlAc q k g Δ) (arbA0R n q k g Δ θ) with h' | h'
    · exact Or.inl ⟨h, min_eq_left h'⟩
    · exact Or.inr (min_eq_right h')
  · exact Or.inr rfl

theorem lvlA_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ lvlA n q k g Δ θ := by
  rcases lvlA_cases (n := n) (q := q) (k := k) (g := g) (Δ := Δ) (θ := θ) with ⟨_, h⟩ | h
  · rw [h]
    exact lvlAc_nonneg hΔ
  · rw [h]
    exact arbA0R_nonneg hq hΔ

theorem lvlA_le_arbA0R : lvlA n q k g Δ θ ≤ arbA0R n q k g Δ θ := by
  unfold lvlA
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-! ## Windows per level -/

theorem log_two_div_tmin_nonneg (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : 0 ≤ Real.log (2 / midTmin k θ) := by
  have ht := midTmin_pos (k := k) hθ
  have ht2 := midTmin_le_half (k := k) hθ hθ2
  apply Real.log_nonneg
  rw [le_div_iff₀ ht]
  linarith

theorem log_two_div_tmin_le_arbLam (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    Real.log (2 / midTmin k θ) ≤ arbLam n q k θ := by
  have ht := midTmin_pos (k := k) hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlq := half_le_log_q hq
  have hkn : (2 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith only [hk1, hn2]
  have h3 : (2 : ℝ) * (1 / 2) ≤ (k : ℝ) * (n : ℝ) * Real.log q :=
    mul_le_mul hkn hlq (by norm_num) (by positivity)
  have h2 : (2 : ℝ) ≤ 4 * (k : ℝ) * (n : ℝ) * Real.log q := by
    have e : 4 * (k : ℝ) * (n : ℝ) * Real.log q = 4 * ((k : ℝ) * (n : ℝ) * Real.log q) := by ring
    rw [e]
    linarith
  unfold arbLam
  exact Real.log_le_log (div_pos two_pos ht) (div_le_div_of_nonneg_right h2 ht.le)

theorem le_lvlN {a : ℝ} : (1 + a) * Real.log (2 / midTmin k θ) ≤ lvlN a k θ := Nat.le_ceil _

theorem lvlN_mono {a a' : ℝ} (h : a ≤ a') (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : lvlN a k θ ≤ lvlN a' k θ := by
  unfold lvlN
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) (log_two_div_tmin_nonneg hθ hθ2))

theorem lvlN_le_arbNqG {a : ℝ} (ha : 0 ≤ a) (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    lvlN a k θ ≤ arbNqG a n q k θ := by
  unfold lvlN arbNqG
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (log_two_div_tmin_le_arbLam hq hk hn hθ) (by linarith))

/-! ## The count `NarbP` -/

theorem arbNordR_eq_G : arbNordR n q k g Δ θ = arbNordG (arbA0R n q k g Δ θ) n q k θ := rfl

theorem arbNordR_le_NarbP : arbNordR n q k g Δ θ ≤ NarbP n q k g Δ θ := Nat.le_add_right _ _

/-- **The pinched count is smaller**: `NarbP ≤ NarbR`. -/
theorem NarbP_le_NarbR (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) :
    NarbP n q k g Δ θ ≤ NarbR n q k g Δ θ := by
  have h1 : lvlN (lvlA n q k g Δ θ) k θ ≤ lvlN (arbA0R n q k g Δ θ) k θ :=
    lvlN_mono lvlA_le_arbA0R hθ hθ2
  have h2 : lvlN (arbA0R n q k g Δ θ) k θ ≤ arbNqG (arbA0R n q k g Δ θ) n q k θ :=
    lvlN_le_arbNqG (arbA0R_nonneg hq hΔ) hq hk hn hθ
  have h3 : arbNlvlP n q k g Δ θ ≤ arbNqR n q k g Δ θ := h1.trans h2
  unfold NarbP NarbR
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _

theorem NarbP_pathGap_le_NarbR (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : 0 < pathGap q k) : NarbP n q k g (pathGap q k) θ ≤ NarbR n q k g (pathGap q k) θ :=
  NarbP_le_NarbR hq hk hn hθ hθ2 h

/-! ## The number of cells `lvlS` and the accuracy `etaLvl` -/

/-- `8 / tmin² ≤ 16^lvlS`: the defining property of `lvlS`. -/
theorem le_sixteen_pow_lvlS (hθ : 0 < θ) : 8 / midTmin k θ ^ 2 ≤ (16 : ℝ) ^ lvlS k θ := by
  have hX : 0 < 8 / midTmin k θ ^ 2 := div_pos (by norm_num) (pow_pos (midTmin_pos hθ) 2)
  calc 8 / midTmin k θ ^ 2 = (16 : ℝ) ^ Real.logb 16 (8 / midTmin k θ ^ 2) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hX).symm
    _ ≤ (16 : ℝ) ^ ((lvlS k θ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (16 : ℝ) ^ lvlS k θ := Real.rpow_natCast _ _

theorem etaLvl_nonneg : 0 ≤ etaLvl k θ := by
  unfold etaLvl
  positivity

/-- `1 ≤ ⌊k²/4⌋` for `k ≥ 2`. -/
theorem one_le_pairsMax (hk : 2 ≤ k) : 1 ≤ k ^ 2 / 4 := by
  have h4 : 2 * k ≤ k ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right k hk
  omega

theorem etaLvl_pos (hk : 2 ≤ k) (hθ : 0 < θ) : 0 < etaLvl k θ := by
  have hP : (1 : ℝ) ≤ ((k ^ 2 / 4 : ℕ) : ℝ) := Nat.one_le_cast.mpr (one_le_pairsMax hk)
  unfold etaLvl
  exact div_pos (pow_pos (midTmin_pos hθ) 2) (mul_pos (by norm_num) (pow_pos (by linarith) _))

/-- `(1/16)^lvlS ≤ tmin²/8`. -/
theorem sixteenth_pow_lvlS_le (hθ : 0 < θ) : (1 / 16 : ℝ) ^ lvlS k θ ≤ midTmin k θ ^ 2 / 8 := by
  have hX : 0 < 8 / midTmin k θ ^ 2 := div_pos (by norm_num) (pow_pos (midTmin_pos hθ) 2)
  have h := le_sixteen_pow_lvlS (k := k) hθ
  calc (1 / 16 : ℝ) ^ lvlS k θ = 1 / (16 : ℝ) ^ lvlS k θ := by rw [_root_.one_div_pow]
    _ ≤ 1 / (8 / midTmin k θ ^ 2) := one_div_le_one_div_of_le hX h
    _ = midTmin k θ ^ 2 / 8 := by rw [one_div_div]

/-- `(2P)^lvlS · etaLvl = tmin²/8` for `k ≥ 2`, `P = ⌊k²/4⌋`. -/
theorem pow_mul_etaLvl (hk : 2 ≤ k) :
    (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ * etaLvl k θ = midTmin k θ ^ 2 / 8 := by
  have hP : (1 : ℝ) ≤ ((k ^ 2 / 4 : ℕ) : ℝ) := Nat.one_le_cast.mpr (one_le_pairsMax hk)
  have hB : 0 < (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ := pow_pos (by linarith) _
  unfold etaLvl
  calc (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ *
        (midTmin k θ ^ 2 / (8 * (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ))
      = midTmin k θ ^ 2 / 8 *
        ((2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ / (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ) := by ring
    _ = midTmin k θ ^ 2 / 8 := by rw [div_self hB.ne', mul_one]

/-- **Budget of the cell weight**: `16^{-s} + (2 π)^s etaLvl ≤ tmin²/4` for `s = lvlS` and the number
`π = (r + 1)(r' + 1)` of pairs of a sector with `r + 1 + (r' + 1) ≤ k`. -/
theorem lvl_weight_le (hθ : 0 < θ) {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    (1 / 16 : ℝ) ^ lvlS k θ + (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ lvlS k θ * etaLvl k θ ≤
      midTmin k θ ^ 2 / 4 := by
  have hk : 2 ≤ k := by omega
  have h1 := sixteenth_pow_lvlS_le (k := k) hθ
  have hPs : (((r + 1) * (r' + 1) : ℕ) : ℝ) ≤ ((k ^ 2 / 4 : ℕ) : ℝ) := Nat.cast_le.mpr (pairs_le h)
  have hbase : (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ lvlS k θ ≤ (2 * ((k ^ 2 / 4 : ℕ) : ℝ)) ^ lvlS k θ :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ)) ^ lvlS k θ * etaLvl k θ ≤ midTmin k θ ^ 2 / 8 := by
    rw [← pow_mul_etaLvl (θ := θ) hk]
    exact mul_le_mul_of_nonneg_right hbase etaLvl_nonneg
  linarith

/-! ## The seed accuracy `etaArbP` -/

theorem etaArbP_le_etaArb : etaArbP n q k θ ≤ etaArb n q k θ := min_le_left _ _

theorem etaArbP_le_etaLvl : etaArbP n q k θ ≤ etaLvl k θ := min_le_right _ _

theorem etaArbP_eq_etaArb (h : etaArb n q k θ ≤ etaLvl k θ) : etaArbP n q k θ = etaArb n q k θ := min_eq_left h

theorem etaArbP_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) : 0 < etaArbP n q k θ :=
  lt_min (etaArb_pos hq (by omega) hn hθ) (etaLvl_pos hk hθ)

/-- `0 < etaArbP n q k θ` at the middle target `θ = kTheta 136 ε k`. -/
theorem etaArbP_kTheta_pos (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hε0 : 0 < ε) :
    0 < etaArbP n q k (kTheta 136 ε k) :=
  etaArbP_pos hq (by omega) hn (kTheta_pos (by norm_num) hε0 k)

/-- At `κ = 136` the accuracy of the strong 2-design blocks is `etaArbP θ`. -/
theorem kEpsL_136_arbP (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : 3 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    kEpsL 136 ε k (etaArbP n q k) = etaArbP n q k (kTheta 136 ε k) := by
  have h := kEpsL_136_arb hq hn hk hε0 hε1
  unfold kEpsL at h ⊢
  unfold etaArbP
  rw [← min_assoc, h]

end StrongKDesign

end
