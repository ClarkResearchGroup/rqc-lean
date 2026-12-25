import Designs.Model.GraphWindowStatement
import Designs.Strong.Additive.HigherMoments.Criteria.Constants
import Designs.Constants.AnyGraph
import Designs.KCopies.Step3RegionsToAll.Bisection
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement

/-!
# Constants of the single-log expander theorem

Arithmetic facts about the constants of `Misc/Designs/StrongKDesign/Graph/ExpanderSingleLogStatement.lean`. No
operators appear in this
file.

## Main results

* **`sleCellCond_bound`**: the cell condition `SleCellCond q k d (sleM0Bound k d)` holds for every `q ≥ 2`, `k`, `d`
  (proved in log form: with `E = clog₂(32 d² (P+1)) + 4P + k + 6`, `log₂` of the left side is at most
  `P (3E + 2) ≤ 3E² + 2E ≤ 2^{E+1}`); hence `sleM0_le_bound`, **`sleCellCond_sleM0`**, `two_le_sleM0`,
  `two_mul_le_pow_sleM0`, `two_mul_sector_le_pow_sleM0`, `pairs_cell_le_pow_sleM0`, `walk_cell_le_pow_sleM0`;
* the cell priors: `sleXb_nonneg`, `sleXb_le_eighth`, `sleXb_le : x̄ ≤ 1/(16 d_c)`, `sleXb_pair_le`,
  `sleXb_mul_sleTinv : x̄ / t = ω`; the contraction `sleKappa_nonneg`, `sleKappa_le_two_mul`, `sleKappa_le_one`,
  **`eight_dc_kappa_le_one : 8 d_c κ ≤ 1`**;
* signs of the constants: `ten_le_sleKJ`, `ten_le_sleK3`, `sleCT2_nonneg`, `one_le_sleA1`, `sleA2_nonneg`,
  `sleHc_pos`, `sleMc_nonneg`, `sleKcell_nonneg`, `sleKblk_nonneg`, `sleCpath_pos`, `sleBL_pos`, `sleBn_pos`,
  `four_le_sleM1_succ_mul_sleKblk`, `sixty_six_le_sleCM`, `sleCM_pos`;
* bridges: `sleCpath_eq : sleCpath = pfCpath`, `sleKJ_eq` (the constant of `Drel_gateCE_le_qjs`),
  `arbPsweep_eq_sleKJ : arbPsweep = 2 g² sleKJ`;
* the ordinary count: **`ordinary_le_sleNQ`** (the hypothesis of `secLe_ordinary_arb_logR` at `τ = tmin`),
  `one_le_sleNQ`;
* the bad event: `le_four_pow_sleSp`, **`bad_budget`**: `B_n (4^{-s'} + (2P d_c²)^{s'} η) ≤ tmin/4` for
  `η ≤ sleEtaM`; `sleEtaM_pos`, `sleEta_pos`, `sleEta_le_sleEtaM`, `sleEta_le_etaLvl`;
* the large-system condition: **`sleLarge_cells : n % m₀ ≤ n / m₀ ∧ 2 ≤ n`**;
* the two branches of `sleNmid`, `sleEtaMid` (`sleNmid_cases`, `sleEtaMid_cases` and the one-sided forms),
  `sleEtaMid_pos`; `kEpsTwo_min`, `kEpsTwo_min_mid` (by `rfl`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g d : ℕ} {h Δ θ : ℝ}

/-! ## The cell size `sleM0` -/

/-- `3E² + 2E ≤ 2^{E+1}` for `E ≥ 6`. -/
theorem three_sq_add_le_two_pow {E : ℕ} (hE : 6 ≤ E) : 3 * E ^ 2 + 2 * E ≤ 2 ^ (E + 1) := by
  induction E, hE using Nat.le_induction with
  | base => norm_num
  | succ E hE ih =>
    have e : (2 : ℕ) ^ (E + 1 + 1) = 2 * 2 ^ (E + 1) := by ring
    rw [e]
    nlinarith [ih]

/-- The cell condition at `m = 2^E` for every `E ≥ clog₂(32 d² (P+1)) + 4P + k + 6` (log form). -/
theorem sleCellCond_two_pow (hq : 2 ≤ q) {C E : ℕ} (hC : 32 * d ^ 2 * (sleP k + 1) ≤ 2 ^ C)
    (hE : C + 4 * sleP k + k + 6 ≤ E) : SleCellCond q k d (2 ^ E) := by
  have hCE : C ≤ E := by omega
  have hPE : sleP k ≤ E := by omega
  have hkE : k + 1 ≤ E := by omega
  have h6 : 6 ≤ E := by omega
  have hEm : E < 2 ^ E := Nat.lt_two_pow_self
  have h1E : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hqm : ∀ j : ℕ, 2 ^ j ≤ q ^ j := fun j => Nat.pow_le_pow_left hq j
  have hsucc : 2 ^ E + 1 ≤ 2 ^ (E + 1) := by rw [pow_succ]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    calc 2 * k ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hkE
      _ ≤ 2 ^ (2 ^ E) := Nat.pow_le_pow_right (by norm_num) hEm.le
      _ ≤ q ^ (2 ^ E) := hqm _
  · have hd : 32 * sleP k * d ≤ 2 ^ C := by
      refine le_trans ?_ hC
      calc 32 * sleP k * d = 32 * (d * sleP k) := by ring
        _ ≤ 32 * (d ^ 2 * (sleP k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_self_pow two_ne_zero d) (Nat.le_succ _))
        _ = 32 * d ^ 2 * (sleP k + 1) := by ring
    calc 32 * sleP k * (2 ^ E + 1) * d = (32 * sleP k * d) * (2 ^ E + 1) := by ring
      _ ≤ 2 ^ C * 2 ^ (E + 1) := Nat.mul_le_mul hd hsucc
      _ = 2 ^ (C + (E + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * 2 ^ E) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q ^ (2 * 2 ^ E) := hqm _
  · have h8 : 8 * d ^ 2 * sleP k ≤ 2 ^ C := by
      refine le_trans ?_ hC
      calc 8 * d ^ 2 * sleP k ≤ 8 * d ^ 2 * (sleP k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ 32 * d ^ 2 * (sleP k + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have hm1 : (2 ^ E + 1) ^ 2 ≤ 2 ^ (2 * E + 2) := by
      calc (2 ^ E + 1) ^ 2 ≤ (2 ^ (E + 1)) ^ 2 := Nat.pow_le_pow_left hsucc 2
        _ = 2 ^ (2 * E + 2) := by rw [← pow_mul]; ring_nf
    have hbase : 8 * ((2 ^ E + 1) * d) ^ 2 * sleP k ≤ 2 ^ (C + (2 * E + 2)) := by
      calc 8 * ((2 ^ E + 1) * d) ^ 2 * sleP k = (2 ^ E + 1) ^ 2 * (8 * d ^ 2 * sleP k) := by ring
        _ ≤ 2 ^ (2 * E + 2) * 2 ^ C := Nat.mul_le_mul hm1 h8
        _ = 2 ^ (C + (2 * E + 2)) := by rw [← pow_add, add_comm]
    have hexp : (C + (2 * E + 2)) * sleP k ≤ 2 * 2 ^ E := by
      calc (C + (2 * E + 2)) * sleP k ≤ (3 * E + 2) * E := Nat.mul_le_mul (by omega) hPE
        _ = 3 * E ^ 2 + 2 * E := by ring
        _ ≤ 2 ^ (E + 1) := three_sq_add_le_two_pow h6
        _ = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    calc (8 * ((2 ^ E + 1) * d) ^ 2 * sleP k) ^ sleP k ≤ (2 ^ (C + (2 * E + 2))) ^ sleP k :=
          Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((C + (2 * E + 2)) * sleP k) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * 2 ^ E) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ q ^ (2 * 2 ^ E) := hqm _

/-- **The explicit bound satisfies the cell condition**, for every `q ≥ 2`, `k`, `d`. -/
theorem sleCellCond_bound (hq : 2 ≤ q) (k d : ℕ) : SleCellCond q k d (sleM0Bound k d) :=
  sleCellCond_two_pow (E := Nat.clog 2 (32 * d ^ 2 * (sleP k + 1)) + 4 * sleP k + k + 6) hq
    (Nat.le_pow_clog (by norm_num) _) le_rfl

theorem sleM0_spec : SleCellCond q k d (sleM0 q k d) ∨ sleM0Bound k d ≤ sleM0 q k d := by
  classical
  unfold sleM0
  convert Nat.find_spec (p := fun m => SleCellCond q k d m ∨ sleM0Bound k d ≤ m)
    ⟨sleM0Bound k d, Or.inr le_rfl⟩

theorem sleM0_le_bound : sleM0 q k d ≤ sleM0Bound k d := by
  classical
  unfold sleM0
  convert Nat.find_min' (p := fun m => SleCellCond q k d m ∨ sleM0Bound k d ≤ m)
    ⟨sleM0Bound k d, Or.inr le_rfl⟩ (Or.inr le_rfl)

/-- **`sleM0` satisfies the cell condition.** -/
theorem sleCellCond_sleM0 (hq : 2 ≤ q) : SleCellCond q k d (sleM0 q k d) := by
  rcases sleM0_spec (q := q) (k := k) (d := d) with hc | hb
  · exact hc
  · rw [le_antisymm sleM0_le_bound hb]
    exact sleCellCond_bound hq k d

theorem two_le_sleM0 (hq : 2 ≤ q) : 2 ≤ sleM0 q k d := (sleCellCond_sleM0 hq).1

theorem two_mul_le_pow_sleM0 (hq : 2 ≤ q) : 2 * k ≤ q ^ sleM0 q k d := (sleCellCond_sleM0 hq).2.1

/-- `2 (p + p') ≤ q^{m₀}` for a sector `(p, p') = (r + 1, r' + 1)` with `r + r' + 2 ≤ k`. -/
theorem two_mul_sector_le_pow_sleM0 (hq : 2 ≤ q) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    2 * (r + 1 + (r' + 1)) ≤ q ^ sleM0 q k d :=
  le_trans (by omega) (two_mul_le_pow_sleM0 (d := d) hq)

theorem pairs_cell_le_pow_sleM0 (hq : 2 ≤ q) :
    32 * sleP k * (sleM0 q k d + 1) * d ≤ q ^ (2 * sleM0 q k d) := (sleCellCond_sleM0 hq).2.2.1

theorem walk_cell_le_pow_sleM0 (hq : 2 ≤ q) :
    (8 * ((sleM0 q k d + 1) * d) ^ 2 * sleP k) ^ sleP k ≤ q ^ (2 * sleM0 q k d) := (sleCellCond_sleM0 hq).2.2.2

theorem one_le_sleDc (hd : 1 ≤ d) : 1 ≤ sleDc q k d := by
  unfold sleDc sleM1
  exact Nat.mul_pos (by omega) hd

/-! ## The priors and the contraction `κ` -/

theorem qpow_pos (hq : 2 ≤ q) (j : ℕ) : (0 : ℝ) < (q : ℝ) ^ j := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact pow_pos (by linarith) j

theorem sixteen_sleP_le (hq : 2 ≤ q) : 16 * sleP k ≤ q ^ (2 * sleM0 q k d) := by
  have h2k := two_mul_le_pow_sleM0 (k := k) (d := d) hq
  have hP : sleP k * 4 ≤ k ^ 2 := by unfold sleP; exact Nat.div_mul_le_self _ _
  calc 16 * sleP k = 4 * (sleP k * 4) := by ring
    _ ≤ 4 * k ^ 2 := Nat.mul_le_mul_left _ hP
    _ = (2 * k) ^ 2 := by ring
    _ ≤ (q ^ sleM0 q k d) ^ 2 := Nat.pow_le_pow_left h2k 2
    _ = q ^ (2 * sleM0 q k d) := by rw [← pow_mul, mul_comm]

theorem sleXb_nonneg : 0 ≤ sleXb q k d := by
  unfold sleXb
  positivity

theorem sleXb_le_eighth (hq : 2 ≤ q) : sleXb q k d ≤ 1 / 8 := by
  have hQ := qpow_pos hq (2 * sleM0 q k d)
  have h16 : (16 * (sleP k : ℝ)) ≤ (q : ℝ) ^ (2 * sleM0 q k d) := by
    exact_mod_cast sixteen_sleP_le (d := d) hq
  unfold sleXb
  rw [div_le_iff₀ hQ]
  linarith

/-- `x̄ ≤ 1/(16 d_c)`, from `32 P (m₀ + 1) d ≤ q^{2m₀}`. -/
theorem sleXb_le (hq : 2 ≤ q) (hd : 1 ≤ d) : sleXb q k d ≤ 1 / (16 * (sleDc q k d : ℝ)) := by
  have hQ := qpow_pos hq (2 * sleM0 q k d)
  have hN : 2 * sleP k * (16 * sleDc q k d) ≤ q ^ (2 * sleM0 q k d) := by
    calc 2 * sleP k * (16 * sleDc q k d) = 32 * sleP k * (sleM0 q k d + 1) * d := by
          unfold sleDc sleM1; ring
      _ ≤ q ^ (2 * sleM0 q k d) := pairs_cell_le_pow_sleM0 hq
  have hR : 2 * (sleP k : ℝ) * (16 * (sleDc q k d : ℝ)) ≤ (q : ℝ) ^ (2 * sleM0 q k d) := by
    exact_mod_cast hN
  have hdc : (0 : ℝ) < sleDc q k d := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  unfold sleXb
  rw [div_le_div_iff₀ hQ (by positivity)]
  linarith

/-- The prior of a sector with `r + r' + 2 ≤ k` is at most `x̄`. -/
theorem sleXb_pair_le {r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * sleM0 q k d) ≤ sleXb q k d := by
  have hP : (((r + 1) * (r' + 1) : ℕ) : ℝ) ≤ (sleP k : ℝ) := Nat.cast_le.mpr (pairs_le (by omega))
  unfold sleXb
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `x̄ · (1/t) = ω`. -/
theorem sleXb_mul_sleTinv (hq : 2 ≤ q) : sleXb q k d * sleTinv q k d = sleOmega q k := by
  have hQ := (qpow_pos hq (2 * sleM0 q k d)).ne'
  unfold sleXb sleTinv sleOmega sleM1
  rw [show 2 * (sleM0 q k d + 1) = 2 * sleM0 q k d + 2 by ring, pow_add, div_mul_eq_mul_div, div_eq_iff hQ]
  ring

theorem one_sub_sleXb_pos (hq : 2 ≤ q) : 0 < 1 - sleXb q k d := by
  linarith [sleXb_le_eighth (k := k) (d := d) hq]

theorem sleKappa_nonneg (hq : 2 ≤ q) : 0 ≤ sleKappa q k d :=
  div_nonneg sleXb_nonneg (one_sub_sleXb_pos hq).le

theorem sleKappa_le_two_mul (hq : 2 ≤ q) : sleKappa q k d ≤ 2 * sleXb q k d := by
  have h1 := sleXb_le_eighth (k := k) (d := d) hq
  have h0 := sleXb_nonneg (q := q) (k := k) (d := d)
  have hp := one_sub_sleXb_pos (k := k) (d := d) hq
  unfold sleKappa
  rw [div_le_iff₀ hp]
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * sleXb q k d)]

theorem sleKappa_le_one (hq : 2 ≤ q) : sleKappa q k d ≤ 1 := by
  linarith [sleKappa_le_two_mul (k := k) (d := d) hq, sleXb_le_eighth (k := k) (d := d) hq]

/-- **`8 d_c κ ≤ 1`.** -/
theorem eight_dc_kappa_le_one (hq : 2 ≤ q) (hd : 1 ≤ d) : 8 * (sleDc q k d : ℝ) * sleKappa q k d ≤ 1 := by
  have hdc : (0 : ℝ) < sleDc q k d := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  have hx := sleXb_le (k := k) hq hd
  rw [le_div_iff₀ (by positivity)] at hx
  have hκ := sleKappa_le_two_mul (k := k) (d := d) hq
  have h8 : 8 * (sleDc q k d : ℝ) * sleKappa q k d ≤ 8 * (sleDc q k d : ℝ) * (2 * sleXb q k d) :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  linarith

/-! ## Signs of the constants -/

theorem log_qpow_nonneg (j : ℕ) : 0 ≤ Real.log ((q : ℝ) ^ j) := by
  rw [Real.log_pow]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)

theorem sleKJ_eq : sleKJ q k = 10 + 52 / 5 * Real.log ((q : ℝ) ^ (4 * k)) := rfl

theorem sleKJ_eq_mul : sleKJ q k = 10 + 208 / 5 * (k : ℝ) * Real.log q := by
  unfold sleKJ
  rw [Real.log_pow]
  push_cast
  ring

/-- `arbPsweep = 2 g² sleKJ`. -/
theorem arbPsweep_eq_sleKJ : arbPsweep q k g = 2 * (g : ℝ) ^ 2 * sleKJ q k := by
  rw [sleKJ_eq_mul]
  unfold arbPsweep
  ring

theorem sleCpath_eq : sleCpath q k Δ = pfCpath q k Δ := rfl

theorem ten_le_sleKJ : 10 ≤ sleKJ q k := by
  have := log_qpow_nonneg (q := q) (4 * k)
  unfold sleKJ
  linarith

theorem ten_le_sleK3 : 10 ≤ sleK3 q k d := by
  have := log_qpow_nonneg (q := q) (4 * k * sleM1 q k d)
  unfold sleK3
  linarith

theorem sleTinv_nonneg : 0 ≤ sleTinv q k d := by
  unfold sleTinv
  positivity

theorem sleOmega_nonneg : 0 ≤ sleOmega q k := by
  unfold sleOmega
  positivity

theorem sleCT2_nonneg : 0 ≤ sleCT2 q k d := by
  have h1 := sleOmega_nonneg (q := q) (k := k)
  unfold sleCT2
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) sleTinv_nonneg

theorem one_le_sleA1 (hq : 2 ≤ q) : 1 ≤ sleA1 q k d := by
  have hκ := sleKappa_nonneg (k := k) (d := d) hq
  have hK3 : 0 ≤ sleK3 q k d := by linarith [ten_le_sleK3 (q := q) (k := k) (d := d)]
  have h1 : 0 ≤ sleKappa q k d * sleK3 q k d := mul_nonneg hκ hK3
  have h2 : 0 ≤ 2 * sleKappa q k d * sleCT2 q k d := mul_nonneg (mul_nonneg (by norm_num) hκ) sleCT2_nonneg
  unfold sleA1
  linarith

theorem sleA2_nonneg : 0 ≤ sleA2 q k d := by
  have hK3 : 0 ≤ sleK3 q k d := by linarith [ten_le_sleK3 (q := q) (k := k) (d := d)]
  unfold sleA2
  exact add_nonneg (mul_nonneg (by norm_num) hK3) (mul_nonneg (by norm_num) sleCT2_nonneg)

theorem sleHc_nonneg (hh : 0 ≤ h) : 0 ≤ sleHc q k d h := by
  unfold sleHc
  exact div_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) (by positivity)

theorem sleHc_pos (hq : 2 ≤ q) (hd : 1 ≤ d) (hh : 0 < h) : 0 < sleHc q k d h := by
  have hm : (0 : ℝ) < sleM0 q k d := by
    have := two_le_sleM0 (k := k) (d := d) hq
    exact_mod_cast (by omega : 0 < sleM0 q k d)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold sleHc
  have hm1 : (0 : ℝ) < sleM1 q k d := by unfold sleM1; positivity
  exact div_pos (mul_pos hh hm) (mul_pos hm1 hd')

theorem sleMc_nonneg (hq : 2 ≤ q) (hh : 0 ≤ h) : 0 ≤ sleMc q k d h := by
  unfold sleMc
  exact mul_nonneg (by norm_num)
    (add_nonneg (one_div_nonneg.mpr (sleHc_nonneg hh)) (mul_nonneg (by norm_num) (sleKappa_nonneg hq)))

theorem sleKcell_nonneg (hΔ : 0 ≤ Δ) : 0 ≤ sleKcell q k d Δ := by
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  unfold sleKcell
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (by norm_num) hl4)
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlq)) hΔ)
    (div_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem sleKblk_nonneg (hΔ : 0 ≤ Δ) : 0 ≤ sleKblk q k d Δ := by
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  unfold sleKblk
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (by norm_num) hl4)
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlq)) hΔ)
    (div_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem sleCpath_pos (hΔ : 0 ≤ Δ) : 0 < sleCpath q k Δ := by
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hA : 0 ≤ (32 * (k : ℝ) * ((8 * sleW q k : ℕ) : ℝ) * Real.log q + 8) / Δ :=
    div_nonneg (add_nonneg (mul_nonneg (by positivity) hlq) (by norm_num)) hΔ
  unfold sleCpath
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem sleBL_pos (hq : 2 ≤ q) : 0 < sleBL q k d := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hm : (0 : ℝ) < sleM1 q k d := by unfold sleM1; positivity
  unfold sleBL
  exact mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) hm) hlq

theorem sleBn_pos (hq : 2 ≤ q) (hn : 1 ≤ n) (hd : 1 ≤ d) (hΔ : 0 ≤ Δ) : 0 < sleBn n q k d Δ := by
  have hdc : (0 : ℝ) < sleDc q k d := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sleBn
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sleCpath_pos hΔ)) hn') (sleBL_pos hq)) hdc

theorem four_le_mul_div {a c : ℝ} (hc : 0 < c) (hca : c ≤ a) : 4 ≤ a * (4 / c) := by
  rw [← mul_div_assoc, le_div_iff₀ hc]
  linarith

/-- `(m₁ + 1) K_blk ≥ 4`, from the summand `4/(m₀ − 1)`. -/
theorem four_le_sleM1_succ_mul_sleKblk (hq : 2 ≤ q) (hΔ : 0 ≤ Δ) :
    4 ≤ ((sleM1 q k d : ℝ) + 1) * sleKblk q k d Δ := by
  have hm0 := two_le_sleM0 (k := k) (d := d) hq
  have hc : (1 : ℝ) ≤ ((sleM0 q k d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ sleM0 q k d - 1 by omega)
  have hca : ((sleM0 q k d - 1 : ℕ) : ℝ) ≤ (sleM1 q k d : ℝ) + 1 := by
    exact_mod_cast (show sleM0 q k d - 1 ≤ sleM1 q k d + 1 by unfold sleM1; omega)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hA : 0 ≤ (2 * Real.log 4 + 8 * ((sleM1 q k d * k : ℕ) : ℝ) * Real.log q) / Δ :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) hl4)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlq)) hΔ
  have h4 := four_le_mul_div (by linarith) hca
  have hm : (0 : ℝ) ≤ (sleM1 q k d : ℝ) + 1 := by positivity
  have hmA := mul_nonneg hm hA
  unfold sleKblk
  rw [mul_add]
  linarith

/-- The constant of the static inequality dominates `66 κ_J C_path`. -/
theorem sixty_six_le_sleCM (hq : 2 ≤ q) (hh : 0 ≤ h) (hΔ : 0 < Δ) :
    66 * sleKJ q k * sleCpath q k Δ ≤ sleCM q k d h Δ := by
  have hKJ : 0 ≤ sleKJ q k := by linarith [ten_le_sleKJ (q := q) (k := k)]
  have hC := sleCpath_pos (q := q) (k := k) hΔ.le
  have hKc := sleKcell_nonneg (q := q) (k := k) (d := d) hΔ.le
  have hKb := sleKblk_nonneg (q := q) (k := k) (d := d) hΔ.le
  have hA1 := one_le_sleA1 (k := k) (d := d) hq
  have hA2 := sleA2_nonneg (q := q) (k := k) (d := d)
  have hMc := sleMc_nonneg (k := k) (d := d) hq hh
  have h4 := four_le_sleM1_succ_mul_sleKblk (k := k) (d := d) hq hΔ.le
  have hm : (0 : ℝ) ≤ (sleM1 q k d : ℝ) + 1 := by positivity
  have hm32 : (0 : ℝ) ≤ 1 + 32 * (sleM1 q k d : ℝ) := by positivity
  have hdc : (0 : ℝ) ≤ (sleDc q k d : ℝ) := Nat.cast_nonneg _
  have h2 : 66 * sleCpath q k Δ ≤
      132 * sleCpath q k Δ * sleA1 q k d * ((sleM1 q k d : ℝ) + 1) * sleKblk q k d Δ := by
    have e : 132 * sleCpath q k Δ * sleA1 q k d * ((sleM1 q k d : ℝ) + 1) * sleKblk q k d Δ =
        132 * sleCpath q k Δ * (sleA1 q k d * (((sleM1 q k d : ℝ) + 1) * sleKblk q k d Δ)) := by ring
    rw [e]
    have hX : 4 ≤ sleA1 q k d * (((sleM1 q k d : ℝ) + 1) * sleKblk q k d Δ) := by nlinarith
    nlinarith
  have h3 : 0 ≤ 536 * sleCpath q k Δ * sleA2 q k d * ((sleM1 q k d : ℝ) + 1) * sleMc q k d h *
      (1 + 32 * (sleM1 q k d : ℝ)) * (sleDc q k d : ℝ) * sleKblk q k d Δ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hC.le) hA2) hm) hMc) hm32) hdc) hKb
  have h1 : 0 ≤ 66 * sleKcell q k d Δ := mul_nonneg (by norm_num) hKc
  unfold sleCM
  rw [show 66 * sleKJ q k * sleCpath q k Δ = sleKJ q k * (66 * sleCpath q k Δ) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hKJ

theorem sleCM_pos (hq : 2 ≤ q) (hh : 0 < h) (hΔ : 0 < Δ) : 0 < sleCM q k d h Δ := by
  have h1 := sixty_six_le_sleCM (k := k) (d := d) hq hh.le hΔ
  have hKJ := ten_le_sleKJ (q := q) (k := k)
  have hC := sleCpath_pos (q := q) (k := k) hΔ.le
  have : 0 < 66 * sleKJ q k * sleCpath q k Δ := mul_pos (mul_pos (by norm_num) (by linarith)) hC
  linarith

/-! ## The ordinary count `sleNQ` -/

/-- `66 C_path P_g ≤ 2 g² C_M`. -/
theorem sixty_six_pfCpath_arbPsweep_le (hq : 2 ≤ q) (hh : 0 ≤ h) (hΔ : 0 < Δ) :
    66 * pfCpath q k Δ * arbPsweep q k g ≤ 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := by
  rw [arbPsweep_eq_sleKJ, ← sleCpath_eq]
  have h1 := sixty_six_le_sleCM (k := k) (d := d) hq hh hΔ
  have hg : (0 : ℝ) ≤ 2 * (g : ℝ) ^ 2 := by positivity
  calc 66 * sleCpath q k Δ * (2 * (g : ℝ) ^ 2 * sleKJ q k) =
        2 * (g : ℝ) ^ 2 * (66 * sleKJ q k * sleCpath q k Δ) := by ring
    _ ≤ 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := mul_le_mul_of_nonneg_left h1 hg

/-- **The ordinary count**: the hypothesis of `secLe_ordinary_arb_logR` at `τ = tmin` holds for `N ≥ sleNQ`. -/
theorem ordinary_le_sleNQ (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hh : 0 < h)
    (hΔ : 0 < Δ) :
    (1 + 66 * pfCpath q k Δ * arbPsweep q k g) *
        Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) ≤ sleNQ n q k g d h Δ θ := by
  have ht := midTmin_pos (k := k) hθ
  have ht2 := midTmin_le_half (k := k) hθ hθ2
  have hlq := half_le_log_q hq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (2 : ℝ) ≤ (k : ℝ) * n := by nlinarith
  have hknl : (1 : ℝ) ≤ (k : ℝ) * n * Real.log q := by nlinarith
  have hx : (2 : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) * Real.log q := by nlinarith
  have hL0 : 0 ≤ Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ ht]
    linarith
  have hLΛ : Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) ≤ arbLam n q k θ := by
    unfold arbLam
    apply Real.log_le_log (div_pos (by linarith) ht)
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith
  have hc := sixty_six_pfCpath_arbPsweep_le (g := g) (k := k) (d := d) hq hh.le hΔ
  have hCM := sleCM_pos (k := k) (d := d) hq hh hΔ
  have hc0 : 0 ≤ 1 + 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := by
    have : 0 ≤ 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := mul_nonneg (by positivity) hCM.le
    linarith
  calc (1 + 66 * pfCpath q k Δ * arbPsweep q k g) *
        Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ)
      ≤ (1 + 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ) *
        Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) :=
        mul_le_mul_of_nonneg_right (by linarith) hL0
    _ ≤ (1 + 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ) * arbLam n q k θ := mul_le_mul_of_nonneg_left hLΛ hc0
    _ ≤ sleNQ n q k g d h Δ θ := Nat.le_ceil _

theorem one_le_sleNQ (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hh : 0 < h)
    (hΔ : 0 < Δ) : 1 ≤ sleNQ n q k g d h Δ θ := by
  have hΛ := arbLam_pos hq hk hn hθ hθ2
  have hCM := sleCM_pos (k := k) (d := d) hq hh hΔ
  have hc : 0 < 1 + 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := by
    have : 0 ≤ 2 * (g : ℝ) ^ 2 * sleCM q k d h Δ := mul_nonneg (by positivity) hCM.le
    linarith
  unfold sleNQ
  exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hc hΛ))

/-! ## The bad event -/

/-- `8 B_n / tmin ≤ 4^{s'}`: the defining property of `sleSp`. -/
theorem le_four_pow_sleSp (hX : 0 < 8 * sleBn n q k d Δ / midTmin k θ) :
    8 * sleBn n q k d Δ / midTmin k θ ≤ (4 : ℝ) ^ sleSp n q k d Δ θ := by
  calc 8 * sleBn n q k d Δ / midTmin k θ = (4 : ℝ) ^ Real.logb 4 (8 * sleBn n q k d Δ / midTmin k θ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hX).symm
    _ ≤ (4 : ℝ) ^ ((sleSp n q k d Δ θ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (4 : ℝ) ^ sleSp n q k d Δ θ := Real.rpow_natCast _ _

theorem two_sleP_dc_sq_pos (hk : 2 ≤ k) (hd : 1 ≤ d) : 0 < 2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2 := by
  have hP : (1 : ℝ) ≤ (sleP k : ℝ) := Nat.one_le_cast.mpr (one_le_pairsMax hk)
  have hdc : (0 : ℝ) < sleDc q k d := by exact_mod_cast one_le_sleDc (q := q) (k := k) hd
  exact mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hdc 2)

theorem sleEtaM_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    0 < sleEtaM n q k d Δ θ := by
  have hB := sleBn_pos (k := k) hq hn hd hΔ.le
  have hX := two_sleP_dc_sq_pos (q := q) hk hd
  unfold sleEtaM
  exact div_pos (midTmin_pos hθ) (mul_pos (mul_pos (by norm_num) hB) (pow_pos hX _))

theorem sleEta_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    0 < sleEta n q k d Δ θ :=
  lt_min (sleEtaM_pos hq hk hn hd hΔ hθ) (etaLvl_pos hk hθ)

theorem sleEta_le_sleEtaM : sleEta n q k d Δ θ ≤ sleEtaM n q k d Δ θ := min_le_left _ _

theorem sleEta_le_etaLvl : sleEta n q k d Δ θ ≤ etaLvl k θ := min_le_right _ _

/-- **Budget of the bad event**: `B_n (4^{-s'} + (2P d_c²)^{s'} η) ≤ tmin/4` for `η ≤ sleEtaM`. -/
theorem bad_budget (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hθ : 0 < θ) {η : ℝ}
    (hη : η ≤ sleEtaM n q k d Δ θ) :
    sleBn n q k d Δ * ((1 / 4 : ℝ) ^ sleSp n q k d Δ θ +
      (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) ≤ midTmin k θ / 4 := by
  have ht := midTmin_pos (k := k) hθ
  have hB := sleBn_pos (k := k) hq hn hd hΔ.le
  have hX : 0 < (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ :=
    pow_pos (two_sleP_dc_sq_pos hk hd) _
  have hY : 0 < 8 * sleBn n q k d Δ / midTmin k θ := div_pos (by linarith) ht
  have h4 := le_four_pow_sleSp hY
  rw [div_le_iff₀ ht] at h4
  have h4p : (0 : ℝ) < (4 : ℝ) ^ sleSp n q k d Δ θ := by positivity
  have h1 : sleBn n q k d Δ * (1 / 4 : ℝ) ^ sleSp n q k d Δ θ ≤ midTmin k θ / 8 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ h4p]
    linarith
  have hE : sleBn n q k d Δ * ((2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ *
      sleEtaM n q k d Δ θ) = midTmin k θ / 8 := by
    have hBX : sleBn n q k d Δ * (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ ≠ 0 :=
      (mul_pos hB hX).ne'
    unfold sleEtaM
    calc sleBn n q k d Δ * ((2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ *
          (midTmin k θ / (8 * sleBn n q k d Δ *
            (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ)))
        = midTmin k θ * (sleBn n q k d Δ * (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ) /
          (8 * (sleBn n q k d Δ * (2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ)) := by ring
      _ = midTmin k θ / 8 := mul_div_mul_right _ _ hBX
  have h2 : sleBn n q k d Δ * ((2 * (sleP k : ℝ) * (sleDc q k d : ℝ) ^ 2) ^ sleSp n q k d Δ θ * η) ≤
      midTmin k θ / 8 := by
    rw [← hE]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hX.le) hB.le
  rw [mul_add]
  linarith

/-! ## The large-system condition -/

/-- **Cells fit**: under `SleLarge`, `n mod m₀ ≤ n / m₀` and `n ≥ 2`. -/
theorem sleLarge_cells (hq : 2 ≤ q) (hL : SleLarge n q k d Δ θ) :
    n % sleM0 q k d ≤ n / sleM0 q k d ∧ 2 ≤ n := by
  have hm := two_le_sleM0 (k := k) (d := d) hq
  have h1 : sleM0 q k d * sleM0 q k d ≤ n := by
    have := hL.1
    rwa [sq] at this
  have hmod : n % sleM0 q k d < sleM0 q k d := Nat.mod_lt _ (by omega)
  have hdiv : sleM0 q k d ≤ n / sleM0 q k d := (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have h4 : 2 * 2 ≤ sleM0 q k d * sleM0 q k d := Nat.mul_le_mul hm hm
  exact ⟨by omega, by omega⟩

/-! ## The counts for every `n` -/

theorem sleNmid_of_large (hL : SleLarge n q k d Δ θ) :
    sleNmid n q k g d h Δ θ = min (sleNstar n q k g d h Δ θ) (NarbR n q k g Δ θ) := by
  unfold sleNmid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem sleNmid_of_not_large (hL : ¬ SleLarge n q k d Δ θ) : sleNmid n q k g d h Δ θ = NarbR n q k g Δ θ := by
  unfold sleNmid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

theorem sleNmid_cases :
    (SleLarge n q k d Δ θ ∧ sleNmid n q k g d h Δ θ = min (sleNstar n q k g d h Δ θ) (NarbR n q k g Δ θ)) ∨
      (¬ SleLarge n q k d Δ θ ∧ sleNmid n q k g d h Δ θ = NarbR n q k g Δ θ) := by
  by_cases hL : SleLarge n q k d Δ θ
  · exact Or.inl ⟨hL, sleNmid_of_large hL⟩
  · exact Or.inr ⟨hL, sleNmid_of_not_large hL⟩

theorem sleNmid_le_NarbR : sleNmid n q k g d h Δ θ ≤ NarbR n q k g Δ θ := by
  rcases sleNmid_cases (n := n) (q := q) (k := k) (g := g) (d := d) (h := h) (Δ := Δ) (θ := θ) with
    ⟨_, he⟩ | ⟨_, he⟩
  · rw [he]; exact min_le_right _ _
  · rw [he]

theorem sleEtaMid_of_large (hL : SleLarge n q k d Δ θ) :
    sleEtaMid n q k d Δ θ = min (sleEta n q k d Δ θ) (etaArb n q k θ) := by
  unfold sleEtaMid
  exact ite_eq_left_of_eq_true _ _ (eq_true hL)

theorem sleEtaMid_of_not_large (hL : ¬ SleLarge n q k d Δ θ) : sleEtaMid n q k d Δ θ = etaArb n q k θ := by
  unfold sleEtaMid
  exact ite_eq_right_of_eq_false _ _ (eq_false hL)

theorem sleEtaMid_cases :
    (SleLarge n q k d Δ θ ∧ sleEtaMid n q k d Δ θ = min (sleEta n q k d Δ θ) (etaArb n q k θ)) ∨
      (¬ SleLarge n q k d Δ θ ∧ sleEtaMid n q k d Δ θ = etaArb n q k θ) := by
  by_cases hL : SleLarge n q k d Δ θ
  · exact Or.inl ⟨hL, sleEtaMid_of_large hL⟩
  · exact Or.inr ⟨hL, sleEtaMid_of_not_large hL⟩

theorem sleEtaMid_le_etaArb : sleEtaMid n q k d Δ θ ≤ etaArb n q k θ := by
  rcases sleEtaMid_cases (n := n) (q := q) (k := k) (d := d) (Δ := Δ) (θ := θ) with ⟨_, he⟩ | ⟨_, he⟩
  · rw [he]; exact min_le_right _ _
  · rw [he]

theorem sleEtaMid_pos (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hd : 1 ≤ d) (hΔ : 0 < Δ) (hθ : 0 < θ) :
    0 < sleEtaMid n q k d Δ θ := by
  have hA := etaArb_pos hq (by omega : 1 ≤ k) hn hθ
  rcases sleEtaMid_cases (n := n) (q := q) (k := k) (d := d) (Δ := Δ) (θ := θ) with ⟨_, he⟩ | ⟨_, he⟩
  · rw [he]
    exact lt_min (sleEta_pos hq hk (by omega) hd hΔ hθ) hA
  · rw [he]
    exact hA

/-- The accuracy of the strong 2-design blocks of Theorem 1 (by `rfl`). -/
theorem kEpsTwo_min (ε : ℝ) :
    kEpsL 136 ε k (sleEta n q k d Δ) = min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k)) := rfl

/-- The accuracy of the strong 2-design blocks of Theorem 1′ (by `rfl`). -/
theorem kEpsTwo_min_mid (ε : ℝ) :
    kEpsL 136 ε k (sleEtaMid n q k d Δ) = min (kEpsTwo 136 ε k) (sleEtaMid n q k d Δ (kTheta 136 ε k)) := rfl

end StrongKDesign

end
