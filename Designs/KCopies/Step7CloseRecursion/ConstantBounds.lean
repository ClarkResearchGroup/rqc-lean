import Designs.Constants.GapBounds
import Designs.KCopies.Step7CloseRecursion.Constants

/-!
# Numerical bounds of the cutoff and of the number of sweeps

`qsL` is the cutoff on the sizes of the Bell weights and `qsN` the number of sweeps in the decay theorem for mixed
sectors (`Designs/KCopies/Step7CloseRecursion/Decay.lean`). `qs_bounds` bounds them with a constant that is not
specified; here it is explicit, for every lower bound `γ ≥ 1/5` on the path gap.

Notation of the comments: `x = log q`, `l = 1 + x`, `G = 1 + log g`, `L = log (2k)`, `Λ = log (2nk/t)`.

## Derivation

* `gsP1 ≤ rsP1 · k l g²`, so `log₂ gsP1 ≤ 155 + 12 L + 15 √l + 3 log g` and the block scale is `gsM ≤ 400 l L G`.
* `qsA ≤ 1.536·10⁸ W` and `qsMuInv ≤ 2.5·10⁹ W` with `W = l² k L g² G`.
* `qsF ≤ 2¹²⁴ l³ k⁴ L G g²` and `qsG ≤ 2¹⁵⁷ l⁵ k⁵ L² G² g²`; both enter through their logarithms only.

## Main results

* **`qsL_le`**: `qsL ≤ 4002 l G Λ`;
* **`qsN_le`**: `qsN ≤ 5.1·10¹¹ l³ g² G² · k L Λ`;
* `sweep_log_inv_le`: `1 / log (1 + γ²/(2g²)) ≤ 51 g²`.
-/

noncomputable section

namespace StrongKDesign

variable {n q k g : ℕ} {γ t : ℝ}

theorem one_le_one_add_log {g : ℕ} (hg : 1 ≤ g) : 1 ≤ 1 + Real.log g :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hg))

/-- One window contracts at a rate of order `1/g²`: `1 / log (1 + γ²/(2g²)) ≤ 51 g²` for `γ ≥ 1/5`. -/
theorem sweep_log_inv_le (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    0 < Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) ∧
      1 / Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) ≤ 51 * (g : ℝ) ^ 2 := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg1
  have h25 : 1 / 25 ≤ γ ^ 2 := by nlinarith only [hγ]
  have hy : 1 / (50 * (g : ℝ) ^ 2) ≤ γ ^ 2 / (2 * (g : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h25 (zero_le_one.trans hg2)]
  have hy0 : 0 < 1 / (50 * (g : ℝ) ^ 2) := by positivity
  have h1 : 1 / (51 * (g : ℝ) ^ 2) ≤ Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (50 * (g : ℝ) ^ 2) by linarith only [hy0])
    have h3 := Real.log_le_log (show 0 < 1 + 1 / (50 * (g : ℝ) ^ 2) by linarith only [hy0])
      (add_le_add (le_refl (1 : ℝ)) hy)
    have h4 : 1 / (51 * (g : ℝ) ^ 2) ≤ 1 - (1 + 1 / (50 * (g : ℝ) ^ 2))⁻¹ := by
      have e : 1 - (1 + 1 / (50 * (g : ℝ) ^ 2))⁻¹ = 1 / (50 * (g : ℝ) ^ 2 + 1) := by
        have h50 : (50 * (g : ℝ) ^ 2) ≠ 0 := by positivity
        have h51 : (50 * (g : ℝ) ^ 2 + 1) ≠ 0 := by positivity
        field_simp
        ring
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hg2])
    exact h4.trans (h2.trans h3)
  have h0 : 0 < Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) := lt_of_lt_of_le (by positivity) h1
  refine ⟨h0, ?_⟩
  rw [div_le_iff₀ h0]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith only [h1]

/-! ## The block scale -/

/-- `gsP1 ≤ rsP1 · k (1 + log q) g²`. -/
theorem gsP1_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 0 < γ) :
    gsP1 q k g γ ≤ rsP1 q k γ * (k * (1 + Real.log q) * (g : ℝ) ^ 2) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hx := rs_log_q_nonneg hq
  have hKx : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (by linarith only [hK]) hx
  have hA : 0 ≤ 13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k γ) :=
    mul_nonneg (mul_nonneg (by positivity) hx) (mul_nonneg (rsCSk_pos hq k).le (lcF_pos' hq k hγ).le)
  have h1 : 10 + 208 / 5 * k * Real.log q ≤ 42 * (k * (1 + Real.log q)) := by nlinarith only [hK, hKx]
  have h2 : 1 + 2 * ((g : ℝ) + 1) ^ 2 ≤ 9 * (g : ℝ) ^ 2 := by nlinarith only [hg1]
  have h0 : 0 ≤ (k : ℝ) * (1 + Real.log q) := by nlinarith only [hK, hKx]
  have h3 : (10 + 208 / 5 * k * Real.log q) * (1 + 2 * ((g : ℝ) + 1) ^ 2) ≤
      42 * (k * (1 + Real.log q)) * (9 * (g : ℝ) ^ 2) :=
    mul_le_mul h1 h2 (by positivity) (mul_nonneg (by norm_num) h0)
  have h4 : 0 ≤ (k : ℝ) * (1 + Real.log q) * (g : ℝ) ^ 2 := mul_nonneg h0 (sq_nonneg _)
  have h5 : (10 + 208 / 5 * k * Real.log q) * (1 + 2 * ((g : ℝ) + 1) ^ 2) * 1026000 ≤
      2700000 * 600 * (k * (1 + Real.log q) * (g : ℝ) ^ 2) := by linarith only [h3, h4]
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  unfold gsP1 rsP1
  calc _ = 13200 * (k : ℝ) ^ 3 * Real.log q * (rsCSk q k * lcF q k γ) *
        ((10 + 208 / 5 * k * Real.log q) * (1 + 2 * ((g : ℝ) + 1) ^ 2) * 1026000) := by ring
    _ ≤ _ := h6
    _ = _ := by ring

/-- `log₂ gsP1 ≤ 155 + 12 log (2k) + 15 √(1 + log q) + 3 log g`. -/
theorem logb_gsP1_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    Real.logb 2 (gsP1 q k g γ) ≤
      155 + 12 * Real.log (2 * k) + 15 * √(1 + Real.log q) + 3 * Real.log g := by
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hK0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hx := rs_log_q_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hlg : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast hg)
  have h2 := Real.log_two_gt_d9
  have hKL : Real.log (2 * k) = Real.log 2 + Real.log k := Real.log_mul two_ne_zero hK0.ne'
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hK1
  have hll := pk_log_root_le hq
  have hll0 : 0 ≤ Real.log (1 + Real.log q) := Real.log_nonneg (by linarith only [hx])
  have hR := rsP1_pos hq hk hγ0
  have hZ : 0 < (k : ℝ) * (1 + Real.log q) * (g : ℝ) ^ 2 := by positivity
  have hlogZ : Real.log ((k : ℝ) * (1 + Real.log q) * (g : ℝ) ^ 2) =
      Real.log k + Real.log (1 + Real.log q) + 2 * Real.log g := by
    rw [Real.log_mul (mul_pos hK0 hl0).ne' (by positivity), Real.log_mul hK0.ne' hl0.ne', Real.log_pow]
    push_cast
    ring
  have h3 : Real.logb 2 ((k : ℝ) * (1 + Real.log q) * (g : ℝ) ^ 2) ≤
      3 / 2 * (Real.log k + Real.log (1 + Real.log q) + 2 * Real.log g) := by
    unfold Real.logb
    rw [hlogZ, div_le_iff₀ (by linarith only [h2])]
    have h4 : 0 ≤ Real.log k + Real.log (1 + Real.log q) + 2 * Real.log g := by linarith only [hlk, hll0, hlg]
    nlinarith only [h4, h2]
  have h5 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (gsP1_pos (g := g) hq hk hγ0)
    (gsP1_le hq hk hg hγ0)
  rw [Real.logb_mul hR.ne' hZ.ne'] at h5
  linarith only [h5, h3, pk_logb_rsP1_le hq hk hγ, hKL, hll, h2]

/-- The block scale: `gsM ≤ 400 (1 + log q) log (2k) (1 + log g)`. -/
theorem gsM_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    (gsM q k g γ : ℝ) ≤ 400 * ((1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g))) := by
  have hx := rs_log_q_nonneg hq
  have hl : 1 ≤ 1 + Real.log q := by linarith only [hx]
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hLG : 1 ≤ Real.log (2 * k) * (1 + Real.log g) := one_le_mul_of_one_le_of_one_le hL hG
  have h1 : Real.log (2 * k) ≤ (1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)) :=
    (le_mul_of_one_le_right (by linarith only [hL]) hG).trans (le_mul_of_one_le_left (by linarith only [hLG]) hl)
  have h2 : 1 + Real.log g ≤ (1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)) :=
    (le_mul_of_one_le_left (by linarith only [hG]) hL).trans (le_mul_of_one_le_left (by linarith only [hLG]) hl)
  have h3 : 1 + Real.log q ≤ (1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)) :=
    le_mul_of_one_le_right (by linarith only [hl]) hLG
  generalize (1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)) = P at h1 h2 h3 ⊢
  unfold gsM
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have h := pfW_le_twelve_log hq hk
    push_cast
    linarith only [h, h1, hl, h3]
  · obtain ⟨hr, hr2⟩ := pk_root_facts hq
    have hr1 : √(1 + Real.log q) ≤ 1 + Real.log q := by nlinarith only [hr, hr2]
    have hlg : 0 ≤ Real.log g := by linarith only [hG]
    refine (ma_ceil_le (logb_gsP1_le hq hk hg hγ) (by linarith only [hr, hL, hlg])).trans ?_
    linarith only [hr1, h1, h2, h3, hl]

/-- The number of sites of a block: `9 gsM + 1 ≤ 4000 (1 + log q) log (2k) (1 + log g)`. -/
theorem gs_block_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    ((9 * gsM q k g γ + 1 : ℕ) : ℝ) ≤ 4000 * ((1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g))) := by
  have h := gsM_le hq hk hg hγ
  have h1 : 1 ≤ (1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [rs_log_q_nonneg hq])
      (one_le_mul_of_one_le_of_one_le (one_le_log_two_mul hk) (one_le_one_add_log hg))
  push_cast
  linarith only [h, h1]

/-! ## The rate -/

/-- `qsW = (1 + log q)² k log (2k) g² (1 + log g)`, the size of the inverse rate. -/
def qsW (q k g : ℕ) : ℝ :=
  (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) * ((g : ℝ) ^ 2 * (1 + Real.log g))

theorem sq_le_qsW (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) : (g : ℝ) ^ 2 ≤ qsW q k g ∧ 1 ≤ qsW q k g := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
  have h1 : 1 ≤ (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [rs_log_q_nonneg hq]))
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)) (one_le_log_two_mul hk))
  have h2 : (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 * (1 + Real.log g) :=
    le_mul_of_one_le_right (by linarith only [hg1]) (one_le_one_add_log hg)
  have h : (g : ℝ) ^ 2 ≤ qsW q k g := h2.trans (le_mul_of_one_le_left (by linarith only [hg1, h2]) h1)
  exact ⟨h, hg1.trans h⟩

/-- `qsB ≤ 3.1·10⁸ W`. -/
theorem qsB_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    qsB q k g γ ≤ 310000000 * qsW q k g := by
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hx := rs_log_q_nonneg hq
  have hA : qsA q k g γ ≤ 153600000 * qsW q k g := by
    have h1 : locC q γ * k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) ≤
        3200 * (1 + Real.log q) * k * (4000 * ((1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pk_locC_le hq hγ) hK0) (gs_block_le hq hk hg hγ) (Nat.cast_nonneg _)
        (mul_nonneg (by linarith only [hx]) hK0)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 6 * (2 * (g : ℝ) ^ 2) by positivity)
    unfold qsA qsW
    calc _ = locC q γ * k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * (6 * (2 * (g : ℝ) ^ 2)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h3 := (sq_le_qsW hq hk hg).1
  unfold qsB
  nlinarith only [hA, h3, hg1]

/-- `qsMuInv ≤ 2.5·10⁹ W`. -/
theorem qsMuInv_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    qsMuInv q k g γ ≤ 2500000000 * qsW q k g := by
  unfold qsMuInv
  linarith only [qsB_le hq hk hg hγ, (sq_le_qsW hq hk hg).2]

/-! ## The arguments of the logarithms -/

/-- `rsC7k ≤ 504000 (1 + log q)² log (2k) (1 + log g) k³` at the block scale `gsM`. -/
theorem gs_rsC7k_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    rsC7k q k (gsM q k g γ) ≤
      504000 * (1 + Real.log q) ^ 2 * (Real.log (2 * k) * (1 + Real.log g)) * (k : ℝ) ^ 3 := by
  unfold rsC7k
  exact pk_c7_arith (by exact_mod_cast (by omega : 1 ≤ k)) (rs_log_q_nonneg hq)
    (one_le_mul_of_one_le_of_one_le (one_le_log_two_mul hk) (one_le_one_add_log hg)) (gs_block_le hq hk hg hγ)

/-- `rsC7k · rsBk ≤ 504000 · 2⁹⁹ (1 + log q)³ k⁴ log (2k) (1 + log g)`. -/
theorem gs_C7_mul_B_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    rsC7k q k (gsM q k g γ) * rsBk q k ≤
      504000 * 2 ^ 99 * ((1 + Real.log q) ^ 3 * (k : ℝ) ^ 4 * (Real.log (2 * k) * (1 + Real.log g))) := by
  have hx := rs_log_q_nonneg hq
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hLG : 0 ≤ Real.log (2 * k) * (1 + Real.log g) := mul_nonneg (by linarith only [hL]) (by linarith only [hG])
  have h := mul_le_mul (gs_rsC7k_le hq hk hg hγ) (pk_rsBk_le hq hk) (rsBk_pos hq k).le (by positivity)
  exact h.trans (le_of_eq (by ring))

/-- `qsF ≤ 2¹²⁴ (1 + log q)³ k⁴ log (2k) (1 + log g) g²`. -/
theorem qsF_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    qsF q k g γ ≤
      2 ^ 124 * ((1 + Real.log q) ^ 3 * (k : ℝ) ^ 4 * (Real.log (2 * k) * (1 + Real.log g)) * (g : ℝ) ^ 2) := by
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx := rs_log_q_nonneg hq
  have hl : 1 ≤ 1 + Real.log q := by linarith only [hx]
  have hl0 : 0 ≤ 1 + Real.log q := by linarith only [hx]
  have hxl : Real.log q ≤ 1 + Real.log q := by linarith only
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hLG : 0 ≤ Real.log (2 * k) * (1 + Real.log g) := mul_nonneg (by linarith only [hL]) (by linarith only [hG])
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hg)
  set V : ℝ := (1 + Real.log q) ^ 3 * (k : ℝ) ^ 4 * (Real.log (2 * k) * (1 + Real.log g)) * (g : ℝ) ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have h1 : qsB q k g γ * k * Real.log q ≤ 310000000 * V := by
    have ha : qsB q k g γ * k * Real.log q ≤ 310000000 * qsW q k g * k * (1 + Real.log q) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (qsB_le hq hk hg hγ) hK0) hxl hx
        (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (sq_le_qsW hq hk hg).2)) hK0)
    have hb : qsW q k g * k * (1 + Real.log q) ≤ V := by
      have hk24 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
      calc qsW q k g * k * (1 + Real.log q)
          = (k : ℝ) ^ 2 * ((1 + Real.log q) ^ 3 * (Real.log (2 * k) * (1 + Real.log g)) * (g : ℝ) ^ 2) := by
            unfold qsW; ring
        _ ≤ (k : ℝ) ^ 4 * ((1 + Real.log q) ^ 3 * (Real.log (2 * k) * (1 + Real.log g)) * (g : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hk24 (by positivity)
        _ = V := by rw [hV]; ring
    linarith only [ha, hb]
  have h2 : rsC7k q k (gsM q k g γ) * rsBk q k ≤ 504000 * 2 ^ 99 * V := by
    refine (gs_C7_mul_B_le hq hk hg hγ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hV]
    exact le_mul_of_one_le_right (by positivity) hg2
  have h3 : k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q ≤ 4000 * V := by
    have ha : k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q ≤
        k * (4000 * ((1 + Real.log q) * (Real.log (2 * k) * (1 + Real.log g)))) * (1 + Real.log q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (gs_block_le hq hk hg hγ) hK0) hxl hx (by positivity)
    have hb : (1 : ℝ) ≤ (1 + Real.log q) * (k : ℝ) ^ 3 * (g : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hK1)) hg2
    have hc := le_mul_of_one_le_right
      (show 0 ≤ (1 + Real.log q) ^ 2 * k * (Real.log (2 * k) * (1 + Real.log g)) by positivity) hb
    have e : (1 + Real.log q) ^ 2 * k * (Real.log (2 * k) * (1 + Real.log g)) *
        ((1 + Real.log q) * (k : ℝ) ^ 3 * (g : ℝ) ^ 2) = V := by rw [hV]; ring
    rw [e] at hc
    linarith only [ha, hc]
  have e : qsF q k g γ = 8 * (qsB q k g γ * k * Real.log q) +
      56 * (rsC7k q k (gsM q k g γ) * rsBk q k) + 4 * (k * ((9 * gsM q k g γ + 1 : ℕ) : ℝ) * Real.log q) := by
    unfold qsF
    ring
  have e1 : (2 : ℝ) ^ 99 = 633825300114114700748351602688 := by norm_num
  have e2 : (2 : ℝ) ^ 124 = 21267647932558653966460912964485513216 := by norm_num
  rw [e, e2]
  rw [e1] at h2
  linarith only [h1, h2, h3, hV0]

/-- `qsG ≤ 2¹⁵⁷ (1 + log q)⁵ k⁵ log (2k)² (1 + log g)² g²`. -/
theorem qsG_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) :
    qsG q k g γ ≤
      2 ^ 157 * ((1 + Real.log q) ^ 5 * (k : ℝ) ^ 5 * (Real.log (2 * k) * (1 + Real.log g)) ^ 2 * (g : ℝ) ^ 2) := by
  have hx := rs_log_q_nonneg hq
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hLG : 0 ≤ Real.log (2 * k) * (1 + Real.log g) := mul_nonneg (by linarith only [hL]) (by linarith only [hG])
  have hmu := (qsMuInv_pos (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)).le
  have h := mul_le_mul (gs_C7_mul_B_le hq hk hg hγ) (qsMuInv_le hq hk hg hγ) hmu (by positivity)
  set U : ℝ := (1 + Real.log q) ^ 5 * (k : ℝ) ^ 5 * (Real.log (2 * k) * (1 + Real.log g)) ^ 2 * (g : ℝ) ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  have e : 504000 * 2 ^ 99 * ((1 + Real.log q) ^ 3 * (k : ℝ) ^ 4 * (Real.log (2 * k) * (1 + Real.log g))) *
      (2500000000 * qsW q k g) = 504000 * 2 ^ 99 * 2500000000 * U := by
    rw [hU]; unfold qsW; ring
  rw [e] at h
  have e0 : qsG q k g γ = 160 * (rsC7k q k (gsM q k g γ) * rsBk q k * qsMuInv q k g γ) := by
    unfold qsG
    ring
  have hnum : (160 : ℝ) * (504000 * 2 ^ 99 * 2500000000) ≤ 2 ^ 157 := by norm_num
  have h' := mul_le_mul_of_nonneg_right hnum hU0
  rw [e0]
  linarith only [h, h']

/-! ## The cutoff and the number of sweeps -/

/-- The parts of `log (2nk/t)`. -/
theorem qs_log_split (hk : 2 ≤ k) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.log (2 * n * k / t) = Real.log (2 * k) + Real.log n - Real.log t ∧ 0 ≤ Real.log n ∧ Real.log t ≤ 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, Real.log_nonneg (by exact_mod_cast hn), Real.log_nonpos ht.le ht1⟩
  rw [show 2 * (n : ℝ) * k / t = 2 * k * n / t by ring, Real.log_div (by positivity) ht.ne',
    Real.log_mul (by positivity) hn0.ne']

/-- `log log`-terms are at most `log`-terms: the bounds of the small logarithms. -/
theorem qs_small_logs (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) :
    Real.log (1 + Real.log q) ≤ Real.log q ∧ Real.log k ≤ Real.log (2 * k) ∧
      Real.log (Real.log (2 * k) * (1 + Real.log g)) ≤ Real.log (2 * k) + Real.log g := by
  have hx := rs_log_q_nonneg hq
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_, Real.log_le_log hk0 (by linarith only [hk0]), ?_⟩
  · linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log q by linarith only [hx])]
  · rw [Real.log_mul (by linarith only [hL]) (by linarith only [hG])]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < Real.log (2 * k) by linarith only [hL]),
      Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log g by linarith only [hG])]

/-- **The number of sweeps**: `qsN ≤ 5.1·10¹¹ (1 + log q)³ g² (1 + log g)² · k log (2k) log (2nk/t)`. -/
theorem qsN_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) :
    (qsN n q k g γ t : ℝ) ≤ 510000000000 * ((1 + Real.log q) ^ 3 * (g * (1 + Real.log g)) ^ 2 *
      (k * Real.log (2 * k) * Real.log (2 * n * k / t))) := by
  have hx := rs_log_q_nonneg hq
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hlg : 0 ≤ Real.log g := by linarith only [hG]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hLG : 0 < Real.log (2 * k) * (1 + Real.log g) := mul_pos (by linarith only [hL]) (by linarith only [hG])
  obtain ⟨hsplit, hln, hlt⟩ := qs_log_split hk hn ht ht1
  obtain ⟨hs1, hs2, hs3⟩ := qs_small_logs hq hk hg
  set Lam := Real.log (2 * n * k / t) with hLam
  have hLam1 : 1 ≤ Lam := by linarith only [hsplit, hln, hlt, hL]
  have hF0 := qsF_pos (g := g) (γ := γ) hq hk
  have hlogF : Real.log (qsF q k g γ) ≤ 86 + 3 * Real.log q + 5 * Real.log (2 * k) + 3 * Real.log g := by
    have h := Real.log_le_log hF0 (qsF_le hq hk hg hγ)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hLG.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h, hs1, hs2, hs3, Real.log_two_lt_d9]
  have hlogZ : Real.log (2 * qsZ0 n q k g γ / t) ≤ 100 * ((1 + Real.log q) * (1 + Real.log g)) * Lam := by
    have e : Real.log (2 * qsZ0 n q k g γ / t) =
        Real.log 2 + (4 * Real.log n + Real.log (qsF q k g γ)) - Real.log t := by
      unfold qsZ0
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul two_ne_zero (by positivity),
        Real.log_mul (by positivity) hF0.ne', Real.log_pow]
      push_cast
      ring
    have h1 : Real.log (2 * qsZ0 n q k g γ / t) ≤ (92 + 3 * Real.log q + 3 * Real.log g) * Lam := by
      have h2 : 87 + 3 * Real.log q + 3 * Real.log g ≤ (87 + 3 * Real.log q + 3 * Real.log g) * Lam :=
        le_mul_of_one_le_right (by linarith only [hx, hlg]) hLam1
      rw [e]
      linarith only [h2, hlogF, Real.log_two_lt_d9, hsplit, hln, hlt]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hLam1]))
    nlinarith only [hx, hlg, mul_nonneg hx hlg]
  have hmu0 := (qsMuInv_pos (k := k) (g := g) (γ := γ) (by omega : 1 ≤ q)).le
  have hB0 : 0 ≤ 100 * ((1 + Real.log q) * (1 + Real.log g)) * Lam := by positivity
  set X : ℝ := (1 + Real.log q) ^ 3 * (g * (1 + Real.log g)) ^ 2 * (k * Real.log (2 * k) * Lam) with hX
  have hX1 : 1 ≤ X :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hx]))
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) hG)))
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)) hL) hLam1)
  have hprod : 2 * qsMuInv q k g γ * Real.log (2 * qsZ0 n q k g γ / t) ≤ 500000000000 * X := by
    calc 2 * qsMuInv q k g γ * Real.log (2 * qsZ0 n q k g γ / t)
        ≤ 2 * qsMuInv q k g γ * (100 * ((1 + Real.log q) * (1 + Real.log g)) * Lam) :=
          mul_le_mul_of_nonneg_left hlogZ (mul_nonneg zero_le_two hmu0)
      _ ≤ 2 * (2500000000 * qsW q k g) * (100 * ((1 + Real.log q) * (1 + Real.log g)) * Lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (qsMuInv_le hq hk hg hγ) zero_le_two) hB0
      _ = 500000000000 * X := by rw [hX]; unfold qsW; ring
  have hceil := ma_ceil_le hprod (by linarith only [hX1])
  unfold qsN
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith only [hX1]) (by linarith only [hceil, hX1])

/-- **The cutoff**: `qsL ≤ 4002 (1 + log q) (1 + log g) log (2nk/t)`. -/
theorem qsL_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hg : 1 ≤ g) (hγ : 1 / 5 ≤ γ) (hn : 1 ≤ n) (ht : 0 < t) (ht1 : t ≤ 1) :
    (qsL n q k g γ t : ℝ) ≤ 4002 * ((1 + Real.log q) * (1 + Real.log g) * Real.log (2 * n * k / t)) := by
  have hx := rs_log_q_ge hq
  have hx0 : 0 < Real.log q := by linarith only [hx]
  have hl0 : 0 < 1 + Real.log q := by linarith only [hx]
  have hL := one_le_log_two_mul hk
  have hG := one_le_one_add_log hg
  have hlg : 0 ≤ Real.log g := by linarith only [hG]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hLG : 0 < Real.log (2 * k) * (1 + Real.log g) := mul_pos (by linarith only [hL]) (by linarith only [hG])
  obtain ⟨hsplit, hln, hlt⟩ := qs_log_split hk hn ht ht1
  obtain ⟨hs1, hs2, hs3⟩ := qs_small_logs hq hk hg
  set Lam := Real.log (2 * n * k / t) with hLam
  have hLam1 : 1 ≤ Lam := by linarith only [hsplit, hln, hlt, hL]
  have hG0 := qsG_pos (g := g) (γ := γ) hq hk
  have hlogG : Real.log (qsG q k g γ) ≤ 109 + 5 * Real.log q + 7 * Real.log (2 * k) + 4 * Real.log g := by
    have h := Real.log_le_log hG0 (qsG_le hq hk hg hγ)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h, hs1, hs2, hs3, Real.log_two_lt_d9]
  have hlogY : Real.log (qsY n q k g γ t) ≤ (116 + 5 * Real.log q + 4 * Real.log g) * Lam := by
    have e : Real.log (qsY n q k g γ t) = Real.log (qsG q k g γ) + 4 * Real.log n - Real.log t := by
      unfold qsY
      rw [Real.log_div (by positivity) ht.ne', Real.log_mul hG0.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    have h2 : 109 + 5 * Real.log q + 4 * Real.log g ≤ (109 + 5 * Real.log q + 4 * Real.log g) * Lam :=
      le_mul_of_one_le_right (by linarith only [hx, hlg]) hLam1
    rw [e]
    linarith only [h2, hlogG, hsplit, hln, hlt]
  have hlogb : Real.logb q (qsY n q k g γ t) ≤ 180 * ((1 + Real.log g) * Lam) := by
    unfold Real.logb
    rw [div_le_iff₀ hx0]
    refine hlogY.trans ?_
    have h3 : 116 + 5 * Real.log q + 4 * Real.log g ≤ 180 * (1 + Real.log g) * Real.log q := by
      linarith only [hx, hlg, mul_le_mul_of_nonneg_right hx hlg]
    calc _ ≤ 180 * (1 + Real.log g) * Real.log q * Lam := mul_le_mul_of_nonneg_right h3 (by linarith only [hLam1])
      _ = _ := by ring
  have hGLam : 1 ≤ (1 + Real.log g) * Lam := one_le_mul_of_one_le_of_one_le hG hLam1
  have hP : (1 + Real.log g) * Lam ≤ (1 + Real.log q) * (1 + Real.log g) * Lam := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by linarith only [hGLam]) (by linarith only [hx])
  have h1 : (⌈Real.logb q (qsY n q k g γ t)⌉₊ : ℝ) ≤ 2001 * ((1 + Real.log q) * (1 + Real.log g) * Lam) := by
    have h := ma_ceil_le hlogb (by linarith only [hGLam])
    linarith only [h, hP, hGLam]
  have h2 : ((5 * gsM q k g γ + 1 : ℕ) : ℝ) ≤ 2001 * ((1 + Real.log q) * (1 + Real.log g) * Lam) := by
    have h := gsM_le (γ := γ) hq hk hg hγ
    have hLL : Real.log (2 * k) ≤ Lam := by linarith only [hsplit, hln, hlt]
    have h3 := mul_le_mul_of_nonneg_left hLL
      (show 0 ≤ (1 + Real.log q) * (1 + Real.log g) from mul_nonneg hl0.le (by linarith only [hG]))
    push_cast
    linarith only [h, h3, hP, hGLam]
  unfold qsL
  push_cast at h2 ⊢
  linarith only [max_le h1 h2]

end StrongKDesign

end
