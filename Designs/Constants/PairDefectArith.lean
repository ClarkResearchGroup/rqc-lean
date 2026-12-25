import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.StartBound
import Designs.Constants.GateStep

/-!
# Elementary real arithmetic for the single-sector Bell-defect bound

Small real-number lemmas used when the constants of the Bell-weighted defect step and of the weighted count
are made explicit.

## Main results

* `stepLam_eighth_pos`, `stepLam_eighth_le`: `0 < stepLam q (1/8) ≤ 9/10` for `q ≥ 2`;
* `one_sub_sqrt_ge`, `one_div_forty_le`: lower bounds for `1 - √lam`;
* `countConst_le`, `countConst_nonneg`: `0 ≤ countConst lam ≤ 2700000` for `lam ≤ 9/10`;
* `natCast_le_pow`, `boundary_le`, `boundary_le_succ`, `succ_div_pow_le`: boundary terms `(c₁ a + c₂)/q^a`;
* `pow_four_le_two_pow`: `M ^ 4 ≤ 2 ^ M` for `M ≥ 16`;
* `le_one_add_pow`: `X ≤ (1 + u)^T` once `T ≥ (2/u) log X`;
* `pow_le_of_logb_le`, `two_pow_ge_of_logb`, `two_pow_mul_two_pow_le`: logarithm-to-power conversions.
-/

noncomputable section

namespace StrongKDesign

theorem stepLam_eighth_pos {q : ℕ} (hq : 2 ≤ q) : 0 < stepLam q (1 / 8) := by
  unfold stepLam
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  positivity

theorem stepLam_eighth_le {q : ℕ} (hq : 2 ≤ q) : stepLam q (1 / 8) ≤ 9 / 10 := by
  unfold stepLam
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) ≤ 4 / 5 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith
  nlinarith

theorem one_sub_sqrt_ge {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (1 - lam) / 2 ≤ 1 - Real.sqrt lam := by
  have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt h0
  have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have hs1 : Real.sqrt lam ≤ 1 := by
    rw [Real.sqrt_le_one]; exact h1
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs1)]

theorem one_div_forty_le {lam : ℝ} (_h0 : 0 ≤ lam) (h1 : lam ≤ 9 / 10) :
    1 / 40 ≤ (1 - Real.sqrt lam) / 2 := by
  have : Real.sqrt lam ≤ 19 / 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  linarith

theorem countConst_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 9 / 10) :
    SetChain.countConst lam ≤ 2700000 := by
  have hl : (1 : ℝ) / 10 ≤ 1 - lam := by linarith
  have hlpos : 0 < 1 - lam := by linarith
  have hs := one_sub_sqrt_ge h0.le (by linarith)
  have hs' : (1 : ℝ) / 20 ≤ 1 - Real.sqrt lam := by linarith
  have hspos : 0 < 1 - Real.sqrt lam := by linarith
  have hA : 2 / (1 - lam) ≤ 20 := by
    rw [div_le_iff₀ hlpos]; linarith
  have hB : 4 / (1 - lam) ≤ 40 := by
    rw [div_le_iff₀ hlpos]; linarith
  have hA0 : 0 ≤ 2 / (1 - lam) := by positivity
  have hB0 : 0 ≤ 4 / (1 - lam) := by positivity
  have hC0 : 0 ≤ 4 / (1 - Real.sqrt lam) ^ 3 := by positivity
  have hcube : ((1 : ℝ) / 20) ^ 3 ≤ (1 - Real.sqrt lam) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hs' 3
  have hC : 4 / (1 - Real.sqrt lam) ^ 3 ≤ 32000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold SetChain.countConst
  have h2 : (2 / (1 - lam) + 1) * (4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3) ≤ 21 * 32040 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  linarith

theorem countConst_nonneg {lam : ℝ} (_h0 : 0 < lam) (h1 : lam < 1) :
    0 ≤ SetChain.countConst lam := by
  have hlpos : 0 < 1 - lam := by linarith
  have hs : Real.sqrt lam < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hspos : 0 < 1 - Real.sqrt lam := by linarith
  unfold SetChain.countConst
  positivity

theorem natCast_le_pow {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : (a : ℝ) ≤ (q : ℝ) ^ a := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a ≤ q ^ a := Nat.pow_le_pow_left hq a
  exact_mod_cast (h1.trans_le h2).le

theorem boundary_le {q : ℕ} {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hq : 2 ≤ q) (a : ℕ) :
    (c1 * a + c2) / (q : ℝ) ^ a ≤ c1 + c2 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ a := by positivity
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ a := one_le_pow₀ (by linarith)
  have h2 := natCast_le_pow hq a
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc1, mul_le_mul_of_nonneg_left h1 hc2]

theorem boundary_le_succ {q : ℕ} {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hq : 2 ≤ q) (L : ℕ) :
    (c1 * L + c2) / (q : ℝ) ^ L ≤ (c1 + c2) * ((L : ℝ) + 1) / (q : ℝ) ^ L := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  apply div_le_div_of_nonneg_right _ hpos.le
  nlinarith [mul_nonneg hc2 hL]

theorem succ_div_pow_le {q L L1 : ℕ} (hq : 2 ≤ q) (h : 2 * L1 ≤ L) :
    ((L : ℝ) + 1) / (q : ℝ) ^ L ≤ 2 / (q : ℝ) ^ L1 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnat : L + 1 ≤ 2 * 2 ^ (L - L1) := by
    have := (Nat.lt_two_pow_self : L - L1 < 2 ^ (L - L1))
    omega
  have hreal : ((L : ℝ) + 1) ≤ 2 * 2 ^ (L - L1) := by exact_mod_cast hnat
  have hpow : (2 : ℝ) ^ (L - L1) * (q : ℝ) ^ L1 ≤ (q : ℝ) ^ L := by
    calc (2 : ℝ) ^ (L - L1) * (q : ℝ) ^ L1 ≤ (q : ℝ) ^ (L - L1) * (q : ℝ) ^ L1 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hqr _) (by positivity)
      _ = (q : ℝ) ^ L := by rw [← pow_add]; congr 1; omega
  have h1 : (0 : ℝ) < (q : ℝ) ^ L1 := by positivity
  have h2 : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [mul_le_mul_of_nonneg_right hreal h1.le]

theorem pow_four_le_two_pow {M : ℕ} (hM : 16 ≤ M) : M ^ 4 ≤ 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h1 : 16 * M ^ 3 ≤ M ^ 4 := by
      have : 16 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM
      calc 16 * M ^ 3 ≤ M * M ^ 3 := this
        _ = M ^ 4 := by ring
    have h2 : 16 * M ^ 2 ≤ M ^ 3 := by
      calc 16 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM
        _ = M ^ 3 := by ring
    have h3 : 16 * M ≤ M ^ 2 := by
      calc 16 * M ≤ M * M := Nat.mul_le_mul_right _ hM
        _ = M ^ 2 := by ring
    have h4 : (M + 1) ^ 4 ≤ 2 * M ^ 4 := by nlinarith
    calc (M + 1) ^ 4 ≤ 2 * M ^ 4 := h4
      _ ≤ 2 * 2 ^ M := by omega
      _ = 2 ^ (M + 1) := by ring

theorem le_one_add_pow {u X : ℝ} {T : ℕ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hX : 0 < X)
    (hT : 2 / u * Real.log X ≤ T) : X ≤ (1 + u) ^ T := by
  have hlog : u / 2 ≤ Real.log (1 + u) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 + u) (by linarith)
    have : u / 2 ≤ 1 - (1 + u)⁻¹ := by
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      rw [this, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h1 : Real.log X ≤ T * (u / 2) := by
    have : Real.log X = u / 2 * (2 / u * Real.log X) := by field_simp
    rw [this]
    nlinarith
  rw [← Real.log_le_log_iff hX (by positivity), Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hlog hT0]

theorem pow_le_of_logb_le {q L1 : ℕ} {Y : ℝ} (hq : 2 ≤ q) (hY : 0 < Y)
    (h : ⌈Real.logb q Y⌉₊ ≤ L1) : Y ≤ (q : ℝ) ^ L1 := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.logb q Y ≤ L1 := (Nat.le_ceil _).trans (by exact_mod_cast h)
  have := (Real.logb_le_iff_le_rpow hqr hY).mp h1
  rwa [Real.rpow_natCast] at this

theorem two_pow_ge_of_logb {M : ℕ} {P : ℝ} (hP : 0 < P) (h : ⌈Real.logb 2 P⌉₊ ≤ M) :
    P ≤ (2 : ℝ) ^ M := by
  have h1 : Real.logb 2 P ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast h)
  have := (Real.logb_le_iff_le_rpow (by norm_num) hP).mp h1
  rwa [Real.rpow_natCast] at this

theorem two_pow_mul_two_pow_le {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    (2 : ℝ) ^ M * 2 ^ M ≤ (q : ℝ) ^ (2 * M) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  calc (2 : ℝ) ^ M * 2 ^ M = 2 ^ (2 * M) := by rw [← pow_add]; congr 1; omega
    _ ≤ (q : ℝ) ^ (2 * M) := pow_le_pow_left₀ (by norm_num) hqr _

end StrongKDesign
