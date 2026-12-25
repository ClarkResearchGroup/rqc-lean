import Misc.Designs.StrongKDesign.RandomEdge.AllToAllWitnessStatement
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const

/-!
# Constants of the single-log all-to-all theorem

This file holds the part of `Designs/Strong/Additive/HigherMoments/Criteria/WitnessLength.lean` that only superseded
results use.

Arithmetic facts about the constants of `Misc/Designs/StrongKDesign/RandomEdge/AllToAllWitnessStatement.lean` (`witW`,
`witM1`, `witM`,
`witKleaf`, `witGamma`, `witA`, `witNord`, `Nwit`, `etaWit`), proved from
`Misc/Designs/StrongKDesign/RandomEdge/Annealed/Const.lean` and the
constants of `Designs/Constants/PathFactor.lean`. No operators appear in this file.

## Main results

* `witW_eq`, `witGamma_eq`: `witW = pfW` and `witGamma = pfGamma` (by `rfl`); `witGamma_le : witGamma ≤ 281/100`;
* `four_mul_pairs_pow_le : (4 (r + 1)(r' + 1))^M ≤ k^(2M)`;
* `le_two_pow_witM`, `half_pow_witM_le : (1/2)^witM ≤ tmin / (256 k n log q)`, `one_le_witM`;
* `witKleaf_ge_four`, `witA_nonneg`, `pfKleaf_le_witKleaf : pfKleaf ≤ 3 witKleaf`,
  `pfCpath_mul_le_witA : pfCpath (n − 1) ≤ witA`, and
  `witEdge_weight_le_witA : (9/4) Kw (M (m₁ − 1) + 2 Γ (N − 1)(m₁ + 1)) ≤ witA` for `N ≤ n`;
* `etaWit_pos`, `etaWit_le_one`, `etaWit_le_etaArb`, `pow_mul_etaWit_le : k^(2M) etaWit ≤ tmin / (256 k n log q)`;
* `bad_const_le : 9 Γ k n log q · ((1/2)^M + k^(2M) etaWit + δ) ≤ tmin / 2` for `δ ≤ tmin / (256 k n log q)`
  (`27 · 2.81 / 256 < 1/2`), and `bad_const_le_of_le` for a weight below that sum;
* `le_witNord`, `witNord_le_Nwit`: the gate counts.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## The overlap and the bisection constant -/

theorem witW_eq : witW q k = pfW q k := rfl

theorem witGamma_eq : witGamma = pfGamma := rfl

theorem five_le_witW : 5 ≤ witW q k := le_max_left _ _

theorem witGamma_pos : 0 < witGamma := Real.exp_pos _

theorem witGamma_le : witGamma ≤ 281 / 100 := by
  rw [witGamma_eq]
  exact pfGamma_le.trans (by norm_num)

/-! ## The block size `witM1` -/

/-- `(4 π)^M ≤ k^(2M)` for the number `π = (r + 1)(r' + 1)` of pairs of a sector with `r + 1 + (r' + 1) ≤ k`. -/
theorem four_mul_pairs_pow_le {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) (M : ℕ) :
    (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1))) ^ M ≤ (k : ℝ) ^ (2 * M) := by
  have hk : (r : ℝ) + 1 + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ (r : ℝ) + 1 + ((r' : ℝ) + 1) := by positivity
  have h2 : ((r : ℝ) + 1 + ((r' : ℝ) + 1)) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ h0 hk 2
  have h1 : 4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) ≤ (k : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((r : ℝ) - r')]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h1 M

/-- Room for the two witness families: from the second part of `witLarge`, `2 M m₁ + 5 ≤ n` with the product
`M m₁` as one term. -/
theorem witM_mul_witM1_add_le (h : 2 * witM n q k θ * witM1 q k + witW q k ≤ n) :
    witM n q k θ * witM1 q k + (witM n q k θ * witM1 q k + 5) ≤ n := by
  have h5 := five_le_witW (q := q) (k := k)
  have e : 2 * witM n q k θ * witM1 q k = witM n q k θ * witM1 q k + witM n q k θ * witM1 q k := by ring
  omega

/-! ## The number of blocks `witM` -/

theorem le_witDen (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) : 256 ≤ 256 * (k : ℝ) * (n : ℝ) * Real.log q := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlq := half_le_log_q hq
  calc (256 : ℝ) = 256 * 1 * 2 * (1 / 2) := by norm_num
    _ ≤ 256 * (k : ℝ) * (n : ℝ) * Real.log q := by gcongr

theorem witDen_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) : 0 < 256 * (k : ℝ) * (n : ℝ) * Real.log q :=
  lt_of_lt_of_le (by norm_num) (le_witDen hq hk hn)

/-- `256 k n log q / tmin ≤ 2^M`: the defining property of `M = witM`. -/
theorem le_two_pow_witM (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ ≤ (2 : ℝ) ^ witM n q k θ := by
  have hX : 0 < 256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ :=
    div_pos (witDen_pos hq hk hn) (midTmin_pos hθ)
  calc 256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ
      = (2 : ℝ) ^ Real.logb 2 (256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hX).symm
    _ ≤ (2 : ℝ) ^ ((witM n q k θ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ witM n q k θ := Real.rpow_natCast _ _

/-- `2^{−M} ≤ tmin / (256 k n log q)`. -/
theorem half_pow_witM_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) :
    (1 / 2 : ℝ) ^ witM n q k θ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := by
  have hX : 0 < 256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ :=
    div_pos (witDen_pos hq hk hn) (midTmin_pos hθ)
  have h := le_two_pow_witM (θ := θ) hq hk hn hθ
  calc (1 / 2 : ℝ) ^ witM n q k θ = 1 / (2 : ℝ) ^ witM n q k θ := by rw [_root_.one_div_pow]
    _ ≤ 1 / (256 * (k : ℝ) * (n : ℝ) * Real.log q / midTmin k θ) := one_div_le_one_div_of_le hX h
    _ = midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := by rw [one_div_div]

theorem one_le_witM (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    1 ≤ witM n q k θ := by
  by_contra hc
  have h0 : witM n q k θ = 0 := by omega
  have h := le_two_pow_witM (θ := θ) hq hk hn hθ
  rw [h0, pow_zero, div_le_iff₀ (midTmin_pos (k := k) hθ)] at h
  have ht := midTmin_le_half (k := k) hθ hθ2
  have hden := le_witDen hq hk hn
  linarith

/-! ## The rate `witA` -/

theorem witKleaf_ge_four (hq : 2 ≤ q) (hΔ : 0 < Δ) : 4 ≤ witKleaf q k Δ := by
  unfold witKleaf
  have : 0 ≤ Real.log q := (log_q_pos hq).le
  have : 0 ≤ (12 * (k : ℝ) * ((11 * witW q k + witM1 q k : ℕ) : ℝ) * Real.log q + 3) / Δ := by positivity
  linarith

theorem witA_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ witA n q k Δ θ := by
  unfold witA
  have hK := witKleaf_ge_four (k := k) hq hΔ
  have hG : 0 ≤ witGamma := witGamma_pos.le
  have h1 : 0 ≤ 2 * witGamma * ((witM1 q k : ℝ) + 1) * (n : ℝ) + (witM n q k θ : ℝ) * (witM1 q k : ℝ) :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (by positivity)) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h1

/-- The weight of the edge template of the `Q`-sector static inequality: for a prefix of `N ≤ n` positions,
`(9/4) Kw (M (m₁ − 1) + 2 Γ (N − 1)(m₁ + 1)) ≤ witA`. -/
theorem witEdge_weight_le_witA (hq : 2 ≤ q) (hΔ : 0 < Δ) {N : ℕ} (hN : N ≤ n) :
    9 / 4 * witKleaf q k Δ * ((witM n q k θ : ℝ) * ((witM1 q k : ℝ) - 1) +
      2 * witGamma * ((N : ℝ) - 1) * ((witM1 q k : ℝ) + 1)) ≤ witA n q k Δ θ := by
  unfold witA
  have hK := witKleaf_ge_four (k := k) hq hΔ
  have hG : 0 ≤ witGamma := witGamma_pos.le
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hM : (0 : ℝ) ≤ (witM n q k θ : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (witM1 q k : ℝ) := Nat.cast_nonneg _
  have h1 : (witM n q k θ : ℝ) * ((witM1 q k : ℝ) - 1) ≤ (witM n q k θ : ℝ) * (witM1 q k : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  have hc : 0 ≤ 2 * witGamma * ((witM1 q k : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hG) (by linarith)
  have h3 : 2 * witGamma * ((witM1 q k : ℝ) + 1) * ((N : ℝ) - 1) ≤
      2 * witGamma * ((witM1 q k : ℝ) + 1) * (n : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hc
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

private theorem div_add_le_aux {a b D : ℝ} (hD : 0 < D) (h : a ≤ 3 * b) : a / D + 4 ≤ 3 * (b / D + 4) := by
  have h1 := div_le_div_of_nonneg_right h hD.le
  rw [mul_div_assoc] at h1
  linarith

/-- The leaf constant of the path factorization is at most three times the witness block constant
(`256 ≤ 3 · 132`, `8 ≤ 3 · 3`). -/
theorem pfKleaf_le_witKleaf (hq : 2 ≤ q) (hΔ : 0 < Δ) : pfKleaf q k Δ ≤ 3 * witKleaf q k Δ := by
  have hkl : 0 ≤ (k : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg _) (log_q_pos hq).le
  have hw : (0 : ℝ) ≤ (pfW q k : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (witM1 q k : ℝ) := Nat.cast_nonneg _
  have hnum : 32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8 ≤
      3 * (12 * (k : ℝ) * ((11 * witW q k + witM1 q k : ℕ) : ℝ) * Real.log q + 3) := by
    rw [witW_eq]
    push_cast
    nlinarith [mul_nonneg hkl hw, mul_nonneg hkl hm]
  unfold pfKleaf witKleaf
  exact div_add_le_aux hΔ hnum

/-- The rate of the ordinary sectors, `pfCpath (n − 1)`, is at most `witA`. -/
theorem pfCpath_mul_le_witA (hq : 2 ≤ q) (hΔ : 0 < Δ) :
    pfCpath q k Δ * ((n : ℝ) - 1) ≤ witA n q k Δ θ := by
  have hK := witKleaf_ge_four (k := k) hq hΔ
  have hP := pfKleaf_le_witKleaf (k := k) hq hΔ
  have hP0 := pfKleaf_ge_four (k := k) (show 1 ≤ q by omega) hΔ
  have hG : 0 ≤ witGamma := witGamma_pos.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (2 : ℝ) ≤ (witM1 q k : ℝ) := by exact_mod_cast two_le_witM1
  have hM : (0 : ℝ) ≤ (witM n q k θ : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ witKleaf q k Δ := by linarith
  have hGn : 0 ≤ witGamma * (n : ℝ) := mul_nonneg hG hn0
  have hPG : 0 ≤ pfKleaf q k Δ * witGamma := mul_nonneg (by linarith) hG
  have h2 : pfKleaf q k Δ * (witGamma * (n : ℝ)) ≤ 3 * witKleaf q k Δ * (witGamma * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hP hGn
  have ha : 0 ≤ witKleaf q k Δ * (witGamma * (n : ℝ)) := mul_nonneg hK0 hGn
  have hb : 0 ≤ witKleaf q k Δ * ((witM n q k θ : ℝ) * (witM1 q k : ℝ)) :=
    mul_nonneg hK0 (mul_nonneg hM (by linarith))
  have hc : 0 ≤ witKleaf q k Δ * (witGamma * (n : ℝ)) * ((witM1 q k : ℝ) - 2) :=
    mul_nonneg ha (by linarith)
  unfold pfCpath witA
  rw [← witGamma_eq]
  linarith

/-! ## The accuracy `etaWit` -/

theorem etaWit_le_etaArb : etaWit n q k θ ≤ etaArb n q k θ := min_le_left _ _

theorem etaWit_le_div : etaWit n q k θ ≤
    midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q * (k : ℝ) ^ (2 * witM n q k θ)) := min_le_right _ _

theorem etaWit_pos (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) : 0 < etaWit n q k θ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold etaWit
  exact lt_min (etaArb_pos hq hk hn hθ)
    (div_pos (midTmin_pos hθ) (mul_pos (witDen_pos hq hk hn) (pow_pos hk0 _)))

theorem etaWit_le_one (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    etaWit n q k θ ≤ 1 :=
  etaWit_le_etaArb.trans (etaArb_le_one hq hk hn hθ hθ2)

/-- `k^(2M) etaWit ≤ tmin / (256 k n log q)`. -/
theorem pow_mul_etaWit_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := by
  have hden := witDen_pos hq hk hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp : (0 : ℝ) < (k : ℝ) ^ (2 * witM n q k θ) := pow_pos hk0 _
  have h := (le_div_iff₀ (mul_pos hden hp)).mp (etaWit_le_div (n := n) (q := q) (k := k) (θ := θ))
  rw [le_div_iff₀ hden]
  linarith

/-! ## The additive constant of the `Q`-sector engine -/

private theorem bad_aux {G a b L t c w : ℝ} (hG0 : 0 ≤ G) (hG : G ≤ 281 / 100) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (hc : c * (256 * a * b * L) = t) (hw : w ≤ 3 * c) :
    9 * G * a * b * L * w ≤ t / 2 := by
  have hcoef : 0 ≤ 9 * G * a * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG0) ha) hb) hL
  have h1 := mul_le_mul_of_nonneg_left hw hcoef
  have h2 : G * (c * (256 * a * b * L)) = G * t := by rw [hc]
  have h3 : G * t ≤ 281 / 100 * t := mul_le_mul_of_nonneg_right hG ht
  linarith

/-- The additive constant of the engine is at most `tmin / 2` for every weight `w` below
`2^{−M} + k^{2M} etaWit + δ` with `δ ≤ tmin / (256 k n log q)`: `9 Γ k n log q · w ≤ tmin / 2`. -/
theorem bad_const_le_of_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) {w δ : ℝ}
    (hδ : δ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q))
    (hw : w ≤ (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ + δ) :
    9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q * w ≤ midTmin k θ / 2 := by
  have h1 := half_pow_witM_le (θ := θ) hq hk hn hθ
  have h2 := pow_mul_etaWit_le (θ := θ) hq hk hn
  have hc : midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) * (256 * (k : ℝ) * (n : ℝ) * Real.log q) =
      midTmin k θ := div_mul_cancel₀ _ (witDen_pos hq hk hn).ne'
  have hw' : w ≤ 3 * (midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q)) :=
    calc w ≤ (1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ + δ := hw
      _ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) +
            midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) +
            midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q) := add_le_add (add_le_add h1 h2) hδ
      _ = 3 * (midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q)) := by ring
  exact bad_aux witGamma_pos.le witGamma_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (log_q_pos hq).le
    (midTmin_pos hθ).le hc hw'

/-- `9 Γ k n log q · (2^{−M} + k^{2M} etaWit + δ) ≤ tmin / 2` for `δ ≤ tmin / (256 k n log q)`: each of the three
terms is at most `tmin / (256 k n log q)` and `27 Γ / 256 ≤ 27 · 2.81 / 256 < 1/2`. -/
theorem bad_const_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) {δ : ℝ}
    (hδ : δ ≤ midTmin k θ / (256 * (k : ℝ) * (n : ℝ) * Real.log q)) :
    9 * witGamma * (k : ℝ) * (n : ℝ) * Real.log q *
      ((1 / 2 : ℝ) ^ witM n q k θ + (k : ℝ) ^ (2 * witM n q k θ) * etaWit n q k θ + δ) ≤ midTmin k θ / 2 :=
  bad_const_le_of_le hq hk hn hθ hδ le_rfl

/-! ## Gate counts -/

theorem le_witNord : (1 + witA n q k Δ θ) * arbLam n q k θ ≤ witNord n q k Δ θ := Nat.le_ceil _

theorem witNord_le_Nwit : witNord n q k Δ θ ≤ Nwit n q k Δ θ := Nat.le_add_right _ _

end StrongKDesign
