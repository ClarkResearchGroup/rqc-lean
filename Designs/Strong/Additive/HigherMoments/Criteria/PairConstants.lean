import Mathlib.Tactic.FieldSimp
import Designs.Constants.Basic

/-!
# The accuracy of the first 2-design and the pair-weight constants

`eta2 L D q k θ = midTmin k θ / (96 k³ n log q)`, `n = L^D`, is an accuracy of the first 2-design for which the bound
on the pair weights (`latPair_weight_le`, `Designs/KCopies/Step4PairsAreRare/TwoDesign.lean`) is small enough for the
recursion over
windows (`Drel_sweepSeq_le_qsector`, `Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean`). No operators
appear in this file.

## Main results

* `weight_const_le_midTmin`: for `η ≤ eta2` the weight bound `w₂ = (k²/2)(q^{-4ℓ} + η)`, `ℓ = midEll`, satisfies
  `96 k n log q · w₂ ≤ midTmin k θ`.
* `coh_const_le`: with `η = etaMid` the same weight bound is at most `midTmin k θ² / 4`.
* `two_mul_pairs_le`: `2 (r + 1)(r' + 1) ≤ k²/2` for `(r + 1) + (r' + 1) ≤ k`.
-/

noncomputable section

namespace StrongKDesign

section Const

variable {L D q k : ℕ} {θ : ℝ}

/-- **The two-design accuracy of the prefix needed by Lemma 5.2 in Prop 5.4**:
`eta2 = midTmin k θ / (96 k³ n log q)`, `n = L^D`. -/
def eta2 (L D q k : ℕ) (θ : ℝ) : ℝ := midTmin k θ / (96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q)

/-- **The weight constant of Prop 5.4.** For `η ≤ eta2 L D q k θ` and `ℓ = midEll L D q k θ`, the weight bound
`w₂ = (k²/2)(q^{-4ℓ} + η)` satisfies `96 k n log q · w₂ ≤ midTmin k θ` (`hwt` of
`Drel_sweepSeq_le_qsector`). -/
theorem weight_const_le_midTmin (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) {η : ℝ} (hη : η ≤ eta2 L D q k θ) :
    96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q *
      ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + η)) ≤ midTmin k θ := by
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set t := midTmin k θ
  have ht0 : 0 < t := midTmin_pos hθ
  have ht2 : t ≤ 1 / 2 := midTmin_le_half hθ hθ2
  have h64 : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := mul_le_midTmin_mul_pow_midEll hq hk hL hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (L : ℝ) ^ D := two_le_pow_sites hL hD
  have hlog0 : 0 < Real.log q := log_q_pos hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hℓ := one_le_midEll hq hk hL hD hθ hθ2
  have hlogX : Real.log q ≤ X := by
    have h1 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : (q : ℝ) ≤ X := by
      rw [hXdef]; exact le_self_pow₀ hq1 (by omega)
    linarith
  have hX0 : 0 < X := by positivity
  -- `X ≥ 128 k² n ≥ 2k`
  have hX2k : 2 * (k : ℝ) ≤ X := by
    have : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ X / 2 := by
      calc 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := h64
        _ ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right ht2 hX0.le
        _ = X / 2 := by ring
    nlinarith
  -- the Haar term: `48 k³ n log q / X⁴ ≤ t/2`
  have hA : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) ≤ t / 2 := by
    have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) =
        48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q / X ^ 4 := by
      field_simp
      norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) < (L : ℝ) ^ D := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    -- `48 k³ n log q ≤ 48 k³ n X ≤ 32 k² n X³ ≤ (t X) X³ / 2`
    have s1 : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q ≤ 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X :=
      mul_le_mul_of_nonneg_left hlogX (by positivity)
    have hXX : 2 * (k : ℝ) ≤ X ^ 2 := by nlinarith
    have s2 : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X ≤ 32 * (k : ℝ) ^ 2 * (L : ℝ) ^ D * X ^ 3 := by
      have : 48 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * X = 24 * ((k : ℝ) ^ 2 * (L : ℝ) ^ D * X) * (2 * k) := by ring
      rw [this]
      have hpos : 0 ≤ (k : ℝ) ^ 2 * (L : ℝ) ^ D * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hXX hpos]
    have s3 : 32 * (k : ℝ) ^ 2 * (L : ℝ) ^ D * X ^ 3 ≤ t / 2 * X ^ 4 := by
      have := mul_le_mul_of_nonneg_right h64 (show (0 : ℝ) ≤ X ^ 3 by positivity)
      nlinarith
    linarith
  -- the prefix term: `48 k³ n log q η ≤ t/2`
  have hB : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) ≤ t / 2 := by
    have hK : 0 < 96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q := by positivity
    have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) =
        (96 * (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q) * η / 2 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hη hK.le
    rw [eta2, mul_div_cancel₀ _ hK.ne'] at this
    linarith
  have e : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + η)) =
      96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * (1 / X ^ 4)) +
        96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * ((k : ℝ) ^ 2 / 2 * η) := by ring
  rw [e]
  linarith

/-- `2 (r + 1)(r' + 1) ≤ k²/2` for `(r + 1) + (r' + 1) ≤ k`. -/
theorem two_mul_pairs_le {r r' : ℕ} (h : r + 1 + (r' + 1) ≤ k) :
    2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) ≤ (k : ℝ) ^ 2 / 2 := by
  have h' : (r : ℝ) + 1 + ((r' : ℝ) + 1) ≤ k := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ (r : ℝ) + 1 + ((r' : ℝ) + 1) := by positivity
  nlinarith [sq_nonneg (((r : ℝ) + 1) - ((r' : ℝ) + 1)), mul_le_mul h' h' h0 (by linarith)]

/-- **The coherence weight constant** (Eisert, Step 2 of Theorem 2.2): with `η = etaMid L D q k θ` the weight bound
`(k²/2)(q^{-4ℓ} + η)`, `ℓ = midEll L D q k θ`, is at most `midTmin k θ² / 4`, the `τ` of
`cohLeR_of_pairWeightLe` (`Designs/Strong/Additive/HigherMoments/Criteria/Coherence.lean`, `h(τ) ≤ 2√τ = midTmin`). -/
theorem coh_const_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ midEll L D q k θ) ^ 4 + etaMid L D q k θ) ≤ midTmin k θ ^ 2 / 4 := by
  set X := (q : ℝ) ^ midEll L D q k θ with hXdef
  set t := midTmin k θ with htdef
  have ht0 : 0 < t := midTmin_pos hθ
  have h64 : 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D ≤ t * X := mul_le_midTmin_mul_pow_midEll hq hk hL hθ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (L : ℝ) ^ D := two_le_pow_sites hL hD
  have hlog : 1 / 2 ≤ Real.log q := half_le_log_q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hX1 : 1 ≤ X := one_le_pow₀ hq1
  have hX0 : 0 < X := by linarith
  -- `t² / 4 ≥ θ⁴ / 4^k`
  have hj : (4 : ℝ) ^ midJ k * 4 ^ midJ k ≤ 4 ^ k := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold midJ; omega)
  have hj0 : (0 : ℝ) < 4 ^ midJ k := by positivity
  have ht2 : θ ^ 4 / 4 ^ k ≤ t ^ 2 / 4 := by
    have e : t ^ 2 / 4 = θ ^ 4 / (4 ^ midJ k * 4 ^ midJ k) := by
      rw [htdef, midTmin, midT]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hj
  -- the Haar part: `(k²/2)/X⁴ ≤ t²/8`
  have hA : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) ≤ t ^ 2 / 8 := by
    have h1 : 128 * (k : ℝ) ^ 2 ≤ t * X := by nlinarith
    have h1' : 2 * (k : ℝ) ≤ t * X := by nlinarith
    have h2 : 4 * (k : ℝ) ^ 2 ≤ (t * X) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1' 2
      nlinarith
    have h3 : (t * X) ^ 2 ≤ t ^ 2 * X ^ 4 := by
      have : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the prefix part: `(k²/2) etaMid ≤ θ⁴/(2 · 4^k) ≤ t²/8`
  have hB : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ ≤ t ^ 2 / 8 := by
    have hkn : 2 ≤ (k : ℝ) * (L : ℝ) ^ D := by nlinarith
    have hknl : 1 ≤ (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have hK : 1 ≤ 64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by nlinarith
    have e : (k : ℝ) ^ 2 / 2 * etaMid L D q k θ =
        θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) := by
      unfold etaMid
      have : (0 : ℝ) < k := by linarith
      field_simp
    rw [e]
    have hθ4 : 0 ≤ θ ^ 4 / 4 ^ k := by positivity
    calc θ ^ 4 / 4 ^ k / (2 * (64 * (k : ℝ) * (L : ℝ) ^ D * Real.log q)) ≤ θ ^ 4 / 4 ^ k / 2 :=
          div_le_div_of_nonneg_left hθ4 (by norm_num) (by linarith)
      _ ≤ t ^ 2 / 8 := by linarith
  have e : (k : ℝ) ^ 2 / 2 * (1 / X ^ 4 + etaMid L D q k θ) =
      (k : ℝ) ^ 2 / 2 * (1 / X ^ 4) + (k : ℝ) ^ 2 / 2 * etaMid L D q k θ := by ring
  rw [e]
  linarith

end Const

end StrongKDesign

end
