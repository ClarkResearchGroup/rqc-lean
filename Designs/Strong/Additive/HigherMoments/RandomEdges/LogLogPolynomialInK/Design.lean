import Designs.CutBounds.CutFacts
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.BoundedDegree
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.CountBound
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.Design

/-!
# Strong `k`-designs from random edges: factor `log log n` and polynomial in `k`

The theorems of `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean` with the constant
`randomEdgeLogLogC q = 10¹³ (1 + log q)⁴`.

* `n ≥ 4 llK`: the middle theorem (`Middle.lean`) for `β = θ²/(2 (4k + 2)²)`, and the passage from parallel to adaptive
  queries (`randomEdgeStrongOfParallel` with one iteration, factor `2`).
* `3 ≤ n < 4 llK`: `sErrLe_of_seed_polyK`, where `log n` is of order `log (2k/θ)`.
* `n = 2`: one gate is Haar random.

## Main results

* **`randomEdgeSharpLogLog`** (separate terms), **`randomEdgeMatchedLogLogSum`**, **`randomEdgeMatchedLogLogPoly`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain

variable {n q k : ℕ} {θ : ℝ}

/-- The constant is at least `10¹³`. -/
theorem le_randomEdgeLogLogC (hq : 2 ≤ q) : (10 : ℝ) ^ 13 ≤ randomEdgeLogLogC q := by
  have h1 : (1 : ℝ) ≤ (1 + Real.log q) ^ 4 := one_le_pow₀ (by linarith [log_nonneg_of_two_le hq])
  unfold randomEdgeLogLogC
  linarith

/-- `1 ≤ 1 + log (1 + log n)`. -/
theorem one_le_logLog (n : ℕ) : 1 ≤ 1 + Real.log (1 + Real.log n) := by
  have h := Real.log_nonneg (by linarith [Real.log_natCast_nonneg n] : 1 ≤ 1 + Real.log n)
  linarith

/-- **From two counts of 2-designs to a strong `k`-design.** `T₁` gates have `(1,1)` error `θ⁴/(160000 k⁶)`, and `T₂`
gates have `(2,0)` error `1/4`. Only `T₂` is multiplied by `1 + log (1 + log n)`. -/
theorem sErrLe_of_seed_logLog (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {c : ℕ} (hc : IsMinCut G c) {T₁ T₂ T : ℕ}
    (hseed : ParErrLe (iidLawW n q (reW G) T₁) 1 1 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)))
    (h2 : ParErrLe (iidLawW n q (reW G) T₂) 2 0 (1 / 4))
    (hT : 2 * (T₁ : ℝ) + randomEdgeLogLogC q * (k * Real.log (2 * k) *
      ((1 + Real.log (1 + Real.log n)) * T₂ + (reE G : ℝ) / c * Real.log (2 * k / θ))) ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hC := le_randomEdgeLogLogC hq
  have hC0 : 0 ≤ randomEdgeLogLogC q := by linarith only [hC]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_le_log_two_mul hk
  have hkL : (1 : ℝ) ≤ k * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) hL
  have hLL := one_le_logLog n
  have he : 0 ≤ (reE G : ℝ) / c := by positivity
  have hLθ : 0 ≤ Real.log (2 * k / θ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith only [hk2, hθ4])
  have hT₂ : (1 : ℝ) ≤ T₂ := by
    exact_mod_cast one_le_of_parErrLe hq hn hw0 hw1 (by norm_num) h2
  rcases hn.eq_or_lt with h2n | h3
  · -- two sites: one gate is Haar
    subst h2n
    have h6 : (1 : ℝ) ≤ (1 + Real.log (1 + Real.log (2 : ℕ))) * T₂ + (reE G : ℝ) / c * Real.log (2 * k / θ) := by
      have := one_le_mul_of_one_le_of_one_le hLL hT₂
      linarith only [this, mul_nonneg he hLθ]
    have h7 : (1 : ℝ) ≤ T := by
      have h8 := one_le_mul_of_one_le_of_one_le (by linarith only [hC] : (1 : ℝ) ≤ randomEdgeLogLogC q)
        (one_le_mul_of_one_le_of_one_le hkL h6)
      linarith only [h8, hT, Nat.cast_nonneg (α := ℝ) T₁]
    exact mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h7)
  · obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
    obtain ⟨hβ0, hβθ, -, hβ⟩ := casc_beta_facts hθ hθ4 k
    by_cases hK : 4 * llK q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))
        ((θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / 16) n ≤ n
    · -- many sites
      obtain ⟨hXc, hX⟩ := X_of_design hq h3 hconn hc hc1 h2
      rw [← reE_eq_card_edgeFinset] at hXc
      have hcount := two_mul_llTail_le hq hk hθ hθ4 (n := n) h3 hc1 hcE hXc
      rw [mul_div_cancel_left₀ (T₂ : ℝ) (by norm_num : (256 : ℝ) ≠ 0)] at hcount
      have hseed' := parErrLe_mono hseed (seed_accuracy_le hθ hk)
      set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
      have hM := aFwdLe_of_seed_logLog hq hk h3 hconn hc hXc hX hβ0 (by linarith only [hβθ, hθ4]) hK hseed' le_rfl
      set N : ℕ := llTail q k (reE G) c n (256 * (T₂ : ℝ)) β
      have h2M : 2 * (1 * (T₁ + N)) ≤ T := by
        have h4 : ((2 * (1 * (T₁ + N)) : ℕ) : ℝ) ≤ T := by
          push_cast
          linarith only [hcount, hT]
        exact_mod_cast h4
      have h := randomEdgeStrongOfParallel n q k (reW G) hw0 hw1 _ 1 T β le_rfl hM h2M
      rwa [hβ] at h
    · -- few sites
      refine sErrLe_of_seed_polyK hq hk hn hθ hθ4 hconn hc hseed (le_trans ?_ hT)
      have h5 := mul_le_mul_of_nonneg_left (polyC_mul_rowA_le_of_lt hq hk hθ hθ4 hn (not_le.1 hK)) he
      have h6 : 0 ≤ randomEdgeLogLogC q * (k * Real.log (2 * k) * ((1 + Real.log (1 + Real.log n)) * T₂)) :=
        mul_nonneg hC0 (mul_nonneg (by linarith only [hkL])
          (mul_nonneg (by linarith only [hLL]) (by linarith only [hT₂])))
      linarith only [h5, h6]

/-- The arithmetic behind the matched count: `ρ` repetitions of the 2-design of `S` gates as a seed, and `e z ≤ 24 S`
for `e = E/c`, `z = log (1/θ)`. -/
theorem matched_logLog_arith {C k L LL e z S ρ : ℝ} (hC : 72 ≤ C) (hkL : 1 ≤ k * L) (hL : 1 ≤ L) (hLL : 0 ≤ LL)
    (he : 0 ≤ e) (hz : 1 ≤ z) (hS : 0 ≤ S) (hρ : 2 * ρ ≤ 72 * L) (hlow : e * z ≤ 24 * S) :
    2 * (ρ * S) + C * (k * L * (LL * S + e * (L + z))) ≤ 50 * C * (k * L) * (LL + L) * S := by
  have h2 : e ≤ 24 * S := (le_mul_of_one_le_right he hz).trans hlow
  -- `e (L + z) ≤ 48 L S`
  have h3 : e * (L + z) ≤ 48 * (L * S) := by
    have a1 := mul_le_mul_of_nonneg_right h2 (by linarith only [hL] : 0 ≤ L)
    have a2 : S ≤ L * S := le_mul_of_one_le_left hS hL
    linarith only [a1, a2, hlow]
  -- the seed: `2 ρ S ≤ 72 L S ≤ C k L (L S)`
  have hLS : 0 ≤ L * S := mul_nonneg (by linarith only [hL]) hS
  have h4 := mul_le_mul_of_nonneg_right hρ hS
  have h5 : 72 * (L * S) ≤ C * (k * L) * (L * S) := by
    refine mul_le_mul_of_nonneg_right ?_ hLS
    have := mul_le_mul_of_nonneg_left hkL (by linarith only [hC] : 0 ≤ C)
    linarith only [this, hC]
  have hCk : 0 ≤ C * (k * L) := mul_nonneg (by linarith only [hC]) (by linarith only [hkL])
  have h6 := mul_le_mul_of_nonneg_left h3 hCk
  have h7 : 0 ≤ C * (k * L) * (LL * S) := mul_nonneg hCk (mul_nonneg hLL hS)
  have h8 := mul_nonneg hCk hLS
  linarith only [h4, h5, h6, h7, h8]

/-- **From the parallel 2-error in every sector to a strong design of the same error**: the two terms
`1 + log (1 + log n)` and `log (2k)` are added. -/
theorem matchedLogLogSum_of_aFwdLe (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) {T₂ T : ℕ}
    (hA : AFwdLe (iidLawW n q (reW G) T₂) 2 θ)
    (hT : 50 * randomEdgeLogLogC q * (k * Real.log (2 * k)) *
      ((1 + Real.log (1 + Real.log n)) + Real.log (2 * k)) * (T₂ : ℝ) ≤ T) :
    SErrLe (iidLawW n q (reW G) T) k θ := by
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hC := le_randomEdgeLogLogC hq
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_le_log_two_mul hk
  have hkL : (1 : ℝ) ≤ k * Real.log (2 * k) := one_le_mul_of_one_le_of_one_le (by linarith only [hk2]) hL
  have hLL := one_le_logLog n
  have h20 := hA 2 0 (by omega)
  have hT₂ : (1 : ℝ) ≤ T₂ := by
    exact_mod_cast one_le_of_parErrLe hq hn hw0 hw1 (by linarith only [hθ4]) h20
  rcases hn.eq_or_lt with h2n | h3
  · -- two sites: one gate is Haar
    subst h2n
    have h7 : (1 : ℝ) ≤ T := by
      refine le_trans ?_ hT
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hkL) (by linarith only [hLL, hL])) hT₂
    exact mc_two_sites hw0 hw1 hθ.le (by exact_mod_cast h7)
  · obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
    have he : 0 ≤ (reE G : ℝ) / c := by positivity
    have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
      obtain ⟨-, A, hA1, hA2, hcard⟩ := hc
      exact graph_log_lower_of_parErrLe hq h3 hA1 hA2 hcard hθ4 h20
    have hη0 : 0 < θ ^ 4 / (160000 * (k : ℝ) ^ 6) := by positivity
    have hη1 : θ ^ 4 / (160000 * (k : ℝ) ^ 6) < 1 := by
      rw [div_lt_one (by positivity)]
      have h4 : θ ^ 4 ≤ 1 := pow_le_one₀ hθ.le (by linarith only [hθ4])
      have h5 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hk2])
      linarith only [h4, h5]
    set R : ℕ := maReps θ (θ ^ 4 / (160000 * (k : ℝ) ^ 6))
    have hseed : ParErrLe (iidLawW n q (reW G) (R * T₂)) 1 1 (θ ^ 4 / (160000 * (k : ℝ) ^ 6)) :=
      parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA 1 1 (by omega)) (one_le_maReps hθ hθ4 hη0 hη1) le_rfl)
        (maReps_spec hθ hθ4 hη0 le_rfl)
    refine sErrLe_of_seed_logLog hq hk hn hθ hθ4 hconn hc hseed (parErrLe_mono h20 hθ4) (le_trans ?_ hT)
    have hR : 2 * (R : ℝ) ≤ 54 + 18 * Real.log k := two_mul_maReps_le hk hθ hθ4
    have hlk : Real.log k ≤ Real.log (2 * k) :=
      Real.log_le_log (by linarith only [hk2]) (by linarith only [hk2])
    have hθ1 : 1 ≤ Real.log (1 / θ) := by linarith only [ma_log_four_le hθ hθ4, ma_log_four.1]
    have hsplit : Real.log (2 * k / θ) = Real.log (2 * k) + Real.log (1 / θ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by linarith only [hk2] : (0 : ℝ) < 2 * k).ne' (one_div_pos.2 hθ).ne']
    rw [hsplit, Nat.cast_mul]
    exact matched_logLog_arith (by linarith only [hC]) hkL hL (by linarith only [hLL]) he hθ1 (by linarith only [hT₂])
      (by linarith only [hR, hlk, hL]) (by linarith only [hlow])

/-- **Separate terms.** Only the count of the 2-design of constant error is multiplied by `1 + log (1 + log n)`. -/
theorem randomEdgeSharpLogLog : RandomEdgeSharpLogLog := by
  intro q k hq hk n c θ G _ T₁ T₂ T hn hθ hθ4 hconn hc hS₁ hS₂ hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (sErrLe_of_seed_logLog hq hk hn hθ hθ4 hconn hc
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS₁ 1 1 (by omega))
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS₂ 2 0 (by omega)) hT)

/-- **From a 2-design to a `k`-design of the same error**, with `log log n` and `log (2k)` added. -/
theorem randomEdgeMatchedLogLogSum : RandomEdgeMatchedLogLogSum := by
  intro q k hq hk n θ G _ T₂ T hn hθ hθ4 hconn hS hT
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (matchedLogLogSum_of_aFwdLe hq hk hn hθ hθ4 hconn
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

/-- **From a 2-design to a `k`-design of the same error**: `T_k ≤ C(q) k log²(2k) (1 + log (1 + log n)) T₂`. -/
theorem randomEdgeMatchedLogLogPoly : RandomEdgeMatchedLogLogPoly := by
  intro q k hq hk n θ G _ T₂ T hn hθ hθ4 hconn hS hT
  refine randomEdgeMatchedLogLogSum q k hq hk n θ G T₂ T hn hθ hθ4 hconn hS (le_trans ?_ hT)
  have hC := le_randomEdgeLogLogC hq
  have hL := one_le_log_two_mul hk
  have hLL := one_le_logLog n
  have h1 : (1 + Real.log (1 + Real.log n)) + Real.log (2 * k) ≤
      2 * (Real.log (2 * k) * (1 + Real.log (1 + Real.log n))) := by
    have a1 := le_mul_of_one_le_left (by linarith only [hLL] : 0 ≤ 1 + Real.log (1 + Real.log n)) hL
    have a2 := le_mul_of_one_le_right (by linarith only [hL] : 0 ≤ Real.log (2 * k)) hLL
    linarith only [a1, a2]
  have h2 : 0 ≤ 50 * randomEdgeLogLogC q * (k * Real.log (2 * k)) :=
    mul_nonneg (by linarith only [hC]) (mul_nonneg (Nat.cast_nonneg k) (by linarith only [hL]))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (Nat.cast_nonneg (α := ℝ) T₂)
  linarith only [h3]

end StrongKDesign

end
