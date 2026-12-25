import Designs.Model.MinCutDefsStatement
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.Cascade
import Designs.Strong.Additive.HigherMoments.RandomEdges.Design
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.Strong.Additive.HigherMoments.RandomEdges.Middle
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.RandomEdges.Architectures

/-!
# Strong `k`-designs from random edges of a graph through the cascade lift: proofs

Proofs of the propositions named below. They are stated in the files `AnyGraph.lean` and `Architectures.lean` of the same
folder; the first of the two is `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`.

## Main results

* `depthCasc_core`: if `T₂` gates have parallel error at most `θ` in the sector `(1,1)`, then
  `T ≥ 2 (C + 1) (T₂ + (E/c) (log n + log (1/θ)))` gates have strong `k`-error at most `θ`, with
  `C = mlMidCK q k ((q − 1)² / (q² + 1)) (maKCasc k)` and `c` the edge connectivity.
* **`randomEdgeExpansionConstCasc : RandomEdgeExpansionConstCasc`**, `randomEdgeExpansionDegConstCasc`,
  `randomEdgeAllToAllConstCasc`, `randomEdgeStarConstCasc` and **`randomEdgeDiamConstCasc`**.

## Proof

The middle `matchedLog_middleK` at accuracy `τ = β` and `K = maKCasc k` gives forward `k`-error `β` in every sector
after `⌈C S⌉` gates, `S = T₂ + (E/c) (log n + log (1/θ))`. The cascade lift `randomEdgeStrongOfParallel` with `j = 1`
turns `2 ⌈C S⌉ ≤ 2 (C + 1) S` gates into strong error `(4k + 2) √(2β) = θ`. The seed is the strong 2-design count at
`θ = min ε (1/4)` (`k2_iidLawW_reW` for expansion, `mc_seed` for bounded degree), and `S` is bounded with the lemmas of
`GateCountTools.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## The core: middle at accuracy `β`, then the cascade -/

/-- **Strong `k`-error `θ` from a `(1,1)`-sector seed at accuracy `θ`.** With `C = mlMidCK q k ((q − 1)² / (q² + 1))
(maKCasc k)`, `T ≥ 2 (C + 1) (T₂ + (E/c) (log n + log (1/θ)))` gates have strong `k`-error at most `θ`. -/
theorem depthCasc_core (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) ∧
    ∀ (n c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → IsMinCut G c →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ →
      2 * (mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k) + 1) *
          ((T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ))) ≤ T →
      SErrLe (iidLawW n q (reW G) T) k θ := by
  obtain ⟨hC, hmid⟩ := matchedLog_middleK hq hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)
    (maKCasc_nonneg k)
  refine ⟨hC, ?_⟩
  intro n c θ G _ T₂ T hn hθ hθ4 hconn hc hseed hT
  obtain ⟨hβ0, hβθ, hβK, hβe⟩ := casc_beta_facts hθ hθ4 k
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  have hE := reE_pos hn hconn
  have hw0 := reW_nonneg G
  have hw1 := sum_reW hE
  have hΛ := ma_log_n_nonneg n
  have hL := ma_log_four_le hθ hθ4
  obtain ⟨l1, -⟩ := ma_log_four
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hW1 : 1 ≤ (reE G : ℝ) / c := by
    rw [one_le_div hc0]
    exact_mod_cast hcE
  have hT₂ : (0 : ℝ) ≤ T₂ := Nat.cast_nonneg _
  have hS1 : 1 ≤ (T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) := by
    have h1 : 1 ≤ (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) :=
      one_le_mul_of_one_le_of_one_le hW1 (by linarith only [hΛ, hL, l1])
    linarith only [h1, hT₂]
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  set S : ℝ := (T₂ : ℝ) + (reE G : ℝ) / c * (Real.log n + Real.log (1 / θ)) with hS
  set β : ℝ := θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)
  have hF := hmid n c θ β G T₂ ⌈C * S⌉₊ hn hθ hθ4 hβ0 hβθ hβK hconn hc.1 hc1 hcE hseed (Nat.le_ceil _)
  have hCS : 0 ≤ C * S := (mul_pos hC (by linarith only [hS1])).le
  have h1 : (⌈C * S⌉₊ : ℝ) ≤ C * S + 1 := (Nat.ceil_lt_add_one hCS).le
  have h2 : ((2 * (1 * ⌈C * S⌉₊) : ℕ) : ℝ) ≤ T := by
    push_cast
    linarith only [h1, hS1, hT]
  have h := randomEdgeStrongOfParallel n q k (reW G) hw0 hw1 ⌈C * S⌉₊ 1 T β le_rfl hF (by exact_mod_cast h2)
  rwa [hβe] at h

/-! ## Edge expansion -/

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h`, through the cascade.** -/
theorem randomEdgeExpansionConstCasc : RandomEdgeExpansionConstCasc := by
  intro q k hq hk n h ε G _ T hn hh hexp hε hε1 hT
  obtain ⟨hC, hcore⟩ := depthCasc_core hq hk
  have hs := one_le_exSeedC q
  unfold middleC at hT
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨-, hhE, hW⟩ := ex_cut_bounds hn hh hexp hc
  have hE := reE_pos hn hconn
  have hΛ := ma_log_n_nonneg n
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ1 : min ε (1 / 4) ≤ 1 := (min_le_left _ _).trans hε1
  have hθ4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hS := (k2_iidLawW_reW hq hn hh hconn hexp hθ0 hθ1 (le_refl (reT2 n q (reE G) h (min ε (1 / 4))))).2
  refine (ApproxDesign.isStrongDesign_reW_iff hn hconn T k ε).2
    (sErrLe_mono (hcore n c _ G _ T hn hθ0 hθ4 hconn hc hS (le_trans ?_ hT)) (min_le_left _ _))
  have b1 := ex_reT2_le (q := q) hn hE hh hhE hθ0 hθ1
  have b2 := ex_log_le hn hε hε1
  have hW0 : 0 ≤ (reE G : ℝ) / h := by positivity
  have b3 := b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hW0)
    (by linarith only [hs] : 0 ≤ exSeedC q))
  have hX : 0 ≤ Real.log (1 / min ε (1 / 4)) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le.trans (ma_log_four_le hθ0 hθ4)
  have b4 : (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      reE G / h * (5 * Real.log (n / ε)) :=
    mul_le_mul hW (by linarith only [b2]) (by linarith only [hΛ, hX]) hW0
  have hsum : (reT2 n q (reE G) h (min ε (1 / 4)) : ℝ) +
      (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      5 * (exSeedC q + 1) * ((reE G : ℝ) / h * Real.log (n / ε)) := by
    linarith only [b3, b4]
  have h34 : exSeedC q = 34 := rfl
  have := mul_le_mul_of_nonneg_left hsum (by linarith only [hC] : (0 : ℝ) ≤ 2 * (C + 1))
  rw [h34] at this
  linarith only [this]

/-! ## Corollaries -/

/-- **Bounded degree and edge expansion, through the cascade.** -/
theorem randomEdgeExpansionDegConstCasc : RandomEdgeExpansionDegConstCasc := by
  intro q k hq hk n d h ε G _ T hn hh hdeg hexp hε hε1 hT
  have hC : 0 < 350 * middleC q k := mul_pos (by norm_num) (middleC_pos hq hk)
  have H := randomEdgeExpansionConstCasc q k hq hk
  refine H n h ε G T hn hh hexp hε hε1 (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) hT)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : (reE G : ℝ) ≤ d * n := by
    have h2 : reE G ≤ d * n := by
      have := two_mul_reE_le hdeg
      rw [mul_comm d n]
      omega
    exact_mod_cast h2
  calc (reE G : ℝ) / h * Real.log (n / ε) ≤ d * n / h * Real.log (n / ε) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hh.le) hL
    _ = d / h * (n * Real.log (n / ε)) := by ring

/-- **All-to-all random circuits, through the cascade.** -/
theorem randomEdgeAllToAllConstCasc : RandomEdgeAllToAllConstCasc := by
  intro q k hq hk n ε T hn hε hε1 hT
  have hC : 0 < 350 * middleC q k := mul_pos (by norm_num) (middleC_pos hq hk)
  have H := randomEdgeExpansionDegConstCasc q k hq hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  rw [← ApproxDesign.randomEdgeLaw_reW_top hn]
  refine H n (n - 1) (n / 2) ε ⊤ T hn (by positivity) (me_maxDeg_top n) (me_expansion_top n) hε hε1 (le_trans ?_ hT)
  rw [show (700 : ℝ) * middleC q k * (n * Real.log (n / ε)) = 350 * middleC q k * (2 * (n * Real.log (n / ε))) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC.le
  rw [div_le_iff₀ (by positivity)]
  exact me_top_ratio hn

/-- **Random edges of a star, through the cascade.** -/
theorem randomEdgeStarConstCasc : RandomEdgeStarConstCasc := by
  intro q k hq hk n c ε T hn hε hε1 hT
  have hC : 0 < 350 * middleC q k := mul_pos (by norm_num) (middleC_pos hq hk)
  have H := randomEdgeExpansionConstCasc q k hq hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  refine H n 1 ε (starGraph c) T hn one_pos (starGraph_expansion c) hε hε1 (le_trans ?_ hT)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hL) hC.le
  rw [div_one, reE_starGraph]
  exact_mod_cast Nat.sub_le n 1

/-! ## Bounded degree and diameter -/

/-- **Random edges of a connected graph of maximum degree at most `q²`, through the cascade.** -/
theorem randomEdgeDiamConstCasc : RandomEdgeDiamConstCasc := by
  intro q k hq hk n ε G _ T hn hconn hdeg hε hε1 hT
  obtain ⟨hC, hcore⟩ := depthCasc_core hq hk
  have hs := (mcS_facts hq).2
  have hs0 : 0 ≤ mcS q := by linarith
  unfold middleC at hT
  set C := mlMidCK q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) (maKCasc k)
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨hc1, -, -⟩ := hc.bounds hconn
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hΛ := ma_log_n_nonneg n
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ1 : min ε (1 / 4) ≤ 1 := (min_le_left _ _).trans hε1
  have hθ4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hD1 := mc_one_le_diam hn hconn
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast hD1
  have hS := (mc_seed hq hn hconn hdeg hθ0 hθ1 le_rfl).2
  refine (ApproxDesign.isStrongDesign_reW_iff hn hconn T k ε).2
    (sErrLe_mono (hcore n c _ G _ T hn hθ0 hθ4 hconn hc hS (le_trans ?_ hT)) (min_le_left _ _))
  have b1 := mc_rgT2Deg hq hn hE hD1 hθ0 hθ1
  have b2 := mc_log_le_diam hn hconn hdeg
  have b3 := ex_log_min_le hε hε1
  have hX : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hY : 0 ≤ Real.log (1 / min ε (1 / 4)) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le.trans (ma_log_four_le hθ0 hθ4)
  set X := Real.log (1 / ε)
  set D : ℝ := (G.diam : ℝ)
  have hq0 : 0 ≤ (q : ℝ) ^ 2 := by positivity
  have hqX : 0 ≤ (q : ℝ) ^ 2 * X := mul_nonneg hq0 hX
  have hqD : 0 ≤ (q : ℝ) ^ 2 * D := mul_nonneg hq0 (by linarith)
  have b4 : D + (Real.log n + Real.log (1 / min ε (1 / 4))) ≤ 3 * (1 + (q : ℝ) ^ 2) * (D + X) := by
    linarith [ma_log_four.2]
  have b5 : mcS q * ((reE G : ℝ) * (D + (Real.log n + Real.log (1 / min ε (1 / 4))))) ≤
      mcS q * ((reE G : ℝ) * (3 * (1 + (q : ℝ) ^ 2) * (D + X))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b4 hE0) hs0
  have b6 : (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      reE G * (3 * (1 + (q : ℝ) ^ 2) * (D + X)) :=
    mul_le_mul (div_le_self hE0 (by exact_mod_cast hc1)) (by linarith only [b4, hD]) (by linarith only [hΛ, hY])
      hE0
  have hsum : (rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) (min ε (1 / 4)) : ℝ) +
      (reE G : ℝ) / c * (Real.log n + Real.log (1 / min ε (1 / 4))) ≤
      (mcS q + 1) * ((reE G : ℝ) * (3 * (1 + (q : ℝ) ^ 2) * (D + X))) := by
    linarith only [b1, b5, b6]
  have := mul_le_mul_of_nonneg_left hsum (by linarith only [hC] : (0 : ℝ) ≤ 2 * (C + 1))
  linarith only [this]

end StrongKDesign

end
