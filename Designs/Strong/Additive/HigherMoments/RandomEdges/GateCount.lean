import Designs.Model.MinCutDefsStatement
import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountTools
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.Design
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.RandomEdges.Architectures
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CompleteGraph

/-!
# Strong `k`-designs from random edges of a graph: gate counts

Proofs of the propositions named below. They are stated in the files `AnyGraph.lean` and `Architectures.lean` of the same
folder; the first of the two is `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean`.

## Main results

* **`randomEdgeExpansionConstCasc : RandomEdgeExpansionConstCasc`** and its corollaries `randomEdgeExpansionDegConstCasc`,
  **`randomEdgeAllToAllConstCasc`** (uniformly random pairs of sites) and `randomEdgeStarConstCasc`;
* **`randomEdgeDiamConstCasc`**.

## Proof

A strong 2-design with error `η = θ⁴/(160000 k⁶)`, `θ = min ε (1/4)`, is followed by the theorem for any connected
graph, `sErrLe_of_seed_polyK` (`PolynomialInK/Design.lean`): `2 T₁ + randomEdgePolyC q (E/c) rowA k n θ` gates have
strong `k`-error at most `θ`, if `T₁` gates have parallel `(1,1)`-error at most `η`. The 2-design counts are
`k2_iidLawW_reW` for expansion and `mc_seed` for bounded degree. The lemmas of `GateCountTools.lean` bound the sum.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## Edge expansion -/

/-- **Strong `k`-designs from random edges of a graph with edge expansion at least `h`.** -/
theorem randomEdgeExpansionConstCasc : RandomEdgeExpansionConstCasc := by
  intro q k hq hk n h ε G _ T hn hh hexp hε hε1 hT
  have hconn := me_connected hn hh hexp
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨-, hhE, hW⟩ := ex_cut_bounds hn hh hexp hc
  have hE := reE_pos hn hconn
  have hW0 : 0 ≤ (reE G : ℝ) / h := by positivity
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hS := (k2_iidLawW_reW hq hn hh hconn hexp (ex_seedErr_pos hθ0 hk) (ex_seedErr_le_one hθ0 hθ4 hk)
    (le_refl (reT2 n q (reE G) h (min ε (1 / 4) ^ 4 / (160000 * (k : ℝ) ^ 6))))).2
  refine (ApproxDesign.isStrongDesign_reW_iff hn hconn T k ε).2
    (sErrLe_mono (sErrLe_of_seed_polyK hq hk hn hθ0 hθ4 hconn hc hS (le_trans ?_ hT)) (min_le_left _ _))
  exact ex_count_le (le_trans (by norm_num) (le_randomEdgePolyC hq)) (mul_nonneg hW0 (ex_rowA_nonneg hk hn hε hε1))
    (ex_two_mul_reT2_le hk hn hE hh hhE hθ0 hθ4)
    (mul_le_mul_of_nonneg_right hW (ex_rowA_nonneg hk hn hθ0 (by linarith)))
    (by linarith only [mul_le_mul_of_nonneg_left (ex_rowA_min_le hk hn hε hε1) hW0])

/-! ## Corollaries -/

/-- **Bounded degree and edge expansion.** -/
theorem randomEdgeExpansionDegConstCasc : RandomEdgeExpansionDegConstCasc := by
  intro q k hq hk n d h ε G _ T hn hh hdeg hexp hε hε1 hT
  have hA := ex_rowA_nonneg hk hn hε hε1
  refine randomEdgeExpansionConstCasc q k hq hk n h ε G T hn hh hexp hε hε1 (le_trans ?_ hT)
  have h1 : 2 * (reE G : ℝ) ≤ n * d := by exact_mod_cast two_mul_reE_le hdeg
  have h2 : 2 * (reE G : ℝ) / h * rowA k n ε ≤ n * d / h * rowA k n ε :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hh.le) hA
  calc 2 * randomEdgePolyC q * ((reE G : ℝ) / h * rowA k n ε)
      = randomEdgePolyC q * (2 * (reE G : ℝ) / h * rowA k n ε) := by ring
    _ ≤ randomEdgePolyC q * (n * d / h * rowA k n ε) :=
        mul_le_mul_of_nonneg_left h2 (randomEdgePolyC_pos hq).le
    _ = randomEdgePolyC q * ((d : ℝ) / h * (n * rowA k n ε)) := by ring

/-- **Uniformly random pairs of sites**: the complete graph has edge expansion at least `n/2` and `n (n − 1)/2` edges. -/
theorem randomEdgeAllToAllConstCasc : RandomEdgeAllToAllConstCasc := by
  intro q k hq hk n ε T hn hε hε1 hT
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  rw [← ApproxDesign.randomEdgeLaw_reW_top hn]
  refine randomEdgeExpansionConstCasc q k hq hk n (n / 2) ε ⊤ T hn (by linarith only [hn0]) (me_expansion_top n) hε hε1
    (le_trans ?_ hT)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (ex_rowA_nonneg hk hn hε hε1))
    (mul_nonneg zero_le_two (randomEdgePolyC_pos hq).le)
  rw [reE_top, div_le_iff₀ (by linarith only [hn0])]
  linarith only [mul_pos hn0 hn0, hn0]

/-- **Random edges of a star.** -/
theorem randomEdgeStarConstCasc : RandomEdgeStarConstCasc := by
  intro q k hq hk n c ε T hn hε hε1 hT
  have hA := ex_rowA_nonneg hk hn hε hε1
  refine randomEdgeExpansionConstCasc q k hq hk n 1 ε (starGraph c) T hn one_pos (starGraph_expansion c) hε hε1
    (le_trans ?_ hT)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hA)
    (mul_nonneg zero_le_two (randomEdgePolyC_pos hq).le)
  rw [div_one, reE_starGraph]
  exact_mod_cast Nat.sub_le n 1

/-! ## Bounded degree and diameter -/

/-- **Random edges of a connected graph of maximum degree at most `q²`.** -/
theorem randomEdgeDiamConstCasc : RandomEdgeDiamConstCasc := by
  intro q k hq hk n ε G _ T hn hconn hdeg hε hε1 hT
  have hs0 : 0 ≤ mcS q := by linarith [(mcS_facts hq).2]
  have hP0 := (randomEdgePolyC_pos hq).le
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  obtain ⟨hc1, -, -⟩ := hc.bounds hconn
  have hE := reE_pos hn hconn
  have hE0 : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hθ0 : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hθ4 : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hD1 := mc_one_le_diam hn hconn
  have hη0 := ex_seedErr_pos hθ0 hk
  have hη1 := ex_seedErr_le_one hθ0 hθ4 hk
  have hS := (mc_seed hq hn hconn hdeg hη0 hη1 le_rfl).2
  refine (ApproxDesign.isStrongDesign_reW_iff hn hconn T k ε).2
    (sErrLe_mono (sErrLe_of_seed_polyK hq hk hn hθ0 hθ4 hconn hc hS (le_trans ?_ hT)) (min_le_left _ _))
  -- the numbers
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl2 := Real.log_two_gt_d9
  have hl : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith only [hl2]
  have ha : (11 : ℝ) / 4 ≤ k * Real.log (2 * k) := by
    have h1 : Real.log 4 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith only [hk2])
    have h2 : 2 * (11 / 8) ≤ (k : ℝ) * Real.log (2 * k) :=
      mul_le_mul hk2 (by linarith only [h1, e4, hl2]) (by norm_num) (by linarith only [hk2])
    linarith only [h2]
  have hD : (1 : ℝ) ≤ G.diam := by exact_mod_cast hD1
  have hN := mc_log_le_diam hn hconn hdeg
  have hK := ex_log_two_le_log hk
  have hX : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [le_div_iff₀ hε, one_mul])
  have hL : Real.log (1 / min ε (1 / 4)) ≤ Real.log (1 / ε) + 2 * Real.log 2 := by
    rw [← e4]
    exact ex_log_min_le hε hε1
  have hk0 : (k : ℝ) ≠ 0 := by linarith only [hk2]
  have eZ : Real.log (2 * k / ε) = Real.log 2 + Real.log k + Real.log (1 / ε) := by
    rw [show 2 * (k : ℝ) / ε = 2 * k * (1 / ε) by ring,
      Real.log_mul (mul_ne_zero two_ne_zero hk0) (one_div_pos.2 hε).ne', Real.log_mul two_ne_zero hk0]
  -- the 2-design
  have b1 := mc_rgT2Deg hq hn hE hD1 hη0 hη1
  have b2 := ex_log_inv_seedErr_le (k := k) hθ0 hk
  have b3 := ex_diam_seed_le hQ ha hD hN hl hK hX hL
  rw [← eZ] at b3
  have b4 : (rgT2Deg n q (q ^ 2) (reE G) G.diam (mcLm q) (min ε (1 / 4) ^ 4 / (160000 * (k : ℝ) ^ 6)) : ℝ) ≤
      mcS q * ((reE G : ℝ) * ((1 + (q : ℝ) ^ 2) * (k * Real.log (2 * k)) * (G.diam + Real.log (2 * k / ε)))) := by
    refine b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans ?_ b3) hE0) hs0)
    linarith only [b2]
  -- the rest of the circuit
  have b5 := ex_diam_log_le hQ hD hN hl hK hX hL
  rw [← eZ, ← ex_log_two_mul_div hk hn hθ0] at b5
  have b6 : (reE G : ℝ) / c * rowA k n (min ε (1 / 4)) ≤
      reE G * (k * Real.log (2 * k) * (2 * (1 + (q : ℝ) ^ 2) * (G.diam + Real.log (2 * k / ε)))) := by
    refine mul_le_mul (div_le_self hE0 (by exact_mod_cast hc1)) ?_
      (ex_rowA_nonneg hk hn hθ0 (by linarith only [hθ4])) hE0
    unfold rowA
    exact mul_le_mul_of_nonneg_left b5 (ex_mul_log_nonneg hk)
  have b7 := mul_le_mul_of_nonneg_left b6 hP0
  linarith only [b4, b7]

end StrongKDesign

end
