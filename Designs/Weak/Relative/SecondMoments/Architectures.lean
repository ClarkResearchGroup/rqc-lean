import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Designs.Weak.Relative.SecondMoments.CriterionProof
import Results.Weak.Relative.SecondMoments

/-!
# Weak 2-designs with relative error, architecture by architecture: proofs

Proofs of `ArchitecturesStatement.lean`. The theorem for fixed schedules is `relErr_of_windows`
(`Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge.lean`), which comes from `BlockEquilibration.designCorollary`.
The others are corollaries of `relativeCriterion` and of a lower bound on the crossing rate of a block: `c/2` for one
random edge whose cuts have weight at least `c`, `p` for a connected list whose gates are present with probability `p`.
These two inputs are stated
for two copies; `relErr_iff_weakRelLe` and `moment_iff_weakRelLe` (`Designs/Operational/RelativeForms.lean`) turn them
into `WeakRelLe _ 2 ε`, which is `IsRelativeDesign _ 2 ε` by `Designs/Operational/Relative.lean`.

## Main results

* `relativeDesignFixedSchedule`: fixed schedules with enough connected windows.
* `relativeDesignBlocks`: `(10/κ) log (16 q n²/ε)` blocks of crossing rate at least `κ`, for every `q`.
* `relativeDesignEdges`, `relativeDesignTree`, `relativeDesignAllToAll`: random edges.
* `relativeDesignThinned`: gates that are present at random.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign

variable {n q : ℕ}

/-- **Connected windows, on every architecture**: the proof of `RelativeDesignFixedSchedule`. -/
theorem relativeDesignFixedSchedule : RelativeDesignFixedSchedule := by
  intro n q L R S ε hq hn hε hε1 hW hR
  have h : sameTypeCount n q ε ≤ R := hR
  exact (isRelativeDesign_circuitLaw_iff (by omega) S 2 ε).2
    ((relErr_iff_weakRelLe (q := q) (by omega) S ε).1 (relErr_of_windows hn hq hε hε1 hW h))

/-- `log (2 n μ²/ε) + ((q+1)/(q-1))² log (5.4 q² n²/((q-1)² ε)) + 2 ≤ 10 log (16 q n²/ε)`, with `x = q`, `y = n`. -/
private theorem rate_le {x y ε : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    log (2 * y * (x ^ 2 * (x ^ 2 + 1) / 2 - 1) ^ 2 / ε) +
      ((x + 1) / (x - 1)) ^ 2 * log (5.4 * x ^ 2 * y ^ 2 / ((x - 1) ^ 2 * ε)) + 2 ≤
      10 * log (16 * x * y ^ 2 / ε) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hy0 : 0 < y := by linarith only [hy]
  have hx1 : 0 < x - 1 := by linarith only [hx]
  have hx2 : 4 ≤ x ^ 2 := by nlinarith only [hx]
  -- the first logarithm
  have hμ0 : 0 < x ^ 2 * (x ^ 2 + 1) / 2 - 1 := by nlinarith only [hx2]
  have hμ : x ^ 2 * (x ^ 2 + 1) / 2 - 1 ≤ 5 / 8 * x ^ 4 := by nlinarith only [hx2]
  have a1 : log (2 * y * (x ^ 2 * (x ^ 2 + 1) / 2 - 1) ^ 2 / ε) ≤ log (y * x ^ 8 / ε) := by
    refine log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hε.le)
    have h := pow_le_pow_left₀ hμ0.le hμ 2
    have h8 : 0 ≤ y * x ^ 8 := by positivity
    calc 2 * y * (x ^ 2 * (x ^ 2 + 1) / 2 - 1) ^ 2 ≤ 2 * y * (5 / 8 * x ^ 4) ^ 2 := by gcongr
      _ = 25 / 32 * (y * x ^ 8) := by ring
      _ ≤ y * x ^ 8 := by linarith only [h8]
  -- the second logarithm
  have hr : ((x + 1) / (x - 1)) ^ 2 ≤ 9 := by
    have h : (x + 1) / (x - 1) ≤ 3 := by rw [div_le_iff₀ hx1]; linarith only [hx]
    have h0 : 0 ≤ (x + 1) / (x - 1) := by positivity
    nlinarith only [h, h0]
  have hs : 5.4 * x ^ 2 * y ^ 2 / ((x - 1) ^ 2 * ε) ≤ 21.6 * y ^ 2 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]
    have h : x ^ 2 ≤ 4 * (x - 1) ^ 2 := by nlinarith only [hx]
    have h' : 0 ≤ y ^ 2 * ε := by positivity
    linarith only [mul_le_mul_of_nonneg_right h h']
  have hlog0 : 0 ≤ log (21.6 * y ^ 2 / ε) := by
    refine log_nonneg ((one_le_div hε).2 ?_)
    nlinarith only [hy, hε1]
  have a2 : ((x + 1) / (x - 1)) ^ 2 * log (5.4 * x ^ 2 * y ^ 2 / ((x - 1) ^ 2 * ε)) ≤
      9 * log (21.6 * y ^ 2 / ε) :=
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hs) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hr hlog0)
  -- the constant
  have a3 : (2 : ℝ) ≤ log 8 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, log_pow]
    have := log_two_gt_d9
    push_cast
    linarith only [this]
  have a4 : log (y * x ^ 8 / ε) + 9 * log (21.6 * y ^ 2 / ε) + log 8 ≤ 10 * log (16 * x * y ^ 2 / ε) := by
    have h9 : 9 * log (21.6 * y ^ 2 / ε) = log ((21.6 * y ^ 2 / ε) ^ 9) := by rw [log_pow]; norm_num
    have h10 : 10 * log (16 * x * y ^ 2 / ε) = log ((16 * x * y ^ 2 / ε) ^ 10) := by rw [log_pow]; norm_num
    rw [h9, h10, ← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    have hp : 0 ≤ x ^ 8 * y ^ 19 := by positivity
    have hxy : 8 ≤ x ^ 2 * y := by nlinarith only [hx2, hy]
    calc y * x ^ 8 / ε * (21.6 * y ^ 2 / ε) ^ 9 * 8 = 8 * 21.6 ^ 9 * (x ^ 8 * y ^ 19) / ε ^ 10 := by field_simp
      _ ≤ 16 ^ 10 * (x ^ 2 * y) * (x ^ 8 * y ^ 19) / ε ^ 10 := by
          gcongr ?_ / _
          refine mul_le_mul_of_nonneg_right ?_ hp
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hxy (by norm_num))
          norm_num
      _ = (16 * x * y ^ 2 / ε) ^ 10 := by field_simp
  linarith only [a1, a2, a3, a4]

theorem relativeDesignBlocks : RelativeDesignBlocks := by
  intro n q _ hq hn κ ε Bs R hκ hε hε1 hR hlog
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrate := rate_le hq' hn' hε hε1
  refine (isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).2 ?_
  refine (moment_iff_weakRelLe (q := q) (by omega) _ ε).1
    (relativeCriterion n q hq hn κ ε Bs R hκ hε hε1 hR (le_trans ?_ hlog))
  -- the rate of a block is at most `1`
  have hpos : 0 < log (16 * q * (n : ℝ) ^ 2 / ε) := by
    refine log_pos ((one_lt_div hε).2 ?_)
    nlinarith only [hq', hn', hε1, mul_le_mul hq' hn' zero_le_two (by linarith only [hq'])]
  have hR0 : 0 < R := by
    have : (0 : ℝ) < R := (mul_pos (div_pos (by norm_num) hκ) hpos).trans_le hlog
    exact_mod_cast this
  obtain ⟨B, hB⟩ := exists_of_countBlocks_pos (hR0.trans_le hR)
  have hκ1 : κ ≤ 1 := hB.trans B.crossingRate_le_one
  have h2 : 2 ≤ 1 / κ * 2 := by
    have := (one_le_div hκ).2 hκ1
    linarith only [this]
  have hm := mul_le_mul_of_nonneg_left hrate (one_div_pos.2 hκ).le
  have e : 1 / κ * (10 * log (16 * q * (n : ℝ) ^ 2 / ε)) = 10 / κ * log (16 * q * (n : ℝ) ^ 2 / ε) := by ring
  rw [e, mul_add, mul_add, ← mul_assoc] at hm
  linarith only [hm, h2]

theorem countBlocks_replicate {P : RandomSchedule n → Prop} {B : RandomSchedule n} (h : P B) (R : ℕ) :
    countBlocks P (List.replicate R B) = R := by
  classical
  unfold countBlocks
  rw [List.countP_replicate]
  simp [h]

/-! ## Random edges -/

/-- Random edges with a law whose cuts all have weight at least `c`. -/
theorem relative_randomEdges_of_cut [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {c ε : ℝ} (hc : 0 < c) (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 20 / c * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T) :
    ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q (randomEdges w h0 h1 T)) 2 ε := by
  refine relativeDesignBlocks n q hq hn (c / 2) ε _ T (half_pos hc) hε hε1
    (countBlocks_replicate (crossingRateEdge n w h0 h1 c hn hc.le hcut) T).ge ?_
  have e : 10 / (c / 2) = 20 / c := by
    field_simp
    norm_num
  rwa [e]

theorem relativeDesignEdges : RelativeDesignEdges := by
  intro n q _ G _ m ε T h0 h1 hq hn hm hconn hε hε1 hT
  obtain ⟨hE, hcut⟩ := TwoDesign.edgeConnected_cutW hn hm hconn
  have hc : (0 : ℝ) < m / reE G := div_pos (by exact_mod_cast hm) (by exact_mod_cast hE)
  refine relative_randomEdges_of_cut hq hn (reW G) h0 h1 hc hcut hε hε1 T ?_
  rwa [div_div_eq_mul_div, mul_div_assoc]

theorem relativeDesignTree : RelativeDesignTree := by
  intro n q _ G _ ε T h0 h1 hq hn htree hε hε1 hT
  have hconn : G.IsEdgeConnected 1 := SimpleGraph.isEdgeConnected_one.2 htree.connected.preconnected
  have hE : reE G + 1 = n := by
    rw [reE_eq_card_edgeFinset, htree.card_edgeFinset, Fintype.card_fin]
  refine relativeDesignEdges n q G 1 ε T h0 h1 hq hn le_rfl hconn hε hε1 ?_
  have e : (reE G : ℝ) = (n : ℝ) - 1 := by
    have : (reE G : ℝ) + 1 = n := by exact_mod_cast hE
    linarith only [this]
  rwa [Nat.cast_one, div_one, e]

theorem relativeDesignAllToAll : RelativeDesignAllToAll := by
  intro n q _ ε T h0 h1 hq hn hε hε1 hT
  obtain ⟨hc, hφ, hcut, -⟩ := TwoDesign.complete_data hn
  refine relative_randomEdges_of_cut hq hn (unifW n) h0 h1 hc (fun A hA => ?_) hε hε1 T ?_
  · obtain ⟨a1, a2⟩ := not_absorbed_card hA
    exact (hφ A.card (by omega) (by omega)).trans (hcut A hA)
  · have e : 20 / (2 / (n : ℝ)) = 10 * n := by
      field_simp
      norm_num
    rwa [e]

/-! ## Gates that are present at random -/

theorem relativeDesignThinned : RelativeDesignThinned := by
  intro n q R _ p h0 h1 S ε hq hn hp hS hε hε1 hR
  exact relativeDesignBlocks n q hq hn p ε _ R hp hε hε1
    (countBlocks_replicate (crossingRateThinned n p h0 h1 S hn hS) R).ge hR

end StrongDesign
