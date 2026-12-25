import Architectures.RelativeTwoDesignStatement
import Architectures.TwoDesign
import StrongDesign.Core.Windows
import StrongDesign.RelativeProof

/-!
# Weak 2-designs with relative error, architecture by architecture: proofs

Proofs of `Architectures/RelativeTwoDesignStatement.lean`. Everything is a corollary of `relativeCriterion` and of a
lower bound on the crossing rate of a block: `c/2` for one random edge whose cuts have weight at least `c`, `1` for a
connected window, `p` for a connected list whose gates are present with probability `p`.

## Main results

* `relativeDesignBlocks`: `(10/κ) log (16 q n²/ε)` blocks of crossing rate at least `κ`, for every `q`.
* `relativeDesignEdges`, `relativeDesignTree`, `relativeDesignAllToAll`: random edges.
* `relativeDesignWindows`, `relativeDesignBrickwork`: fixed schedules.
* `relativeDesignThinned`: gates that are present at random.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign

variable {n q : ℕ}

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
  refine relativeCriterion n q hq hn κ ε Bs R hκ hε hε1 hR (le_trans ?_ hlog)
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
    (randomEdges w h0 h1 T).IsRelativeTwoDesign q ε := by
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

/-! ## Fixed schedules -/

private theorem sum_concat_fixed (Ls : List (List (Edge n))) (F : List (Edge n) → ℂ) :
    ∑ ω, ((concat (Ls.map RandomSchedule.fixed)).prob ω : ℂ) * F ((concat (Ls.map RandomSchedule.fixed)).sched ω) =
      F Ls.flatten := by
  induction Ls generalizing F with
  | nil =>
    change ∑ _ω : Unit, ((1 : ℝ) : ℂ) * F [] = _
    simp
  | cons L Ls ih =>
    change ∑ ω : Unit × (concat (Ls.map RandomSchedule.fixed)).Ω,
      ((1 * (concat (Ls.map RandomSchedule.fixed)).prob ω.2 : ℝ) : ℂ) *
        F (L ++ (concat (Ls.map RandomSchedule.fixed)).sched ω.2) = _
    rw [Fintype.sum_prod_type]
    simp only [one_mul, univ_unique, sum_const, card_singleton, one_smul]
    exact ih fun S => F (L ++ S)

/-- The two-copy channel of a fixed schedule is that of its pieces, seen as deterministic blocks. -/
private theorem moment_concat_fixed (Ls : List (List (Edge n))) {R : Type} [Fintype R] [DecidableEq R]
    (ρ : TwoCopyOp n q R) :
    (concat (Ls.map RandomSchedule.fixed)).moment ρ = (RandomSchedule.fixed Ls.flatten).moment ρ := by
  ext a b
  have h := sum_concat_fixed Ls fun S => ∫ g, twoCopyConj (circuit S.get g) ρ a b ∂ gateMeasure q S.length
  refine h.trans ?_
  change _ = ∑ _ω : Unit, ((1 : ℝ) : ℂ) *
    ∫ g, twoCopyConj (circuit Ls.flatten.get g) ρ a b ∂ gateMeasure q Ls.flatten.length
  simp

theorem relativeDesignWindows : RelativeDesignWindows := by
  intro n q M R _ S ε hq hn hε hε1 hW hR
  obtain ⟨W, Bw, hP, hS⟩ := hW
  have hflat : List.ofFn S = (W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).flatten := by
    rw [hS, List.flatten_cons, List.flatten_flatten, List.map_ofFn]
    congr 2
    exact congrArg List.ofFn (funext fun k => by simp)
  have hcount : R ≤ countBlocks (fun B : RandomSchedule n => 1 ≤ B.crossingRate)
      ((W 0 :: (List.ofFn fun k : Fin R => [Bw k, W k.succ]).flatten).map RandomSchedule.fixed) := by
    refine (FixedSchedule.le_countBlocks_windows (P := fun B => 1 ≤ B.crossingRate) R Bw (fun k => W k.succ)
      fun k => (crossingRateConnected n _ hn fun _ _ => hP k).ge).trans ?_
    classical
    unfold countBlocks
    rw [List.map_cons, List.countP_cons]
    exact Nat.le_add_right _ _
  have h := relativeDesignBlocks n q hq hn 1 ε _ R one_pos hε hε1 hcount (by rwa [div_one])
  rw [hflat]
  refine ⟨fun A _ _ ρ hρ => ?_, fun A _ _ ρ hρ => ?_⟩
  · rw [← moment_concat_fixed]
    exact h.1 A ρ hρ
  · rw [← moment_concat_fixed]
    exact h.2 A ρ hρ

theorem relativeDesignBrickwork : RelativeDesignBrickwork := by
  intro L D q T M _ σ S ε hD hL hq hε hε1 hσ hS hT
  have hn : 2 ≤ L ^ D := hL.trans (le_self_pow (by omega) (by omega))
  refine relativeDesignWindows (L ^ D) q M (T / (2 * D)) S ε hq hn hε hε1
    (hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB)
      (GridDBrick.hasWindows_brickwork hσ hS)) ?_
  have h1 : T < 2 * D * (T / (2 * D) + 1) := Nat.lt_mul_div_succ T (by omega)
  have h2 : (T : ℝ) < 2 * D * (((T / (2 * D) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have hD' : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  have h3 := lt_of_mul_lt_mul_left (hT.trans_lt h2) hD'.le
  rw [Nat.cast_pow]
  linarith only [h3]

/-! ## Gates that are present at random -/

theorem relativeDesignThinned : RelativeDesignThinned := by
  intro n q R _ p h0 h1 S ε hq hn hp hS hε hε1 hR
  exact relativeDesignBlocks n q hq hn p ε _ R hp hε hε1
    (countBlocks_replicate (crossingRateThinned n p h0 h1 S hn hS) R).ge hR

end StrongDesign
