import Misc.Designs.Sharpenings.BlockFreePath
import Designs.TwoCopies.MeasurableError.Proof
import Misc.Designs.StrongDesign.Coins
import Misc.Designs.StrongDesign.DepthStatement
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.Theorem3b
import Misc.Designs.StrongDesign.Theorem3bPath
import Misc.Designs.StrongDesign.Theorem3bRun
import Misc.Designs.StrongDesign.Theorem3bTail
import Misc.Designs.StrongDesign.WindowLists

/-!
# A depth bound with no blocks: proofs of the statements of `BlockFreeStatement.lean`

Theorem 3b, with the matching bound replaced by the crossing time `crossTime S s` of the schedule. On the event `Good`
every conflict-indexed run is absorbed as soon as `L ≥ τ(1)(14 b + 2 H(b) + 3) + 27 ∑_s τ(s)` (`BlockFreePath`); the
tail bound and the choice of `b` are those of Corollary 3b. For the strong design, same-type pairs use the windows
formed by `τ(1)` consecutive gates, and mixed pairs use the block-free theorem for `S` and for the reversed schedule.

## Main results

* `theorem3b_free`, `corollary3b_free`: Theorem 3b and its corollary with the hypothesis on `L`.
* `blockFreeTheorem : BlockFreeTheorem`, `strongDesignBlockFree : StrongDesignBlockFree`,
  `strongDesignBlockFreeMeas : StrongDesignBlockFreeMeas`.

These sharpen the main-line theorem `StrongDesign.wallBlocks`
(`Designs/TwoCopies/ConflictCounts/BlockCriterionProof.lean`): no blocks are chosen in advance.
-/

open Finset StrongDesign.Coins StrongDesign.Thm3b

noncomputable section

namespace StrongDesign

variable {n : ℕ}

theorem crossSum_nonneg {L : ℕ} (S : Fin L → Edge n) : 0 ≤ crossSum S :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Theorem 3b with the crossing time. -/
theorem theorem3b_free (n q L b : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hb : 1 ≤ b)
    (hL : (crossTime S 1 : ℝ) * (14 * b + 2 * bandCount n b + 3) + 27 * crossSum S ≤ L) :
    alphaFrom q S V ≤ 191 * n * Real.exp (-0.15 * b) := by
  have hpos : 0 ≤ 191 * (n : ℝ) * Real.exp (-0.15 * b) := by positivity
  by_cases hV : Absorbed V
  · rw [alphaFrom_of_absorbed q S hV]; exact hpos
  set M := 4 * (n + b) with hMdef
  set N := L + 2 * M with hNdef
  set r := Real.exp (0.3 * 0.3) * (coefP q * Real.exp (-0.3) + (1 - coefP q) * Real.exp 0.3) with hr
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hM : (n : ℝ) + b ≤ 0.3 * (M : ℝ) := by
    rw [hMdef]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hL' : (crossTime S 1 : ℝ) * (2 + 4 * b / (0.3 : ℝ) + 2 * bandCount n b + 1) +
      8 / (0.3 : ℝ) * crossSum S ≤ L := by
    have hτ : (0 : ℝ) ≤ crossTime S 1 := Nat.cast_nonneg _
    have hSig := crossSum_nonneg S
    have e1 : 4 * (b : ℝ) / 0.3 ≤ 14 * b := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have e2 : (8 : ℝ) / 0.3 ≤ 27 := by norm_num
    have h1 : (crossTime S 1 : ℝ) * (2 + 4 * b / (0.3 : ℝ) + 2 * bandCount n b + 1) ≤
        crossTime S 1 * (14 * b + 2 * bandCount n b + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ
    have h2 : 8 / (0.3 : ℝ) * crossSum S ≤ 27 * crossSum S := mul_le_mul_of_nonneg_right e2 hSig
    linarith
  have key := alpha_le_markov q S V (θ := 0.3) (b := b) (M := M)
    (fun a k ξ => Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum ξ a (a + k + 1))))
    (fun _ _ _ => (Real.exp_pos _).le)
    (fun a k ξ h => Real.one_le_exp (by linarith))
    (fun ξ hg => absorbed_of_good_free (by norm_num) hb hM hL' hV hg) N (by omega)
  refine le_trans key ?_
  have hr0 : 0 ≤ r := rate3b_nonneg q
  have hr1 : r ≤ 0.95 := rate3b_le q hq
  have hE : ∀ a ∈ range M, ∀ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
      Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1))) =
      Real.exp (-0.3 * b) * r ^ (k + 1) := by
    intro a ha k hk
    have ha' := Finset.mem_range.1 ha
    have hk' := Finset.mem_range.1 hk
    have h := sum_wt_exp_csum q N a (k + 1) (by omega) 0.3 (0.3 * ((k : ℝ) + 1) - b)
    simp only [← Nat.add_assoc] at h
    rw [h, hr, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring
  have hgeo : ∑ k ∈ range M, r ^ (k + 1) ≤ 19 := by
    have hg := geom_range_le hr0 (by linarith) M
    have : ∑ k ∈ range M, r ^ (k + 1) = r * ∑ k ∈ range M, r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' r k
    rw [this]
    have h1 : r * (1 / (1 - r)) ≤ 19 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc r * ∑ k ∈ range M, r ^ k ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hg hr0
      _ ≤ 19 := h1
  calc ∑ a ∈ range M, ∑ k ∈ range M, ∑ ω : Fin N → Bool, wt q ω *
        Real.exp (0.3 * (0.3 * ((k : ℝ) + 1) - b - csum (extC ω) a (a + k + 1)))
      = ∑ a ∈ range M, ∑ k ∈ range M, Real.exp (-0.3 * b) * r ^ (k + 1) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun k hk => hE a ha k hk
    _ = (M : ℝ) * (Real.exp (-0.3 * b) * ∑ k ∈ range M, r ^ (k + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.exp (-0.3 * b) * 19) := by
        gcongr
    _ ≤ 191 * n * Real.exp (-0.15 * b) := final3b n b hn

/-- Corollary 3b with the crossing time. -/
theorem corollary3b_free (n q L : ℕ) (S : Fin L → Edge n) (V : Finset (Fin n)) (tol : ℝ) (hq : 2 ≤ q)
    (hn : 2 ≤ n) (htol : 0 < tol) (htol1 : tol ≤ 1)
    (hL : 27 * crossSum S + (97 * Real.log (n / tol) + 510) * crossTime S 1 ≤ L) :
    alphaFrom q S V ≤ tol := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set Lt := Real.log (n / tol) with hLt
  set Lg := Real.log (191 * n / tol) with hLg
  have hsplit : Lg = Real.log 191 + Lt := by
    rw [hLg, hLt, mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hnt : (n : ℝ) ≤ n / tol := by rw [le_div_iff₀ htol]; nlinarith
  have hLtn : Real.log n ≤ Lt := Real.log_le_log hnpos hnt
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have h191 : 0 < Real.log 191 := Real.log_pos (by norm_num)
  have hLg0 : 0 < Lg := by rw [hsplit]; linarith
  set b := ⌈20 / 3 * Lg⌉₊ with hbdef
  have hb1 : 1 ≤ b := Nat.ceil_pos.2 (by positivity)
  have hbup : (b : ℝ) < 20 / 3 * Lg + 1 := Nat.ceil_lt_add_one (by positivity)
  have hblo : 20 / 3 * Lg ≤ b := Nat.le_ceil _
  have hH := Thm3b.bandCount_le_log n b (by omega) hb1
  have hl2 := Real.log_two_gt_d9
  have hH' : 2 * (bandCount n b : ℝ) ≤ 2.886 * Lt := by
    have h1 : Real.log n / Real.log 2 ≤ Real.log n / 0.6931 :=
      div_le_div_of_nonneg_left hlogn.le (by norm_num) (by linarith)
    have h2 : Real.log n / 0.6931 ≤ Lt / 0.6931 := div_le_div_of_nonneg_right hLtn (by norm_num)
    have h3 : 2 * (Lt / 0.6931) ≤ 2.886 * Lt := by
      rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith [hLtn, hlogn]
    linarith
  have h191' := Thm3b.log_191_le
  have hbp : 14 * (b : ℝ) + 2 * bandCount n b + 3 ≤ 97 * Lt + 510 := by
    rw [hsplit] at hbup
    nlinarith
  have hτ : (0 : ℝ) ≤ crossTime S 1 := Nat.cast_nonneg _
  have hL' : (crossTime S 1 : ℝ) * (14 * b + 2 * bandCount n b + 3) + 27 * crossSum S ≤ L := by
    have := mul_le_mul_of_nonneg_left hbp hτ
    linarith
  refine le_trans (theorem3b_free n q L b S V hq hn hb1 hL') ?_
  have hexp : Real.exp (-0.15 * b) ≤ tol / (191 * n) := by
    have h1 : Real.exp (-0.15 * b) ≤ Real.exp (-Lg) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-Lg) = tol / (191 * n) := by
      rw [Real.exp_neg, hLg, Real.exp_log (by positivity)]; field_simp
    linarith
  calc 191 * (n : ℝ) * Real.exp (-0.15 * b) ≤ 191 * n * (tol / (191 * n)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = tol := by field_simp

theorem blockFreeTheorem : BlockFreeTheorem := by
  intro n q L S V η hq hn hη hη1 hL
  exact corollary3b_free n q L S V η hq hn hη hη1 hL

theorem tau_le_free {n q L : ℕ} [NeZero q] (S : Fin L → Edge n) (ε : ℝ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : EveryTouched S)
    (hL : 27 * crossSum S + (97 * Real.log ((n : ℝ) ^ 2 / ε) + 510) * crossTime S 1 ≤ L) :
    tau (q := q) S ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
  rw [Grid.alphaAt_eq_alphaFrom]
  refine corollary3b_free n q L S {y} (ε / n) hq hn (by positivity) ?_ ?_
  · rw [div_le_one hn0]; linarith
  · have : (n : ℝ) / (ε / n) = (n : ℝ) ^ 2 / ε := by field_simp
    rw [this]; exact hL

theorem strongDesignBlockFree : StrongDesignBlockFree := by
  intro n q _ L S ε hn hq hε hε1 hL Q₁ Q₂ α _ _ x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / ε) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]
    nlinarith
  have hSig := crossSum_nonneg S
  set m := crossTime S 1 with hm
  have hm1 : 1 ≤ m := crossTime_pos S (by omega)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hLm : (97 * Real.log ((n : ℝ) ^ 2 / ε) + 510) * m ≤ L := by linarith
  have hlt : (L : ℝ) < m * ((L / m : ℕ) + 1) := by
    have := Nat.lt_mul_div_succ L (by omega : 0 < m)
    exact_mod_cast this
  have hR : 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ ((L / m : ℕ) : ℝ) + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hR1 : 1 ≤ L / m := by
    have : (1 : ℝ) ≤ ((L / m : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hW1 : HasWindows S (L / m) IsWindow := hasWindows_chunks S m fun t ht => isWindow_chunk S hn ht
  have hT := Grid.everyTouched_of hn S hR1 hW1
  by_cases hfw : Q₁.forward = Q₂.forward
  · refine sameTypeWindows n q L (L / m) S ε hn hq hε hε1 hW1 ?_ Q₁ Q₂ hfw α x
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans ?_
    have e : Real.log ((n : ℝ) ^ 2 / ε) = 2 * Real.log n + Real.log (1 / ε) := by
      rw [Real.log_div (by positivity) hε.ne', one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    have a := Real.log_nonneg hn1
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    rw [e] at hR
    linarith
  · refine mixed_le hq S hT ε (tau_le_free S ε hn hq hε hε1 hT hL) ?_ Q₁ Q₂ hfw α x
    have hWr : HasWindows (rev S) (L / m) IsWindow :=
      hasWindows_rev_of (fun B hB => isWindow_reverse hB) hW1
    have hTr := Grid.everyTouched_of hn (rev S) hR1 hWr
    refine tau_le_free (rev S) ε hn hq hε hε1 hTr ?_
    rw [crossSum_rev, crossTime_rev]
    exact hL

theorem strongDesignBlockFreeMeas : StrongDesignBlockFreeMeas := by
  intro n q _ L S ε h1 h2 h3 h4 h5
  exact measErrLe_of_advantage (strongDesignBlockFree n q L S ε h1 h2 h3 h4 h5)

end StrongDesign
