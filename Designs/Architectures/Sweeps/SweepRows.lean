import Architectures.Brickwork.BrickworkK2
import Architectures.Sweeps.SweepRowsStatement
import StrongKDesign.Brickwork.Rows.Brick
import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.Middle.SweepLog
import StrongKDesign.Rows.Path

/-!
# Strong `k`-designs from consecutive sweeps: proofs for the architectures

Each statement of `Architectures/Sweeps/SweepRowsStatement.lean` is `sweepDesignK`
(`StrongKDesign/Middle/SweepMiddle.lean`) with a count for `k = 2` that is already in the library.

## Main results

* `graphSweep_gateGraph`: a `g`-sweep is a graph sweep of its own gate graph;
* **`sweepAnyGraphK`**, **`sweepExpanderK`**, **`sweepBrickworkK`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Any connected graph -/

/-- **`SweepAnyGraphK` holds.** -/
theorem sweepAnyGraphK : SweepAnyGraphK := fun n q k g ε G R M S hn hq hg hk hε0 hε1 hconn hS hR =>
  sweepDesignK n q k g ε G (GraphSweep G g) (pathR₂ n q) R M S hn hq hg hk hε0 hε1 hconn (fun _ h => h)
    (K2Windows.tiled fun ε' h0 h1 R M S hS hR =>
      k2Windows_path (g := g) hn hq ε' h0 h1 R M S (hasWindows_mono hS fun _ hB => hB.1.1) hR)
    hS hR

/-! ## Expanders -/

/-- A graph with a graph `g`-sweep has degree at most `g + 1`. -/
theorem maxDegLe_of_graphSweep {n g : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)}
    (hB : GraphSweep G g B) : MaxDegLe G (g + 1) := by
  intro v
  refine le_trans ?_ (card_inc_le hB.1 v)
  refine Finset.card_le_card_of_injOn (fun w => s(v, w)) (fun w hw => ?_) (fun a _ b _ h => ?_)
  · have hadj : G.Adj v w := (Finset.mem_filter.1 hw).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simpa using hadj, Sym2.mem_mk_left _ _⟩)
  · exact Sym2.congr_right.1 h

theorem LogB.const_mul_abs {f : ℕ → ℝ} (h : LogB fun n => |f n|) (c : ℝ) : LogB fun n => c * f n :=
  (h.const_mul (abs_nonneg c)).mono fun n _ => by
    rw [← abs_mul]
    exact le_abs_self _

/-- **`SweepExpanderK` holds.** -/
theorem sweepExpanderK : SweepExpanderK := by
  intro q k g h ε hq hg hk hh hε0 hε1
  have hk2 : 2 ≤ k := by omega
  have hθ : 0 < kTheta 136 ε k ∧ kTheta 136 ε k ≤ 1 / 2 := kTheta_mem hk hε0 hε1
  obtain ⟨hT0, hT1⟩ := kEpsTwo_mem (κ := 136) (k := k) le_rfl hε0 hε1
  obtain ⟨C₀, hC₀, hlog⟩ := middleSweepLog q k g _ hq hk2 hθ.1 hθ.2
  set η : ℕ → ℝ := fun n => gsEtaMid n q k g (pathGap q k) (kTheta 136 ε k) with hη
  set e : ℕ → ℝ := fun n => min (kEpsTwo 136 ε k) (η n) with he
  have he0 : ∀ n, 2 ≤ n → 0 < e n := fun n hn => lt_min hT0 (hlog n hn).2.1
  have he1 : ∀ n, e n ≤ 1 := fun n => (min_le_left _ _).trans hT1
  have hle : LogB fun n => Real.log (1 / e n) := by
    have h1 : LogB fun n => Real.log (1 / η n) := ⟨C₀, hC₀.le, fun n hn => (hlog n hn).2.2⟩
    refine (h1.max (LogB.const (Real.log (1 / kEpsTwo 136 ε k)))).mono fun n _ => ?_
    simp only [he]
    rcases min_choice (kEpsTwo 136 ε k) (η n) with h' | h' <;> rw [h']
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hln : LogB fun n => Real.log n := ⟨1, zero_le_one, fun n _ => by rw [one_mul]⟩
  have hR₂ : LogB fun n => expanderR₂ n q (sleWallH (g + 1) h) (e n) := by
    have h1 : LogB fun n => 1 + Real.log n := (LogB.const 1).add hln
    have h2 : LogB fun n => Real.log (2 * n / e n) := by
      refine (((LogB.const (Real.log 2)).add hln).add hle).mono fun n hn => le_of_eq ?_
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [show (2 : ℝ) * n / e n = 2 * n * (1 / e n) by rw [mul_one_div],
        Real.log_mul (mul_ne_zero two_ne_zero hn0) (one_div_pos.2 (he0 n hn)).ne', Real.log_mul two_ne_zero hn0]
    have hw : 0 < sleWallH (g + 1) h := by
      refine div_pos hh ?_
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      push_cast
      linarith only [this]
    have hL : (0 : ℝ) ≤ 1 / Real.log 2 := one_div_nonneg.2 (Real.log_nonneg one_le_two)
    refine (((h1.const_mul (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hw.le)).add
      (h2.const_mul (by norm_num : (0 : ℝ) ≤ 18))).const_mul hL).mono fun n _ => le_of_eq ?_
    unfold expanderR₂
    ring
  have hN : LogB fun n => (gsNmid n q k g (pathGap q k) (kTheta 136 ε k) : ℝ) :=
    ⟨C₀, hC₀.le, fun n hn => (hlog n hn).1⟩
  obtain ⟨C, hC, hR⟩ := (hR₂.ceil.const_mul (Nat.cast_nonneg (k - 1))).add (hN.const_mul (Nat.cast_nonneg (k - 2)))
  refine ⟨C + 1, by linarith, fun n G _ R M S hn hconn hexp hS hCR => ?_⟩
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR1 : 1 ≤ R := by
    have : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hCR
    exact_mod_cast this
  have hdeg : MaxDegLe G (g + 1) := by
    obtain ⟨x, B, y, ⟨Bw, hB, -⟩, -⟩ := hasWindowsL_one_tiled.1 ((hasWindows_iff S 1 _).1 hS)
    exact maxDegLe_of_graphSweep (hB ⟨0, hR1⟩)
  refine sweepDesignK n q k g ε G (GraphSweep G g) (expanderR₂ n q (sleWallH (g + 1) h)) R M S hn hq hg hk hε0 hε1
    hconn (fun _ h => h) (K2Windows.tiled fun ε' h0 h1 R M S hS hR =>
      k2Windows_graphWin (g := g) hn hq (by omega) hdeg hh hexp ε' h0 h1 R M S (hasWindows_mono hS fun _ hB => hB.1) hR)
    hS ?_
  have h1 := hR n hn
  have h2 : ((sweepR (expanderR₂ n q (sleWallH (g + 1) h)) n q k g (pathGap q k) ε : ℕ) : ℝ) ≤ R := by
    unfold sweepR
    push_cast
    simp only [he, hη] at h1
    nlinarith
  exact_mod_cast h2

/-! ## Brickwork -/

/-- A `g`-sweep is a graph sweep of the graph of its gates. -/
theorem graphSweep_gateGraph {n g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) : GraphSweep (gateGraph B) g B := by
  refine ⟨⟨hB, fun u v huv => ?_⟩, fun e he => ?_⟩
  · obtain ⟨⟨e, he, hs⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    exact ⟨e, he, hs.symm⟩
  · exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, rfl⟩, e.2⟩

/-- All periods of a brick order are the same gate list. -/
theorem period_eq_zero {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (j : ℕ) :
    period L D σ j = period L D σ 0 := by
  have h : ∀ j t, σ (2 * D * j + t) = σ t := by
    intro j
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      intro t
      rw [show 2 * D * (j + 1) + t = (2 * D * j + t) + 2 * D by ring, hσ.1, ih]
  unfold period
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.flatMap_map, List.flatMap_map]
  simp only [h]

/-- Brickwork of depth `2Ds` is `s` copies of its first period. -/
theorem brickwork_eq_replicate {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) :
    brickwork L D (2 * D * s) σ = (List.replicate s (period L D σ 0)).flatten := by
  induction s with
  | zero => simp [brickwork]
  | succ s ih =>
    rw [List.replicate_succ', List.flatten_append, ← ih, List.flatten_singleton, ← period_eq_zero hσ s, brickwork,
      brickwork, period, List.range_eq_range', List.range_eq_range', ← List.flatMap_append,
      show 2 * D * (s + 1) = 2 * D * s + 2 * D by ring, ← List.range'_append]
    simp

/-- **`SweepBrickworkK` holds.** -/
theorem sweepBrickworkK : SweepBrickworkK := by
  intro L D q k s M σ S ε hD hL hq hk hε0 hε1 hσ hS hs
  have : NeZero q := ⟨by omega⟩
  have hB := period_isGSweep hL hσ 0
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine sweepDesignK (L ^ D) q k (4 * D - 2) ε (gateGraph (period L D σ 0)) (fun B => B = period L D σ 0) _ s M S
    (GridD.two_le_pow hD hL) hq (by omega) hk hε0 hε1 hB.1 (fun B hBe => by rw [hBe]; exact graphSweep_gateGraph hB) ?_ ?_ hs
  · intro ε' h0 h1 R M S hS hR
    refine brickworkDepth_k2 L D q (2 * D * R) M σ S ε' hD hL hq h0 h1 hσ
      ((tiled_const_iff.1 hS).trans (brickwork_eq_replicate hσ R).symm) ?_
    push_cast
    have h2 := mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ 2 * D)
    nlinarith
  · refine (hasWindows_iff S 1 _).2 (hasWindowsL_one_tiled.2 ⟨[], _, [], ?_, by rw [List.nil_append, List.append_nil]⟩)
    exact tiled_const_iff.2 (hS.trans (brickwork_eq_replicate hσ s))

end StrongKDesign

end
