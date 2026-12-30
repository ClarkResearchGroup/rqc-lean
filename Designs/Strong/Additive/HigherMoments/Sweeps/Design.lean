import Designs.KCopies.TwoHalves.Layout
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleOverlap
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph

/-!
# Strong `k`-designs from strong 2-designs at accuracy `ε / (10000 k⁴)`

`SweepSharpDesign` (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`) from the middle theorem in
overlap, `MiddleSweepOverlap`. The seed error is linear in `ε`, because the overlap error of the middle part is linear in that
of the seed, and the error of the two-block lift is linear in the overlap error of the halves.

## Main results

* `sweepSharpDesign_of`: `MiddleSweepOverlap → SweepSharpDesign`;
* **`sweepSharpDesign`**: `SweepSharpDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem sweepC_pos {q g : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g) : 0 < sweepC q g := by
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hg' : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast hg)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  unfold sweepC
  positivity

/-- `sweepC q g` grows by at least `10¹³` in each step of `g`. -/
theorem sweepC_add_le {q g : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g) : sweepC q g + 10 ^ 13 ≤ sweepC q (g + 1) := by
  have hl : 1 ≤ (1 + Real.log q) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hq)))
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : 0 ≤ Real.log g := Real.log_nonneg hg1
  have hGG : Real.log g ≤ Real.log ((g + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith only [hg1]) (by push_cast; linarith only)
  have h1 : (g : ℝ) * (1 + Real.log g) + 1 ≤ ((g + 1 : ℕ) : ℝ) * (1 + Real.log ((g + 1 : ℕ) : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hGG) (Nat.cast_nonneg (g + 1))
    refine le_trans ?_ h
    push_cast
    linarith only [hG]
  have h0 : 0 ≤ (g : ℝ) * (1 + Real.log g) := by positivity
  have h2 := pow_le_pow_left₀ (by linarith only [h0]) h1 2
  have h3 : ((g : ℝ) * (1 + Real.log g)) ^ 2 + 1 ≤ (((g + 1 : ℕ) : ℝ) * (1 + Real.log ((g + 1 : ℕ) : ℝ))) ^ 2 := by
    linarith only [h2, h0]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * 10 ^ 13 * (1 + Real.log q) ^ 3 by positivity)
  unfold sweepC
  linarith only [h4, hl]

/-- A sweep of a connected graph on at least two sites has a gate. -/
theorem graphSweep_ne_nil {n g : ℕ} {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (hconn : G.Connected) {B : List (Edge n)}
    (h : GraphSweep G g B) : B ≠ [] := by
  rintro rfl
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨y, hy⟩ := hconn.preconnected.exists_adj_of_nontrivial (⟨0, by omega⟩ : Fin n)
  obtain ⟨e, he, -⟩ := h.1.2 _ _ hy
  simp at he

/-- `SweepSharpDesign` from the middle theorem in overlap at order `2k`, with target `η = ε / (24 (2k+1)²)` and a seed of
error `η / (16 (2k)²)`. -/
theorem sweepSharpDesign_of (hm : MiddleSweepOverlap) : SweepSharpDesign := by
  intro q g hq hg k n ε G Pw R₂ R M S hk hn hε hε1 hconn hPw hK hS hR
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨N, hN1, hN, hmid⟩ := hm q g hq hg (2 * k) n (headlineEta ε k) G (by omega) hn (headlineEta_pos hε)
    (headlineEta_le_half hε1) hconn
  set ε' := ε / (10000 * (k : ℝ) ^ 4) with hε'
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ 1 := by
    have h4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    rw [hε', div_le_iff₀ (by positivity), one_mul]
    linarith only [hε1, h4]
  have hδ : ε' ≤ headlineEta ε k / (16 * ((2 * k : ℕ) : ℝ) ^ 2) := by
    have h25 : (2 * (k : ℝ) + 1) ^ 2 ≤ (5 / 2 * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hD : 24 * (2 * (k : ℝ) + 1) ^ 2 * (16 * (2 * (k : ℝ)) ^ 2) ≤ 10000 * (k : ℝ) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 1536 * (k : ℝ) ^ 2)
      have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
      linear_combination h + 400 * h4
    unfold headlineEta
    rw [div_div, Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
  refine isCoherentDesign_of_middleOvl (R := R) (N := N) hK (fun B hB => graphSweep_ne_nil hn hconn (hPw B hB)) hN1
    (fun a b W T hW hT => hmid a b W T hW (hasWindows_mono hT fun _ h => Tiled.mono h hPw)) hε h0 h1 hδ hS ?_
  have hNle : 2 * (N : ℝ) ≤ sweepC q g * rowA k n ε := by
    have hC := (sweepC_pos (q := q) (by omega) hg).le
    have h := mul_le_mul_of_nonneg_left (rowA_headlineEta_le hk hn hε hε1)
      (show 0 ≤ sweepC q g / 40 by linarith only [hC])
    obtain ⟨hl2k, hL⟩ := headline_logs hk hn hε hε1
    have hA : 0 ≤ rowA k n ε :=
      mul_nonneg (mul_nonneg hk0.le (by linarith only [hl2k])) (by linarith only [hL])
    linarith only [hN, h, mul_nonneg hC hA]
  have : (2 * (⌈R₂ ε'⌉₊ : ℝ) + 2 * N) ≤ R := by linarith only [hR, hNle]
  exact_mod_cast this

/-- **`SweepSharpDesign` holds.** -/
theorem sweepSharpDesign : SweepSharpDesign := sweepSharpDesign_of middleSweepOverlap

end StrongKDesign

end
