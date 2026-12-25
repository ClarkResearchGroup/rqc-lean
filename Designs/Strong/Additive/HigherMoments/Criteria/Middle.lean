import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Designs.Strong.Additive.HigherMoments.Criteria.FromLevels
import Designs.Strong.Additive.HigherMoments.Criteria.CellCoherence
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Criteria.Constants

/-!
# The middle theorem for arbitrary `g`-sweeps with pinched levels

The middle theorem for `g`-sweeps with the count `NarbP n q k g Δ` and the seed accuracy `etaArbP n q k`
(`Designs/Model/MiddleWinStatement.lean`). The version with the count `NarbR` and the seed accuracy `etaArb` is in
`Misc/Designs/StrongKDesign/MiddleArbRoute.lean`. Three regimes of `n` are covered:

* `n < 2 arbEll`: every sector is within `tmin/2` after `arbNordR ≤ NarbP` windows (`secLe_small_arbG`);
* `2 arbEll ≤ n`: the ordinary and `Q` sectors are within `tmin` after `arbNordR` windows, and the pair-removal
  levels are assembled by `middleWinAt_of_levels` (`Designs/Strong/Additive/HigherMoments/Criteria/FromLevels.lean`)
  with the coherence step of rate `lvlA`: the cell pinching `cohStep_cells` when `lvlS · lvlM ≤ n` and `lvlA = lvlAc`,
  else the region twirl over `2 arbEll` sites (`cohStep_of_winCoh` with `winCoh_arbR`, `cohLeR_arb`).

## Main results

* `middleWinAt_smallP`: `MiddleWinAt` for `n < 2 arbEll` with any count `N ≥ arbNordR` and any seed accuracy;
* `middleWinAt_largeP`: `MiddleWinAt … θ (NarbP n q k g Δ θ) (etaArbP n q k θ)` for `2 arbEll ≤ n`;
* **`middleGSweep_explicitP`**: `MiddleGSweep n q k g (NarbP n q k g Δ) (etaArbP n q k)` given
  `PathGapGe q k Δ`, `0 < Δ`;
* **`middleGSweep_pathGapP`**: the same with the value `Δ = (q − 1)² / (q² + 1)` of the path gap.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ : ℝ}

/-- **Small system** (`n < 2 arbEll`): every sector is within `tmin / 2` after `N ≥ arbNordR` windows, for any
seed (the seed is not used). -/
theorem middleWinAt_smallP (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn2 : 2 ≤ n) (hq : 2 ≤ q) (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hn : n < 2 * arbEll n q k θ) {N : ℕ} {η : ℝ}
    (hN : arbNordR n q k g Δ θ ≤ N) : MiddleWinAt n q k (IsGSweep g) θ N η := by
  have ha0 : 0 ≤ arbA0R n q k g Δ θ := arbA0R_nonneg hq hΔ
  have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn2 hB
  have hN' : arbNordG (arbA0R n q k g Δ θ) n q k θ ≤ N := hN
  refine middleWinAt_of_entropy (fun _ h => isGSweep_reverse h) hθ.le fun l hl b W _hW p p' hpk => ?_
  have hR : 1 ≤ N := (one_le_arbNordG ha0 hq hk hn2 hθ hθ2).trans hN'
  obtain ⟨x, S, rfl⟩ := exists_sweepSeq hR hl
  rw [← List.append_assoc]
  have ht := midTmin_pos (k := k) hθ
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  exact (secLe_small_arbG ha0 hq hk hn2 hθ hθ2 hpk (winBound_smallR hVP hq hn2 hΔ hgap hn hpk) _ S hN').mono
    (by linarith)

/-- **Large system** (`2 arbEll ≤ n`): the middle conclusion with `NarbP` windows and seed accuracy `etaArbP`,
from `middleWinAt_of_levels` with `N₀ = arbNordR` and the level rate `lvlA`. -/
theorem middleWinAt_largeP (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn2 : 2 ≤ n) (hq : 2 ≤ q) (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hn' : 2 * arbEll n q k θ ≤ n) :
    MiddleWinAt n q k (IsGSweep g) θ (NarbP n q k g Δ θ) (etaArbP n q k θ) := by
  have ha0 : 0 ≤ arbA0R n q k g Δ θ := arbA0R_nonneg hq hΔ
  have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn2 hB
  have hℓ := one_le_arbEll hq hk hn2 hθ hθ2
  have hN₀ : 1 ≤ arbNordR n q k g Δ θ := one_le_arbNordG ha0 hq hk hn2 hθ hθ2
  show MiddleWinAt n q k (IsGSweep g) θ (arbNordR n q k g Δ θ + midJ k * lvlN (lvlA n q k g Δ θ) k θ)
    (etaArbP n q k θ)
  refine middleWinAt_of_levels (Pw := IsGSweep g) (fun _ h => h) (fun _ h => isGSweep_reverse h) hθ hθ2
    (a := lvlA n q k g Δ θ) (lvlA_nonneg hq hΔ) (N₀ := arbNordR n q k g Δ θ) hN₀ ?_ ?_ ?_
  · intro b W _hW S _hS p p' hs hpk s hsN
    exact secLe_ordinary_arbG ha0 hq hk hn2 hθ hθ2 hpk
      (winBound_largeR hVP hq hk hn2 hθ hθ2 hΔ hgap hpk
        (fun v α _ _ _ hρ htr => Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn' p p' hs hpk α hρ htr))
      (List.ofFn W) S hsN
  · intro b W hW S _hS r r' hrk s hsN
    exact qsecLe_arbG ha0 hq hk hn2 hθ hθ2 hn' hrk (winBlk_arbR hVP hq hk hn2 hθ hθ2 hΔ hgap (by omega))
      (fun v α _ _ _ hρ htr => Drel_latIndepCE_le_sum_blocksV v hq hk hn2 hθ hθ2 hn' (by omega) hρ htr)
      W (mErrLe_mono hW etaArbP_le_etaArb) S hsN
  · intro b W hW S _hS r r' hrk s _hsN
    rcases lvlA_cases (n := n) (q := q) (k := k) (g := g) (Δ := Δ) (θ := θ) with ⟨hsm, hA⟩ | hA
    · rw [hA]
      exact cohStep_cells hq hn2 hθ hθ2 hΔ hgap hsm hrk W (mErrLe_mono hW etaArbP_le_etaLvl) (S.list s)
        (S.isGSweep s)
    · rw [hA]
      exact cohStep_of_winCoh (b := 2 * arbEll n q k θ) hn'
        (winCoh_arbR (θ := θ) hVP hq hΔ hgap (by omega) (by omega) (by omega) hn') (S.isGSweep s)
        (fun R hR => by
          rw [List.append_assoc]
          exact cohLeR_arb hq hk hn2 hθ hθ2 hR W (mErrLe_mono hW etaArbP_le_etaArb) _ hrk)

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels.** With `N θ = NarbP n q k g Δ θ` sweeps and
`m(ν_W) ≤ etaArbP n q k θ`, the forward and mirror errors are at most `θ`, for every `g`-sweep schedule, given a
lower bound `Δ` on the path gap. -/
theorem middleGSweep_explicitP (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    MiddleGSweep n q k g (NarbP n q k g Δ) (etaArbP n q k) := by
  intro hn2 hq _hg θ hθ hθ2
  show MiddleWinAt n q k (IsGSweep g) θ (NarbP n q k g Δ θ) (etaArbP n q k θ)
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    refine middleWinAt_of_entropy (fun _ h => isGSweep_reverse h) hθ.le fun l _ b W _ p p' hpk => ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ p' = 0 := by omega
    exact secLe_zero_zero (by omega) _ (by positivity)
  by_cases hn' : 2 * arbEll n q k θ ≤ n
  · exact middleWinAt_largeP hΔ hgap hn2 hq hk hθ hθ2 hn'
  · exact middleWinAt_smallP hΔ hgap hn2 hq hk hθ hθ2 (by omega) arbNordR_le_NarbP

/-- **Middle theorem for arbitrary `g`-sweeps with pinched levels, with the value of the path gap.**
`MiddleGSweep` holds with `N θ = NarbP n q k g ((q − 1)² / (q² + 1)) θ` and `η = etaArbP n q k`. -/
theorem middleGSweep_pathGapP (hq : 2 ≤ q) :
    MiddleGSweep n q k g (NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))) (etaArbP n q k) :=
  middleGSweep_explicitP (pathGapGe_value_pos hq) (pathGapGe_value hq k)

end StrongKDesign

end
