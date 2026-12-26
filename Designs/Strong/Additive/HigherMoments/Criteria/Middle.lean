import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Designs.Strong.Additive.HigherMoments.Criteria.ReversedCircuit
import Designs.Strong.Additive.HigherMoments.Sweeps.FromHarmonic
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Results.Constants

/-!
# The middle theorem for arbitrary `g`-sweeps

The middle theorem for `g`-sweeps with the count `NarbP n q k g Δ = arbNordR n q k g Δ + arbNcon k g Δ` and the seed
accuracy `etaArbP n q k` (`Results/Constants.lean`). Two regimes of `n`:

* `n < 2 arbEll`: every sector is within `tmin/2` after `arbNordR ≤ NarbP` windows (`secLe_small_arbG`);
* `2 arbEll ≤ n`: after the seed and `arbNordR` windows the sectors with `p = 0` or `p' = 0` and the `Q` sectors are
  within relative entropy `tmin` of Haar, so all harmonic sectors are (`harmLe_of_ordinary_mixed`). The next `arbNcon`
  windows, with any gates in between, contract the squared Hilbert–Schmidt distance to Haar by `θ²/(3k)`
  (`hsContr_sweeps`). The reassembly of a sector from its harmonic parts (`aFwdLe_of_harm`) gives the error
  `√tmin + √(θ²/3)/2 ≤ θ`.

The second regime needs `k ≥ 2`: then `tmin ≤ θ²/2`.

## Main results

* `sqrt_midTmin_add_le`: the error budget of the large systems;
* `middleWinAt_smallP`: `MiddleWinAt` for `n < 2 arbEll` with any count `N ≥ arbNordR` and any seed accuracy;
* `middleWinAt_largeP`: `MiddleWinAt … θ (NarbP n q k g Δ θ) (etaArbP n q k θ)` for `2 arbEll ≤ n`, `k ≥ 2`;
* **`middleGSweep_explicitP`**: `MiddleGSweep n q k g (NarbP n q k g Δ) (etaArbP n q k)` for `k ≥ 2`, given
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

/-- **The error budget**: `√tmin + √(c k)/2 ≤ θ` for `k ≥ 2`, where `c ≤ θ²/(3k)` is the contraction factor of
`arbNcon` windows. The two terms are at most `0.71 θ` and `0.29 θ`. -/
theorem sqrt_midTmin_add_le (hg : 1 ≤ g) (hΔ : 0 < Δ) (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) :
    Real.sqrt (midTmin k θ) + Real.sqrt (sweepRate g Δ ^ arbNcon k g Δ θ * k) / 2 ≤ θ := by
  have ht : midTmin k θ ≤ (71 / 100 * θ) ^ 2 := by
    have hJ : 1 ≤ midJ k := by unfold midJ; omega
    have h4 : (4 : ℝ) ^ 1 ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hJ
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (71 / 100 * θ))
    unfold midTmin midT
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h5, sq_nonneg θ]
  have hc : sweepRate g Δ ^ arbNcon k g Δ θ * k ≤ (29 / 50 * θ) ^ 2 := by
    have hM : mwN2 (3 * k) g Δ θ ≤ arbNcon k g Δ θ := by
      simp only [mwN2, arbNcon, Nat.cast_mul, Nat.cast_ofNat, le_refl]
    have h := sweepRate_pow_mul_le hg hΔ (by omega : 1 ≤ 3 * k) hθ hM
    have e : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
    rw [e] at h
    nlinarith only [h, sq_nonneg θ]
  have h1 : Real.sqrt (midTmin k θ) ≤ 71 / 100 * θ :=
    (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq (by positivity))
  have h2 : Real.sqrt (sweepRate g Δ ^ arbNcon k g Δ θ * k) ≤ 29 / 50 * θ :=
    (Real.sqrt_le_sqrt hc).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- **Large system** (`2 arbEll ≤ n`, `k ≥ 2`): the middle conclusion with `NarbP` windows and seed accuracy `etaArbP`.
The first `arbNordR` windows bring the harmonic sectors within `tmin`, the other `arbNcon` windows contract. -/
theorem middleWinAt_largeP (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn2 : 2 ≤ n) (hq : 2 ≤ q) (hg : 1 ≤ g)
    (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hn' : 2 * arbEll n q k θ ≤ n) :
    MiddleWinAt n q k (IsGSweep g) θ (NarbP n q k g Δ θ) (etaArbP n q k θ) := by
  have hk1 : 1 ≤ k := by omega
  have ha0 : 0 ≤ arbA0R n q k g Δ θ := arbA0R_nonneg hq hΔ
  have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn2 hB
  have hN₀ : 1 ≤ arbNordR n q k g Δ θ := one_le_arbNordG ha0 hq hk1 hn2 hθ hθ2
  have ht0 : 0 ≤ midTmin k θ := (midTmin_pos hθ).le
  -- a circuit with `NarbP` windows is one window of the class `fun l => HasWindowsL l NarbP (IsGSweep g)`
  suffices h : MiddleWinAt n q k (fun l => HasWindowsL l (NarbP n q k g Δ θ) (IsGSweep g)) θ 1 (etaArbP n q k θ) from
    fun a b W T hW hT => h a b W T hW ((hasWindows_iff T 1 _).2 (hasWindowsL_succ.2
      ⟨[], List.ofFn T, [], (hasWindows_iff T _ _).1 hT, hasWindowsL_zero [] _, by simp⟩))
  refine middleWinAt_of_forward (fun _ h => hasWindowsL_reverse (fun _ h' => isGSweep_reverse h') h)
    fun b W hW x₀ l y hl => ?_
  have hl' : HasWindowsL l (arbNordR n q k g Δ θ + arbNcon k g Δ θ) (IsGSweep g) := hl
  clear hl
  obtain ⟨l₁, B, rfl, hl₁, hB⟩ := hasWindowsL_split _ _ l hl'
  obtain ⟨x₁, S, rfl⟩ := exists_sweepSeq hN₀ hl₁
  -- the gates before the first window belong to the seed
  have hW' : MErrLe (q := q) (cat W (x₀ ++ x₁).get) (etaArb n q k θ) := mErrLe_cat_right W (x₀ ++ x₁).get hW
  have e : List.ofFn W ++ (x₀ ++ (x₁ ++ S.list (arbNordR n q k g Δ θ) ++ B ++ y)) =
      List.ofFn (cat W (x₀ ++ x₁).get) ++ S.list (arbNordR n q k g Δ θ) ++ (B ++ y) := by
    rw [show List.ofFn (cat W (x₀ ++ x₁).get) = List.ofFn W ++ List.ofFn (x₀ ++ x₁).get from
      List.ofFn_fin_append W (x₀ ++ x₁).get, List.ofFn_get]
    simp only [List.append_assoc]
  rw [e]
  refine aFwdLe_of_harm (by omega) _ B y (c := sweepRate g Δ ^ arbNcon k g Δ θ) ht0
    (pow_nonneg (sweepRate_nonneg g Δ) _) (harmLe_of_ordinary_mixed (by omega) ht0 _ ?_ ?_)
    (fun p r hr hpr => hsContr_sweeps hΔ hgap hr hpr hg hn2 hB) (sqrt_midTmin_add_le hg hΔ hk hθ)
  · intro p p' hs _ hpk
    exact secLe_ordinary_arbG ha0 hq hk1 hn2 hθ hθ2 hpk
      (winBound_largeR hVP hq hk1 hn2 hθ hθ2 hΔ hgap hpk
        (fun v α _ _ _ hρ htr => Drel_haarCE_le_sum_blocksV_arbEll v hq hk1 hn2 hθ hθ2 hn' p p' hs hpk α hρ htr))
      (List.ofFn (cat W (x₀ ++ x₁).get)) S le_rfl
  · intro r r' hrk
    exact qsecLe_arbG ha0 hq hk1 hn2 hθ hθ2 hn' hrk (winBlk_arbR hVP hq hk1 hn2 hθ hθ2 hΔ hgap (by omega))
      (fun v α _ _ _ hρ htr => Drel_latIndepCE_le_sum_blocksV v hq hk1 hn2 hθ hθ2 hn' (by omega) hρ htr)
      (cat W (x₀ ++ x₁).get) hW' S le_rfl

/-- **Middle theorem for arbitrary `g`-sweeps.** For `k ≥ 2`, with `N θ = NarbP n q k g Δ θ` sweeps and
`m(ν_W) ≤ etaArbP n q k θ`, the forward and mirror errors are at most `θ`, for every `g`-sweep schedule, given a
lower bound `Δ` on the path gap. -/
theorem middleGSweep_explicitP (hk : 2 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    MiddleGSweep n q k g (NarbP n q k g Δ) (etaArbP n q k) := by
  intro hn2 hq hg θ hθ hθ2
  show MiddleWinAt n q k (IsGSweep g) θ (NarbP n q k g Δ θ) (etaArbP n q k θ)
  by_cases hn' : 2 * arbEll n q k θ ≤ n
  · exact middleWinAt_largeP hΔ hgap hn2 hq hg hk hθ hθ2 hn'
  · exact middleWinAt_smallP hΔ hgap hn2 hq (by omega) hθ hθ2 (by omega) (Nat.le_add_right _ _)

/-- **Middle theorem for arbitrary `g`-sweeps, with the value of the path gap.** `MiddleGSweep` holds for `q ≥ 2` and
`k ≥ 2` with `N θ = NarbP n q k g ((q − 1)² / (q² + 1)) θ` and `η = etaArbP n q k`. -/
theorem middleGSweep_pathGapP (hq : 2 ≤ q) (hk : 2 ≤ k) :
    MiddleGSweep n q k g (NarbP n q k g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))) (etaArbP n q k) :=
  middleGSweep_explicitP hk (pathGapGe_value_pos hq) (pathGapGe_value hq k)

end StrongKDesign

end
