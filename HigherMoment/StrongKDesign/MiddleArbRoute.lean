import StrongKDesign.Middle.ArbRoute
import StrongKDesign.MiddleArbFree

/-!
# The middle theorem for arbitrary `g`-sweeps with the routed comparison

The middle theorem of `StrongKDesign/MiddleArbFree.lean` with the count `NarbR n q k g Δ`
(`StrongKDesign/MiddleArbRouteStatement.lean`) in place of `Narb n q k g Δ`: the per-window bounds come from
`StrongKDesign/Middle/ArbRoute.lean` (virtual pairs routed along tree paths, constant `33` in place of `arbK4`), and
the rest of the proof is the rate-generic skeleton `middleGSweep_of_partsG` at the rate `arbA0R`.

## Main results

* `arbA0R_nonneg`, `NarbR_eq_G` (`NarbR = NarbG arbA0R`, by `rfl`);
* **`NarbR_le_Narb`**: `NarbR ≤ Narb` for `q ≥ 2`, `k ≥ 3`, `0 < Δ ≤ 1` (`arbK4 q k Δ ≥ 33` there), and
  `NarbR_pathGap_le_Narb` at `Δ = pathGap q k`;
* **`middleGSweep_explicitR`**: `MiddleGSweep n q k g (NarbR n q k g Δ) (etaArb n q k)` given `PathGapGe q k Δ`, `0 < Δ`;
* **`middleGSweep_pathGapR`**: the same with `Δ = pathGap q k`, given `0 < pathGap q k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

theorem arbA0R_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ arbA0R n q k g Δ θ := by
  unfold arbA0R
  have h1 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have h2 := arbPsweep_nonneg (q := q) (k := k) (g := g)
  have h3 : 0 ≤ arbKblk n q k Δ θ := by linarith
  positivity

theorem NarbR_eq_G : NarbR n q k g Δ θ = NarbG (arbA0R n q k g Δ θ) n q k θ := rfl

/-- `arbK4 q k Δ ≥ 33` for `q ≥ 2`, `k ≥ 3`, `0 < Δ ≤ 1`. -/
theorem thirtyThree_le_arbK4 (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : 33 ≤ arbK4 q k Δ := by
  unfold arbK4
  have hl2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum0 : 0 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
  have hnum : 29 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
  have hdiv := le_div_self hnum0 hΔ hΔ1
  linarith

/-- **The routed count is smaller**: `NarbR ≤ Narb` for `q ≥ 2`, `k ≥ 3`, `0 < Δ ≤ 1` (recall
`pathGap q k ≤ 1`). -/
theorem NarbR_le_Narb (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) : NarbR n q k g Δ θ ≤ Narb n q k g Δ θ := by
  have hK4 := thirtyThree_le_arbK4 hq hk hΔ hΔ1
  have h1 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have h2 := arbPsweep_nonneg (q := q) (k := k) (g := g)
  have hnn : 0 ≤ 2 * arbKblk n q k Δ θ * arbPsweep q k g := mul_nonneg (by linarith) h2
  have hA : arbA0R n q k g Δ θ ≤ arbA0 n q k g Δ θ := by
    unfold arbA0R arbA0
    calc 2 * arbKblk n q k Δ θ * 33 * arbPsweep q k g = (2 * arbKblk n q k Δ θ * arbPsweep q k g) * 33 := by ring
      _ ≤ (2 * arbKblk n q k Δ θ * arbPsweep q k g) * arbK4 q k Δ := mul_le_mul_of_nonneg_left hK4 hnn
      _ = _ := by ring
  have hL := arbLam_pos hq (by omega) hn hθ hθ2 (n := n) (k := k)
  rw [NarbR_eq_G, Narb_eq_G]
  unfold NarbG arbNordG arbNqG
  refine Nat.add_le_add (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hL.le))
    (Nat.mul_le_mul_left _ (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hL.le)))

/-- `NarbR ≤ Narb` at `Δ = pathGap q k` (`pathGap q k ≤ 1`). -/
theorem NarbR_pathGap_le_Narb (hq : 2 ≤ q) (hk : 3 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (h : 0 < pathGap q k) : NarbR n q k g (pathGap q k) θ ≤ Narb n q k g (pathGap q k) θ :=
  NarbR_le_Narb hq hk hn hθ hθ2 h (pathGap_le_one hq (by omega))

/-- **Middle theorem for arbitrary `g`-sweeps, routed.** With `N θ = NarbR n q k g Δ θ` sweeps and
`m(ν_W) ≤ etaArb n q k θ`, the forward and mirror errors are at most `θ`, for every `g`-sweep schedule, given a lower
bound `Δ` on the path gap. -/
theorem middleGSweep_explicitR (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) :
    MiddleGSweep n q k g (NarbR n q k g Δ) (etaArb n q k) := by
  have hlarge : 2 ≤ n → 2 ≤ q → 1 ≤ k → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * arbEll n q k θ ≤ n →
      ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k →
      WinBound n q g p p' (2 * arbA0R n q k g Δ θ) (midTmin k θ / 16) :=
    fun hn2 hq hk θ hθ hθ2 hn p p' hs hpk =>
      winBound_largeR (fun _ hB => vPath_exists hn2 hB) hq hk hn2 hθ hθ2 hΔ hgap hpk
        (fun v α _ _ _ hρ htr => Drel_haarCE_le_sum_blocksV_arbEll v hq hk hn2 hθ hθ2 hn p p' hs hpk α hρ htr)
  refine middleGSweep_of_partsG (fun θ => arbA0R n q k g Δ θ) (fun hq θ => arbA0R_nonneg hq hΔ) hlarge ?_ ?_
  · intro hn2 hq _hk θ _hθ _hθ2 hn p p' hpk
    exact winBound_smallR (fun _ hB => vPath_exists hn2 hB) hq hn2 hΔ hgap hn hpk
  · intro hn2 hq θ hθ hθ2 hn a W hW S s hs p p' hp hp' hpk
    have hk : 1 ≤ k := by omega
    have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn2 hB
    have hℓ := one_le_arbEll hq hk hn2 hθ hθ2
    have ha0 : 0 ≤ arbA0R n q k g Δ θ := arbA0R_nonneg hq hΔ
    exact entropyLe_mixed_arbG ha0 hq hk hn2 hθ hθ2 hn W hW
      (fun p p' hs hpk S s hsN => secLe_ordinary_arbG ha0 hq hk hn2 hθ hθ2 hpk
        (hlarge hn2 hq hk θ hθ hθ2 hn p p' hs hpk) (List.ofFn W) S hsN)
      (fun p p' hpk => winBlk_arbR hVP hq hk hn2 hθ hθ2 hΔ hgap hpk)
      (fun p p' hpk => winCoh_arbR (θ := θ) hVP hq hΔ hgap hpk (b := 2 * arbEll n q k θ) (by omega)
        (by omega) hn)
      (fun p p' hpk v α _ _ _ hρ htr => Drel_latIndepCE_le_sum_blocksV v hq hk hn2 hθ hθ2 hn hpk hρ htr)
      (fun B hB l r r' hrk => cohLeR_arb hq hk hn2 hθ hθ2 hB W hW l hrk)
      S hp hp' hpk hs

/-- **Middle theorem for arbitrary `g`-sweeps, routed, path-gap form.** If `0 < pathGap q k`, then `MiddleGSweep`
holds with `N θ = NarbR n q k g (pathGap q k) θ` and `η = etaArb n q k`. -/
theorem middleGSweep_pathGapR (h : 0 < pathGap q k) :
    MiddleGSweep n q k g (NarbR n q k g (pathGap q k)) (etaArb n q k) :=
  middleGSweep_explicitR h (pathGapGe_pathGap q k)

end StrongKDesign
