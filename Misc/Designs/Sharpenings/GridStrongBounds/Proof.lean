import Designs.Graphs.GridDBrick
import Designs.LowerBounds.RelativeMixed.Proof
import Designs.Model.TwoQueries.WindowLists
import Designs.Operational.Relative
import Designs.TwoCopies.ConflictCounts.WindowTools
import Misc.Designs.Sharpenings.GridStrongBounds.Asymptotics
import Misc.Designs.Sharpenings.GridStrongBounds.ConflictCount
import Misc.Designs.Sharpenings.GridStrongBounds.CornerGates
import Misc.Designs.Sharpenings.GridStrongBounds.FrontLower
import Misc.Designs.Sharpenings.GridStrongRel.Sector

/-!
# Strong relative error on the grid: both bounds with explicit constants

* `gridStrongRelBounds`: upper bound from the number of conflicts (`conflicts_ge`) and the row-sum criterion
  `isStrongRelativeDesign_of_rowLe`; lower bound from `mixedFixedBound` at a corner of the grid.
* `gridStrongRelQubits`, `gridStrongRelLargeQ`: large grids.

The bound for strong additive error, `gridStrongAddFrontLower`, is in `FrontLower.lean`.
-/

noncomputable section

namespace StrongDesign.GridBounds

open Real
open BlockEquilibration (eta zero_lt_eta)
open StrongDesign (brickwork IsBrickOrder)
open GridSharp (RowLe one_lt_cast isStrongRelativeDesign_of_rowLe)
open StrongKDesign (SecRelUpper lawAvg siteGates mixedFixedBound isStrongRelativeDesign_circuitLaw_iff)

variable {L D : ℕ} {σ : ℕ → Fin D × Fin 2}

theorem everyTouched_brickwork (hL : 2 ≤ L) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {T : ℕ} (hT : 2 * D ≤ T) :
    EveryTouched (brickwork L D T σ).get := by
  refine Grid.everyTouched_of (R := T / (2 * D)) (GridD.two_le_pow hD hL) _ ?_
    (hasWindows_mono (fun B hB => GridD.isWindow_of_gridD (by omega) hB)
      (GridDBrick.hasWindows_brickwork hσ (List.ofFn_get _)))
  rw [Nat.le_div_iff_mul_le (by omega), one_mul]
  exact hT

/-- The row sums of `T` layers: one factor `eta q` for each layer, up to `3 D - 1` layers. -/
theorem rowLe_layers {q : ℝ} (hq : 1 < q) (hσ : IsBrickOrder D σ) (hL : 3 * D ≤ L + 1) (T : ℕ) :
    RowLe q (brickwork L D T σ) (eta q ^ (T - (3 * D - 1))) :=
  rowLe_of_run hq fun _ hA hT => conflicts_ge hσ hL hA hT

/-- **Proof of `GridStrongRelBounds`.** -/
theorem gridStrongRelBounds : StrongKDesign.GridStrongRelBounds := by
  intro q D L σ hq hD hL hσ
  have hn : 2 ≤ L ^ D := GridD.two_le_pow hD hL
  refine ⟨fun T k ε hk hε h => ?_, fun hLD T ε hε hε1 hT => ?_⟩
  · have hrel : SecRelUpper (lawAvg (q := q) (brickwork L D T σ).get) 1 1 (1 + ε) :=
      ((isStrongRelativeDesign_circuitLaw_iff (by omega) _ k ε).1 h 1 1 hk).2
    obtain ⟨u, hu⟩ := exists_corner (L := L) (D := D) (by omega)
    have h1 := (mixedFixedBound (L ^ D) q _ hq hn (brickwork L D T σ).get (1 + ε) hrel).1 u
    rw [List.ofFn_get] at h1
    have h2 : ((2 * siteGates u (brickwork L D T σ) : ℕ) : ℝ) ≤ ((T + 2 * D : ℕ) : ℝ) :=
      Nat.cast_le.2 (two_mul_siteGates_corner_le hσ T hu)
    push_cast at h2
    linarith only [h1, h2]
  · have hqN : 0 < q := by omega
    have hq1 : (1 : ℝ) < q := one_lt_cast hq
    have hq0 : (0 : ℝ) < q := one_pos.trans hq1
    have hη := zero_lt_eta hq1
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
    have hℓ0 : 0 < ℓ := by
      rw [hℓ]
      refine log_pos ((one_lt_div (by positivity)).2 ?_)
      nlinarith only [mul_pos (sub_pos.2 hq1) (sub_pos.2 hq1)]
    have hηℓ : eta (q : ℝ) = exp (-ℓ) := by
      rw [hℓ, ← log_inv, inv_div, exp_log (by positivity)]
      rfl
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (L : ℝ) ^ D * log q + log (2 / ε) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      have h1 : 0 ≤ log (2 / ε) := log_nonneg ((one_le_div hε).2 (by linarith only [hε1]))
      have h2 : 0 ≤ 2 * (L : ℝ) ^ D * log q := mul_nonneg (by positivity) (log_pos hq1).le
      rw [hX]
      exact add_nonneg h2 h1
    rw [← hℓ, ← hX] at hT
    have hTD : 3 * D ≤ T := by
      have h1 : 0 ≤ X / ℓ := div_nonneg hX0 hℓ0.le
      have h2 : (3 : ℝ) * D ≤ T := by linarith only [h1, hT]
      exact_mod_cast h2
    obtain ⟨m, hm⟩ : ∃ m, m = T - (3 * D - 1) := ⟨_, rfl⟩
    have hmT : X / ℓ ≤ m := by
      have h1 : T ≤ m + 3 * D := by omega
      have h2 : (T : ℝ) ≤ m + 3 * D := by exact_mod_cast h1
      linarith only [h2, hT]
    rw [div_le_iff₀ hℓ0] at hmT
    refine isStrongRelativeDesign_of_rowLe hq (by omega) (everyTouched_brickwork hL hD hσ (by omega))
      (rowLe_layers hq1 hσ hLD T) ?_
    rw [← hm]
    have h1 : (q : ℝ) ^ (2 * L ^ D) = exp (2 * (L : ℝ) ^ D * log q) := by
      have h := exp_nat_mul (log q) (2 * L ^ D)
      rw [exp_log hq0] at h
      rw [← h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : eta (q : ℝ) ^ m = exp (-(m * ℓ)) := by
      rw [hηℓ, ← exp_nat_mul, mul_neg]
    have h3 : exp (-log (2 / ε)) = ε / 2 := by
      rw [← log_inv, inv_div, exp_log (by positivity)]
    calc 2 * (q : ℝ) ^ (2 * L ^ D) * eta (q : ℝ) ^ m
        = 2 * exp (2 * (L : ℝ) ^ D * log q + -(m * ℓ)) := by
          rw [h1, h2, exp_add]
          ring
      _ ≤ 2 * exp (-log (2 / ε)) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) zero_le_two
          linarith only [hmT, hX]
      _ = ε := by
          rw [h3]
          ring

/-- **Proof of `GridStrongRelQubits`.** -/
theorem gridStrongRelQubits : StrongKDesign.GridStrongRelQubits :=
  StrongKDesign.gridStrongRelQubits_of_bounds gridStrongRelBounds

/-- **Proof of `GridStrongRelLargeQ`.** -/
theorem gridStrongRelLargeQ : StrongKDesign.GridStrongRelLargeQ :=
  StrongKDesign.gridStrongRelLargeQ_of_bounds gridStrongRelBounds

end StrongDesign.GridBounds

end
