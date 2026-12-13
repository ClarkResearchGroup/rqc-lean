import Misc.ExactEntropy.Statement
import ExactEntropy.Bridge
import Misc.ExactEntropy.Main
import Misc.ExactEntropy.MainCleanAll
import RqcLean.Spectral.PowerSums

/-!
# Proofs of Theorems 1 and 2

`ExactEntropyStatement.theorem1 : ExactEntropyStatement.Theorem1` (`Misc/ExactEntropy/Statement.lean`),
proved for all `t ≥ 1` from the library theorem `Main.main_clean_all` (`Misc/ExactEntropy/MainCleanAll.lean`) plus the
closed form of `EulerMaclaurin.D` (`DClosedForm.D_eq`, `ExactEntropy/Analysis/DClosedForm.lean`).
`theorem2` (explicit bounds, with the simplified form for `τ ≤ d/8`) is proved from `Main.main_explicit_full` and
`Main.main_explicit`.

Theorems 3, 3' and 4 (the second-order rate notes) are proved in `Misc/EntropyRates/Theorem3Proof.lean` (3, 3') and `EntropyRates/Proof.lean` (4); the former imports this file
for `K_eq`.

Every object of `Statement.lean` is a literal (mostly `rfl`-equal) re-statement of a library
object; the bridging lemmas (`pathMeasure_eq`, `S_eq`, `D_eq`, `ε_eq`, `κ_eq`, `isUnit_det_of_ε_lt_one`, ...) are in
`ExactEntropy/Bridge.lean`.
* no classical hypotheses: `Main.main_clean` uses the theorems `Rqc.HC.harishChandra` (Harish-Chandra's formula) and
  `OneStep.zeta4Facts` (AX5) internally.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## Theorem 1 -/

theorem theorem1 : ExactEntropyStatement.Theorem1 := by
  intro d B htr hd hε hp2 t ht
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) := by
    rw [κ_eq]
    have h1 : 0 < Rqc.PowerSums.κ d (Setting.stepC B) :=
      Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2
    have h2 : (0 : ℝ) < t := by exact_mod_cast ht
    exact mul_pos h1 h2
  have hmain : |∫ U, Fluct.S B t U ∂(Walk.P t) - (Real.log d - EulerMaclaurin.D (κ B * t))|
      ≤ |p B 3| / p B 2 + 3.4 * ε B ^ 2 + (1 + κ B * t) ^ 3 * Real.log d / d :=
    Main.main_clean_all B hB htr hd hε hp2 t ht
  rw [pathMeasure_eq, D_eq _ hκpos]
  have hSeq : (∫ V, S B t V ∂(Walk.P t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) :=
    integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  rw [hSeq]
  exact hmain

/-! ## Theorem 2 -/

theorem δD_eq (τ : ℝ) : δD τ = EulerMaclaurin.δD τ := rfl

theorem K_eq (τ : ℝ) : K τ = EulerMaclaurin.K τ := by
  unfold K EulerMaclaurin.K; ring

/-- `RHSsimple` (self-contained) is `CleanFromExplicit.RHSp` (using the library `δD`, `K`), up to
term order. -/
theorem RHSsimple_eq (τ ε q c : ℝ) :
    RHSsimple d τ ε q c = CleanFromExplicit.RHSp d τ ε q c := by
  unfold RHSsimple CleanFromExplicit.RHSp CleanFromExplicit.RHS
  rw [δD_eq, K_eq]
  ring

theorem theorem2 : ExactEntropyStatement.Theorem2 := by
  intro d B htr hd hε hp2 t ht
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) := by
    rw [κ_eq]
    exact mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have hSeq : (∫ V, S B t V ∂(pathMeasure t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) := by
    rw [pathMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  refine ⟨?_, ?_⟩
  · -- unconditional bound (Theorem 2, eq:main)
    have h1 := Main.main_explicit_full B hB htr hd hε hp2 t ht
    dsimp only at h1
    rw [hSeq, D_eq _ hκpos, K_eq]
    exact h1
  · -- simplified bound, valid for `τ ≤ d/8` (eq:mainsimple)
    intro hτd
    rw [κ_eq] at hτd
    have h1 := Main.main_explicit B hB htr hd hε hp2 t ht hτd
    dsimp only at h1
    rw [hSeq, D_eq _ hκpos, RHSsimple_eq]
    exact h1

end ExactEntropyStatement
