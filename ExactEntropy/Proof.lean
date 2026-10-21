import ExactEntropy.Statement
import ExactEntropy.Bridge
import ExactEntropy.Main
import ExactEntropy.Rate3.Main
import ExactEntropy.Rate4.Main
import ExactEntropy.Final.Main
import RqcLean.Spectral.PowerSums

/-!
# Proofs of Theorems 1, 2, 3, 3' and 4

`ExactEntropyStatement.theorem1 : ExactEntropyStatement.Theorem1` (`ExactEntropy/Statement.lean`),
proved for all `t ≥ 1` from the library theorem `Main.main_clean_all` (`ExactEntropy/Final/Main.lean`) plus the
closed form of `EulerMaclaurin.D` (`DClosedForm.D_eq`, `ExactEntropy/Analysis/DClosedForm.lean`).
`theorem3` (all `t ≥ 1`, closed-form limiting profile `φ`) is proved from `Main.main_eps2_all`, and `theorem3'`
(explicit remainder `R′(τ)/d³`, `τ ≤ d/8`) from `Main.main_eps2_phi`. `theorem4` (all `t ≥ 1`, second order,
`(1+τ)³log(2+τ)/d³` remainder) is proved from `Main.main_eps4_all` (`ExactEntropy/Rate4/Main.lean`).

Every object of `Statement.lean` is a literal (mostly `rfl`-equal) re-statement of a library
object; the bridging lemmas (`pathMeasure_eq`, `S_eq`, `D_eq`, `ε_eq`, `κ_eq`, `isUnit_det_of_ε_lt_one`, ...) are in
`ExactEntropy/Bridge.lean`, and the lemmas relating the profile functions of `Statement.lean` to those of the rate notes
are below.
* no classical hypotheses: `Main.main_clean` uses the theorems `Rqc.HC.harishChandra` (Harish-Chandra's formula) and
  `CChannel.zeta4Facts` (AX5) internally.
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

theorem K_eq (τ : ℝ) : K τ = EulerMaclaurin.K τ := by
  show CleanFromExplicit.Kem τ = EulerMaclaurin.K τ
  rw [Main.Main_K]

/-- `RHSsimple` (self-contained) is `CleanFromExplicit.RHSp` (using the library `δD`, `K`), up to
term order. -/
theorem RHSsimple_eq (τ ε q c : ℝ) :
    RHSsimple d τ ε q c = CleanFromExplicit.RHSp d τ ε q c := by
  unfold RHSsimple CleanFromExplicit.RHSp CleanFromExplicit.RHS δD K
    CleanFromExplicit.deltaD CleanFromExplicit.Kem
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

/-! ## Theorem 3 -/

theorem g_eq (τ : ℝ) : g τ = Rate2.g τ := rfl

theorem φ_eq (τ : ℝ) : φ τ = Final.phiC τ := rfl

theorem theorem3 : ExactEntropyStatement.Theorem3 := by
  intro d B htr hd hε hp2 t ht
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have hSeq : (∫ V, S B t V ∂(pathMeasure t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) := by
    rw [pathMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  have h1 := Main.main_eps2_all B hB htr hd hε hp2 t ht
  dsimp only at h1
  rw [hSeq, D_eq _ hκpos, φ_eq, g_eq]
  convert h1 using 3
  all_goals first | rfl | (simp only [p_eq, κ_eq]; ring)

/-! ## Theorem 3' (explicit remainder, `τ ≤ d/8`) -/

theorem ellT_eq (τ : ℝ) : ellT τ = Rate2.ellT τ := rfl
theorem sT_eq (τ : ℝ) : sT τ = Rate2.sT τ := rfl
theorem MT_eq (τ : ℝ) : MT τ = Rate2.MT τ := rfl
theorem Rm_eq (τ : ℝ) : Rm τ = Rate2.Rm τ := rfl

theorem Rcoef_eq (τ : ℝ) : Rcoef τ = Rate2.Rcoef τ := by
  unfold Rcoef Rate2.Rcoef
  rw [K_eq, ellT_eq, Rm_eq]

theorem Pt_eq (τ : ℝ) : Pt τ = Rate3.Pt τ := rfl

theorem Rprime_eq (τ : ℝ) : Rprime τ = Rate3.Rprime τ := by
  unfold Rprime Rate3.Rprime
  rw [Rcoef_eq, Pt_eq]

theorem theorem3' : ExactEntropyStatement.Theorem3' := by
  intro d B htr hd hε hp2 t ht hτd
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have hSeq : (∫ V, S B t V ∂(pathMeasure t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) := by
    rw [pathMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  have h1 := Main.main_eps2_phi B hB htr hd hε hp2 t ht hτd
  dsimp only at h1
  rw [hSeq, D_eq _ hκpos, φ_eq, g_eq, Rprime_eq]
  convert h1 using 3
  all_goals first | rfl | (simp only [p_eq, κ_eq]; ring)

/-! ## Theorem 4 (second order, all `τ`, `(1+τ)³log(2+τ)/d³` remainder) -/

theorem theorem4 : ExactEntropyStatement.Theorem4 := by
  intro d B htr hd hε hp2 t ht
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have hSeq : (∫ V, S B t V ∂(pathMeasure t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) := by
    rw [pathMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  have h1 := Main.main_eps4_all B hB htr hd hε hp2 t ht
  dsimp only at h1
  rw [hSeq, D_eq _ hκpos, φ_eq, g_eq]
  convert h1 using 3
  all_goals first | rfl | (simp only [p_eq, κ_eq]; ring)

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theorem1
#print axioms ExactEntropyStatement.theorem2
#print axioms ExactEntropyStatement.theorem3
#print axioms ExactEntropyStatement.theorem3'
#print axioms ExactEntropyStatement.theorem4
