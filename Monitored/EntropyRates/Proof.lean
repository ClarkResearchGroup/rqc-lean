import ExactEntropy.Statement
import ExactEntropy.Bridge
import ExactEntropy.Proof
import EntropyRates.FirstOrderTerm.Main
import EntropyRates.AllTau.Main
import EntropyRates.Profiles.Main
import RqcLean.Spectral.PowerSums

/-!
# Proofs of Theorems 3, 3' and 4

`ExactEntropyStatement.theorem3`, `theorem3'` and `theorem4` are the proofs of the propositions `Theorem3`, `Theorem3'`,
`Theorem4` stated in `ExactEntropy/Statement.lean` (the leaf library reopens the namespace `ExactEntropyStatement`).
`theorem3` (all `t ≥ 1`, closed-form limiting profile `φ`) is proved from `Main.main_eps2_all`, and `theorem3'`
(explicit remainder `R′(τ)/d³`, `τ ≤ d/8`) from `Main.main_eps2_phi` (`EntropyRates/Profiles/Main.lean`). `theorem4`
(all `t ≥ 1`, second order, `(1+τ)³log(2+τ)/d³` remainder) is proved from `Main.main_eps4_all`
(`EntropyRates/AllTau/Main.lean`). Theorems 1 and 2 are proved in `ExactEntropy/Proof.lean`, which this file imports
for `K_eq`.

The bridging lemmas of `ExactEntropy/Bridge.lean` connect the objects of `Statement.lean` to the library; the lemmas
relating the profile functions of `Statement.lean` to those of the rate notes are below
(`g_eq`, `φ_eq`, `ellT_eq`, `sT_eq`, `MT_eq`, `Rm_eq`, `Rcoef_eq`, `Pt_eq`, `Rprime_eq`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## Theorem 3 -/

theorem g_eq (τ : ℝ) : g τ = Coefficient.g τ := rfl

theorem φ_eq (τ : ℝ) : φ τ = Profiles.phiC τ := rfl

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
  all_goals rfl

/-! ## Theorem 3' (explicit remainder, `τ ≤ d/8`) -/

theorem ellT_eq (τ : ℝ) : ellT τ = Coefficient.ellT τ := rfl
theorem sT_eq (τ : ℝ) : sT τ = Coefficient.sT τ := rfl
theorem MT_eq (τ : ℝ) : MT τ = Coefficient.MT τ := rfl
theorem Rm_eq (τ : ℝ) : Rm τ = Coefficient.Rm τ := rfl

theorem Rcoef_eq (τ : ℝ) : Rcoef τ = Coefficient.Rcoef τ := by
  unfold Rcoef Coefficient.Rcoef
  rw [K_eq, ellT_eq, Rm_eq]

theorem Pt_eq (τ : ℝ) : Pt τ = FirstOrderTerm.Pt τ := rfl

theorem Rprime_eq (τ : ℝ) : Rprime τ = FirstOrderTerm.Rprime τ := by
  unfold Rprime FirstOrderTerm.Rprime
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
  all_goals rfl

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
  all_goals rfl

end ExactEntropyStatement
