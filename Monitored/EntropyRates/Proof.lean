import ExactEntropy.Statement
import ExactEntropy.Bridge
import EntropyRates.AllTau.Main
import EntropyRates.Profiles.PhiG
import RqcLean.Spectral.PowerSums

/-!
# Proof of Theorem 4

`ExactEntropyStatement.theorem4` is the proof of the proposition `Theorem4` stated in `ExactEntropy/Statement.lean`
(the leaf library reopens the namespace `ExactEntropyStatement`). `theorem4` (all `t ≥ 1`, second order,
`(1+τ)³log(2+τ)/d³` remainder) is proved from `Main.main_eps4_all` (`EntropyRates/AllTau/Main.lean`), which has `9.5ε²`
in place of the `15.4ε²` of the statement. Theorems 3 and 3'
are proved in `Misc/EntropyRates/Theorem3Proof.lean`, Theorems 1 and 2 in `Misc/ExactEntropy/Proof.lean`.

The bridging lemmas of `ExactEntropy/Bridge.lean` connect the objects of `Statement.lean` to the library; the lemmas
relating the profile functions of `Statement.lean` to those of the rate notes are below (`g_eq`, `φ_eq`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## Profile bridges -/

theorem g_eq (τ : ℝ) : g τ = Coefficient.g τ := rfl

theorem φ_eq (τ : ℝ) : φ τ = Profiles.phiC τ := rfl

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
  have he : 9.5 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 ≤ 15.4 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
    nlinarith only [sq_nonneg (Rqc.PowerSums.ε (Setting.stepC B))]
  have h2 := h1.trans (add_le_add (add_le_add he le_rfl) le_rfl)
  convert h2 using 3
  all_goals rfl

end ExactEntropyStatement
