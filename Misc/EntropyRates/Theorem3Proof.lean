import Misc.ExactEntropy.Statement
import Misc.ExactEntropy.Proof
import Misc.EntropyRates.Profiles.Main
import EntropyRates.Proof

/-!
# Proofs of Theorems 3 and 3'

`ExactEntropyStatement.theorem3` and `theorem3'` are the proofs of the propositions `Theorem3`, `Theorem3'` stated in
`Misc/ExactEntropy/Statement.lean`. `theorem3` (all `t ≥ 1`, closed-form limiting profile `φ`) is proved from
`Main.main_eps2_all`, and `theorem3'` (explicit remainder `R′(τ)/d³`, `τ ≤ d/8`) from `Main.main_eps2_phi`
(`Misc/EntropyRates/Profiles/Main.lean`), whose right-hand side lacks the term `τε/(2d²)`. Theorem 4 is proved in
`EntropyRates/Proof.lean`, which also holds `g_eq`, `φ_eq`.

The lemmas relating the profile functions of `Statement.lean` to those of the rate notes that only Theorem 3' needs are
below (`ellT_eq`, `sT_eq`, `MT_eq`, `Rm_eq`, `Rcoef_eq`, `Pt_eq`, `Rprime_eq`; `Rcoef_eq` uses `K_eq` of
`Misc/ExactEntropy/Proof.lean`).
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-! ## Theorem 3 -/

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
  have h0 : 0 ≤ κ B * t * ε B / (2 * (d : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg hκpos.le (norm_nonneg _)) (by positivity)
  refine le_trans (b := 15.4 * ε B ^ 2 + FirstOrderTerm.Rprime (κ B * t) / (d : ℝ) ^ 3) ?_
    (by linarith only [h0])
  convert h1 using 3
  all_goals rfl

end ExactEntropyStatement
