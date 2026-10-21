import ExactEntropy.VarianceStatementFinal2
import ExactEntropy.VarianceProof
import ExactEntropy.Route2.Assembly
import RqcLean.Spectral.PowerSums

/-!
# Proof of the θ-free variance bound `TheoremVar2'Final`

`Route2.var_S_route2` (`ExactEntropy/Route2/Assembly.lean`) gives the bound with
`4.5 Ḡ_d τ/d`; `Route2.Gbar_explicit` gives `4.5 Ḡ_d ≤ 0.667 log² d + 1.56 log d + 4.6`.
-/

open Real

namespace ExactEntropyStatement

theorem theoremVar2'_final : TheoremVar2'Final := by
  intro d B htr hd hε t τ
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  show VarS B t ≤ _
  rw [VarS_eq B hB (by omega) t]
  refine (Route2.var_S_route2 hd B htr hε t).trans ?_
  rw [show Rqc.PowerSums.κ d (Setting.stepC B) * (t : ℝ) = τ from rfl,
    show Rqc.PowerSums.ε (Setting.stepC B) = ε B from rfl]
  unfold Route2.finalBound
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 0 ≤ κ B := by
    unfold κ
    have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this
  have hτ : 0 ≤ τ := mul_nonneg hκ (Nat.cast_nonneg t)
  have hG := Route2.Gbar_explicit (d := d) (by omega)
  have hGb : 4.5 * Variance.Pointwise.Gbar d * τ / d
      ≤ τ / d * (4.6 + 1.56 * Real.log d + 0.667 * Real.log d ^ 2) := by
    have e : 4.5 * Variance.Pointwise.Gbar d * τ / d = τ / d * (4.5 * Variance.Pointwise.Gbar d) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h0 : 0 ≤ τ * (1 + τ) / (d : ℝ) ^ 2 * Real.exp (3 * τ / d) := by positivity
  have h1 : 0 ≤ (1 + 3 * ε B) ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) h0) h1

end ExactEntropyStatement

#print axioms ExactEntropyStatement.theoremVar2'_final
