import ExactEntropy.Fluct.Process
import ExactEntropy.FluctSimple
import RqcLean.Spectral.HarishChandra.Assembly
import RqcLean.Spectral.PowerSums
import RqcLean.Probability.Integrable

/-!
# `E(Z - 1)^2` on the path space

`Fluct.intZsq_le`: `E (Z_t - 1)² ≤ 𝒱 = FluctSimple.Vb d τ`, `τ = κ t`, from the first two moments of `Z_t`
(`Walk.EZ`, `Walk.EZsq`) and the closed-form bound `Fluct.varZ_le`.
-/

open MeasureTheory Matrix Real

noncomputable section

namespace Fluct

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `E(Z − 1)² ≤ 𝒱 = FluctSimple.Vb d τ` (`Walk.EZ`, `Walk.EZsq`, `Fluct.varZ_le`) -/
theorem intZsq_le (hd : 2 ≤ d) (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1) (t : ℕ) :
    ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t ≤ FluctSimple.Vb d (Rqc.PowerSums.κ d (Setting.stepC B) * t) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hd0 : 0 < k + 2 := by omega
  have hZi := Walk.integrable_Z B hB t
  have hZ2i : Integrable (fun U => Walk.Z B t U ^ 2) (Walk.P t) := Walk.integrable_Z_sq B hB t
  have hmean : ∫ U, Walk.Z B t U ∂Walk.P t = 1 := Walk.EZ B hd0 hB htr t
  have hexp : ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t = ∫ U, Walk.Z B t U ^ 2 ∂Walk.P t - 1 := by
    have e : ∀ U, (Walk.Z B t U - 1) ^ 2 = (Walk.Z B t U ^ 2 - 2 * Walk.Z B t U) + 1 := fun U => by
      ring
    have h2 : Integrable (fun U => Walk.Z B t U ^ 2 - 2 * Walk.Z B t U) (Walk.P t) :=
      hZ2i.sub (hZi.const_mul 2)
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add h2 (integrable_const _),
      integral_sub hZ2i (hZi.const_mul 2), integral_const_mul, hmean, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hVle := Fluct.varZ_le B (Rqc.HC.harishChandra (k + 2)) hd hB htr hε t
  rw [hexp, Walk.EZsq B (Rqc.HC.harishChandra (k + 2)) hB t]
  refine le_trans (le_of_eq ?_) hVle
  push_cast
  ring

end Fluct

#print axioms Fluct.intZsq_le
