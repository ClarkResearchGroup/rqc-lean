import ExactEntropy.MeanAllTauStatement
import ExactEntropy.Bridge
import ExactEntropy.VarianceLogFreeProof
import ExactEntropy.LogFree.MeanAllTau
import RqcLean.Entropy.Klein
import RqcLean.Spectral.PowerSums

/-!
# Proof of `TheoremMeanAllTau`

`LogFree.mean_all_tau` (mean identity + `E D̂` vs `D(τ)`) with the variance input `LogFree.var_S_logFree`.
Bridges (`ExactEntropy/Bridge.lean`): `S ↔ Fluct.S` (`S_eq`), `pathMeasure ↔ Walk.P`, `D ↔ EulerMaclaurin.D` for `τ > 0`,
`Vb ↔ FluctSimple.Vb`, and `pvar (Fluct.S) = pvar (Sm ∘ X)` (`Variance.S_eq_Sm`).
-/

open Matrix MeasureTheory Real

namespace ExactEntropyStatement

variable {d : ℕ}

theorem Vb_eq (d τ : ℝ) : Vb d τ = FluctSimple.Vb d τ := by
  unfold Vb FluctSimple.Vb; ring_nf

theorem theoremMeanAllTau : TheoremMeanAllTau := by
  intro d B htr hd hε hp2 t ht
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have hκpos : 0 < κ B * (t : ℝ) :=
    mul_pos (Rqc.PowerSums.κ_pos (by omega) (Setting.stepC B) hp2) (by exact_mod_cast ht)
  have hvar := LogFree.var_S_logFree hd B htr hε t
  have hpv : Variance.pvar t (Fluct.S B t) = Variance.pvar t (Rqc.vnEntropy ∘ Walk.X B t) := by
    have : Fluct.S B t = Rqc.vnEntropy ∘ Walk.X B t := funext fun V => Variance.S_eq_Sm B t V
    rw [this]
  rw [← hpv] at hvar
  have h := LogFree.mean_all_tau B hB htr hd hε hp2 t ht hvar
  simp only at h
  have hSeq : (∫ V, S B t V ∂(pathMeasure t)) = ∫ V, Fluct.S B t V ∂(Walk.P t) := by
    rw [pathMeasure_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall (S_eq B t))
  rw [hSeq, D_eq _ hκpos]
  unfold betaOd
  rw [Vb_eq]
  refine h.trans (le_of_eq ?_)
  rw [ε_eq, κ_eq, show LogFree.VS3 = VS3 from rfl]
  ring

end ExactEntropyStatement
