import Misc.ExactEntropy.VarianceConditionalStatement
import ExactEntropy.Bridge
import Misc.ExactEntropy.Variance.LogSqBound
import Misc.ExactEntropy.Variance.MomentBound
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Entropy.Klein
import Misc.RqcLean.Haar.Poincare.Defs

/-!
# Proof of the variance bounds (the `log²` bound and the moment bound)

`ExactEntropyStatement.theoremVar1 : ExactEntropyStatement.TheoremVar1`
(`Misc/ExactEntropy/VarianceConditionalStatement.lean`), from the library theorem `Variance.var_S_logSq`
(`Misc/ExactEntropy/Variance/LogSqBound.lean`), which has the constant `35` where the statement has `138`.  Bridges:
* `hs ↔ Rqc.hs`, `PoincareU' ↔ Rqc.PoincareU` (both definitional);
* `VarS B t = Variance.pvar t (Sm ∘ Walk.X B t)` (`VarS_eq`, `ExactEntropy/Bridge.lean`);
* `ε B ≤ 1/33` gives the eigenvalue bounds `|λᵢ(Bᴴ B) − 1| ≤ ε B` used by `var_S_logSq`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

theorem hs_eq (M : Matrix (Fin d) (Fin d) ℂ) : hs M = Rqc.hs M := rfl

/-- the self-contained Poincaré hypothesis is literally `Rqc.PoincareU` -/
theorem PoincareU'_iff (d : ℕ) : PoincareU' d ↔ Rqc.PoincareU d := Iff.rfl

theorem theoremVar1 : TheoremVar1 := by
  intro d B hd hP hε t
  have hε0 : 0 ≤ ε B := norm_nonneg _
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε B := fun i => by
    have h := norm_le_pi_norm (c B) i
    rwa [Real.norm_eq_abs] at h
  rw [VarS_eq B hB t]
  refine (Variance.var_S_logSq hd ((PoincareU'_iff d).mp hP) B hε0 hε heig t).trans ?_
  have hx : 0 ≤ (t : ℝ) * ε B ^ 2 * Real.log d ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

/-- Moment bound (Theorem B), from `Variance.var_S_moment` (`Misc/ExactEntropy/Variance/MomentBound.lean`). -/
theorem theoremVar2 : TheoremVar2 := by
  intro d B htr hd hP hε t τ θτ
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  rw [VarS_eq B hB t]
  exact Variance.var_S_moment hd ((PoincareU'_iff d).mp hP) B htr hε t

end ExactEntropyStatement
