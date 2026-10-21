import ExactEntropy.VarianceStatement
import ExactEntropy.Proof
import ExactEntropy.Variance.Tier1
import ExactEntropy.Variance.Tier2
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.Klein
import RqcLean.Haar.Poincare.Statement

/-!
# Proof of the variance bounds (Tier 1 and Tier 2)

`ExactEntropyStatement.theoremVar1 : ExactEntropyStatement.TheoremVar1`
(`ExactEntropy/VarianceStatement.lean`), from the library theorem `Variance.var_S_tier1`
(`ExactEntropy/Variance/Tier1.lean`).  Bridges:
* `hs ↔ Rqc.hs`, `PoincareU' ↔ Rqc.PoincareU` (both definitional);
* `VarS B t = Variance.pvar t (Sm ∘ Walk.X B t)` (`Proof.pathMeasure_eq`, `Proof.S_eq`,
  `Variance.S_eq_Sm`, `Variance.pvar_eq`);
* `ε B ≤ 1/33` gives the eigenvalue bounds `|λᵢ(Bᴴ B) − 1| ≤ ε B` used by `var_S_tier1`.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

theorem hs_eq (M : Matrix (Fin d) (Fin d) ℂ) : hs M = Rqc.hs M := rfl

/-- the self-contained Poincaré hypothesis is literally `Rqc.PoincareU` -/
theorem PoincareU'_iff (d : ℕ) : PoincareU' d ↔ Rqc.PoincareU d := Iff.rfl

theorem VarS_eq (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det) (hd : 0 < d) (t : ℕ) :
    VarS B t = Variance.pvar t (Rqc.vnEntropy ∘ Walk.X B t) := by
  have hc : Continuous (Rqc.vnEntropy ∘ Walk.X B t) :=
    (Variance.winCont_Sm hd).comp_X B hB t
  rw [Variance.pvar_eq hc, VarS, pathMeasure_eq]
  have hS : ∀ V, S B t V = (Rqc.vnEntropy ∘ Walk.X B t) V := fun V => by
    rw [S_eq, Variance.S_eq_Sm]; rfl
  simp_rw [hS]

theorem theoremVar1 : TheoremVar1 := by
  intro d B hd hP hε t
  have hε0 : 0 ≤ ε B := norm_nonneg _
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε B := fun i => by
    have h := norm_le_pi_norm (c B) i
    rwa [Real.norm_eq_abs] at h
  rw [VarS_eq B hB (by omega) t]
  exact Variance.var_S_tier1 hd ((PoincareU'_iff d).mp hP) B hε0 hε heig t

/-- Tier 2 (Theorem B), from `Variance.var_S_tier2` (`ExactEntropy/Variance/Tier2.lean`). -/
theorem theoremVar2 : TheoremVar2 := by
  intro d B htr hd hP hε t τ θτ
  have hB : IsUnit B.det := isUnit_det_of_ε_lt_one B (hε.trans_lt (by norm_num))
  rw [VarS_eq B hB (by omega) t]
  exact Variance.var_S_tier2 hd ((PoincareU'_iff d).mp hP) B htr hε t

end ExactEntropyStatement

#print axioms ExactEntropyStatement.PoincareU'_iff
#print axioms ExactEntropyStatement.theoremVar1
#print axioms ExactEntropyStatement.theoremVar2
