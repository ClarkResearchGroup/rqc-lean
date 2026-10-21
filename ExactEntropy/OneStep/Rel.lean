import ExactEntropy.Setting
import ExactEntropy.CChannel.PivotRel
import ExactEntropy.CChannel.PivotM1
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi

/-!
# §3 One step: `prop:rel` and `lem:m1` on the process

The per-step labels of the monitored process are values of the spherical function (= pivot
transform, `Rqc.Spectral.psi`) of the one-step matrix `A = Bᴴ B` (`Setting.stepMat`):

* `ζ_m := ψ_{δ+e_m}(A)` (`OneStep.zeta`, paper-indexed `m`; `0` for `m > d`);
* `g₁ := ∂_n ψ_{δ+ne₁}(A)|_{n=1}`.

Bridges to the `CChannel` pivot files, which work with `diag(y_A)`:
* `zeta_eq_zetaP`: `ζ_m = zetaP y_A m` — the pivot transform with a single exponent `1` is the Haar
  integral of one pivot, and `ψ(A) = ψ(diag y_A)` (spectral theorem + `Rqc.Spectral.psi_conj`);
* `g1_hasDerivAt`: `g₁ = E[(1+u) log(1+u)]`, `u = (U diag(c) U†)₀₀`.

Then `rel`, `rel_log` (`prop:rel`) and `m1` (`lem:m1`) are `CChannel.pivot_rel`,
`CChannel.pivot_rel_log`, `CChannel.m1P_rel` restated for `ζ_m`, `g₁`. No `PivotFacts`, no `Model`:
`ζ_m` is by definition the pivot mean.
-/

open Matrix MeasureTheory
open Rqc.Spherical (staircase shift)

noncomputable section

namespace OneStep

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- the per-step eigenvalue `ζ_m = ψ_{δ+e_m}(A)` (paper's `m`, `1`-indexed; `0` if `m − 1 ≥ d`) -/
def zeta (m : ℕ) : ℝ :=
  if h : m - 1 < d then Rqc.Spectral.psi (shift (staircase d) 1 ⟨m - 1, h⟩) (Setting.stepMat B) else 0

/-- `ζ` at a `0`-indexed label -/
theorem psi_shift_one_eq_zeta (i : Fin d) :
    Rqc.Spectral.psi (shift (staircase d) 1 i) (Setting.stepMat B) = zeta B ((i : ℕ) + 1) := by
  have h : (i : ℕ) + 1 - 1 < d := by omega
  unfold zeta
  simp only [h, ↓reduceDIte]
  congr 3

/-- **Bridge**: `ζ_m = zetaP y_A m = E_U π_{m−1}(U diag(y_A) U†)` -/
theorem zeta_eq_zetaP (m : ℕ) : zeta B m = CChannel.zetaP (Setting.stepEig B) m := by
  unfold zeta
  by_cases h : m - 1 < d
  · rw [CChannel.zetaP_eq _ _ h]
    simp only [h, ↓reduceDIte]
    rw [ Setting.psi_stepMat, Walk.Moments_psi_shift]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    simp only [Real.rpow_one]
    rfl
  · unfold CChannel.zetaP
    simp only [h, ↓reduceDIte]

/-- **Proposition `rel`** (relative form): for `2 ≤ m ≤ d`,
`ζ_m − 1 = −(κ(m−1)/d)(1 + η'_m)` with `|η'_m| ≤ ρ_m`. -/
theorem rel (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m)
    (hmd : m ≤ d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    ∃ η' : ℝ, |η'| ≤ CChannel.ρmP d m (Setting.stepC B) ∧
      zeta B m - 1 = -(Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d) * (1 + η') := by
  rw [zeta_eq_zetaP]
  exact CChannel.pivot_rel (Setting.stepEig B) hd m hm hmd (Setting.sum_stepC B htr) hp2 hε

/-- **Proposition `rel`** (log form): for `2 ≤ m ≤ d`, `ζ_m > 0` and
`log ζ_m = −(κ(m−1)/d)(1 + η_m)` with `|η_m| ≤ ρ_m + κ(1+ρ_m)²`
(the hypothesis `κ(1+ρ_m) ≤ 1/2` is discharged by `CChannel.κρP_le_half`). -/
theorem rel_log (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d) (m : ℕ) (hm : 2 ≤ m)
    (hmd : m ≤ d) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    0 < zeta B m ∧
    ∃ η : ℝ, |η| ≤ CChannel.ρmP d m (Setting.stepC B) + Rqc.PowerSums.κ d (Setting.stepC B) *
        (1 + CChannel.ρmP d m (Setting.stepC B)) ^ 2 ∧
      Real.log (zeta B m) = -(Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d) * (1 + η) := by
  rw [zeta_eq_zetaP]
  exact CChannel.pivot_rel_log (Setting.stepEig B) hd m hm hmd (Setting.sum_stepC B htr) hp2 hε
    (CChannel.κρP_le_half hd m hm hmd _ hε)

section m1

variable {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

/-- `(U diag(y_A) U†)₀₀ = 1 + u`, `u = (U diag(c) U†)₀₀` -/
theorem entry_eq_one_add_u (U : Rqc.UG (k + 1)) :
    (Rqc.cj U (diagonal fun i => (Setting.stepEig B i : ℂ)) ⟨0, Nat.succ_pos k⟩
        ⟨0, Nat.succ_pos k⟩).re = 1 + CChannel.pm1u (Setting.stepC B) U := by
  have hdiag : (diagonal fun i => (Setting.stepEig B i : ℂ))
      = diagonal fun i => ((1 + Setting.stepC B i : ℝ) : ℂ) := by
    congr 1
    funext i
    simp [Setting.stepC]
  rw [hdiag, ← CChannel.pm1_pivot_eq, CChannel.pm1_schurPivot_zero]

/-- **Bridge for `g₁`**: `∂_n ψ_{δ+ne₁}(A)|_{n=1} = E[(1+u) log(1+u)]` (unitary invariance) -/
theorem g1_hasDerivAt (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Setting.stepMat B))
      (∫ U, (1 + CChannel.pm1u (Setting.stepC B) U)
          * Real.log (1 + CChannel.pm1u (Setting.stepC B) U) ∂Rqc.haarU) 1 := by
  have h := Walk.hasDerivAt_psi_first (Nat.succ_pos k)
    (Rqc.Spectral.diagonal_posDef (Setting.stepEig_pos B hB))
  have e : (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Setting.stepMat B))
      = fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n ⟨0, Nat.succ_pos k⟩)
          (diagonal fun i => (Setting.stepEig B i : ℂ)) :=
    funext fun n => Setting.psi_stepMat B _
  rw [e]
  simp_rw [entry_eq_one_add_u] at h
  exact h

/-- **Lemma `m1`**: `n ↦ ψ_{δ+ne₁}(A)` is differentiable at `1` with derivative
`g₁ = κ(d−1)/(2d²)(1 + η₁)`, `|η₁| ≤ ρ₁`. -/
theorem m1 (hB : IsUnit B.det) (htr : (Setting.stepMat B).trace.re = (k + 1 : ℕ))
    (hd : 3 ≤ k + 1) (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    ∃ g₁ η₁ : ℝ,
      HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Setting.stepMat B)) g₁ 1
      ∧ g₁ = Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * (((k + 1 : ℕ) : ℝ) - 1)
          / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) * (1 + η₁)
      ∧ |η₁| ≤ CChannel.ρ₁P (k + 1) (Setting.stepC B) := by
  obtain ⟨η₁, hg, hη⟩ := CChannel.m1P_rel hd (Setting.stepC B) (Setting.sum_stepC B htr) hε hp2
  exact ⟨_, η₁, g1_hasDerivAt B hB, hg, hη⟩

end m1

end OneStep

end

#print axioms OneStep.zeta_eq_zetaP
#print axioms OneStep.rel
#print axioms OneStep.rel_log
#print axioms OneStep.m1
