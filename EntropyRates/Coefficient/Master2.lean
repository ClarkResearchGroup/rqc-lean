import EntropyRates.Covariance.Master1
import RqcLean.Matrix.SpecSumDeriv
import EntropyRates.Coefficient.Defs
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Frobenius
import RqcLean.Probability.Integrable
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.Psi
import RqcLean.Spectral.Master
import RqcLean.Spectral.Pieri
import RqcLean.Spectral.PartitionPivots

/-!
# Rate note 2, §3: the master formula with base `p₁²` (`lem:master2`, l. 204–216)

Notation (0-indexed; the note's `m` is Lean's `m + 1`):
* `lab2 d = δ + (2)`, `lab11 d = δ + (1,1)` (`Rqc.partLabel`);
* `labM2 d m n = δ + (2) + n e_m`, `labM11 d m n = δ + (1,1) + n e_m` (`Rqc.Spherical.shift`); the four labels, their
  identities and pivot forms are in `RqcLean/Spectral/PartitionPivots.lean` (namespace `Rqc.Spectral`);
* `c2 d m n = Δ(δ+(2)+ne_m)/Δ(δ)`, `c11 d m n = Δ(δ+(1,1)+ne_m)/Δ(δ)` (the note's `c^μ_m(n)`).

Main statements:
* `master2` (`lem:master2`): `(tr X)² tr Xⁿ = Σ_m c2 ψ_{labM2} + Σ_m c11 ψ_{labM11}` for `X ≻ 0`: the Pieri rule of the
  core, `Rqc.Spectral.pieri`, for the base labels `δ+(2)` and `δ+(1,1)`, whose alternant ratios add up to `(tr X)²`
  (`Rqc.Spectral.trace_sq_eq_altRatio`); `c2 d m n = cLab (labM2 d m n)`, `c11 d m n = cLab (labM11 d m n)`;
* `E_master2`, `hasDerivAt_E_master2`: on the process (multiplicativity, dominated differentiation with the weight
  `(tr X_t)²`, `Walk.hasDerivAt_E_trace_pow_mul_trace_rpow`);
* `Dhat_mul_Zsq`: `d³ D̂ Z² = (tr X)² tr X log X`.

The label identities `labM2_zero_one = δ+(3)`, `labM2_one_one = labM11_zero_one = δ+(2,1)`,
`labM11_two_one = δ+(1³)` and the pivot forms of the new labels (`psi_labM2_eq`, …) are in
`Rqc.Spectral` (`RqcLean/Spectral/PartitionPivots.lean`).

Template: `Covariance.Master1` (the base-`p₁` version: `master1`, `E_master1`, `hasDerivAt_E_master1`, `psi_labL_eq`,
`hasDerivAt_psi_labL`).
-/

open MeasureTheory Matrix Filter Topology
open Rqc.Spherical (staircase shift vand alternant)
open scoped ComplexOrder

open Rqc.Spectral (lab2 lab11 labM2 labM11)

noncomputable section

namespace Coefficient

variable {d : ℕ}

/-! ## Labels and weights -/

/-- `c^{(2)}_m(n) = Δ(δ+(2)+ne_m)/Δ(δ)` -/
def c2 (d : ℕ) (m : Fin d) (n : ℝ) : ℝ := vand (labM2 d m n) / vand (staircase d)

/-- `c^{(1,1)}_m(n) = Δ(δ+(1,1)+ne_m)/Δ(δ)` -/
def c11 (d : ℕ) (m : Fin d) (n : ℝ) : ℝ := vand (labM11 d m n) / vand (staircase d)

/-! ## The master formula (`lem:master2`) -/

/-- **Lemma master2** (l. 204–216): `(tr X)² tr Xⁿ = Σ_{μ,m} c^μ_m(n) ψ_{δ+μ+ne_m}(X)`, `X ≻ 0`, `n ∈ ℝ`: the Pieri
rule `Rqc.Spectral.pieri` for the base labels `δ+(2)`, `δ+(1,1)`, with
`(tr X)² = altRatio (δ+(2)) X + altRatio (δ+(1,1)) X` (`Rqc.Spectral.trace_sq_eq_altRatio`; `2 ≤ d` is needed,
at `d = 1` the right side is `y² + y`). -/
theorem master2 (hd : 2 ≤ d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (n : ℝ) :
    Rqc.specSum id X ^ 2 * Rqc.specSum (fun x => x ^ n) X
      = ∑ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) X
        + ∑ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) X := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  calc Rqc.specSum id X ^ 2 * Rqc.specSum (fun x => x ^ n) X
      = Rqc.specSum (fun x => x ^ n) X * Rqc.Spectral.altRatio (Rqc.partLabel (k + 2) [2]) X
        + Rqc.specSum (fun x => x ^ n) X * Rqc.Spectral.altRatio (Rqc.partLabel (k + 2) [1, 1]) X := by
        rw [Rqc.Spectral.trace_sq_eq_altRatio hX]; ring
    _ = _ := by rw [Rqc.Spectral.pieri hX, Rqc.Spectral.pieri hX]; rfl

section process

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- `E[(tr X_t)² tr X_tⁿ] = Σ_{μ,m} c^μ_m(n) ψ_{δ+μ+ne_m}(A)^t` (`Walk.E_sum_psi`) -/
theorem E_master2 (hd : 2 ≤ d) (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    ∫ U, Rqc.specSum id (Walk.X B t U) ^ 2 * Rqc.specSum (fun x => x ^ n) (Walk.X B t U)
        ∂Walk.P t
      = ∑ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) (Bᴴ * B) ^ t
        + ∑ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) (Bᴴ * B) ^ t := by
  have h : (fun U => Rqc.specSum id (Walk.X B t U) ^ 2
        * Rqc.specSum (fun x => x ^ n) (Walk.X B t U))
      = fun U => ∑ i : Fin d ⊕ Fin d,
          Sum.elim (fun m => c2 d m n) (fun m => c11 d m n) i
            * Rqc.Spectral.psi (Sum.elim (fun m => labM2 d m n) (fun m => labM11 d m n) i)
              (Walk.X B t U) := by
    funext U
    rw [master2 hd (Walk.X_posDef B hB t U) n, Fintype.sum_sum_type]
    rfl
  rw [h, Walk.E_sum_psi B hB t, Fintype.sum_sum_type]
  rfl

/-- `∂_n E[(tr X_t)² tr X_tⁿ]|_{n=1} = E[(tr X_t)² tr X_t log X_t]` (weight `(tr X_t)²`, i.e. `j = 2` of
`Walk.hasDerivAt_E_trace_pow_mul_trace_rpow`) -/
theorem hasDerivAt_E_master2 (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt
      (fun n : ℝ => ∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
          * Rqc.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      (∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
          * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t) 1 :=
  Walk.hasDerivAt_E_trace_pow_mul_trace_rpow B hB t 2

/-- `d³ D̂ Z² = (tr X)² · tr X log X` (definitions of `Walk.Dhat`, `Walk.Z`; template `Covariance.Dhat_mul_Z`) -/
theorem Dhat_mul_Zsq (t : ℕ) (U : Fin t → Rqc.UG d) :
    (d : ℝ) ^ 3 * (Walk.Dhat B t U * Walk.Z B t U ^ 2)
      = Rqc.specSum id (Walk.X B t U) ^ 2
        * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    simp [Walk.Dhat, Walk.Z, Rqc.specSum]
  · have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    unfold Walk.Dhat Walk.Z
    field_simp

end process

end Coefficient
