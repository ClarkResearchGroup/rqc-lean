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
import RqcLean.Spectral.PartitionPivots

/-!
# Rate note 2, §3: the master formula with base `p₁²` (`lem:master2`, l. 204–216)

Notation (0-indexed; the note's `m` is Lean's `m + 1`):
* `lab2 d = δ + (2)`, `lab11 d = δ + (1,1)` (`Rqc.partLabel`);
* `labM2 d m n = δ + (2) + n e_m`, `labM11 d m n = δ + (1,1) + n e_m` (`Rqc.Spherical.shift`); the four labels, their
  identities and pivot forms are in `RqcLean/Spectral/PartitionPivots.lean` (namespace `Rqc.Spectral`);
* `c2 d m n = Δ(δ+(2)+ne_m)/Δ(δ)`, `c11 d m n = Δ(δ+(1,1)+ne_m)/Δ(δ)` (the note's `c^μ_m(n)`).

Main statements:
* `sum_sq_mul_alternant_staircase` (Pieri, `p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}`, l. 212) and
  `master2_pointwise` (both node shifts);
* `master2` (`lem:master2`): `(tr X)² tr Xⁿ = Σ_m c2 ψ_{labM2} + Σ_m c11 ψ_{labM11}` for `X ≻ 0`;
* `E_master2`, `hasDerivAt_E_master2`: on the process (multiplicativity, dominated differentiation);
* `Dhat_mul_Zsq`: `d³ D̂ Z² = (tr X)² tr X log X`.

The label identities `labM2_zero_one = δ+(3)`, `labM2_one_one = labM11_zero_one = δ+(2,1)`,
`labM11_two_one = δ+(1³)` and the pivot forms of the new labels (`psi_labM2_eq`, …) are in
`Rqc.Spectral` (`RqcLean/Spectral/PartitionPivots.lean`).

Templates: `Covariance.Master1` (the base-`p₁` version: `sum_mul_alternant_staircase`, `master1_pointwise`,
`master1_simple`, `master1`, `E_master1`, `hasDerivAt_E_master1`, `psi_labL_eq`, `hasDerivAt_psi_labL`).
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

/-- Pieri (l. 212; v2 Prop. 18): `p₁² a_δ = a_{δ+(2)} + a_{δ+(1,1)}`
(`Rqc.Spherical.sum_sq_mul_alternant_staircase`). `2 ≤ d` is needed (at `d = 1` the right side is `y² + y`). -/
theorem sum_sq_mul_alternant_staircase (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i) ^ 2 * alternant y (staircase d) = alternant y (lab2 d) + alternant y (lab11 d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [lab2, lab11, Rqc.Spectral.partLabel_two, Rqc.Spectral.partLabel_one_one]
  exact Rqc.Spherical.sum_sq_mul_alternant_staircase y hy

/-- both node shifts: `p₁² pₙ a_δ = Σ_m a_{δ+(2)+ne_m} + Σ_m a_{δ+(1,1)+ne_m}` -/
theorem master2_pointwise (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) (n : ℝ) :
    (∑ i, y i) ^ 2 * Rqc.Spherical.rpowSum y n * alternant y (staircase d)
      = ∑ m, alternant y (labM2 d m n) + ∑ m, alternant y (labM11 d m n) := by
  have h1 := sum_sq_mul_alternant_staircase hd y hy
  have h2 := Rqc.Spherical.node_shift y (lab2 d) n hy
  have h3 := Rqc.Spherical.node_shift y (lab11 d) n hy
  calc (∑ i, y i) ^ 2 * Rqc.Spherical.rpowSum y n * alternant y (staircase d)
      = Rqc.Spherical.rpowSum y n * ((∑ i, y i) ^ 2 * alternant y (staircase d)) := by ring
    _ = Rqc.Spherical.rpowSum y n * alternant y (lab2 d)
        + Rqc.Spherical.rpowSum y n * alternant y (lab11 d) := by rw [h1]; ring
    _ = ∑ m, alternant y (labM2 d m n) + ∑ m, alternant y (labM11 d m n) := by
        rw [h2, h3]; rfl

/-- at simple spectrum (HC's formula `Rqc.Spectral.alt_ratio_eq_psi`; labels with a repeated entry have
`a_L = 0 = Δ(L)`) -/
theorem master2_simple (hd : 2 ≤ d) {y : Fin d → ℝ}
    (hy : ∀ i, 0 < y i) (hinj : Function.Injective y) (n : ℝ) :
    (∑ i, y i) ^ 2 * ∑ i, y i ^ n
      = ∑ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
        + ∑ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ)) := by
  have hδ := Rqc.Spectral.alternant_staircase_ne_zero (d := d) hinj
  have h := master2_pointwise hd y hy n
  have hpow : Rqc.Spherical.rpowSum y n = ∑ i, y i ^ n := rfl
  rw [hpow] at h
  have hterm2 : ∀ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
      = alternant y (labM2 d m n) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (labM2 d m n) = 0
    · rw [Rqc.Spherical.alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp [c2, hv]
    · rw [c2, Rqc.Spectral.alt_ratio_eq_psi hy hinj hv]
  have hterm11 : ∀ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ))
      = alternant y (labM11 d m n) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (labM11 d m n) = 0
    · rw [Rqc.Spherical.alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp [c11, hv]
    · rw [c11, Rqc.Spectral.alt_ratio_eq_psi hy hinj hv]
  simp_rw [hterm2, hterm11]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← h, mul_div_cancel_right₀ _ hδ]

/-- **Lemma master2** (l. 204–216): `(tr X)² tr Xⁿ = Σ_{μ,m} c^μ_m(n) ψ_{δ+μ+ne_m}(X)`, `X ≻ 0`, `n ∈ ℝ`
(density + continuity, `Rqc.Spectral.eq_of_simple`, as `Covariance.master1`) -/
theorem master2 (hd : 2 ≤ d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (n : ℝ) :
    Rqc.specSum id X ^ 2 * Rqc.specSum (fun x => x ^ n) X
      = ∑ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) X
        + ∑ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := Rqc.Spectral.exists_diag hX
  have e1 : Rqc.specSum id X = ∑ i, y i := by rw [hspec]; simp
  have e2 : Rqc.specSum (fun x => x ^ n) X = ∑ i, y i ^ n := hspec _
  rw [e1, e2]
  simp_rw [hpsi]
  refine Rqc.Spectral.eq_of_simple
    (f := fun y : Fin d → ℝ => (∑ i, y i) ^ 2 * ∑ i, y i ^ n)
    (g := fun y : Fin d → ℝ =>
      ∑ m, c2 d m n * Rqc.Spectral.psi (labM2 d m n) (diagonal fun i => (y i : ℂ))
        + ∑ m, c11 d m n * Rqc.Spectral.psi (labM11 d m n) (diagonal fun i => (y i : ℂ)))
    ?_ ?_ (fun y hy hinj => master2_simple hd hy hinj n) hy
  · exact ((continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn).pow 2).mul
      (Rqc.Spectral.continuousOn_sum_rpow n)
  · exact (continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.mul (Rqc.Spectral.continuousOn_psi_diag (labM2 d m n))).add
      (continuousOn_finsetSum _ fun m _ =>
        continuousOn_const.mul (Rqc.Spectral.continuousOn_psi_diag (labM11 d m n)))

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

/-- `∂_n E[(tr X_t)² tr X_tⁿ]|_{n=1} = E[(tr X_t)² tr X_t log X_t]` (`Rqc.hasDerivAt_integral_mul_specSum_rpow`
with the weight `(tr X_t)² ≤ (d·winHi)²`; template `Covariance.hasDerivAt_E_master1`) -/
theorem hasDerivAt_E_master2 (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt
      (fun n : ℝ => ∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
          * Rqc.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      (∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
          * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t) 1 := by
  have h := Rqc.hasDerivAt_integral_mul_specSum_rpow (μ := Walk.P t) (Walk.winLo_pos B t)
    (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)
    (F := fun U => Rqc.specSum id (Walk.X B t U) ^ 2) (C := (d * Walk.winHi B t) ^ 2)
    ((Walk.continuous_specSum_X B hB t continuousOn_id).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun U => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (Rqc.abs_specSum_id_le (Walk.winLo_pos B t).le (Walk.X_mem_specIn B hB t U)) 2) 1
  simpa only [Real.rpow_one] using h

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
