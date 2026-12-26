import EntropyRates.Covariance.Master1
import ExactEntropy.Brownian.Model
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Matrix.Eigenvalues.SpectralSum
import ExactEntropy.Walk.Process
import RqcLean.Matrix.Pivots.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Psi

/-!
# Rate note §3: the covariance exactly (`prop:exactcov`) and the Brownian covariance (`def:covB`)

* `covDZ B t = E[D̂ Z] − E D̂` — the covariance `Cov(D̂, Z)` (equal to it because `E Z = 1`,
  `Walk.EZ`; see `covDZ_eq`). Deviation: the note writes `Cov(D̂,Z)`; the formal object is
  `E[D̂Z] − E D̂`, which is what the proofs use.
* `exactCov` (`prop:exactcov`, `d = k + 2`): with `Ψ₁′ = ∂_nψ_{δ+(n+1)e₁}(A)|₁`,
  `Ψ₂′ = ∂_nψ_{δ+e₁+ne₂}(A)|₁` given as `HasDerivAt` hypotheses (as in `Walk.E_Dhat`):
  `d² Cov = c^{1′}₁(1) ζ_{(2)}^t + c^{1′}₂(1) ζ_{(1,1)}^t + Σ_{m≥3} c^{1′}_m(1) Ψ_m^t
            + t[n_{(2)} ζ_{(2)}^{t−1} Ψ₁′ + n_{(1,1)} ζ_{(1,1)}^{t−1} Ψ₂′] − d² E D̂`
  (`ζ_{(2)} = Walk.zeta2 B = 1 + y`, `ζ_{(1,1)} = Walk.zeta11 B = 1 − y′` by `Fluct.zeta2_stepMat`,
  `Fluct.zeta11_stepMat`; `E D̂` is `Walk.E_Dhat`, the note's `v2, Cor. 24`).
* `covB d τ` (`def:covB`): the right side with every `ψ_L(A)^t` replaced by `e^{τΛ(L−δ)}`, written
  out with `α = τ(d−1)/d²`, `α′ = τ(d+1)/d²`, `z_m = e^{−τ(m−1)/d}`, `θ_B = e^{−τ/d²}`, and `E D̂`
  replaced by `EulerMaclaurin.EDEM τ d` (`= Brownian.EDhatB d τ`, `Brownian.ED_brownian`).
* `Lambda_labL`, `covB_eq_brownian`: the `Λ` values quoted in `def:covB` and the identification of
  `covB` with the Brownian substitution (justification of the definition; not used downstream).
-/

open MeasureTheory Matrix Finset
open Rqc.Spherical (staircase shift)
open scoped ComplexOrder

noncomputable section

namespace Covariance

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `Cov(D̂, Z)` in the form `E[D̂ Z] − E D̂` -/
def covDZ (t : ℕ) : ℝ :=
  ∫ U, Walk.Dhat B t U * Walk.Z B t U ∂Walk.P t - ∫ U, Walk.Dhat B t U ∂Walk.P t

/-- `d² D̂ Z = tr X · tr X log X` (pointwise) -/
theorem Dhat_mul_Z (t : ℕ) (U : Fin t → Rqc.UG d) :
    (d : ℝ) ^ 2 * (Walk.Dhat B t U * Walk.Z B t U)
      = Rqc.specSum id (Walk.X B t U)
        * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    simp [Walk.Dhat, Walk.Z, Rqc.specSum]
  · unfold Walk.Dhat Walk.Z
    field_simp

/-- private: reindex a sum over `Fin k` shifted by `3` (the note's `m = i + 3`, `i : Fin k`) to a
sum over `Icc 3 (k+2)` (the note's 1-indexed `m`). -/
private theorem reindex3 (k : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin k, F ((i : ℕ) + 3) = ∑ j ∈ Icc 3 (k + 2), F j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 3))]
  rw [show Icc 3 (k + 2) = (Finset.range k).image (fun i => i + 3) by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - 3, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega]
  rw [Finset.sum_image (fun a _ b _ h => by omega)]

section exact

variable {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)

/-- **Proposition exactcov** (`d = k + 2`). The note's 1-indexed labels: `m = 1, 2` carry the
weights `n_{(2)}(H_{d+1} − 3/2)`, `n_{(1,1)}(H_{d−1} − 2)`; `m ≥ 3` carry `w1 d m`
(`lem:weights1`, `Covariance.hasDerivAt_c1_*`). Proof: `Dhat_mul_Z`, `hasDerivAt_E_master1`,
`E_master1`, the weights, and `HasDerivAt.unique` (template: `Walk.E_Dhat`). -/
theorem exactCov (hB : IsUnit B.det) (t : ℕ) {Ψ1' Ψ2' : ℝ}
    (h1 : HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 2) 0 n) (Bᴴ * B)) Ψ1' 1)
    (h2 : HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 2) 1 n) (Bᴴ * B)) Ψ2' 1) :
    ((k + 2 : ℕ) : ℝ) ^ 2 * covDZ B t
      = n2 k * (EulerMaclaurin.H (k + 3) - 3 / 2) * Walk.zeta2 B ^ t
        + n11 k * (EulerMaclaurin.H (k + 1) - 2) * Walk.zeta11 B ^ t
        + ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Psi B m ^ t
        + t * (n2 k * Walk.zeta2 B ^ (t - 1) * Ψ1' + n11 k * Walk.zeta11 B ^ (t - 1) * Ψ2')
        - ((k + 2 : ℕ) : ℝ) ^ 2 * ∫ U, Walk.Dhat B t U ∂Walk.P t := by
  have hA : (Bᴴ * B).PosDef := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  set ψ : Fin (k + 2) → ℝ → ℝ := fun m n => Rqc.Spectral.psi (labL (k + 2) m n) (Bᴴ * B) with hψdef
  -- the derivative of each of the three kinds of term in the master-formula weighted sum
  have hterm0 : HasDerivAt (fun n => c1 (k + 2) 0 n * ψ 0 n ^ t)
      (n2 k * (EulerMaclaurin.H (k + 3) - 3 / 2) * ψ 0 1 ^ t
        + c1 (k + 2) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * Ψ1')) 1 :=
    hasDerivAt_c1_zero.mul (h1.pow t)
  have hterm1 : HasDerivAt (fun n => c1 (k + 2) 1 n * ψ 1 n ^ t)
      (n11 k * (EulerMaclaurin.H (k + 1) - 2) * ψ 1 1 ^ t
        + c1 (k + 2) 1 1 * ((t : ℝ) * ψ 1 1 ^ (t - 1) * Ψ2')) 1 :=
    hasDerivAt_c1_one.mul (h2.pow t)
  have htermS : ∀ i : Fin k, HasDerivAt (fun n => c1 (k + 2) i.succ.succ n * ψ i.succ.succ n ^ t)
      (w1 (k + 2) ((i : ℕ) + 3) * ψ i.succ.succ 1 ^ t
        + c1 (k + 2) i.succ.succ 1 * ((t : ℝ) * ψ i.succ.succ 1 ^ (t - 1)
          * deriv (ψ i.succ.succ) 1)) 1 := fun i =>
    (hasDerivAt_c1_ss i).mul
      ((hasDerivAt_psi_labL (k := k + 1) hA i.succ.succ
        (Fin.succ_ne_zero _)).differentiableAt.hasDerivAt.pow t)
  -- the derivative of the whole master-formula sum, via `Fin.sum_univ_succ` twice
  have hRHS : HasDerivAt (fun n => ∑ m : Fin (k + 2), c1 (k + 2) m n * ψ m n ^ t)
      ((n2 k * (EulerMaclaurin.H (k + 3) - 3 / 2) * ψ 0 1 ^ t
          + c1 (k + 2) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * Ψ1'))
        + ((n11 k * (EulerMaclaurin.H (k + 1) - 2) * ψ 1 1 ^ t
            + c1 (k + 2) 1 1 * ((t : ℝ) * ψ 1 1 ^ (t - 1) * Ψ2'))
          + ∑ i : Fin k, (w1 (k + 2) ((i : ℕ) + 3) * ψ i.succ.succ 1 ^ t
              + c1 (k + 2) i.succ.succ 1 * ((t : ℝ) * ψ i.succ.succ 1 ^ (t - 1)
                * deriv (ψ i.succ.succ) 1)))) 1 := by
    have e : (fun n => ∑ m : Fin (k + 2), c1 (k + 2) m n * ψ m n ^ t)
        = fun n => c1 (k + 2) 0 n * ψ 0 n ^ t
          + (c1 (k + 2) 1 n * ψ 1 n ^ t
            + ∑ i : Fin k, c1 (k + 2) i.succ.succ n * ψ i.succ.succ n ^ t) := by
      funext n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
    rw [e]
    exact hterm0.add (hterm1.add (HasDerivAt.fun_sum fun i _ => htermS i))
  -- the left side: `E master1`
  have hLHS := hasDerivAt_E_master1 B hB t
  have hfun : (fun n : ℝ => ∫ U, Rqc.specSum id (Walk.X B t U)
        * Rqc.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      = fun n => ∑ m : Fin (k + 2), c1 (k + 2) m n * ψ m n ^ t :=
    funext fun n => E_master1 B hB t n
  rw [hfun] at hLHS
  have hE := hLHS.unique hRHS
  -- assemble via `Dhat_mul_Z`
  have hDZ : (fun U => ((k + 2 : ℕ) : ℝ) ^ 2 * (Walk.Dhat B t U * Walk.Z B t U))
      = fun U => Rqc.specSum id (Walk.X B t U)
        * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) :=
    funext fun U => Dhat_mul_Z B t U
  have hint : ((k + 2 : ℕ) : ℝ) ^ 2 * (∫ U, Walk.Dhat B t U * Walk.Z B t U ∂Walk.P t)
      = ∫ U, Rqc.specSum id (Walk.X B t U)
          * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t := by
    rw [← integral_const_mul, hDZ]
  have hpsi_eq : ∀ i : Fin k, Psi B ((i : ℕ) + 3) = ψ i.succ.succ 1 := by
    intro i
    have hlt : (i : ℕ) + 3 - 1 < k + 2 := by omega
    show (if h : (i : ℕ) + 3 - 1 < k + 2
        then Rqc.Spectral.psi (labL (k + 2) ⟨(i : ℕ) + 3 - 1, h⟩ 1) (Bᴴ * B) else 0) = ψ i.succ.succ 1
    rw [dite_eq_left hlt]
    have hval : (⟨(i : ℕ) + 3 - 1, hlt⟩ : Fin (k + 2)) = i.succ.succ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [hval]
  have hz2 : ψ 0 1 = Walk.zeta2 B := by
    show Rqc.Spectral.psi (labL (k + 2) 0 1) (Bᴴ * B) = Walk.zeta2 B
    rw [labL_zero_one]
  have hz11 : ψ 1 1 = Walk.zeta11 B := by
    show Rqc.Spectral.psi (labL (k + 2) 1 1) (Bᴴ * B) = Walk.zeta11 B
    rw [labL_one_one]
  have hSum : ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Psi B m ^ t
      = ∑ i : Fin k, w1 (k + 2) ((i : ℕ) + 3) * ψ i.succ.succ 1 ^ t := by
    rw [← reindex3 k (fun m => w1 (k + 2) m * Psi B m ^ t)]
    exact Finset.sum_congr rfl fun i _ => by rw [hpsi_eq i]
  have hDeq : covDZ B t = ∫ U, Walk.Dhat B t U * Walk.Z B t U ∂Walk.P t
      - ∫ U, Walk.Dhat B t U ∂Walk.P t := rfl
  rw [hDeq, mul_sub, hint, hE, c1_zero_one, c1_one_one, hz2, hz11, hSum]
  have hzero : ∀ i : Fin k, c1 (k + 2) i.succ.succ 1 = 0 := c1_ss_one
  simp only [hzero, zero_mul, add_zero]
  ring

end exact

/-! ## The Brownian covariance (`def:covB`) -/

/-- **Definition covB**: `Cov_B(τ, d)`, i.e. `d⁻²` times
`n_{(2)}(H_{d+1}−3/2) e^α + n_{(1,1)}(H_{d−1}−2) e^{−α′} + Σ_{m=3}^d c^{1′}_m(1) z_m θ_B
 + n_{(2)} (3/2) α e^α − n_{(1,1)} (τ/(2d))(1 + 3/d) e^{−α′} − d² EDEM(τ, d)`. -/
def covB (d : ℕ) (τ : ℝ) : ℝ :=
  let D : ℝ := d
  let α : ℝ := τ * (D - 1) / D ^ 2
  let α' : ℝ := τ * (D + 1) / D ^ 2
  let θB : ℝ := Real.exp (-τ / D ^ 2)
  (1 / D ^ 2) *
    (D * (D + 1) / 2 * (EulerMaclaurin.H (d + 1) - 3 / 2) * Real.exp α
      + D * (D - 1) / 2 * (EulerMaclaurin.H (d - 1) - 2) * Real.exp (-α')
      + ∑ m ∈ Icc 3 d, w1 d m * Real.exp (-τ * ((m : ℝ) - 1) / D) * θB
      + D * (D + 1) / 2 * (3 / 2 * α * Real.exp α)
      - D * (D - 1) / 2 * (τ / (2 * D) * (1 + 3 / D) * Real.exp (-α'))
      - D ^ 2 * EulerMaclaurin.EDEM τ d)

end Covariance
