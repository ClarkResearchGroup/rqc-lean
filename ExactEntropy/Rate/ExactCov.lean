import ExactEntropy.Rate.Master1
import ExactEntropy.Brownian.Model
import RqcLean.Analysis.EulerMaclaurin
import RqcLean.Matrix.SpecSum
import ExactEntropy.Walk.Process
import RqcLean.Matrix.Cholesky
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

namespace Rate

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `Cov(D̂, Z)` in the form `E[D̂ Z] − E D̂` -/
def covDZ (t : ℕ) : ℝ :=
  ∫ U, Walk.Dhat B t U * Walk.Z B t U ∂Walk.P t - ∫ U, Walk.Dhat B t U ∂Walk.P t

/-- `covDZ` is the covariance: `E[D̂ Z] − E D̂ = E[(D̂ − E D̂)(Z − 1)]` since `E Z = 1` -/
theorem covDZ_eq (hd : 0 < d) (hB : IsUnit B.det) (htr : (Bᴴ * B).trace.re = d) (t : ℕ) :
    covDZ B t = ∫ U, (Walk.Dhat B t U - ∫ V, Walk.Dhat B t V ∂Walk.P t) * (Walk.Z B t U - 1)
      ∂Walk.P t := by
  have hDI : Integrable (Walk.Dhat B t) (Walk.P t) := Walk.integrable_Dhat B hB t
  have hZI : Integrable (Walk.Z B t) (Walk.P t) := Walk.integrable_Z B hB t
  have hDZI : Integrable (fun U => Walk.Dhat B t U * Walk.Z B t U) (Walk.P t) :=
    Walk.integrable_of_continuous_path
      ((Walk.continuous_Dhat B hB t).mul (Walk.continuous_Z B hB t))
  have hEZ : ∫ U, Walk.Z B t U ∂Walk.P t = 1 := Walk.EZ B hd hB htr t
  set ED : ℝ := ∫ V, Walk.Dhat B t V ∂Walk.P t with hEDdef
  have h1 : Integrable (fun U => Walk.Dhat B t U * Walk.Z B t U - Walk.Dhat B t U) (Walk.P t) :=
    hDZI.sub hDI
  have h2 : Integrable (fun U => ED * Walk.Z B t U) (Walk.P t) := hZI.const_mul ED
  have h3 : Integrable
      (fun U => Walk.Dhat B t U * Walk.Z B t U - Walk.Dhat B t U - ED * Walk.Z B t U)
      (Walk.P t) := h1.sub h2
  have hexpand : (fun U => (Walk.Dhat B t U - ED) * (Walk.Z B t U - 1))
      = fun U => Walk.Dhat B t U * Walk.Z B t U - Walk.Dhat B t U - ED * Walk.Z B t U + ED := by
    funext U; ring
  rw [hexpand,
    integral_add h3 (integrable_const ED),
    integral_sub h1 h2, integral_sub hDZI hDI, integral_const_mul,
    hEZ, integral_const]
  simp only [mul_one, probReal_univ, one_smul]
  unfold covDZ
  ring

/-- `d² D̂ Z = tr X · tr X log X` (pointwise) -/
theorem Dhat_mul_Z (t : ℕ) (U : Fin t → Rqc.UG d) :
    (d : ℝ) ^ 2 * (Walk.Dhat B t U * Walk.Z B t U)
      = Rqc.specSum id (Walk.X B t U)
        * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    simp [Walk.Dhat, Walk.Z, Rqc.specSum]
  · have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    unfold Walk.Dhat Walk.Z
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
(`lem:weights1`, `Rate.hasDerivAt_c1_*`). Proof: `Dhat_mul_Z`, `hasDerivAt_E_master1`,
`E_master1`, the weights, and `HasDerivAt.unique` (template: `Walk.E_Dhat`). -/
theorem exactCov (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det) (t : ℕ) {Ψ1' Ψ2' : ℝ}
    (h1 : HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 2) 0 n) (Bᴴ * B)) Ψ1' 1)
    (h2 : HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 2) 1 n) (Bᴴ * B)) Ψ2' 1) :
    ((k + 2 : ℕ) : ℝ) ^ 2 * covDZ B t
      = n2 k * (Rqc.EulerMaclaurin.H (k + 3) - 3 / 2) * Walk.zeta2 B ^ t
        + n11 k * (Rqc.EulerMaclaurin.H (k + 1) - 2) * Walk.zeta11 B ^ t
        + ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Psi B m ^ t
        + t * (n2 k * Walk.zeta2 B ^ (t - 1) * Ψ1' + n11 k * Walk.zeta11 B ^ (t - 1) * Ψ2')
        - ((k + 2 : ℕ) : ℝ) ^ 2 * ∫ U, Walk.Dhat B t U ∂Walk.P t := by
  have hA : (Bᴴ * B).PosDef := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  set ψ : Fin (k + 2) → ℝ → ℝ := fun m n => Rqc.Spectral.psi (labL (k + 2) m n) (Bᴴ * B) with hψdef
  -- the derivative of each of the three kinds of term in the master-formula weighted sum
  have hterm0 : HasDerivAt (fun n => c1 (k + 2) 0 n * ψ 0 n ^ t)
      (n2 k * (Rqc.EulerMaclaurin.H (k + 3) - 3 / 2) * ψ 0 1 ^ t
        + c1 (k + 2) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * Ψ1')) 1 :=
    hasDerivAt_c1_zero.mul (h1.pow t)
  have hterm1 : HasDerivAt (fun n => c1 (k + 2) 1 n * ψ 1 n ^ t)
      (n11 k * (Rqc.EulerMaclaurin.H (k + 1) - 2) * ψ 1 1 ^ t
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
      ((n2 k * (Rqc.EulerMaclaurin.H (k + 3) - 3 / 2) * ψ 0 1 ^ t
          + c1 (k + 2) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * Ψ1'))
        + ((n11 k * (Rqc.EulerMaclaurin.H (k + 1) - 2) * ψ 1 1 ^ t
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
    funext fun n => E_master1 B H hB t n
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
    rw [dif_pos hlt]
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
    (D * (D + 1) / 2 * (Rqc.EulerMaclaurin.H (d + 1) - 3 / 2) * Real.exp α
      + D * (D - 1) / 2 * (Rqc.EulerMaclaurin.H (d - 1) - 2) * Real.exp (-α')
      + ∑ m ∈ Icc 3 d, w1 d m * Real.exp (-τ * ((m : ℝ) - 1) / D) * θB
      + D * (D + 1) / 2 * (3 / 2 * α * Real.exp α)
      - D * (D - 1) / 2 * (τ / (2 * D) * (1 + 3 / D) * Real.exp (-α'))
      - D ^ 2 * EulerMaclaurin.EDEM τ d)

/-- private helper: the pointwise formula for `labL m n − staircase`, as a sum of two column
indicators (`m = 0` collapses the two into one). -/
private theorem labL_sub_staircase {k : ℕ} (m : Fin (k + 1)) (n : ℝ) (j : Fin (k + 1)) :
    labL (k + 1) m n j - staircase (k + 1) j
      = (if j = 0 then (1 : ℝ) else 0) + (if j = m then n else 0) := by
  simp only [labL, lab1, shift]
  by_cases hj0 : j = 0
  · rw [if_pos hj0, if_pos (show (j : ℕ) = 0 by simp [hj0])]
    ring
  · rw [if_neg hj0, if_neg (show (j : ℕ) ≠ 0 from fun h => hj0 (Fin.ext h))]
    ring

private theorem ite_sum {k : ℕ} (c : Fin (k + 1)) (v : ℝ) :
    ∑ j : Fin (k + 1), (if j = c then v else (0 : ℝ)) = v := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ c) h

private theorem ite_sq_sub_sum {k : ℕ} (c : Fin (k + 1)) (v : ℝ) :
    ∑ j : Fin (k + 1), ((if j = c then v else (0 : ℝ)) ^ 2
        - (2 * (j : ℝ) + 1) * (if j = c then v else 0))
      = v ^ 2 - (2 * (c : ℝ) + 1) * v := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ c) h

private theorem ite_mul_ite_sum {k : ℕ} (m : Fin (k + 1)) (n : ℝ) :
    ∑ j : Fin (k + 1), (if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) * (if j = m then n else 0)
      = if (0 : Fin (k + 1)) = m then n else 0 := by
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin (k + 1))) h

/-- the `Λ` values quoted in `def:covB`: `Λ(e₁ + n e_m) = (1/d)[n(n−2m+1)/2 − n(n+1)/(2d)]`
(1-indexed `m ≥ 2`; Lean index `m`, so `2m − 1` becomes `2m + 1`) and
`Λ((n+1)e₁) = n(n+1)(d−1)/(2d²)` -/
theorem Lambda_labL {k : ℕ} (m : Fin (k + 1)) (n : ℝ) :
    Brownian.Lambda (k + 1) (fun j => labL (k + 1) m n j - staircase (k + 1) j)
      = if m = 0 then n * (n + 1) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        else (1 / ((k + 1 : ℕ) : ℝ)) * (n * (n - 2 * (m : ℝ) - 1) / 2
          - n * (n + 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  have hmu : (fun j : Fin (k + 1) => labL (k + 1) m n j - staircase (k + 1) j)
      = fun j => (if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0) :=
    funext (labL_sub_staircase m n)
  unfold Brownian.Lambda
  rw [hmu]
  have hd0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hlin : ∑ j : Fin (k + 1),
        ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0))
      = 1 + n := by rw [Finset.sum_add_distrib, ite_sum, ite_sum]
  have hquad : ∑ j : Fin (k + 1),
        (((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0)) ^ 2
          - (2 * (j : ℝ) + 1)
            * ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0)))
      = (n ^ 2 - (2 * (m : ℝ) + 1) * n) + 2 * (if (0 : Fin (k + 1)) = m then n else 0) := by
    have hexpand : ∀ j : Fin (k + 1),
        ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0)) ^ 2
            - (2 * (j : ℝ) + 1)
              * ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) + (if j = m then n else 0))
          = ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) ^ 2
              - (2 * (j : ℝ) + 1) * (if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0))
            + ((if j = m then n else (0 : ℝ)) ^ 2 - (2 * (j : ℝ) + 1) * (if j = m then n else 0))
            + 2 * ((if j = (0 : Fin (k + 1)) then (1 : ℝ) else 0) * (if j = m then n else 0)) := by
      intro j; ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ite_sq_sub_sum, ite_sq_sub_sum,
      ← Finset.mul_sum, ite_mul_ite_sum]
    simp only [Fin.val_zero, Nat.cast_zero]
    ring
  rw [hlin, hquad]
  by_cases hm : m = 0
  · rw [if_pos hm, if_pos hm.symm]
    subst hm
    simp only [Fin.val_zero, Nat.cast_zero]
    field_simp
    ring
  · rw [if_neg hm, if_neg (Ne.symm hm)]
    field_simp
    ring

/-- `covB` is the Brownian substitution: `d² Cov_B = ∂_n[Σ_m c¹_m(n) e^{τΛ(e₁+ne_m)}]_{n=1} − d² E_ν D̂`
(justification of `def:covB`; analogue of `Brownian.ED_brownian`). -/
theorem covB_eq_brownian {k : ℕ} (τ : ℝ) :
    ((k + 2 : ℕ) : ℝ) ^ 2 * covB (k + 2) τ
      = deriv (fun n => ∑ m : Fin (k + 2), c1 (k + 2) m n
          * Real.exp (τ * Brownian.Lambda (k + 2) (fun j => labL (k + 2) m n j - staircase (k + 2) j))) 1
        - ((k + 2 : ℕ) : ℝ) ^ 2 * Brownian.EDhatB (k + 2) τ := by
  have hED : Brownian.EDhatB (k + 2) τ = EulerMaclaurin.EDEM τ (k + 2) :=
    Brownian.ED_brownian (by omega) τ
  rw [hED]
  have h10 : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff, Fin.val_one, Fin.val_zero]
  -- generic derivative of the `else`-branch quadratic (works for any `m`, including `m = 1`)
  have hgGen : ∀ m : Fin (k + 2), HasDerivAt (fun n : ℝ => (1 / ((k + 2 : ℕ) : ℝ))
      * (n * (n - 2 * (m : ℝ) - 1) / 2 - n * (n + 1) / (2 * ((k + 2 : ℕ) : ℝ)))) _ (1 : ℝ) :=
    fun m => by
      have h1 : HasDerivAt (fun n : ℝ => n * (n - 2 * (m : ℝ) - 1)) _ (1 : ℝ) :=
        (hasDerivAt_id' (x := (1 : ℝ))).mul
          (((hasDerivAt_id' (x := (1 : ℝ))).sub_const (2 * (m : ℝ))).sub_const 1)
      have h2 : HasDerivAt (fun n : ℝ => n * (n + 1)) _ (1 : ℝ) :=
        (hasDerivAt_id' (x := (1 : ℝ))).mul ((hasDerivAt_id' (x := (1 : ℝ))).add_const 1)
      exact ((h1.div_const 2).sub (h2.div_const (2 * ((k + 2 : ℕ) : ℝ)))).const_mul
        (1 / ((k + 2 : ℕ) : ℝ))
  -- generic derivative of the `m ≠ 0` exponential factor
  have heM : ∀ m : Fin (k + 2), m ≠ 0 → HasDerivAt (fun n : ℝ => Real.exp (τ * Brownian.Lambda
      (k + 2) (fun j => labL (k + 2) m n j - staircase (k + 2) j))) _ (1 : ℝ) :=
    fun m hm => by
      have hFm : (fun n : ℝ => Real.exp (τ * Brownian.Lambda (k + 2)
            (fun j => labL (k + 2) m n j - staircase (k + 2) j)))
          = fun n => Real.exp (τ * ((1 / ((k + 2 : ℕ) : ℝ))
              * (n * (n - 2 * (m : ℝ) - 1) / 2 - n * (n + 1) / (2 * ((k + 2 : ℕ) : ℝ))))) := by
        funext n
        rw [Lambda_labL (k := k + 1) m n, if_neg hm]
      rw [hFm]
      exact ((hgGen m).const_mul τ).exp
  -- derivative of the `m = 0` exponential factor
  have he0 := by
    have hF0 : (fun n : ℝ => Real.exp (τ * Brownian.Lambda (k + 2)
          (fun j => labL (k + 2) (0 : Fin (k + 2)) n j - staircase (k + 2) j)))
        = fun n => Real.exp (τ * (n * (n + 1) * (((k + 2 : ℕ) : ℝ) - 1)
            / (2 * ((k + 2 : ℕ) : ℝ) ^ 2))) := by
      funext n
      rw [Lambda_labL (k := k + 1) (0 : Fin (k + 2)) n, if_pos rfl]
    have hg0 : HasDerivAt (fun n : ℝ => n * (n + 1) * (((k + 2 : ℕ) : ℝ) - 1)
        / (2 * ((k + 2 : ℕ) : ℝ) ^ 2)) _ (1 : ℝ) :=
      (((hasDerivAt_id' (x := (1 : ℝ))).mul
          ((hasDerivAt_id' (x := (1 : ℝ))).add_const 1)).mul_const
        (((k + 2 : ℕ) : ℝ) - 1)).div_const (2 * ((k + 2 : ℕ) : ℝ) ^ 2)
    have hraw := (hg0.const_mul τ).exp
    rw [← hF0] at hraw
    exact hraw
  -- assemble the three kinds of terms of the master-formula sum
  have hterm0 : HasDerivAt (fun n => c1 (k + 2) 0 n * Real.exp (τ * Brownian.Lambda (k + 2)
      (fun j => labL (k + 2) (0 : Fin (k + 2)) n j - staircase (k + 2) j))) _ (1 : ℝ) :=
    hasDerivAt_c1_zero.mul he0
  have hterm1 : HasDerivAt (fun n => c1 (k + 2) 1 n * Real.exp (τ * Brownian.Lambda (k + 2)
      (fun j => labL (k + 2) (1 : Fin (k + 2)) n j - staircase (k + 2) j))) _ (1 : ℝ) :=
    hasDerivAt_c1_one.mul (heM 1 h10)
  have htermS : ∀ i : Fin k, HasDerivAt (fun n => c1 (k + 2) i.succ.succ n
      * Real.exp (τ * Brownian.Lambda (k + 2)
        (fun j => labL (k + 2) i.succ.succ n j - staircase (k + 2) j))) _ (1 : ℝ) := fun i =>
    (hasDerivAt_c1_ss i).mul (heM i.succ.succ (Fin.succ_ne_zero i.succ))
  have hFsum : (fun n : ℝ => ∑ m : Fin (k + 2), c1 (k + 2) m n * Real.exp (τ * Brownian.Lambda
        (k + 2) (fun j => labL (k + 2) m n j - staircase (k + 2) j)))
      = fun n => c1 (k + 2) 0 n * Real.exp (τ * Brownian.Lambda (k + 2)
            (fun j => labL (k + 2) (0 : Fin (k + 2)) n j - staircase (k + 2) j))
          + (c1 (k + 2) 1 n * Real.exp (τ * Brownian.Lambda (k + 2)
              (fun j => labL (k + 2) (1 : Fin (k + 2)) n j - staircase (k + 2) j))
            + ∑ i : Fin k, c1 (k + 2) i.succ.succ n * Real.exp (τ * Brownian.Lambda (k + 2)
                (fun j => labL (k + 2) i.succ.succ n j - staircase (k + 2) j))) := by
    funext n
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  have hRHS := by
    have hnice : HasDerivAt (fun n : ℝ => c1 (k + 2) 0 n * Real.exp (τ * Brownian.Lambda (k + 2)
            (fun j => labL (k + 2) (0 : Fin (k + 2)) n j - staircase (k + 2) j))
          + (c1 (k + 2) 1 n * Real.exp (τ * Brownian.Lambda (k + 2)
              (fun j => labL (k + 2) (1 : Fin (k + 2)) n j - staircase (k + 2) j))
            + ∑ i : Fin k, c1 (k + 2) i.succ.succ n * Real.exp (τ * Brownian.Lambda (k + 2)
                (fun j => labL (k + 2) i.succ.succ n j - staircase (k + 2) j)))) _ (1 : ℝ) :=
      hterm0.add (hterm1.add
        (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k))) fun i _ => htermS i))
    rw [← hFsum] at hnice
    exact hnice
  rw [hRHS.deriv]
  have hDne : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : ((1 : Fin (k + 2)) : ℝ) = 1 := by
    have hv : ((1 : Fin (k + 2)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [hv]; norm_num
  -- identify the values at `n = 1` via `Lambda_labL`, then match against `covB`'s definition
  have hz0 : Real.exp (τ * Brownian.Lambda (k + 2)
        (fun j => labL (k + 2) (0 : Fin (k + 2)) 1 j - staircase (k + 2) j))
      = Real.exp (τ * (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    rw [Lambda_labL (k := k + 1) (0 : Fin (k + 2)) 1, if_pos rfl]
    congr 1
    ring
  have hz1 : Real.exp (τ * Brownian.Lambda (k + 2)
        (fun j => labL (k + 2) (1 : Fin (k + 2)) 1 j - staircase (k + 2) j))
      = Real.exp (-(τ * (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) ^ 2)) := by
    rw [Lambda_labL (k := k + 1) (1 : Fin (k + 2)) 1, if_neg h10]
    congr 1
    have h1cast : ((1 : Fin (k + 2)) : ℝ) = 1 := by
      have hv : ((1 : Fin (k + 2)) : ℕ) = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [hv]; norm_num
    rw [h1cast]
    field_simp
    ring
  have hzS : ∀ i : Fin k, Real.exp (τ * Brownian.Lambda (k + 2)
        (fun j => labL (k + 2) i.succ.succ 1 j - staircase (k + 2) j))
      = Real.exp (-τ * (((i : ℕ) + 3 : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
        * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    intro i
    rw [Lambda_labL (k := k + 1) i.succ.succ 1, if_neg (Fin.succ_ne_zero i.succ),
      ← Real.exp_add]
    congr 1
    have hival : ((i.succ.succ : Fin (k + 2)) : ℝ) = (i : ℝ) + 2 := by
      simp only [Fin.val_succ]
      push_cast
      ring
    rw [hival]
    ring
  -- the same identities, but for the *raw* (un-simplified) exponent forms that survive inside
  -- `he0`/`heM`'s own derivative-value slot (the `c1(...) * (exp * n-derivative)` correction term),
  -- which are algebraically but not syntactically equal to `hz0`/`hz1`/`hzS`'s targets.
  have hExp0 : Real.exp (τ * (1 * (1 + 1) * (((k + 2 : ℕ) : ℝ) - 1) / (2 * ((k + 2 : ℕ) : ℝ) ^ 2)))
      = Real.exp (τ * (((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    congr 1; ring
  have hExp1 : Real.exp (τ * (1 / ((k + 2 : ℕ) : ℝ)
        * (1 * (1 - 2 * ((1 : Fin (k + 2)) : ℝ) - 1) / 2 - 1 * (1 + 1) / (2 * ((k + 2 : ℕ) : ℝ)))))
      = Real.exp (-(τ * (((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) ^ 2)) := by
    rw [hc1]; congr 1; field_simp; ring
  have hExpS : ∀ i : Fin k, Real.exp (τ * (1 / ((k + 2 : ℕ) : ℝ)
        * (1 * (1 - 2 * ((i.succ.succ : Fin (k + 2)) : ℝ) - 1) / 2
          - 1 * (1 + 1) / (2 * ((k + 2 : ℕ) : ℝ)))))
      = Real.exp (-τ * (((i : ℕ) + 3 : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
        * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    intro i
    rw [← Real.exp_add]
    congr 1
    have hival : ((i.succ.succ : Fin (k + 2)) : ℝ) = (i : ℝ) + 2 := by
      simp only [Fin.val_succ]; push_cast; ring
    rw [hival]; field_simp; ring
  simp only [hz0, hz1, hzS, hExp0, hExp1, hExpS]
  -- the finite sum: reindex `Fin k` to `Icc 3 (k+2)` and simplify the weights at `n = 1`
  have hSum : ∑ i : Fin k, w1 (k + 2) ((i : ℕ) + 3)
        * (Real.exp (-τ * (((i : ℕ) + 3 : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
          * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2))
      = ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Real.exp (-τ * ((m : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
          * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    rw [← reindex3 k (fun m => w1 (k + 2) m * Real.exp (-τ * ((m : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
      * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2))]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
  simp only [c1_zero_one, c1_one_one, c1_ss_one, zero_mul, add_zero, hc1]
  rw [hSum]
  simp only [covB]
  -- freeze the (now syntactically identical, on both sides) `Icc`-sum as an opaque atom so that
  -- `field_simp`/`ring` cannot reorder its summand's factors on only one side
  set S : ℝ := ∑ m ∈ Icc 3 (k + 2), w1 (k + 2) m * Real.exp (-τ * ((m : ℝ) - 1) / ((k + 2 : ℕ) : ℝ))
      * Real.exp (-τ / ((k + 2 : ℕ) : ℝ) ^ 2) with hSdef
  simp only [show k + 2 - 1 = k + 1 from by omega, n2, n11]
  push_cast
  field_simp
  ring

end Rate
