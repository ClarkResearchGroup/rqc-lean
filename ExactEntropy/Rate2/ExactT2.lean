import ExactEntropy.Rate2.Weights2
import ExactEntropy.Rate.CovComp
import ExactEntropy.Brownian.Model
import RqcLean.Analysis.EulerMaclaurin
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.Psi

/-!
# Rate note 2, §3: the exact `E[D̂ Z²]` (`prop:T2`, l. 243–271) and its Brownian value (`def:brownian`, l. 273–292)

* `T2 B t = E[D̂ Z²]` (the note's `T₂`);
* one-step values (the note's 1-indexed `m`, as `Rate.Psi`): `Psi2 B m = Ψ^{(2)}_m = ψ_{δ+(2)+e_m}(A)`,
  `Psi11 B m = Ψ^{(11)}_m = ψ_{δ+(1,1)+e_m}(A)` (so `Ψ_e = Psi11 B 2`), and the partition values
  `zeta3 = ζ_{(3)}`, `zeta21 = ζ_{(2,1)}`, `zeta111 = ζ_{(1³)}`;
* `exactT2` (**Prop. 3.3**): `d³ T₂ = Σ_{μ,m} c^{μ′}_m (Ψ^μ_m)^t + t[n₃ζ₃^{t−1}Φ_a + n₂₁ζ₂₁^{t−1}(Φ_b+Φ_c)
  + n₁₁₁ζ₁₁₁^{t−1}Φ_d]`, with the derivative values `Φ_•` passed as `HasDerivAt` hypotheses (as in
  `Rate.exactCov`); `d = k + 3`;
* `T2B d τ` (**Def. 3.5**, the Brownian `T₂^B`), written out as the explicit sum: `ψ_L(A)^t ↦ e^{τΛ(L−δ)}`,
  `tψ^{t−1}∂ψ ↦ τ∂Λ e^{τΛ}`, with `Λ`, `ℓ` from `Rate2.Defs` and the bulk values
  `e^{τΛ(2e₁+e_m)} = z_m Θ₂`, `e^{τΛ(e₁+e₂+e_m)} = z_m Θ₁₁` (`z_m = Rate.zB`);
* `Lambda_labM2`, `Lambda_labM11`: `Brownian.Lambda` at the new labels (generic `n`), and
  `T2B_eq_brownian` (optional: `T2B` is the Brownian substitution of `E_master2`'s `n`-derivative).

Conventions: `D = ((k+3 : ℕ) : ℝ)`; `H (k+3+2)` etc. are written exactly as `T2B` writes `H (d+2)` at
`d = k+3`, so that the splitting in `Comp2` is syntactic.
-/

open MeasureTheory Matrix Finset Real
open Rqc.Spherical (staircase shift)
open scoped ComplexOrder

noncomputable section

namespace Rate2

section defs

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `T₂ = E[D̂ Z²]` -/
def T2 (t : ℕ) : ℝ := ∫ U, Walk.Dhat B t U * Walk.Z B t U ^ 2 ∂Walk.P t

/-- `Ψ^{(2)}_m = ψ_{δ+(2)+e_m}(A)` (1-indexed `m`; `0` if `m − 1 ≥ d`) -/
def Psi2 (m : ℕ) : ℝ :=
  if h : m - 1 < d then Rqc.Spectral.psi (labM2 d ⟨m - 1, h⟩ 1) (Setting.stepMat B) else 0

/-- `Ψ^{(11)}_m = ψ_{δ+(1,1)+e_m}(A)` (1-indexed `m`; `Ψ_e = Psi11 B 2`) -/
def Psi11 (m : ℕ) : ℝ :=
  if h : m - 1 < d then Rqc.Spectral.psi (labM11 d ⟨m - 1, h⟩ 1) (Setting.stepMat B) else 0

/-- `ζ_{(3)} = ψ_{δ+(3)}(A)` -/
def zeta3 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [3]) (Setting.stepMat B)

/-- `ζ_{(2,1)} = ψ_{δ+(2,1)}(A)` -/
def zeta21 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [2, 1]) (Setting.stepMat B)

/-- `ζ_{(1³)} = ψ_{δ+(1,1,1)}(A)` -/
def zeta111 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [1, 1, 1]) (Setting.stepMat B)

end defs

/-! ## Prop. 3.3 (exact `T₂`) -/

/-- private: `Σ_{i : Fin n} F(i + a) = Σ_{j ∈ Icc a (a + n − 1)} F j` (written with `a + n = top + 1`) -/
private theorem et2_reindex (n a : ℕ) (F : ℕ → ℝ) {top : ℕ} (htop : a + n = top + 1) :
    ∑ i : Fin n, F ((i : ℕ) + a) = ∑ j ∈ Icc a top, F j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + a)), Finset.range_eq_Ico,
    Finset.sum_Ico_add' F 0 n a, zero_add]
  congr 1
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

section exact

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- **Proposition T2** (l. 258–271). Proof: `d³ D̂Z² = ∂_n[(trX)² trXⁿ]_{n=1}` (`Dhat_mul_Zsq`),
`E_master2` + `hasDerivAt_E_master2` and `HasDerivAt.unique`; the product rule on each
`c^μ_m(n) ψ(n)^t` with `Weights2` (only the four partition labels have `c(1) ≠ 0`; elsewhere `ψ` is
differentiable by `hasDerivAt_psi_shift_gen`); label identities `labM2_zero_one` etc.; reindex
`Fin` to `Icc 3 d`, `Icc 4 d` (`MeanVsD.Process_reindex`). Template `Rate.exactCov`. -/
theorem exactT2 (H : Rqc.Spectral.HarishChandra (k + 3)) (hB : IsUnit B.det) (t : ℕ)
    {Φa Φb Φc Φd : ℝ}
    (ha : HasDerivAt (fun n => Rqc.Spectral.psi (labM2 (k + 3) 0 n) (Setting.stepMat B)) Φa 1)
    (hb : HasDerivAt (fun n => Rqc.Spectral.psi (labM2 (k + 3) 1 n) (Setting.stepMat B)) Φb 1)
    (hc : HasDerivAt (fun n => Rqc.Spectral.psi (labM11 (k + 3) 0 n) (Setting.stepMat B)) Φc 1)
    (hd : HasDerivAt (fun n => Rqc.Spectral.psi (labM11 (k + 3) 2 n) (Setting.stepMat B)) Φd 1) :
    ((k + 3 : ℕ) : ℝ) ^ 3 * T2 B t
      = nW3 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 2) - 11 / 6) * zeta3 B ^ t
        + nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 1) - 3 / 2) * zeta21 B ^ t
        + ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m * Psi2 B m ^ t
        + nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 1) - 4 / 3) * zeta21 B ^ t
        - nW11 ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2) * Psi11 B 2 ^ t
        + nW111 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 2) - 5 / 2) * zeta111 B ^ t
        + ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m * Psi11 B m ^ t
        + t * (nW3 ((k + 3 : ℕ) : ℝ) * zeta3 B ^ (t - 1) * Φa
          + nW21 ((k + 3 : ℕ) : ℝ) * zeta21 B ^ (t - 1) * (Φb + Φc)
          + nW111 ((k + 3 : ℕ) : ℝ) * zeta111 B ^ (t - 1) * Φd) := by
  have hA : (Bᴴ * B).PosDef := Rqc.posDef_conjTranspose_mul_self_of_isUnit hB
  set ψ2 : Fin (k + 3) → ℝ → ℝ := fun m n => Rqc.Spectral.psi (labM2 (k + 3) m n) (Bᴴ * B)
    with hψ2def
  set ψ11 : Fin (k + 3) → ℝ → ℝ := fun m n => Rqc.Spectral.psi (labM11 (k + 3) m n) (Bᴴ * B)
    with hψ11def
  have hg2 : ∀ m : Fin (k + 3), HasDerivAt (ψ2 m) (deriv (ψ2 m) 1) 1 := fun m =>
    (show HasDerivAt (fun n => Rqc.Spectral.psi (shift (lab2 (k + 3)) n m) (Bᴴ * B)) _ 1 from
      hasDerivAt_psi_shift_gen hA (lab2 (k + 3)) m 1).differentiableAt.hasDerivAt
  have hg11 : ∀ m : Fin (k + 3), HasDerivAt (ψ11 m) (deriv (ψ11 m) 1) 1 := fun m =>
    (show HasDerivAt (fun n => Rqc.Spectral.psi (shift (lab11 (k + 3)) n m) (Bᴴ * B)) _ 1 from
      hasDerivAt_psi_shift_gen hA (lab11 (k + 3)) m 1).differentiableAt.hasDerivAt
  -- the derivative of the `μ = (2)` sum
  have hR2 : HasDerivAt (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n * ψ2 m n ^ t)
      ((nW3 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 2) - 11 / 6) * ψ2 0 1 ^ t
          + c2 (k + 3) 0 1 * ((t : ℝ) * ψ2 0 1 ^ (t - 1) * Φa))
        + ((nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 1) - 3 / 2) * ψ2 1 1 ^ t
            + c2 (k + 3) 1 1 * ((t : ℝ) * ψ2 1 1 ^ (t - 1) * Φb))
          + ∑ i : Fin (k + 1), (w2 (k + 3) ((i : ℕ) + 3) * ψ2 i.succ.succ 1 ^ t
              + c2 (k + 3) i.succ.succ 1 * ((t : ℝ) * ψ2 i.succ.succ 1 ^ (t - 1)
                * deriv (ψ2 i.succ.succ) 1)))) 1 := by
    have e : (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n * ψ2 m n ^ t)
        = fun n => c2 (k + 3) 0 n * ψ2 0 n ^ t
          + (c2 (k + 3) 1 n * ψ2 1 n ^ t
            + ∑ i : Fin (k + 1), c2 (k + 3) i.succ.succ n * ψ2 i.succ.succ n ^ t) := by
      funext n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
    rw [e]
    exact (hasDerivAt_c2_zero.mul (ha.pow t)).add ((hasDerivAt_c2_one.mul (hb.pow t)).add
      (HasDerivAt.fun_sum fun i _ => (hasDerivAt_c2_ss i).mul ((hg2 i.succ.succ).pow t)))
  -- the derivative of the `μ = (1,1)` sum
  have hR11 : HasDerivAt (fun n => ∑ m : Fin (k + 3), c11 (k + 3) m n * ψ11 m n ^ t)
      ((nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 1) - 4 / 3) * ψ11 0 1 ^ t
          + c11 (k + 3) 0 1 * ((t : ℝ) * ψ11 0 1 ^ (t - 1) * Φc))
        + ((-(nW11 ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2)) * ψ11 1 1 ^ t
            + c11 (k + 3) 1 1 * ((t : ℝ) * ψ11 1 1 ^ (t - 1) * deriv (ψ11 1) 1))
          + ((nW111 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 2) - 5 / 2) * ψ11 2 1 ^ t
              + c11 (k + 3) 2 1 * ((t : ℝ) * ψ11 2 1 ^ (t - 1) * Φd))
            + ∑ i : Fin k, (w11 (k + 3) ((i : ℕ) + 4) * ψ11 i.succ.succ.succ 1 ^ t
                + c11 (k + 3) i.succ.succ.succ 1 * ((t : ℝ) * ψ11 i.succ.succ.succ 1 ^ (t - 1)
                  * deriv (ψ11 i.succ.succ.succ) 1))))) 1 := by
    have e : (fun n => ∑ m : Fin (k + 3), c11 (k + 3) m n * ψ11 m n ^ t)
        = fun n => c11 (k + 3) 0 n * ψ11 0 n ^ t
          + (c11 (k + 3) 1 n * ψ11 1 n ^ t
            + (c11 (k + 3) 2 n * ψ11 2 n ^ t
              + ∑ i : Fin k, c11 (k + 3) i.succ.succ.succ n * ψ11 i.succ.succ.succ n ^ t)) := by
      funext n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e]
    exact (hasDerivAt_c11_zero.mul (hc.pow t)).add ((hasDerivAt_c11_one.mul ((hg11 1).pow t)).add
      ((hasDerivAt_c11_two.mul (hd.pow t)).add
        (HasDerivAt.fun_sum fun i _ => (hasDerivAt_c11_sss i).mul
          ((hg11 i.succ.succ.succ).pow t))))
  -- the left side
  have hLHS := hasDerivAt_E_master2 B hB t
  have hfun : (fun n : ℝ => ∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
        * Rqc.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      = fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n * ψ2 m n ^ t
          + ∑ m : Fin (k + 3), c11 (k + 3) m n * ψ11 m n ^ t :=
    funext fun n => E_master2 B H (by omega) hB t n
  rw [hfun] at hLHS
  have hE := hLHS.unique (hR2.add hR11)
  have hint : ((k + 3 : ℕ) : ℝ) ^ 3 * T2 B t
      = ∫ U, Rqc.specSum id (Walk.X B t U) ^ 2
          * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t := by
    unfold T2
    rw [← integral_const_mul]
    exact congrArg (fun f => ∫ U, f U ∂Walk.P t) (funext fun U => Dhat_mul_Zsq B t U)
  -- identify the one-step values
  have hz3 : ψ2 0 1 = zeta3 B := by
    show Rqc.Spectral.psi (labM2 (k + 3) 0 1) (Bᴴ * B) = zeta3 B
    rw [labM2_zero_one (k := k + 2)]; rfl
  have hz21a : ψ2 1 1 = zeta21 B := by
    show Rqc.Spectral.psi (labM2 (k + 3) 1 1) (Bᴴ * B) = zeta21 B
    rw [labM2_one_one (k := k + 1)]; rfl
  have hz21b : ψ11 0 1 = zeta21 B := by
    show Rqc.Spectral.psi (labM11 (k + 3) 0 1) (Bᴴ * B) = zeta21 B
    rw [labM11_zero_one (k := k + 1)]; rfl
  have hz111 : ψ11 2 1 = zeta111 B := by
    show Rqc.Spectral.psi (labM11 (k + 3) 2 1) (Bᴴ * B) = zeta111 B
    rw [labM11_two_one (k := k)]; rfl
  have hze : ψ11 1 1 = Psi11 B 2 := by
    show Rqc.Spectral.psi (labM11 (k + 3) 1 1) (Bᴴ * B)
      = if h : 2 - 1 < k + 3 then Rqc.Spectral.psi (labM11 (k + 3) ⟨2 - 1, h⟩ 1)
          (Setting.stepMat B) else 0
    rw [dite_eq_left (by omega)]; rfl
  have hP2 : ∀ i : Fin (k + 1), Psi2 B ((i : ℕ) + 3) = ψ2 i.succ.succ 1 := by
    intro i
    have hlt : (i : ℕ) + 3 - 1 < k + 3 := by omega
    show (if h : (i : ℕ) + 3 - 1 < k + 3
        then Rqc.Spectral.psi (labM2 (k + 3) ⟨(i : ℕ) + 3 - 1, h⟩ 1) (Setting.stepMat B) else 0)
      = ψ2 i.succ.succ 1
    rw [dite_eq_left hlt]
    have hval : (⟨(i : ℕ) + 3 - 1, hlt⟩ : Fin (k + 3)) = i.succ.succ := by
      apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hval]
  have hP11 : ∀ i : Fin k, Psi11 B ((i : ℕ) + 4) = ψ11 i.succ.succ.succ 1 := by
    intro i
    have hlt : (i : ℕ) + 4 - 1 < k + 3 := by omega
    show (if h : (i : ℕ) + 4 - 1 < k + 3
        then Rqc.Spectral.psi (labM11 (k + 3) ⟨(i : ℕ) + 4 - 1, h⟩ 1) (Setting.stepMat B) else 0)
      = ψ11 i.succ.succ.succ 1
    rw [dite_eq_left hlt]
    have hval : (⟨(i : ℕ) + 4 - 1, hlt⟩ : Fin (k + 3)) = i.succ.succ.succ := by
      apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [hval]
  have hS2 : ∑ m ∈ Icc 3 (k + 3), w2 (k + 3) m * Psi2 B m ^ t
      = ∑ i : Fin (k + 1), w2 (k + 3) ((i : ℕ) + 3) * ψ2 i.succ.succ 1 ^ t := by
    rw [← et2_reindex (k + 1) 3 (fun m => w2 (k + 3) m * Psi2 B m ^ t) (top := k + 3) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [hP2 i]
  have hS11 : ∑ m ∈ Icc 4 (k + 3), w11 (k + 3) m * Psi11 B m ^ t
      = ∑ i : Fin k, w11 (k + 3) ((i : ℕ) + 4) * ψ11 i.succ.succ.succ 1 ^ t := by
    rw [← et2_reindex k 4 (fun m => w11 (k + 3) m * Psi11 B m ^ t) (top := k + 3) (by omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [hP11 i]
  rw [hint, hE, c2_zero_one, c2_one_one, c11_zero_one, c11_one_one, c11_two_one,
    hz3, hz21a, hz21b, hz111, hze, hS2, hS11]
  simp only [c2_ss_one, c11_sss_one, zero_mul, add_zero]
  ring

end exact

/-! ## Def. 3.5 (the Brownian `T₂^B`) -/

/-- `Θ₂ = e^{τ(d−3)/d²} = e^{τ[Λ(2e₁+e_m) − Λ(e_m)]}` -/
def Theta2B (d : ℕ) (τ : ℝ) : ℝ := exp (τ * (((d : ℝ) - 3) / (d : ℝ) ^ 2))

/-- `Θ₁₁ = e^{−τ(d+3)/d²} = e^{τ[Λ(e₁+e₂+e_m) − Λ(e_m)]}` -/
def Theta11B (d : ℕ) (τ : ℝ) : ℝ := exp (-(τ * (((d : ℝ) + 3) / (d : ℝ) ^ 2)))

/-- **Definition Brownian** (`T₂^B`): the Brownian value of `prop:T2`, i.e. `d⁻³` times
`Σ_{μ,m} c^{μ′}_m e^{τΛ(δ+μ+e_m−δ)} + τ[n₃ℓ_a e^{τΛ₃} + n₂₁(ℓ_b+ℓ_c)e^{τΛ₂₁} + n₁₁₁ℓ_d e^{τΛ₁₁₁}]`.
Checked against the raw label sum in `formal_checks/check_T2B.py`. -/
def T2B (d : ℕ) (τ : ℝ) : ℝ :=
  let D : ℝ := d
  (1 / D ^ 3) *
    (nW3 D * (Rqc.EulerMaclaurin.H (d + 2) - 11 / 6) * exp (τ * Lam3 D)
      + nW21 D * (Rqc.EulerMaclaurin.H (d - 1) - 3 / 2) * exp (τ * Lam21 D)
      + ∑ m ∈ Icc 3 d, w2 d m * (Rate.zB d τ m * Theta2B d τ)
      + nW21 D * (Rqc.EulerMaclaurin.H (d + 1) - 4 / 3) * exp (τ * Lam21 D)
      - nW11 D * (D / 2) * exp (τ * LamE D)
      + nW111 D * (Rqc.EulerMaclaurin.H (d - 2) - 5 / 2) * exp (τ * Lam111 D)
      + ∑ m ∈ Icc 4 d, w11 d m * (Rate.zB d τ m * Theta11B d τ)
      + τ * (nW3 D * ellA D * exp (τ * Lam3 D) + nW21 D * (ellB D + ellC D) * exp (τ * Lam21 D)
        + nW111 D * ellD D * exp (τ * Lam111 D)))


/-! ### private helpers for the `Λ` lemmas -/

private theorem et2_labM2_sub {k : ℕ} (m : Fin (k + 1)) (n : ℝ) (j : Fin (k + 1)) :
    labM2 (k + 1) m n j - staircase (k + 1) j
      = (if j = 0 then (2 : ℝ) else 0) + (if j = m then n else 0) := by
  obtain ⟨j, hj⟩ := j
  rcases j with _ | j
  · simp [labM2, lab2, shift, Rqc.partLabel]; ring
  · simp [labM2, lab2, shift, Rqc.partLabel, Fin.ext_iff]

private theorem et2_labM11_sub {k : ℕ} (m : Fin (k + 2)) (n : ℝ) (j : Fin (k + 2)) :
    labM11 (k + 2) m n j - staircase (k + 2) j
      = (if j = 0 then (1 : ℝ) else 0) + (if j = 1 then (1 : ℝ) else 0)
        + (if j = m then n else 0) := by
  obtain ⟨j, hj⟩ := j
  rcases j with _ | _ | j
  · simp [labM11, lab11, shift, Rqc.partLabel, Fin.ext_iff]; ring
  · simp [labM11, lab11, shift, Rqc.partLabel, Fin.ext_iff]; ring
  · simp [labM11, lab11, shift, Rqc.partLabel, Fin.ext_iff]

private theorem et2_sum2 {K : ℕ} (a b : Fin K) (x y : ℝ) (F : Fin K → ℝ)
    (hF : ∀ j, F j = (if j = a then x else 0) + (if j = b then y else 0)) :
    ∑ j, F j = x + y := by
  simp only [hF, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem et2_sum3 {K : ℕ} (a b c : Fin K) (x y z : ℝ) (F : Fin K → ℝ)
    (hF : ∀ j, F j = (if j = a then x else 0) + (if j = b then y else 0)
      + (if j = c then z else 0)) :
    ∑ j, F j = x + y + z := by
  simp only [hF, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `Λ(δ+(2)+ne_m − δ)` (0-indexed `m`; `Brownian.Lambda`, v2 Def. 32) -/
theorem Lambda_labM2 {k : ℕ} (m : Fin (k + 1)) (n : ℝ) :
    Brownian.Lambda (k + 1) (fun j => labM2 (k + 1) m n j - staircase (k + 1) j)
      = if m = 0 then (n + 1) * (n + 2) * (((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        else (1 / ((k + 1 : ℕ) : ℝ)) * (1 + n * (n - 2 * (m : ℝ) - 1) / 2
          - (n + 2) * (n + 1) / (2 * ((k + 1 : ℕ) : ℝ))) := by
  have hd0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  unfold Brownian.Lambda
  simp only [et2_labM2_sub]
  by_cases hm : m = 0
  · subst hm
    rw [et2_sum2 0 0 ((n + 2) ^ 2 - (n + 2)) 0 _
        (fun j => by by_cases hj : j = 0 <;> simp [hj]; ring),
      et2_sum2 0 0 (n + 2) 0 _ (fun j => by by_cases hj : j = 0 <;> simp [hj]; ring),
      ite_eq_left rfl]
    field_simp
    ring
  · rw [et2_sum2 0 m 2 (n ^ 2 - (2 * (m : ℝ) + 1) * n) _
        (fun j => by
          by_cases hj : j = 0
          · subst hj; simp [Ne.symm hm]; norm_num
          · by_cases hjm : j = m
            · subst hjm; simp [hj]
            · simp [hj, hjm]), et2_sum2 0 m 2 n _ (fun j => rfl), ite_eq_right hm]
    field_simp
    ring

/-- `Λ(δ+(1,1)+ne_m − δ)` (0-indexed `m`) -/
theorem Lambda_labM11 {k : ℕ} (m : Fin (k + 2)) (n : ℝ) :
    Brownian.Lambda (k + 2) (fun j => labM11 (k + 2) m n j - staircase (k + 2) j)
      = if m = 0 then (1 / ((k + 2 : ℕ) : ℝ)) * ((n * (n + 1) - 2) / 2
          - (n + 2) * (n + 1) / (2 * ((k + 2 : ℕ) : ℝ)))
        else if m = 1 then (1 / ((k + 2 : ℕ) : ℝ)) * ((n + 1) * (n - 2) / 2
          - (n + 2) * (n + 1) / (2 * ((k + 2 : ℕ) : ℝ)))
        else (1 / ((k + 2 : ℕ) : ℝ)) * (-1 + n * (n - 2 * (m : ℝ) - 1) / 2
          - (n + 2) * (n + 1) / (2 * ((k + 2 : ℕ) : ℝ))) := by
  have hd0 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h10 : (1 : Fin (k + 2)) ≠ 0 := by simp
  unfold Brownian.Lambda
  simp only [et2_labM11_sub]
  by_cases hm0 : m = 0
  · subst hm0
    rw [et2_sum2 0 1 ((n + 1) ^ 2 - (n + 1)) (-2) _ (fun j => by
          by_cases hj : j = 0
          · subst hj; simp [Ne.symm h10]; ring
          · by_cases hj1 : j = 1
            · subst hj1; simp [h10]
            · simp [hj, hj1]),
      et2_sum2 0 1 (n + 1) 1 _ (fun j => by
          by_cases hj : j = 0
          · subst hj; simp [Ne.symm h10]; ring
          · simp [hj]), ite_eq_left rfl]
    field_simp
    ring
  · by_cases hm1 : m = 1
    · subst hm1
      rw [et2_sum2 0 1 0 ((n + 1) ^ 2 - 3 * (n + 1)) _ (fun j => by
            by_cases hj : j = 0
            · subst hj; simp [Ne.symm h10]
            · by_cases hj1 : j = 1
              · subst hj1; simp [h10]; ring
              · simp [hj, hj1]),
        et2_sum2 0 1 1 (n + 1) _ (fun j => by
            by_cases hj1 : j = 1
            · subst hj1; simp [h10]; ring
            · simp [hj1]), ite_eq_right h10, ite_eq_left rfl]
      field_simp
      ring
    · rw [et2_sum3 0 1 m 0 (-2) (n ^ 2 - (2 * (m : ℝ) + 1) * n) _ (fun j => by
            by_cases hj : j = 0
            · subst hj; simp [Ne.symm h10, Ne.symm hm0]
            · by_cases hj1 : j = 1
              · subst hj1; simp [h10, Ne.symm hm1]
              · by_cases hjm : j = m
                · subst hjm; simp [hj, hj1]
                · simp [hj, hj1, hjm]), et2_sum3 0 1 m 1 1 n _ (fun j => rfl),
        ite_eq_right hm0, ite_eq_right hm1]
      field_simp
      ring

/-- private: one term `c(n) e^{τΛ(n)}` of the Brownian label sum, with `Λ` a quadratic in `n` of
the shape of `Lambda_labM2`/`Lambda_labM11`; value and derivative at `n = 1` in closed form. -/
private theorem et2_term (τ D b c V L c' : ℝ) {cf g : ℝ → ℝ} (hc : HasDerivAt cf c' 1)
    (hg : ∀ n, g n = exp (τ * ((1 / D) * ((n * n + b * n + c) / 2 - (n + 2) * (n + 1) / (2 * D)))))
    (hV : (1 / D) * ((1 + b + c) / 2 - 3 / D) = V)
    (hL : (1 / D) * ((2 + b) / 2 - 5 / (2 * D)) = L) :
    HasDerivAt (fun n => cf n * g n) (c' * exp (τ * V) + cf 1 * (exp (τ * V) * (τ * L))) 1 := by
  have hg' : g = fun n => exp (τ * ((1 / D) * ((n * n + b * n + c) / 2
      - (n + 2) * (n + 1) / (2 * D)))) := funext hg
  subst hg'
  have hq : HasDerivAt (fun n : ℝ => (1 / D) * ((n * n + b * n + c) / 2
      - (n + 2) * (n + 1) / (2 * D))) L 1 := by
    have h := (((((hasDerivAt_id' (x := (1 : ℝ))).mul (hasDerivAt_id' (x := (1 : ℝ)))).add
      ((hasDerivAt_id' (x := (1 : ℝ))).const_mul b)).add_const c).div_const 2).sub
      ((((hasDerivAt_id' (x := (1 : ℝ))).add_const 2).mul
        ((hasDerivAt_id' (x := (1 : ℝ))).add_const 1)).div_const (2 * D))
    exact (h.const_mul (1 / D)).congr_deriv (by rw [← hL]; ring)
  have e : τ * V = τ * ((1 / D) * ((1 * 1 + b * 1 + c) / 2 - (1 + 2) * (1 + 1) / (2 * D))) := by
    rw [← hV]; ring
  rw [e]
  exact hc.mul ((hq.const_mul τ).exp)

/-- (optional, not on the critical path) `T2B` is the Brownian substitution of the label sum:
`d³ T₂^B = ∂_n|₁ Σ_{μ,m} c^μ_m(n) e^{τΛ(δ+μ+ne_m−δ)}` (template `Rate.covB_eq_brownian`) -/
theorem T2B_eq_brownian {k : ℕ} (τ : ℝ) :
    ((k + 3 : ℕ) : ℝ) ^ 3 * T2B (k + 3) τ
      = deriv (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n
            * exp (τ * Brownian.Lambda (k + 3) (fun j => labM2 (k + 3) m n j - staircase (k + 3) j))
          + ∑ m : Fin (k + 3), c11 (k + 3) m n
            * exp (τ * Brownian.Lambda (k + 3)
                (fun j => labM11 (k + 3) m n j - staircase (k + 3) j))) 1 := by
  set D : ℝ := ((k + 3 : ℕ) : ℝ) with hDdef
  have hD : D ≠ 0 := by rw [hDdef]; positivity
  have hD' : ((k + 2 + 1 : ℕ) : ℝ) = D := by rw [hDdef]
  have hD'' : ((k + 1 + 2 : ℕ) : ℝ) = D := by rw [hDdef]
  set g2 : Fin (k + 3) → ℝ → ℝ := fun m n =>
    exp (τ * Brownian.Lambda (k + 3) (fun j => labM2 (k + 3) m n j - staircase (k + 3) j))
    with hg2
  set g11 : Fin (k + 3) → ℝ → ℝ := fun m n =>
    exp (τ * Brownian.Lambda (k + 3) (fun j => labM11 (k + 3) m n j - staircase (k + 3) j))
    with hg11
  have h10 : (1 : Fin (k + 3)) ≠ 0 := by simp
  have h2v : ((2 : Fin (k + 3)) : ℕ) = 2 := by simp
  have h20 : (2 : Fin (k + 3)) ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [h2v] at this; simp at this
  have h21 : (2 : Fin (k + 3)) ≠ 1 := fun h => by
    have := congrArg Fin.val h; rw [h2v, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    omega
  have c1 : ((1 : Fin (k + 3)) : ℝ) = 1 := by
    have hv : ((1 : Fin (k + 3)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [hv]; norm_num
  have c2' : ((2 : Fin (k + 3)) : ℝ) = 2 := by
    rw [h2v]; norm_num
  have cS : ∀ i : Fin (k + 1), ((i.succ.succ : Fin (k + 3)) : ℝ) = (i : ℝ) + 2 := by
    intro i; simp only [Fin.val_succ]; push_cast; ring
  have cSS : ∀ i : Fin k, ((i.succ.succ.succ : Fin (k + 3)) : ℝ) = (i : ℝ) + 3 := by
    intro i; simp only [Fin.val_succ]; push_cast; ring
  -- the `Λ` values as quadratics in `n`
  have hq2 : ∀ (m : Fin (k + 3)), m ≠ 0 → ∀ n, g2 m n = exp (τ * ((1 / D) * ((n * n
      + (-(2 * (m : ℝ) + 1)) * n + 2) / 2 - (n + 2) * (n + 1) / (2 * D)))) := by
    intro m hm n
    simp only [hg2]
    rw [Lambda_labM2 (k := k + 2) m n, ite_eq_right hm, hD']
    congr 2; ring
  have hq20 : ∀ n, g2 0 n = exp (τ * ((1 / D) * ((n * n + 3 * n + 2) / 2
      - (n + 2) * (n + 1) / (2 * D)))) := by
    intro n
    simp only [hg2]
    rw [Lambda_labM2 (k := k + 2) 0 n, ite_eq_left rfl, hD']
    congr 2; field_simp; ring
  have hq110 : ∀ n, g11 0 n = exp (τ * ((1 / D) * ((n * n + 1 * n + (-2)) / 2
      - (n + 2) * (n + 1) / (2 * D)))) := by
    intro n
    simp only [hg11]
    rw [Lambda_labM11 (k := k + 1) 0 n, ite_eq_left rfl, hD'']
    congr 2; ring
  have hq111 : ∀ n, g11 1 n = exp (τ * ((1 / D) * ((n * n + (-1) * n + (-2)) / 2
      - (n + 2) * (n + 1) / (2 * D)))) := by
    intro n
    simp only [hg11]
    rw [Lambda_labM11 (k := k + 1) 1 n, ite_eq_right h10, ite_eq_left rfl, hD'']
    congr 2; ring
  have hq11 : ∀ (m : Fin (k + 3)), m ≠ 0 → m ≠ 1 → ∀ n, g11 m n = exp (τ * ((1 / D) * ((n * n
      + (-(2 * (m : ℝ) + 1)) * n + (-2)) / 2 - (n + 2) * (n + 1) / (2 * D)))) := by
    intro m hm0 hm1 n
    simp only [hg11]
    rw [Lambda_labM11 (k := k + 1) m n, ite_eq_right hm0, ite_eq_right hm1, hD'']
    congr 2; ring
  -- the seven kinds of terms
  have t20 := et2_term τ D 3 2 (Lam3 D) (ellA D) _ (hasDerivAt_c2_zero (k := k)) hq20
    (by unfold Lam3; field_simp; ring) (by unfold ellA; field_simp; ring)
  have t21 := et2_term τ D _ 2 (Lam21 D) (ellB D) _ (hasDerivAt_c2_one (k := k)) (hq2 1 h10)
    (by rw [c1]; unfold Lam21; field_simp; ring) (by rw [c1]; unfold ellB; field_simp; ring)
  have t2S := fun i : Fin (k + 1) => et2_term τ D _ 2 _ _ _ (hasDerivAt_c2_ss i)
    (hq2 i.succ.succ (Fin.succ_ne_zero _)) rfl rfl
  have t110 := et2_term τ D 1 (-2) (Lam21 D) (ellC D) _ (hasDerivAt_c11_zero (k := k)) hq110
    (by unfold Lam21; field_simp; ring) (by unfold ellC; field_simp; ring)
  have t111 := et2_term τ D (-1) (-2) (LamE D) _ _ (hasDerivAt_c11_one (k := k)) hq111
    (by unfold LamE; field_simp; ring) rfl
  have t112 := et2_term τ D _ (-2) (Lam111 D) (ellD D) _ (hasDerivAt_c11_two (k := k)) (hq11 2 h20 h21)
    (by rw [c2']; unfold Lam111; field_simp; ring) (by rw [c2']; unfold ellD; field_simp; ring)
  have t11S := fun i : Fin k => et2_term τ D _ (-2) _ _ _ (hasDerivAt_c11_sss i)
    (hq11 i.succ.succ.succ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])) rfl rfl
  have e2 : (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n * g2 m n)
        = fun n => c2 (k + 3) 0 n * g2 0 n
          + (c2 (k + 3) 1 n * g2 1 n
            + ∑ i : Fin (k + 1), c2 (k + 3) i.succ.succ n * g2 i.succ.succ n) := by
      funext n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  have hR2 := ((t20.add (t21.add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => t2S i))
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun n => congrFun e2 n) :
    HasDerivAt (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n * g2 m n) _ 1)
  have e11 : (fun n => ∑ m : Fin (k + 3), c11 (k + 3) m n * g11 m n)
        = fun n => c11 (k + 3) 0 n * g11 0 n
          + (c11 (k + 3) 1 n * g11 1 n
            + (c11 (k + 3) 2 n * g11 2 n
              + ∑ i : Fin k, c11 (k + 3) i.succ.succ.succ n * g11 i.succ.succ.succ n)) := by
      funext n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hR11 := ((t110.add (t111.add (t112.add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => t11S i)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun n => congrFun e11 n) :
    HasDerivAt (fun n => ∑ m : Fin (k + 3), c11 (k + 3) m n * g11 m n) _ 1)
  have hRHS : HasDerivAt (fun n => ∑ m : Fin (k + 3), c2 (k + 3) m n
            * exp (τ * Brownian.Lambda (k + 3) (fun j => labM2 (k + 3) m n j - staircase (k + 3) j))
          + ∑ m : Fin (k + 3), c11 (k + 3) m n
            * exp (τ * Brownian.Lambda (k + 3)
                (fun j => labM11 (k + 3) m n j - staircase (k + 3) j))) _ 1 := hR2.add hR11
  rw [hRHS.deriv]
  -- the bulk values
  have hzS2 : ∀ i : Fin (k + 1), exp (τ * ((1 / D) * ((1 + -(2 * ((i.succ.succ : Fin (k + 3)) : ℝ)
      + 1) + 2) / 2 - 3 / D))) = Rate.zB (k + 3) τ ((i : ℕ) + 3) * Theta2B (k + 3) τ := by
    intro i
    rw [Rate.zB, Theta2B, ← exp_add, cS i]
    congr 1; rw [← hDdef]; push_cast; field_simp; ring
  have hzS11 : ∀ i : Fin k, exp (τ * ((1 / D) * ((1 + -(2 * ((i.succ.succ.succ : Fin (k + 3)) : ℝ)
      + 1) + -2) / 2 - 3 / D))) = Rate.zB (k + 3) τ ((i : ℕ) + 4) * Theta11B (k + 3) τ := by
    intro i
    rw [Rate.zB, Theta11B, ← exp_add, cSS i]
    congr 1; rw [← hDdef]; push_cast; field_simp; ring
  simp only [c2_zero_one, c2_one_one, c2_ss_one, c11_zero_one, c11_one_one, c11_two_one,
    c11_sss_one, zero_mul, add_zero, hzS2, hzS11]
  have hS2 := et2_reindex (k + 1) 3
    (fun m => w2 (k + 3) m * (Rate.zB (k + 3) τ m * Theta2B (k + 3) τ)) (top := k + 3) (by omega)
  have hS11 := et2_reindex k 4
    (fun m => w11 (k + 3) m * (Rate.zB (k + 3) τ m * Theta11B (k + 3) τ)) (top := k + 3) (by omega)
  rw [hS2, hS11]
  simp only [T2B]
  rw [← hDdef, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 3 hD), one_mul]
  ring

end Rate2
