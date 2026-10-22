import ExactEntropy.Walk.Moments
import RqcLean.Analysis.MellinDeriv
import ExactEntropy.Tools.ConfluentWeights
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Frobenius
import RqcLean.Probability.Integrable
import ExactEntropy.Walk.Process
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.Psi
import RqcLean.Spectral.Master

/-!
# Rate note §3: the master formula with base label `δ + e₁` (`lem:master1`, `lem:weights1`)

Notation (0-indexed; the note's `m` is Lean's `m + 1`):
* `lab1 d = δ + e₁` (Lean: `+1` at index `0`), `labL d m n = δ + e₁ + n e_m` (`shift (lab1 d) n m`);
* `c1 d m n = Δ(δ + e₁ + n e_m)/Δ(δ)` (the note's `c¹_m(n)`, `Rqc.Spherical.vand` ratios).

Main statements:
* `master1` (`lem:master1`): `tr X · tr Xⁿ = Σ_m c¹_m(n) ψ_{δ+e₁+ne_m}(X)` for `X ≻ 0`, `n ∈ ℝ`;
* `E_master1`, `hasDerivAt_E_master1`: expectation on the process (multiplicativity `Walk.E_sum_psi`)
  and the label derivative at `n = 1` (template: `Walk.hasDerivAt_E_trace_rpow`);
* weights at `n = 1` (`lem:weights1`) for `d = k + 2`: `c1_zero_one`, `hasDerivAt_c1_zero`,
  `c1_one_one`, `hasDerivAt_c1_one`, `c1_ss_one`, `hasDerivAt_c1_ss`;
* pivot form of `ψ_{δ+e₁+ne_m}` and its `n`-derivative at `1` (`psi_labL_eq`, `hasDerivAt_psi_labL`, …):
  `Ψ_m(n) = E_V π₀ π_mⁿ` (`m ≠ 0`), `Ψ₁(n) = E_V π₀^{n+1}`.

Proof templates: `Rqc.Spherical.node_shift`, `Rqc.Spectral.alt_ratio_eq_psi`, `Rqc.Spectral.master` (density +
continuity via `Rqc.Spectral.eq_of_simple`), `Spherical.cm_zero_eq`, `Spherical.cOne_hasDerivAt`,
`Spherical.cm_succ_hasDerivAt`, `Rqc.hasDerivAt_integral_mul_rpow`, `Rqc.hasDerivAt_integral_mul_specSum_rpow`.
-/

open MeasureTheory Matrix Filter Topology
open Rqc.Spherical (staircase shift vand alternant)
open scoped ComplexOrder

noncomputable section

namespace Rate

variable {d : ℕ}

/-! ## Labels and weights -/

/-- the base label `δ + e₁` (Lean: `+1` at index `0`) -/
def lab1 (d : ℕ) : Fin d → ℝ := fun j => staircase d j + if (j : ℕ) = 0 then 1 else 0

/-- the label `δ + e₁ + n e_m` (`m` 0-indexed) -/
def labL (d : ℕ) (m : Fin d) (n : ℝ) : Fin d → ℝ := shift (lab1 d) n m

/-- the weight `c¹_m(n) = Δ(δ + e₁ + n e_m)/Δ(δ)` -/
def c1 (d : ℕ) (m : Fin d) (n : ℝ) : ℝ := vand (labL d m n) / vand (staircase d)

/-! ## The master formula with base label `δ + e₁` (`lem:master1`) -/

/-- first node shift (`n = 1`, `α = δ`): `p₁ a_δ = a_{δ+e₁}` (the labels `δ + e_m`, `m ≥ 2`, have a
repeated entry). **Deviation**: a hypothesis `0 < d` is added (harmless; the only use is within this
file, and the statement is false at `d = 0`, where `alternant y (lab1 0) = 1 ≠ 0 = (∑ i, y i) *
alternant y (staircase 0)`). -/
theorem sum_mul_alternant_staircase (hd : 0 < d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) :
    (∑ i, y i) * alternant y (staircase d) = alternant y (lab1 d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hlab : shift (staircase (k + 1)) 1 0 = lab1 (k + 1) := by
    funext j
    simp only [shift, lab1, Fin.ext_iff, Fin.val_zero]
  rw [← hlab]
  exact Rqc.Spherical.sum_mul_alternant_staircase y hy

/-- both node shifts: `p₁ pₙ a_δ = Σ_m a_{δ+e₁+ne_m}` -/
theorem master1_pointwise (y : Fin d → ℝ) (hy : ∀ i, 0 < y i) (n : ℝ) :
    (∑ i, y i) * Rqc.Spherical.rpowSum y n * alternant y (staircase d)
      = ∑ m, alternant y (labL d m n) := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0; simp
  · have h1 := sum_mul_alternant_staircase hd y hy
    have h2 := Rqc.Spherical.node_shift y (lab1 d) n hy
    calc (∑ i, y i) * Rqc.Spherical.rpowSum y n * alternant y (staircase d)
        = Rqc.Spherical.rpowSum y n * ((∑ i, y i) * alternant y (staircase d)) := by ring
      _ = Rqc.Spherical.rpowSum y n * alternant y (lab1 d) := by rw [h1]
      _ = ∑ m, alternant y (shift (lab1 d) n m) := h2
      _ = ∑ m, alternant y (labL d m n) := rfl

/-- `lem:master1` at a simple positive spectrum (Harish-Chandra transport, `Rqc.Spectral.alt_ratio_eq_psi`) -/
theorem master1_simple {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) (n : ℝ) :
    (∑ i, y i) * ∑ i, y i ^ n
      = ∑ m, c1 d m n * Rqc.Spectral.psi (labL d m n) (diagonal fun i => (y i : ℂ)) := by
  have hδ := Rqc.Spectral.alternant_staircase_ne_zero (d := d) hinj
  have h := master1_pointwise y hy n
  have hpow : Rqc.Spherical.rpowSum y n = ∑ i, y i ^ n := rfl
  rw [hpow] at h
  have hterm : ∀ m, c1 d m n * Rqc.Spectral.psi (labL d m n) (diagonal fun i => (y i : ℂ))
      = alternant y (labL d m n) / alternant y (staircase d) := by
    intro m
    by_cases hv : vand (labL d m n) = 0
    · rw [Rqc.Spherical.alternant_eq_zero_of_vand_eq_zero y _ hv]
      simp [c1, hv]
    · rw [c1, Rqc.Spectral.alt_ratio_eq_psi hy hinj hv]
  simp_rw [hterm]
  rw [← Finset.sum_div, ← h, mul_div_cancel_right₀ _ hδ]

/-- **Lemma master1**: `tr X · tr Xⁿ = Σ_m c¹_m(n) ψ_{δ+e₁+ne_m}(X)` for every `X ≻ 0` and `n ∈ ℝ`
(extension from simple spectra by `Rqc.Spectral.eq_of_simple`, as in `Rqc.Spectral.master`). -/
theorem master1 {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef)
    (n : ℝ) :
    Rqc.specSum id X * Rqc.specSum (fun x => x ^ n) X
      = ∑ m, c1 d m n * Rqc.Spectral.psi (labL d m n) X := by
  obtain ⟨y, hy, hspec, hpsi⟩ := Rqc.Spectral.exists_diag hX
  have e1 : Rqc.specSum id X = ∑ i, y i := by rw [hspec]; simp
  have e2 : Rqc.specSum (fun x => x ^ n) X = ∑ i, y i ^ n := hspec _
  rw [e1, e2]
  simp_rw [hpsi]
  refine Rqc.Spectral.eq_of_simple
    (f := fun y : Fin d → ℝ => (∑ i, y i) * ∑ i, y i ^ n)
    (g := fun y : Fin d → ℝ =>
      ∑ m, c1 d m n * Rqc.Spectral.psi (labL d m n) (diagonal fun i => (y i : ℂ)))
    ?_ ?_ (fun y hy hinj => master1_simple hy hinj n) hy
  · exact (continuousOn_finsetSum _ fun i _ => (continuous_apply i).continuousOn).mul
      (Rqc.Spectral.continuousOn_sum_rpow n)
  · exact continuousOn_finsetSum _ fun m _ =>
      continuousOn_const.mul (Rqc.Spectral.continuousOn_psi_diag (labL d m n))

section process

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- `E[tr X_t · tr X_tⁿ] = Σ_m c¹_m(n) ψ_{δ+e₁+ne_m}(A)^t` (multiplicativity, `Walk.E_sum_psi`) -/
theorem E_master1 (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    ∫ U, Rqc.specSum id (Walk.X B t U) * Rqc.specSum (fun x => x ^ n) (Walk.X B t U)
        ∂Walk.P t
      = ∑ m, c1 d m n * Rqc.Spectral.psi (labL d m n) (Bᴴ * B) ^ t := by
  have h : (fun U => Rqc.specSum id (Walk.X B t U)
        * Rqc.specSum (fun x => x ^ n) (Walk.X B t U))
      = fun U => ∑ m, c1 d m n * Rqc.Spectral.psi (labL d m n) (Walk.X B t U) :=
    funext fun U => master1 (Walk.X_posDef B hB t U) n
  rw [h, Walk.E_sum_psi B hB t]

/-- `Ψ_m = ψ_{δ+e₁+e_m}(A) = E_V π₁ π_m` (the note's 1-indexed `m`; `0` if `m − 1 ≥ d`) -/
def Psi (m : ℕ) : ℝ :=
  if h : m - 1 < d then Rqc.Spectral.psi (labL d ⟨m - 1, h⟩ 1) (Bᴴ * B) else 0

/-- `∂_n E[tr X_t · tr X_tⁿ]|_{n=1} = E[tr X_t · tr X_t log X_t]` (`Rqc.hasDerivAt_integral_mul_specSum_rpow`
with the weight `tr X_t ≤ d · winHi`; template `Walk.hasDerivAt_E_trace_rpow`) -/
theorem hasDerivAt_E_master1 (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt
      (fun n : ℝ => ∫ U, Rqc.specSum id (Walk.X B t U)
          * Rqc.specSum (fun x => x ^ n) (Walk.X B t U) ∂Walk.P t)
      (∫ U, Rqc.specSum id (Walk.X B t U)
          * Rqc.specSum (fun x => x * Real.log x) (Walk.X B t U) ∂Walk.P t) 1 := by
  have h := Rqc.hasDerivAt_integral_mul_specSum_rpow (μ := Walk.P t) (Walk.winLo_pos B t)
    (Walk.continuous_X B t) (Walk.X_mem_specIn B hB t)
    (F := fun U => Rqc.specSum id (Walk.X B t U)) (C := d * Walk.winHi B t)
    (Walk.continuous_specSum_X B hB t continuousOn_id).aestronglyMeasurable
    (Eventually.of_forall fun U =>
      Rqc.abs_specSum_id_le (Walk.winLo_pos B t).le (Walk.X_mem_specIn B hB t U)) 1
  simpa only [Real.rpow_one] using h

end process

/-! ## Weights at `n = 1` (`lem:weights1`), `d = k + 2` -/

section weights

variable {k : ℕ}

/-- `n_{(2)} = d(d+1)/2`, `d = k + 2` -/
def n2 (k : ℕ) : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 3) / 2

/-- `n_{(1,1)} = d(d−1)/2`, `d = k + 2` -/
def n11 (k : ℕ) : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2

/-- `c^{1′}_m(1) = −d(m−1)(d−m+1)/(m(m−2))` for `3 ≤ m ≤ d` (the note's 1-indexed `m`) -/
def w1 (d : ℕ) (m : ℕ) : ℝ :=
  -((d : ℝ) * ((m : ℝ) - 1) * ((d : ℝ) - m + 1)) / ((m : ℝ) * ((m : ℝ) - 2))

/-- `δ + e₁ + n e₁ = δ + (n+1) e₁` -/
theorem labL_zero (n : ℝ) : labL (k + 1) 0 n = shift (staircase (k + 1)) (n + 1) 0 := by
  funext j
  simp only [labL, lab1, shift]
  by_cases hj : j = 0 <;> simp [hj]
  ring

/-- `c¹₁(n) = c₁(n+1)` -/
theorem c1_zero (n : ℝ) : c1 (k + 1) 0 n = Rqc.Spherical.cm (k + 1) 0 (n + 1) := by
  unfold c1 Rqc.Spherical.cm
  rw [labL_zero]

/-- private helper: `lab1 (k+2) = Rqc.Spherical.alpha1 k` (both equal `staircase (k+2) + e₁`) -/
private theorem lab1_eq_alpha1 : lab1 (k + 2) = Rqc.Spherical.alpha1 k := by
  funext j
  simp only [lab1, Rqc.Spherical.alpha1, shift]
  by_cases hj : j = 0
  · simp [hj]
  · have hjn : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj, hjn]

/-- `δ + 2e₁ = δ + (2)` -/
theorem labL_zero_one : labL (k + 2) 0 1 = Rqc.partLabel (k + 2) [2] := by
  have h := labL_zero (k := k + 1) 1
  norm_num at h
  rw [h, Rqc.Spectral.partLabel_two]

/-- `δ + e₁ + e₂ = δ + (1,1)` -/
theorem labL_one_one : labL (k + 2) 1 1 = Rqc.partLabel (k + 2) [1, 1] := by
  unfold labL
  rw [lab1_eq_alpha1, ← Rqc.Spectral.partLabel_one_one]

/-- `c¹₁(1) = n_{(2)}` -/
theorem c1_zero_one : c1 (k + 2) 0 1 = n2 k := by
  unfold c1 n2
  rw [labL_zero_one]
  exact Rqc.Spectral.n_two

/-- `cOne k' 2 = (k'+1)(k'+2)/2` (`Rqc.Spherical.prod_telescope2`) -/
private theorem cOne_two (k' : ℕ) : Spherical.cOne k' 2 = ((k' : ℝ) + 1) * ((k' : ℝ) + 2) / 2 := by
  unfold Spherical.cOne
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => (2 + ((j : ℝ) + 1)) / ((j : ℝ) + 1))]
  rw [show (fun j : ℕ => (2 + ((j : ℝ) + 1)) / ((j : ℝ) + 1))
      = (fun j : ℕ => ((j : ℝ) + 3) / ((j : ℝ) + 1)) by funext j; ring_nf]
  exact Rqc.Spherical.prod_telescope2 k'

private theorem cOne_prod_erase_two (k' : ℕ) (j : Fin k') :
    ∏ i ∈ (Finset.univ : Finset (Fin k')).erase j, (2 + ((i : ℝ) + 1)) / ((i : ℝ) + 1)
      = ((k' : ℝ) + 1) * ((k' : ℝ) + 2) / 2 * ((j : ℝ) + 1) / ((j : ℝ) + 3) := by
  have hprod : (2 + ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      ∏ i ∈ (Finset.univ : Finset (Fin k')).erase j, (2 + ((i : ℝ) + 1)) / ((i : ℝ) + 1)
        = ((k' : ℝ) + 1) * ((k' : ℝ) + 2) / 2 := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k'))
      (fun i : Fin k' => (2 + ((i : ℝ) + 1)) / ((i : ℝ) + 1)) (Finset.mem_univ j)
    rw [← cOne_two k']
    unfold Spherical.cOne
    exact h1
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj3 : ((j : ℝ) + 3) ≠ 0 := by positivity
  rw [← hprod]
  field_simp
  ring

/-- `n ↦ cOne k' (n+1)` has derivative at `n = 1` (product rule directly on the shifted family, so
that the point stays `1`; avoids composing with `n ↦ n+1` at the level of `HasDerivAt`). -/
private theorem cOne_shift_hasDerivAt (k' : ℕ) :
    HasDerivAt (fun n : ℝ => Spherical.cOne k' (n + 1))
      (((k' : ℝ) + 1) * ((k' : ℝ) + 2) / 2 * ∑ j : Fin k', 1 / ((j : ℝ) + 3)) 1 := by
  have hf : ∀ j ∈ (Finset.univ : Finset (Fin k')),
      HasDerivAt (fun n : ℝ => (n + 1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) 1 :=
    fun j _ => (((hasDerivAt_id' (x := (1 : ℝ))).add_const 1).add_const ((j : ℝ) + 1)).div_const
      ((j : ℝ) + 1)
  have hfun : (fun n : ℝ => Spherical.cOne k' (n + 1))
      = fun n => ∏ j : Fin k', (n + 1 + ((j : ℝ) + 1)) / ((j : ℝ) + 1) := by
    funext n; rfl
  rw [hfun]
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  have hval : (∏ i ∈ (Finset.univ : Finset (Fin k')).erase j,
        (1 + 1 + ((i : ℝ) + 1)) / ((i : ℝ) + 1))
      = ∏ i ∈ (Finset.univ : Finset (Fin k')).erase j, (2 + ((i : ℝ) + 1)) / ((i : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    norm_num
  rw [hval, cOne_prod_erase_two k' j]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj3 : ((j : ℝ) + 3) ≠ 0 := by positivity
  field_simp

/-- `Σ_{j<k+1} 1/(j+3) = H_{k+3} − 3/2` -/
private theorem harm3 : ∑ j : Fin (k + 1), 1 / ((j : ℝ) + 3) = EulerMaclaurin.H (k + 3) - 3 / 2 := by
  have h := EulerMaclaurin.sum_inv_add_two (k + 2)
  rw [Fin.sum_univ_succ] at h
  have heq : ∀ j : Fin (k + 1), 1 / (((j.succ : Fin (k + 2)) : ℝ) + 2) = 1 / ((j : ℝ) + 3) := by
    intro j
    rw [Fin.val_succ]
    push_cast
    ring_nf
  simp only [Fin.val_zero] at h
  rw [Finset.sum_congr rfl fun j _ => heq j] at h
  norm_num at h
  have hH3 : EulerMaclaurin.H (k + 2 + 1) = EulerMaclaurin.H (k + 3) := by norm_num
  rw [hH3] at h
  simp only [one_div]
  linarith [h]

/-- `c^{1′}₁(1) = n_{(2)}(H_{d+1} − 3/2)` -/
theorem hasDerivAt_c1_zero :
    HasDerivAt (c1 (k + 2) 0) (n2 k * (EulerMaclaurin.H (k + 3) - 3 / 2)) 1 := by
  have hfun : c1 (k + 2) 0 = fun n => Spherical.cOne (k + 1) (n + 1) := by
    funext n
    rw [c1_zero (k := k + 1), Spherical.cm_zero_eq]
  rw [hfun]
  have hderiv := cOne_shift_hasDerivAt (k + 1)
  convert hderiv using 1
  rw [harm3]
  unfold n2
  push_cast
  ring

/-- `vand(alpha1 k) = (k+2) vand(staircase (k+2))` -/
private theorem vand_alpha1_eq : vand (Rqc.Spherical.alpha1 k) = ((k : ℝ) + 2) * vand (staircase (k + 2)) := by
  have h : vand (Rqc.Spherical.alpha1 k) / vand (staircase (k + 2)) = (k : ℝ) + 2 := by
    have h0 := Rqc.Spherical.c_zero_one (k := k + 1)
    have e : vand (shift (staircase (k + 1 + 1)) 1 0) = vand (Rqc.Spherical.alpha1 k) := rfl
    rw [e] at h0
    rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    exact h0
  rw [div_eq_iff (Rqc.Spherical.vand_staircase_ne_zero (d := k + 2))] at h
  exact h

/-- **General-`n` closed form** for `c¹₂(n)` (via `vand_shift_mul` on `alpha1 k`, unconditionally,
mirroring `Rqc.Spherical.vand_alpha1_shift`'s proof at general `n` instead of `n = 1`). -/
private theorem c1_one_eq (n : ℝ) :
    c1 (k + 2) 1 n = ((k : ℝ) + 2) * (2 - n) / 2 * Spherical.cOne k n := by
  have h := Rqc.Spherical.vand_shift_mul (Rqc.Spherical.alpha1 k) n 1
  have hden : ∏ j ∈ (Finset.univ : Finset (Fin (k + 2))).erase (1 : Fin (k + 2)),
      (Rqc.Spherical.alpha1 k 1 - Rqc.Spherical.alpha1 k j)
      = (-2 : ℝ) * ∏ j : Fin k, ((j : ℝ) + 1) := by
    rw [Rqc.Spherical.prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e0 : (if (0 : Fin (k + 2)) = 1 then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 - Rqc.Spherical.alpha1 k 0) = -2 := by
      rw [ite_eq_right (by simp), Rqc.Spherical.alpha1_one, Rqc.Spherical.alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 - Rqc.Spherical.alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [ite_eq_left (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 - Rqc.Spherical.alpha1 k j.succ.succ) = (j : ℝ) + 1 := by
      intro j
      rw [ite_eq_right (Fin.succ_succ_ne_one j), Rqc.Spherical.alpha1_one, Rqc.Spherical.alpha1_succ_succ]; ring
    rw [e0, e1, one_mul]
    simp_rw [e2]
  have hnum : ∏ j ∈ (Finset.univ : Finset (Fin (k + 2))).erase (1 : Fin (k + 2)),
      (Rqc.Spherical.alpha1 k 1 + n - Rqc.Spherical.alpha1 k j)
      = (n - 2) * ∏ j : Fin k, (n + 1 + (j : ℝ)) := by
    rw [Rqc.Spherical.prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e0 : (if (0 : Fin (k + 2)) = 1 then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 + n - Rqc.Spherical.alpha1 k 0) = n - 2 := by
      rw [ite_eq_right (by simp), Rqc.Spherical.alpha1_one, Rqc.Spherical.alpha1_zero]; ring
    have e1 : (if (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 + n - Rqc.Spherical.alpha1 k (0 : Fin (k + 1)).succ) = 1 := by
      rw [ite_eq_left (by simp)]
    have e2 : ∀ j : Fin k, (if j.succ.succ = (1 : Fin (k + 2)) then (1 : ℝ)
        else Rqc.Spherical.alpha1 k 1 + n - Rqc.Spherical.alpha1 k j.succ.succ) = n + 1 + (j : ℝ) := by
      intro j
      rw [ite_eq_right (Fin.succ_succ_ne_one j), Rqc.Spherical.alpha1_one, Rqc.Spherical.alpha1_succ_succ]; ring
    rw [e0, e1, one_mul]
    simp_rw [e2]
  rw [hden, hnum] at h
  have hp : (0:ℝ) < ∏ j : Fin k, ((j : ℝ) + 1) := Rqc.Spherical.prod_succ_pos
  have hpne : (∏ j : Fin k, ((j : ℝ) + 1)) ≠ 0 := hp.ne'
  have hd_ne : (-2 : ℝ) * ∏ j : Fin k, ((j : ℝ) + 1) ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h1 | h1
    · norm_num at h1
    · exact hpne h1
  have hratio := (eq_div_iff hd_ne).mpr h
  have hδne : vand (staircase (k + 2)) ≠ 0 := Rqc.Spherical.vand_staircase_ne_zero
  have hcOneEq : Spherical.cOne k n
      = (∏ j : Fin k, (n + 1 + (j : ℝ))) / ∏ j : Fin k, ((j : ℝ) + 1) := by
    unfold Spherical.cOne
    rw [Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by ring
  unfold c1
  rw [show labL (k + 2) 1 n = shift (Rqc.Spherical.alpha1 k) n 1 by
      unfold labL; rw [lab1_eq_alpha1], hratio, vand_alpha1_eq, hcOneEq]
  field_simp
  ring

/-- `c¹₂(1) = n_{(1,1)}` -/
theorem c1_one_one : c1 (k + 2) 1 1 = n11 k := by
  rw [c1_one_eq, Spherical.cOne_one]
  unfold n11
  ring

/-- `c^{1′}₂(1) = n_{(1,1)}(H_{d−1} − 2)` -/
theorem hasDerivAt_c1_one :
    HasDerivAt (c1 (k + 2) 1) (n11 k * (EulerMaclaurin.H (k + 1) - 2)) 1 := by
  have hfun : c1 (k + 2) 1 = fun n => ((k : ℝ) + 2) * (2 - n) / 2 * Spherical.cOne k n :=
    funext c1_one_eq
  rw [hfun]
  have hA : HasDerivAt (fun n : ℝ => ((k : ℝ) + 2) * (2 - n) / 2) (-(((k : ℝ) + 2) / 2)) 1 := by
    have : HasDerivAt (fun n : ℝ => ((k : ℝ) + 2) * (2 - n) / 2)
        (((k : ℝ) + 2) * (-1) / 2) 1 := by
      have h1 : HasDerivAt (fun n : ℝ => (2 : ℝ) - n) (-1) 1 := (hasDerivAt_id' (x := (1:ℝ))).const_sub 2
      exact (h1.const_mul (((k:ℝ)+2))).div_const 2
    convert this using 1; ring
  have hderiv := hA.mul (Spherical.cOne_hasDerivAt k)
  convert hderiv using 1
  rw [Spherical.cOne_one]
  rw [EulerMaclaurin.sum_inv_add_two]
  unfold n11
  ring

/-- `alpha1 k` is injective (it agrees with the strictly decreasing `staircase (k+2)` away from
index `0`, and index `0`'s value `k+2` exceeds `staircase (k+2) 0 = k+1`, the maximum of the rest). -/
private theorem alpha1_injective : Function.Injective (Rqc.Spherical.alpha1 k) := by
  have heq : ∀ j : Fin (k + 2), j ≠ 0 → Rqc.Spherical.alpha1 k j = staircase (k + 2) j := by
    intro j hj
    show shift (staircase (k + 2)) 1 0 j = staircase (k + 2) j
    simp [shift, hj]
  intro a b hab
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · rw [ha0, hb0]
  · exfalso
    rw [ha0, Rqc.Spherical.alpha1_zero, heq b hb0] at hab
    unfold staircase at hab
    have hbnn : (0 : ℝ) ≤ (b : ℝ) := by positivity
    push_cast at hab
    linarith
  · exfalso
    rw [hb0, Rqc.Spherical.alpha1_zero, heq a ha0] at hab
    unfold staircase at hab
    have hann : (0 : ℝ) ≤ (a : ℝ) := by positivity
    push_cast at hab
    linarith
  · rw [heq a ha0, heq b hb0] at hab
    exact Rqc.Spherical.staircase_injective hab

/-- `alpha1 k ∘ Fin.succ = staircase (k+1)`: `alpha1 k` restricted to indices `≥ 1` (reindexed by
`Fin.succ`) is exactly `staircase (k+1)`. -/
private theorem alpha1_succ_eq (p : Fin (k + 1)) :
    Rqc.Spherical.alpha1 k p.succ = staircase (k + 1) p := by
  induction p using Fin.cases with
  | zero =>
    show Rqc.Spherical.alpha1 k 1 = staircase (k + 1) 0
    rw [Rqc.Spherical.alpha1_one]; unfold staircase; simp
  | succ q =>
    rw [Rqc.Spherical.alpha1_succ_succ]
    unfold staircase
    simp only [Fin.val_succ]
    push_cast
    ring

/-- **General-`n` closed form** for `c¹_m(n)`, `m = i + 3` (Lean index `i.succ.succ`), via
`vand_shift_div` twice (`alpha1 k`, then `staircase (k+1)`) and the Fin.succ reindexing between
`erase (i.succ.succ)` in `Fin (k+2)` (minus `0`) and `erase i.succ` in `Fin (k+1)`. -/
private theorem c1_ss_eq (i : Fin k) (n : ℝ) :
    c1 (k + 2) i.succ.succ n
      = ((k : ℝ) + 2) * (((i : ℝ) + 3 - n) / ((i : ℝ) + 3)) * Rqc.Spherical.cm (k + 1) i.succ n := by
  have hratio : vand (shift (Rqc.Spherical.alpha1 k) n i.succ.succ) / vand (Rqc.Spherical.alpha1 k)
      = (((i : ℝ) + 3 - n) / ((i : ℝ) + 3)) * Rqc.Spherical.cm (k + 1) i.succ n := by
    rw [Rqc.Spherical.vand_shift_div (Rqc.Spherical.alpha1 k) alpha1_injective n i.succ.succ]
    show _ = _ * (vand (shift (staircase (k + 1)) n i.succ) / vand (staircase (k + 1)))
    rw [Rqc.Spherical.vand_shift_div (staircase (k + 1)) Rqc.Spherical.staircase_injective n i.succ]
    have hmem0 : (0 : Fin (k + 2)) ∈ (Finset.univ : Finset (Fin (k + 2))).erase i.succ.succ := by
      simp [Fin.ext_iff]
    rw [← Finset.mul_prod_erase _ _ hmem0]
    have hratio0 : (Rqc.Spherical.alpha1 k i.succ.succ + n - Rqc.Spherical.alpha1 k 0)
        / (Rqc.Spherical.alpha1 k i.succ.succ - Rqc.Spherical.alpha1 k 0)
        = ((i : ℝ) + 3 - n) / ((i : ℝ) + 3) := by
      rw [Rqc.Spherical.alpha1_succ_succ, Rqc.Spherical.alpha1_zero,
        show (k : ℝ) - 1 - (i : ℝ) + n - ((k : ℝ) + 2) = -(((i : ℝ) + 3 - n)) by ring,
        show (k : ℝ) - 1 - (i : ℝ) - ((k : ℝ) + 2) = -((i : ℝ) + 3) by ring,
        neg_div_neg_eq]
    rw [hratio0]
    congr 1
    have himg : (Finset.univ : Finset (Fin (k + 1))).image Fin.succ
        = (Finset.univ : Finset (Fin (k + 2))).erase 0 := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact Fin.exists_succ_eq
    have hkey : ((Finset.univ : Finset (Fin (k + 1))).erase i.succ).image Fin.succ
        = ((Finset.univ : Finset (Fin (k + 2))).erase i.succ.succ).erase 0 := by
      rw [Finset.image_erase (Fin.succ_injective (k + 1)), himg, Finset.erase_right_comm]
    rw [← hkey, Finset.prod_image (fun a _ b _ h => Fin.succ_injective (k + 1) h)]
    exact Finset.prod_congr rfl fun p _ => by simp only [alpha1_succ_eq]
  have hvne : vand (Rqc.Spherical.alpha1 k) ≠ 0 := det_vandermonde_ne_zero_iff.mpr alpha1_injective
  unfold c1
  rw [show labL (k + 2) i.succ.succ n = shift (Rqc.Spherical.alpha1 k) n i.succ.succ by
      unfold labL; rw [lab1_eq_alpha1]]
  rw [(div_eq_iff hvne).mp hratio, vand_alpha1_eq]
  have hδne : vand (staircase (k + 2)) ≠ 0 := Rqc.Spherical.vand_staircase_ne_zero
  field_simp

/-- `c¹_m(1) = 0` for `m ≥ 3` (Lean index `i + 2`) -/
theorem c1_ss_one (i : Fin k) : c1 (k + 2) i.succ.succ 1 = 0 := by
  rw [c1_ss_eq, Walk.Moments_cm_succ_one]
  ring

/-- `c^{1′}_m(1) = −d(m−1)(d−m+1)/(m(m−2))` for `m = i + 3 ≥ 3` -/
theorem hasDerivAt_c1_ss (i : Fin k) :
    HasDerivAt (c1 (k + 2) i.succ.succ) (w1 (k + 2) ((i : ℕ) + 3)) 1 := by
  have hfun : c1 (k + 2) i.succ.succ
      = fun n => ((k : ℝ) + 2) * (((i : ℝ) + 3 - n) / ((i : ℝ) + 3)) * Rqc.Spherical.cm (k + 1) i.succ n :=
    funext (c1_ss_eq i)
  rw [hfun]
  have hA : HasDerivAt (fun n : ℝ => ((k : ℝ) + 2) * (((i : ℝ) + 3 - n) / ((i : ℝ) + 3)))
      (-(((k : ℝ) + 2) / ((i : ℝ) + 3))) 1 := by
    have h1 : HasDerivAt (fun n : ℝ => (i : ℝ) + 3 - n) (-1) 1 :=
      (hasDerivAt_id' (x := (1 : ℝ))).const_sub ((i : ℝ) + 3)
    have h2 := (h1.div_const ((i : ℝ) + 3)).const_mul ((k : ℝ) + 2)
    convert h2 using 1
    ring
  have hderiv := hA.mul (Spherical.cm_succ_hasDerivAt i)
  convert hderiv using 1
  rw [Walk.Moments_cm_succ_one, Spherical.Rfac_one']
  unfold w1
  have hcast : (((i : ℕ) + 3 : ℕ) : ℝ) - 2 = (i : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  push_cast
  have hi1 : ((i : ℝ) + 3) ≠ 0 := by positivity
  have hi2 : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

end weights

/-! ## Pivot form: `Ψ_m(n) = E_V π₀ π_mⁿ`, `Ψ₁(n) = E_V π₀^{n+1}` -/

section pivot

variable {k : ℕ}

/-- `ψ_{δ+e₁+ne_m}(X) = E_V π₀(VXV†) π_m(VXV†)ⁿ` for `m ≠ 0` (`Rqc.Spectral.psi_def`) -/
theorem psi_labL_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (m : Fin (k + 1)) (hm : m ≠ 0)
    (n : ℝ) :
    Rqc.Spectral.psi (labL (k + 1) m n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 * Rqc.pivots (Rqc.cj V X) m ^ n
          ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  set p : Fin (k + 1) → ℝ := fun i => Rqc.pivots (Rqc.cj V X) i with hpdef
  have he : ∀ i, labL (k + 1) m n i - staircase (k + 1) i
      = (if i = 0 then (1 : ℝ) else 0) + (if i = m then n else 0) := by
    intro i
    simp only [labL, lab1, shift]
    by_cases hi0 : i = 0
    · subst hi0
      have him : (0 : Fin (k + 1)) ≠ m := Ne.symm hm
      simp [him]
    · by_cases him : i = m
      · simp [him, hm]
      · simp [hi0, him]
  have hfun : (fun i => p i ^ (labL (k + 1) m n i - staircase (k + 1) i))
      = fun i => p i ^ ((if i = 0 then (1 : ℝ) else 0) + (if i = m then n else 0)) := by
    funext i; rw [he]
  show ∏ i, p i ^ (labL (k + 1) m n i - staircase (k + 1) i) = p 0 * p m ^ n
  rw [hfun]
  set f : Fin (k + 1) → ℝ :=
    fun i => p i ^ ((if i = 0 then (1 : ℝ) else 0) + (if i = m then n else 0)) with hfdef
  have hfm : f m = p m ^ n := by
    simp [hfdef, hm]
  have hf0 : f 0 = p 0 := by
    simp [hfdef, Ne.symm hm]
  have h0mem : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).erase m :=
    Finset.mem_erase.mpr ⟨Ne.symm hm, Finset.mem_univ 0⟩
  have hrest : ∏ i ∈ ((Finset.univ : Finset (Fin (k + 1))).erase m).erase 0, f i = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have him' : i ≠ m := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
    simp only [hfdef, ite_eq_right hi0, ite_eq_right him', add_zero, Real.rpow_zero]
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (k + 1))) f (Finset.mem_univ m)
  have h2 := Finset.mul_prod_erase ((Finset.univ : Finset (Fin (k + 1))).erase m) f h0mem
  rw [← h1, ← h2, hrest, mul_one, hf0, hfm]
  ring

/-- `ψ_{δ+(n+1)e₁}(X) = E_V π₀(VXV†)^{n+1}` -/
theorem psi_labL_zero_eq (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (n : ℝ) :
    Rqc.Spectral.psi (labL (k + 1) 0 n) X
      = ∫ V, Rqc.pivots (Rqc.cj V X) 0 ^ (n + 1) ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  rw [Finset.prod_eq_single (0 : Fin (k + 1))]
  · congr 1
    simp only [labL, lab1, shift]
    norm_num
    ring
  · intro i _ hi
    have he : labL (k + 1) 0 n i - staircase (k + 1) i = 0 := by
      simp only [labL, lab1, shift, ite_eq_right hi]
      have hin : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [hin]
    rw [he, Real.rpow_zero]
  · simp

/-- `∂_n ψ_{δ+e₁+ne_m}(X)|_{n=1} = E_V π₀ π_m log π_m` (`m ≠ 0`; `Rqc.hasDerivAt_integral_mul_rpow` with the
weight `π₀`) -/
theorem hasDerivAt_psi_labL {X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hX : X.PosDef)
    (m : Fin (k + 1)) (hm : m ≠ 0) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 1) m n) X)
      (∫ V, Rqc.pivots (Rqc.cj V X) 0
          * (Rqc.pivots (Rqc.cj V X) m * Real.log (Rqc.pivots (Rqc.cj V X) m))
          ∂Rqc.haarU) 1 := by
  have h := Rqc.hasDerivAt_integral_mul_rpow (μ := Rqc.haarU)
    (Rqc.Spectral.continuous_pivot_cj hX 0) (Rqc.Spectral.continuous_pivot_cj hX m)
    (fun V => Rqc.pivots_pos (Rqc.cj_posDef hX V) m) 1
  simpa only [Real.rpow_one, ← psi_labL_eq X m hm] using h

/-- `∂_n ψ_{δ+(n+1)e₁}(X)|_{n=1} = E_V π₀² log π₀` (`Rqc.hasDerivAt_integral_mul_rpow` at `n₀ = 2`) -/
theorem hasDerivAt_psi_labL_zero {X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hX : X.PosDef) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labL (k + 1) 0 n) X)
      (∫ V, Rqc.pivots (Rqc.cj V X) 0 ^ 2 * Real.log (Rqc.pivots (Rqc.cj V X) 0)
          ∂Rqc.haarU) 1 := by
  have h := (Rqc.hasDerivAt_integral_mul_rpow (μ := Rqc.haarU) (F := fun _ => (1 : ℝ))
    continuous_const (Rqc.Spectral.continuous_pivot_cj hX 0)
    (fun V => Rqc.pivots_pos (Rqc.cj_posDef hX V) 0) (1 + 1)).comp_add_const 1 1
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [h2, one_mul, Real.rpow_two, ← psi_labL_zero_eq] using h

end pivot

end Rate
