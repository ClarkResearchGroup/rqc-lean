import RqcLean.Spectral.Psi
import RqcLean.Spectral.Master
import RqcLean.Spectral.Pieri
import ExactEntropy.Tools.ConfluentWeights
import ExactEntropy.EulerMaclaurin
import RqcLean.Analysis.MellinDeriv
import RqcLean.Matrix.SpecSumDeriv
import RqcLean.Matrix.Frobenius
import ExactEntropy.Tools.EulerMaclaurinKernel
import RqcLean.Matrix.SpecSum
import RqcLean.Probability.Integrable
import ExactEntropy.Walk.GramSchmidt
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.CharFormula
import RqcLean.Spectral.Labels

/-!
# Exact moments of the concrete process (blueprint §2: `cor:moments`, `cor:ED`, `lem:det`)

For `B` invertible, `A := B†B`, the process `X_t = W_t† W_t` (`Walk/Process.lean`) under the path
measure `P t`, and the spectral statistics

  `Z = tr X_t / d`, `m̂₂ = tr X_t² / d`, `D̂ = tr (X_t log X_t) / d`,

we prove:
* `X_mem_specIn`: the spectrum of `X_t` lies surely in the window `[winLo, winHi]`, `winLo > 0`
  (`winLo_pos`, `Moments_Icc_sub`: the window lies in `(0, ∞)`);
  hence all spectral statistics with `f` continuous on `(0, ∞)` are continuous (`continuous_specSum_X`,
  `continuous_Z`, `continuous_m2`, `continuous_Dhat`, `continuous_psi_X`; `Moments_cont_xlog` is the
  continuity of `x log x`), measurable (`measurable_Z`, `measurable_Dhat`) and integrable
  (`integrable_of_continuous_path` for continuous functions of the path, then `integrable_Z`, `integrable_Z_sq`,
  `integrable_Dhat`, `integrable_psi_X`);
* `E_psi`, `E_sum_psi`: `E ψ_α(X_t) = ψ_α(A)^t` (Theorem mult in `psi` form), and its linear combinations;
* `E_altRatio_trace_rpow`: `E[altRatio α (X_t) · tr X_tⁿ] = Σₘ cLab(α+neₘ) ψ_{α+neₘ}(A)^t` for an **arbitrary base
  label** `α` (`Rqc.Spectral.pieri` and `E_sum_psi`; `altRatio α` is the Schur function `a_α/a_δ`);
* `E_trace_rpow` (`cor:moments`(i)): `E tr X_tⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(A)^t`, every real `n` (the base label `δ`, where
  `altRatio δ = 1`; the weights `tr X_t` and `(tr X_t)²` are the base labels `δ + e₁` and `δ + (2)`, `δ + (1,1)`:
  `Covariance.E_master1`, `Coefficient.E_master2` in `EntropyRates`);
* `Z_eq_psi`, `EZ`, `Z_sq_eq`, `EZsq`, `varZ`, `m2_sq_eq`, `Em2sq_exact`, `zeta2_eq`, `zeta11_eq`
  (`cor:moments`(ii)–(v); `zeta2`, `zeta11`, `zetaμ` are the `ψ`-values at the partition labels);
* `Moments_psi_shift`: `ψ_{δ+neₘ}(X) = E_V πₘ(V X V†)ⁿ` (a corollary of `Rqc.Spectral.prod_rpow_shift_sub_erase`);
  `hasDerivAt_psi_shift`, `hasDerivAt_psi_first`: `n ↦ ψ_{δ+neₘ}(X)` is differentiable at `n = 1`
  with derivative `E_V πₘ log πₘ` (`π₀(V A V†) = (V A V†)₀₀`); a corollary of the core
  `Rqc.hasDerivAt_integral_mul_rpow`;
* `hasDerivAt_E_mul_trace_rpow`: differentiation of `n ↦ E[F · tr X_tⁿ]` under `E` for a bounded measurable weight `F` of
  the path (the core `Rqc.hasDerivAt_integral_mul_specSum_rpow` with the spectral window of `X_t`);
  `hasDerivAt_E_trace_pow_mul_trace_rpow`: the weights `(tr X_t)^j` at `n = 1`, and `hasDerivAt_E_trace_rpow`: the case
  `j = 0`, `n ↦ E tr X_tⁿ` (`j = 1, 2` are `Covariance.hasDerivAt_E_master1`, `Coefficient.hasDerivAt_E_master2`);
* `Moments_cast2`, `Moments_cm_succ_one`, `Moments_cm_zero_one`: the cast identity `((k + 2 : ℕ) : ℝ) = k + 2`
  and the values `cm (k+1) i.succ 1 = 0`, `cm (k+1) 0 1 = k + 1` of the spherical coefficients used in `Z_sq_eq`
  and `E_Dhat`;
* `E_Dhat` (`cor:ED`): `E D̂ = H_d − 1 + t g₁ − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) ζ_{j+1}^t`;
* `log_det_X` (`lem:det`): `Σ log λᵢ(X_t) = t log det A`.
-/

open Rqc
open MeasureTheory Matrix Filter Topology
open scoped ComplexOrder
open Rqc.Spherical (staircase shift)

noncomputable section

namespace Walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-! ## The deterministic spectral window -/

/-- lower end of the spectral window of `X_t`: `((‖B⁻¹‖_F² + 1)^t)⁻¹` -/
def winLo (t : ℕ) : ℝ := ((frobSq B⁻¹ + 1) ^ t)⁻¹

/-- upper end of the spectral window of `X_t`: `‖B‖_F^{2t}` -/
def winHi (t : ℕ) : ℝ := frobSq B ^ t

theorem winLo_pos (t : ℕ) : 0 < winLo B t := by
  unfold winLo
  have := frobSq_nonneg B⁻¹
  positivity

/-- **Spectral window** (`lem:det`): `X_t ∈ specIn winLo winHi` surely. -/
theorem X_mem_specIn (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    X B t U ∈ Rqc.specIn (winLo B t) (winHi B t) := by
  refine ⟨(X_posDef B hB t U).1, fun x => ?_⟩
  rw [Rqc.re_star_dotProduct_self]
  obtain ⟨-, h2⟩ := X_quad_bounds B hB t U x
  refine ⟨?_, h2⟩
  have h := normSq_le_W B hB t U x
  rw [X_quad]
  have hq := Rqc.sum_norm_sq_nonneg (W B t U *ᵥ x)
  have hf := frobSq_nonneg B⁻¹
  have hle : frobSq B⁻¹ ^ t ≤ (frobSq B⁻¹ + 1) ^ t := pow_le_pow_left₀ hf (by linarith) t
  have hpos : 0 < (frobSq B⁻¹ + 1) ^ t := by positivity
  unfold winLo
  rw [inv_mul_le_iff₀ hpos]
  exact h.trans (mul_le_mul_of_nonneg_right hle hq)

theorem Moments_Icc_sub (t : ℕ) : Set.Icc (winLo B t) (winHi B t) ⊆ Set.Ioi 0 :=
  fun _ hx => lt_of_lt_of_le (winLo_pos B t) hx.1

/-- spectral sums of `X_t` are continuous in the path for `f` continuous on `(0, ∞)` -/
theorem continuous_specSum_X (hB : IsUnit B.det) (t : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) :
    Continuous fun U => Rqc.specSum f (X B t U) :=
  Rqc.continuous_specSum_comp f (hf.mono (Moments_Icc_sub B t)) (continuous_X B t)
    (X_mem_specIn B hB t)

theorem integrable_of_continuous_path {t : ℕ} {g : (Fin t → Rqc.UG d) → ℝ}
    (hg : Continuous g) : Integrable g (P t) :=
  Rqc.integrable_of_continuous _ hg

theorem Moments_cont_xlog : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ioi 0) :=
  continuousOn_id.mul (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)

/-! ## The spectral statistics -/

/-- `Z = tr X_t / d` -/
def Z (t : ℕ) (U : Fin t → Rqc.UG d) : ℝ := Rqc.specSum id (X B t U) / d

/-- `m̂₂ = tr X_t² / d` -/
def m2 (t : ℕ) (U : Fin t → Rqc.UG d) : ℝ :=
  Rqc.specSum (fun x => x ^ 2) (X B t U) / d

/-- `D̂ = tr (X_t log X_t) / d` -/
def Dhat (t : ℕ) (U : Fin t → Rqc.UG d) : ℝ :=
  Rqc.specSum (fun x => x * Real.log x) (X B t U) / d

theorem continuous_Z (hB : IsUnit B.det) (t : ℕ) : Continuous (Z B t) :=
  (continuous_specSum_X B hB t continuousOn_id).div_const _

theorem continuous_m2 (hB : IsUnit B.det) (t : ℕ) : Continuous (m2 B t) :=
  (continuous_specSum_X B hB t (continuous_pow 2).continuousOn).div_const _

theorem continuous_Dhat (hB : IsUnit B.det) (t : ℕ) : Continuous (Dhat B t) :=
  (continuous_specSum_X B hB t Moments_cont_xlog).div_const _

theorem measurable_Z (hB : IsUnit B.det) (t : ℕ) : Measurable (Z B t) :=
  (continuous_Z B hB t).measurable

theorem measurable_Dhat (hB : IsUnit B.det) (t : ℕ) : Measurable (Dhat B t) :=
  (continuous_Dhat B hB t).measurable

theorem integrable_Z (hB : IsUnit B.det) (t : ℕ) : Integrable (Z B t) (P t) :=
  integrable_of_continuous_path (continuous_Z B hB t)

theorem integrable_Z_sq (hB : IsUnit B.det) (t : ℕ) : Integrable (fun U => Z B t U ^ 2) (P t) :=
  integrable_of_continuous_path ((continuous_Z B hB t).pow 2)

theorem integrable_Dhat (hB : IsUnit B.det) (t : ℕ) : Integrable (Dhat B t) (P t) :=
  integrable_of_continuous_path (continuous_Dhat B hB t)

/-! ## `E ψ_α(X_t) = ψ_α(A)^t` -/

theorem continuous_psi_X (hB : IsUnit B.det) (α : Fin d → ℝ) (t : ℕ) :
    Continuous fun U => Rqc.Spectral.psi α (X B t U) :=
  continuous_pivotTransform_gram (fun i => α i - staircase d i) (continuous_W B t) (isUnit_det_W B hB t)

theorem integrable_psi_X (hB : IsUnit B.det) (α : Fin d → ℝ) (t : ℕ) :
    Integrable (fun U => Rqc.Spectral.psi α (X B t U)) (P t) :=
  integrable_of_continuous_path (continuous_psi_X B hB α t)

/-- **Theorem mult, `ψ` form**: `E ψ_α(X_t) = ψ_α(A)^t`, `A = B†B`. -/
theorem E_psi (hB : IsUnit B.det) (α : Fin d → ℝ) (t : ℕ) :
    ∫ U, Rqc.Spectral.psi α (X B t U) ∂P t = Rqc.Spectral.psi α (Bᴴ * B) ^ t :=
  mult B hB _ t

/-- linear combinations of spherical functions -/
theorem E_sum_psi (hB : IsUnit B.det) (t : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (α : ι → Fin d → ℝ) :
    ∫ U, ∑ i ∈ s, c i * Rqc.Spectral.psi (α i) (X B t U) ∂P t
      = ∑ i ∈ s, c i * Rqc.Spectral.psi (α i) (Bᴴ * B) ^ t := by
  rw [integral_finsetSum _ fun i _ => (integrable_psi_X B hB (α i) t).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, E_psi B hB]

/-- **`E[s_α(X_t) · tr X_tⁿ]` for an arbitrary base label `α`**: the Pieri rule `Rqc.Spectral.pieri`
(`tr Xⁿ · altRatio α X = Σₘ cLab(α+neₘ) ψ_{α+neₘ}(X)`) and multiplicativity `E_sum_psi`. -/
theorem E_altRatio_trace_rpow (hB : IsUnit B.det) (α : Fin d → ℝ) (t : ℕ) (n : ℝ) :
    ∫ U, Rqc.Spectral.altRatio α (X B t U) * Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t
      = ∑ m, Rqc.Spectral.cLab (shift α n m) * Rqc.Spectral.psi (shift α n m) (Bᴴ * B) ^ t := by
  have h : (fun U => Rqc.Spectral.altRatio α (X B t U) * Rqc.specSum (fun x => x ^ n) (X B t U))
      = fun U => ∑ m, Rqc.Spectral.cLab (shift α n m) * Rqc.Spectral.psi (shift α n m) (X B t U) :=
    funext fun U => (mul_comm _ _).trans (Rqc.Spectral.pieri (X_posDef B hB t U) α n)
  rw [h, E_sum_psi B hB t]

/-- **`cor:moments`(i)**: `E tr X_tⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(A)^t` for every real `n` (`E_altRatio_trace_rpow` for
the base label `δ`, where `altRatio δ = 1`). -/
theorem E_trace_rpow (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    ∫ U, Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t
      = ∑ m, Rqc.Spherical.cm d m n * Rqc.Spectral.psi (shift (staircase d) n m) (Bᴴ * B) ^ t := by
  have h := E_altRatio_trace_rpow B hB (staircase d) t n
  simp only [Rqc.Spectral.altRatio_staircase, one_mul] at h
  exact h

/-! ## `cor:moments`(ii): `E Z = 1` -/

/-- `Z = ψ_{δ+e₁}(X_t)` -/
theorem Z_eq_psi (hd : 0 < d) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Z B t U = Rqc.Spectral.psi (Rqc.emLabel d 1 1) (X B t U) := by
  rw [Rqc.Spectral.psi_emLabel_one hd, Z, Rqc.specSum_id (X_posDef B hB t U).1]

/-- **`E Z = 1`** (`cor:moments`(ii)) -/
theorem EZ (hd : 0 < d) (hB : IsUnit B.det) (htr : (Bᴴ * B).trace.re = d) (t : ℕ) :
    ∫ U, Z B t U ∂P t = 1 := by
  simp_rw [Z_eq_psi B hd hB t]
  rw [E_psi B hB, Rqc.Spectral.psi_emLabel_one hd, htr,
    div_self (Nat.cast_ne_zero.2 hd.ne'), one_pow]

/-! ## Degree two (`d = k + 2`): `E Z²`, `Var Z`, `E m̂₂` -/

section Deg2

variable {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)

/-- `ζ_{(2)} = ψ_{δ+(2)}(A)` -/
abbrev zeta2 : ℝ := Rqc.Spectral.psi (Rqc.partLabel (k + 2) [2]) (Bᴴ * B)

/-- `ζ_{(1,1)} = ψ_{δ+(1,1)}(A)` -/
abbrev zeta11 : ℝ := Rqc.Spectral.psi (Rqc.partLabel (k + 2) [1, 1]) (Bᴴ * B)

theorem Moments_cast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring

theorem Z_sq_eq (hB : IsUnit B.det) (t : ℕ)
    (U : Fin t → Rqc.UG (k + 2)) :
    Z B t U ^ 2 = ∑ i : Fin 2, ![((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)),
        ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))] i
      * Rqc.Spectral.psi (![Rqc.partLabel (k + 2) [2], Rqc.partLabel (k + 2) [1, 1]] i)
          (X B t U) := by
  have hX := X_posDef B hB t U
  have h := Rqc.Spectral.trace_sq_eq_psi hX
  rw [Z, Rqc.specSum_id hX.1, Moments_cast2, div_pow, h]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- **`E Z²`** (`cor:moments`(iii)): `E Z² = (d+1)/(2d) ζ_{(2)}^t + (d−1)/(2d) ζ_{(1,1)}^t`. -/
theorem EZsq (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, Z B t U ^ 2 ∂P t
      = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) * zeta2 B ^ t
        + ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) * zeta11 B ^ t := by
  simp_rw [Z_sq_eq B hB t]
  rw [E_sum_psi B hB t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **`Var Z`** (`cor:moments`(iii)), with `tr A = d`:
`E (Z − 1)² = (d+1)/(2d) ζ_{(2)}^t + (d−1)/(2d) ζ_{(1,1)}^t − 1`. -/
theorem varZ (hB : IsUnit B.det)
    (htr : (Bᴴ * B).trace.re = (k + 2 : ℕ)) (t : ℕ) :
    ∫ U, (Z B t U - 1) ^ 2 ∂P t
      = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) * zeta2 B ^ t
        + ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) * zeta11 B ^ t - 1 := by
  have e : (fun U => (Z B t U - 1) ^ 2) = fun U => (Z B t U ^ 2 - 2 * Z B t U) + 1 :=
    funext fun U => by ring
  have i1 : Integrable (fun U => Z B t U ^ 2 - 2 * Z B t U) (P t) :=
    (integrable_Z_sq B hB t).sub ((integrable_Z B hB t).const_mul 2)
  rw [e, integral_add i1 (integrable_const _),
    integral_sub (integrable_Z_sq B hB t) ((integrable_Z B hB t).const_mul 2),
    integral_const_mul, EZ B (by omega) hB htr, EZsq B hB t]
  simp
  ring

/-- `ζ_{(2)} = ((tr A)² + tr A²)/(d(d+1))` (`cor:moments`(iii)) -/
theorem zeta2_eq (hB : IsUnit B.det) :
    zeta2 B = ((Bᴴ * B).trace.re ^ 2 + ((Bᴴ * B) ^ 2).trace.re)
      / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have hA := posDef_conjTranspose_mul_self_of_isUnit hB
  have h1 := Rqc.Spectral.trace_sq_eq_psi hA
  have h2 := Rqc.Spectral.specSum_sq_eq_psi hA
  rw [Rqc.specSum_pow hA.1] at h2
  rw [h1, h2]
  have : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

/-- `ζ_{(1,1)} = ((tr A)² − tr A²)/(d(d−1))` (`cor:moments`(iii)) -/
theorem zeta11_eq (hB : IsUnit B.det) :
    zeta11 B = ((Bᴴ * B).trace.re ^ 2 - ((Bᴴ * B) ^ 2).trace.re)
      / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  have hA := posDef_conjTranspose_mul_self_of_isUnit hB
  have h1 := Rqc.Spectral.trace_sq_eq_psi hA
  have h2 := Rqc.Spectral.specSum_sq_eq_psi hA
  rw [Rqc.specSum_pow hA.1] at h2
  rw [h1, h2]
  have : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

end Deg2

/-! ## Degree four (`d = k + 4`): `E m̂₂²` -/

section Deg4

variable {k : ℕ} (B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℂ)

/-- `ζ_μ = ψ_{δ+μ}(A)` -/
abbrev zetaμ (μ : List ℕ) : ℝ := Rqc.Spectral.psi (Rqc.partLabel (k + 4) μ) (Bᴴ * B)

theorem m2_sq_eq (hB : IsUnit B.det) (t : ℕ)
    (U : Fin t → Rqc.UG (k + 4)) :
    m2 B t U ^ 2 = ∑ i : Fin 5,
      ![1 / ((k : ℝ) + 4) ^ 2 * Rqc.CharFormula.n4 k, -(1 / ((k : ℝ) + 4) ^ 2 * Rqc.CharFormula.n31 k),
        1 / ((k : ℝ) + 4) ^ 2 * (2 * Rqc.CharFormula.n22 k), -(1 / ((k : ℝ) + 4) ^ 2 * Rqc.CharFormula.n211 k),
        1 / ((k : ℝ) + 4) ^ 2 * Rqc.CharFormula.n1111 k] i
      * Rqc.Spectral.psi (![Rqc.partLabel (k + 4) [4], Rqc.partLabel (k + 4) [3, 1],
          Rqc.partLabel (k + 4) [2, 2], Rqc.partLabel (k + 4) [2, 1, 1],
          Rqc.partLabel (k + 4) [1, 1, 1, 1]] i) (X B t U) := by
  have hX := X_posDef B hB t U
  have hc : ((k + 4 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
  rw [m2, div_pow, Rqc.Spectral.specSum_sq_sq_eq_psi hX, hc]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  have : (k : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- **`E m̂₂²`** (`cor:moments`(v)): `d² E m̂₂² = Σ_{μ⊢4} χ_μ n_μ ζ_μ^t`. -/
theorem Em2sq_exact (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, m2 B t U ^ 2 ∂P t
      = (1 / ((k : ℝ) + 4) ^ 2)
          * (Rqc.CharFormula.n4 k * zetaμ B [4] ^ t - Rqc.CharFormula.n31 k * zetaμ B [3, 1] ^ t
              + 2 * Rqc.CharFormula.n22 k * zetaμ B [2, 2] ^ t - Rqc.CharFormula.n211 k * zetaμ B [2, 1, 1] ^ t
              + Rqc.CharFormula.n1111 k * zetaμ B [1, 1, 1, 1] ^ t) := by
  simp_rw [m2_sq_eq B hB t]
  rw [E_sum_psi B hB t]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  ring

end Deg4

/-! ## Differentiation in the label -/

/-- pivot form of the shifted staircase: `ψ_{δ+neₘ}(X) = E_V πₘ(V X V†)ⁿ`
(`Rqc.Spectral.prod_rpow_shift_sub_erase` for `α = δ`) -/
theorem Moments_psi_shift (m : Fin d) (n : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Rqc.Spectral.psi (shift (staircase d) n m) X
      = ∫ V, pivots (Rqc.cj V X) m ^ n ∂Rqc.haarU := by
  simp [Rqc.Spectral.psi_def, Rqc.Spectral.prod_rpow_shift_sub_erase]

/-- **Label derivative**: for `X ≻ 0`, `n ↦ ψ_{δ+neₘ}(X) = E_V πₘ(V X V†)ⁿ` has derivative
`E_V πₘ log πₘ` at `n = 1` (`Rqc.hasDerivAt_integral_mul_rpow`; `πₘ` is continuous and positive on `U(d)`). -/
theorem hasDerivAt_psi_shift {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (m : Fin d) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase d) n m) X)
      (∫ V, pivots (Rqc.cj V X) m * Real.log (pivots (Rqc.cj V X) m)
        ∂Rqc.haarU) 1 := by
  have h := Rqc.hasDerivAt_integral_mul_rpow (μ := Rqc.haarU) (F := fun _ => (1 : ℝ))
    continuous_const (Rqc.Spectral.continuous_pivot_cj hX m)
    (fun V => pivots_pos (Rqc.cj_posDef hX V) m) 1
  simpa only [one_mul, Real.rpow_one, ← Moments_psi_shift] using h

/-- **`g₁`**: `∂_n ψ_{δ+ne₁}(X)|_{n=1} = E_V (V X V†)₁₁ log (V X V†)₁₁`. -/
theorem hasDerivAt_psi_first (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase d) n ⟨0, hd⟩) X)
      (∫ V, (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re * Real.log (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re
        ∂Rqc.haarU) 1 := by
  have h := hasDerivAt_psi_shift hX ⟨0, hd⟩
  simp_rw [Rqc.pivots_zero_of_pos hd] at h
  exact h

/-! ## Differentiation under `E` -/

/-- the trace of `X_t` is bounded: `|tr X_t| ≤ d · winHi` -/
theorem abs_specSum_id_X_le (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    |Rqc.specSum id (X B t U)| ≤ d * winHi B t :=
  Rqc.abs_specSum_id_le (winLo_pos B t).le (X_mem_specIn B hB t U)

/-- **`∂_n E[F · tr X_tⁿ] = E[F · tr (X_tⁿ log X_t)]`** for a bounded measurable weight `F` of the path, at every
`n₀` (`Rqc.hasDerivAt_integral_mul_specSum_rpow`; the spectrum of `X_t` lies surely in `[winLo, winHi]`,
`winLo > 0`). -/
theorem hasDerivAt_E_mul_trace_rpow (hB : IsUnit B.det) (t : ℕ) {F : (Fin t → Rqc.UG d) → ℝ} {C : ℝ}
    (hF : AEStronglyMeasurable F (P t)) (hFC : ∀ᵐ U ∂P t, |F U| ≤ C) (n₀ : ℝ) :
    HasDerivAt (fun n : ℝ => ∫ U, F U * Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t)
      (∫ U, F U * Rqc.specSum (fun x => x ^ n₀ * Real.log x) (X B t U) ∂P t) n₀ :=
  Rqc.hasDerivAt_integral_mul_specSum_rpow (μ := P t) (winLo_pos B t) (continuous_X B t)
    (X_mem_specIn B hB t) hF hFC n₀

/-- **`∂_n E[(tr X_t)^j · tr X_tⁿ]|_{n=1} = E[(tr X_t)^j · tr X_t log X_t]`**: the weights `1, tr, tr²`
(`j = 0, 1, 2`) of `hasDerivAt_E_trace_rpow`, `Covariance.hasDerivAt_E_master1`,
`Coefficient.hasDerivAt_E_master2`; the weight is bounded by `(d · winHi)^j` (`abs_specSum_id_X_le`). -/
theorem hasDerivAt_E_trace_pow_mul_trace_rpow (hB : IsUnit B.det) (t j : ℕ) :
    HasDerivAt
      (fun n : ℝ => ∫ U, Rqc.specSum id (X B t U) ^ j
          * Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t)
      (∫ U, Rqc.specSum id (X B t U) ^ j
          * Rqc.specSum (fun x => x * Real.log x) (X B t U) ∂P t) 1 := by
  have h := hasDerivAt_E_mul_trace_rpow B hB t (F := fun U => Rqc.specSum id (X B t U) ^ j)
    (C := (d * winHi B t) ^ j) ((continuous_specSum_X B hB t continuousOn_id).pow j).aestronglyMeasurable
    (Eventually.of_forall fun U => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_specSum_id_X_le B hB t U) j) 1
  simpa only [Real.rpow_one] using h

/-- **`∂_n E tr X_tⁿ |_{n=1} = E tr X_t log X_t`** (the weight `1`, i.e. `j = 0`). -/
theorem hasDerivAt_E_trace_rpow (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt (fun n : ℝ => ∫ U, Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t)
      (∫ U, Rqc.specSum (fun x => x * Real.log x) (X B t U) ∂P t) 1 := by
  simpa only [pow_zero, one_mul] using hasDerivAt_E_trace_pow_mul_trace_rpow B hB t 0

/-! ## `cor:ED`: `E D̂` exactly (`d = k + 1`) -/

section ED

variable {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem Moments_cm_succ_one (i : Fin k) : Rqc.Spherical.cm (k + 1) i.succ 1 = 0 := by
  rw [Spherical.cm_succ]; ring

theorem Moments_cm_zero_one : Rqc.Spherical.cm (k + 1) 0 1 = (k : ℝ) + 1 := by
  rw [Spherical.cm_zero_eq]; exact Spherical.cOne_one k

/-- **Corollary ED** (`cor:ED`), `d = k + 1`, `tr A = d`, `g₁ = ∂_n ψ_{δ+ne₁}(A)|_{n=1}`:
`E D̂ = H_d − 1 + t g₁ − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) ζ_{j+1}^t`, `ζ_{j+1} = ψ_{δ+e_{j+1}}(A)`
(here `j = i + 1`, `i : Fin k`, and `ζ_{j+1}` is the label `shift δ 1 i.succ`, 0-indexed). -/
theorem E_Dhat (hB : IsUnit B.det)
    (htr : (Bᴴ * B).trace.re = (k + 1 : ℕ)) (t : ℕ) {g₁ : ℝ}
    (hg : HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Bᴴ * B)) g₁ 1) :
    ∫ U, Dhat B t U ∂P t
      = EulerMaclaurin.H (k + 1) - 1 + t * g₁
        - 1 / ((k : ℝ) + 1) * ∑ i : Fin k, (((k : ℝ) - i) / ((i : ℝ) + 1))
            * Rqc.Spectral.psi (shift (staircase (k + 1)) 1 i.succ) (Bᴴ * B) ^ t := by
  have hA := posDef_conjTranspose_mul_self_of_isUnit hB
  set ψ : Fin (k + 1) → ℝ → ℝ := fun m n => Rqc.Spectral.psi (shift (staircase (k + 1)) n m) (Bᴴ * B)
    with hψ
  -- the derivative of the right side of `E_trace_rpow`
  have hψd : ∀ m, HasDerivAt (ψ m) _ 1 := fun m => hasDerivAt_psi_shift hA m
  have hψ0 : ψ 0 1 = 1 := by
    have e : shift (staircase (k + 1)) 1 (0 : Fin (k + 1)) = Rqc.emLabel (k + 1) 1 1 := by
      rw [Rqc.emLabel_eq_shift (k + 1) 1 1 le_rfl (by omega)]; rfl
    simp only [hψ, e]
    rw [Rqc.Spectral.psi_emLabel_one (by omega), htr, div_self (by positivity)]
  have hc0 : HasDerivAt (Rqc.Spherical.cm (k + 1) 0)
      (((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) 1 := by
    have : Rqc.Spherical.cm (k + 1) 0 = Spherical.cOne k := funext Spherical.cm_zero_eq
    rw [this]; exact Spherical.cOne_hasDerivAt k
  have hterm0 : HasDerivAt (fun n => Rqc.Spherical.cm (k + 1) 0 n * ψ 0 n ^ t)
      ((((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) * ψ 0 1 ^ t
        + Rqc.Spherical.cm (k + 1) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * g₁)) 1 :=
    hc0.mul (hg.pow t)
  have htermS : ∀ i : Fin k, HasDerivAt (fun n => Rqc.Spherical.cm (k + 1) i.succ n * ψ i.succ n ^ t)
      (-(Spherical.Rfac k i 1) * ψ i.succ 1 ^ t
        + Rqc.Spherical.cm (k + 1) i.succ 1 * ((t : ℝ) * ψ i.succ 1 ^ (t - 1)
          * deriv (ψ i.succ) 1)) 1 :=
    fun i => (Spherical.cm_succ_hasDerivAt i).mul ((hψd i.succ).differentiableAt.hasDerivAt.pow t)
  have hRHS : HasDerivAt (fun n => ∑ m, Rqc.Spherical.cm (k + 1) m n * ψ m n ^ t)
      (((((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) * ψ 0 1 ^ t
        + Rqc.Spherical.cm (k + 1) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * g₁))
        + ∑ i : Fin k, (-(Spherical.Rfac k i 1) * ψ i.succ 1 ^ t
          + Rqc.Spherical.cm (k + 1) i.succ 1 * ((t : ℝ) * ψ i.succ 1 ^ (t - 1)
            * deriv (ψ i.succ) 1))) 1 := by
    have e : (fun n => ∑ m, Rqc.Spherical.cm (k + 1) m n * ψ m n ^ t)
        = fun n => Rqc.Spherical.cm (k + 1) 0 n * ψ 0 n ^ t
          + ∑ i : Fin k, Rqc.Spherical.cm (k + 1) i.succ n * ψ i.succ n ^ t :=
      funext fun n => Fin.sum_univ_succ _
    rw [e]
    exact hterm0.add (HasDerivAt.fun_sum fun i _ => htermS i)
  -- the left side
  have hLHS := hasDerivAt_E_trace_rpow B hB t
  have hfun : (fun n : ℝ => ∫ U, Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t)
      = fun n => ∑ m, Rqc.Spherical.cm (k + 1) m n * ψ m n ^ t :=
    funext fun n => E_trace_rpow B hB t n
  rw [hfun] at hLHS
  have hE := hLHS.unique hRHS
  -- assemble
  have hD : ∫ U, Dhat B t U ∂P t
      = (∫ U, Rqc.specSum (fun x => x * Real.log x) (X B t U) ∂P t) / ((k : ℝ) + 1) := by
    unfold Dhat
    rw [integral_div]
    push_cast; ring_nf
  rw [hD, hE, hψ0, Moments_cm_zero_one]
  simp only [Moments_cm_succ_one, zero_mul, add_zero, one_pow, mul_one, Spherical.Rfac_one',
    EulerMaclaurin.sum_inv_add_two]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [hψ, neg_mul, Finset.sum_neg_distrib]
  field_simp
  ring

end ED

/-! ## `lem:det`: the log-determinant is deterministic -/

/-- **`Σᵢ log λᵢ(X_t) = t log det A`** surely. -/
theorem log_det_X (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Rqc.specSum Real.log (X B t U) = t * Real.log (Bᴴ * B).det.re := by
  rw [Rqc.specSum_log (X_posDef B hB t U), det_X]
  obtain ⟨-, him⟩ := Complex.pos_iff.1 (posDef_conjTranspose_mul_self_of_isUnit hB).det_pos
  have e : (Bᴴ * B).det = (((Bᴴ * B).det.re : ℝ) : ℂ) := Complex.ext (by rw [Complex.ofReal_re])
    (by rw [Complex.ofReal_im]; exact him.symm)
  rw [e, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re, Real.log_pow]

end Walk
