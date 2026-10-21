import RqcLean.Haar.Twirl2
import RqcLean.Analysis.Moments
import Noisy.TheoremA.Statement
import RqcLean.Matrix.Basic
import RqcLean.Matrix.TracePower

/-!
# Noisy/TheoremA/Normalise: Lemma 5, Step 3 of `moment_theorem.tex` (the normalisation `(1+ξ)^{-n}`)

Convention (that of `Twirl2`, `V = U†PU`): `ρ` a density matrix (`tr ρ = 1`), `σ_U = U†ρU`, `C` with `tr C = 0`
(Hermitian where stated), and
`ξ(U) = re tr(C σ_U)` (`xi`), `L_mon(U) = 2n d^{n-1} re tr(A σ_U^n)` (`lmon`),
`m̃_k = NoisyA.mt k ρ = d^{k-1} tr ρ^k`.

* **Real analysis** (`Normalise`): `R2 n ξ = (1+ξ)^{-n} − (1 − nξ)`; exact identity
  `R2 n ξ = ξ² Q_n(ξ)`, `Q_n = ∑_{k=1}^n ∑_{j=1}^k (1+ξ)^{-j}` (`R2_eq`, no calculus), hence for `|ξ| ≤ 1/2`:
  `0 ≤ R2 n ξ ≤ C_n ξ²`, `C_n = CR n = n² 2ⁿ` (`R2_nonneg`, `R2_le`; `n² 2ⁿ ≤ n(n+1)2^{n+2}`).
* **Moments**: `mt_eq_lc` (`m̃_k(ρ) = Rqc.LogConvex.momentMean (dλ) k`, `λ` = eigenvalues of `ρ ⪰ 0`), `mt_succ_le_d`
  (`m̃_{k+1} ≤ d m̃_k`, via `Rqc.LogConvex.momentMean_succ_le`), `mt_le_succ`, `mt_nonneg'`, `one_le_mt'`, `mt_two_le` (`m̃_2 ≤ d`).
* **Haar identities** (`Rqc.integral_trace_conj`, `Rqc.integral_trace_mul_trace`):
  - `integral_xi`: `E ξ = 0` (`tr C = 0`);
  - `integral_xi_sq`, `integral_xi_sq_mt`: `E ξ² = tr C² (d tr ρ² − 1)/(d(d²−1)) = tr C² (m̃_2 − 1)/(d(d²−1))`;
  - `integral_xi_mul_trace`: `E[ξ re tr(Aσⁿ)] = (d tr ρ^{n+1} − tr ρⁿ) re tr(CA)/(d(d²−1))`;
  - `integral_xi_lmon` (3c): `E[ξ L_mon] = 2n re tr(CA) (m̃_{n+1} − m̃_n)/(d(d²−1))`.
* **Bounds**: `integral_xi_sq_le`: `E ξ² ≤ tr C²/(d²−1)`; `abs_integral_xi_lmon_le` (3c):
  `|E[ξ L_mon]| ≤ 2n |tr CA| m̃_n/(d²−1)`; `integral_R2_mul_bounds` (3a): for `0 ≤ T ≤ K m̃_n`,
  `0 ≤ E[R₂(ξ) T] ≤ K C_n m̃_n tr C²/(d²−1)`; `abs_integral_xi_sub_le` (3b): `|T − m − L_mon| ≤ B`,
  `|ξ| ≤ δ` ⇒ `|E[ξ(T−m)] − E[ξ L_mon]| ≤ δB`.
* **Assembly**: `integral_decomp`: `E[T(1+ξ)^{-n}] = E T − n E[ξ(T−m)] + E[R₂(ξ)T]` (uses `E ξ = 0`);
  **`step3_bound`**: under `0 ≤ T ≤ K m̃_n`, `T` a.e.-strongly measurable, `|ξ| ≤ δ ≤ 1/2`, `|T − m̃_n − L_mon| ≤ B`:
  `|E[T(1+ξ)^{-n}] − E T| ≤ n(2n|tr CA| m̃_n/(d²−1) + δB) + K C_n m̃_n tr C²/(d²−1)`.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace NoisyA

/-! ## Real analysis: `(1+ξ)^{-n} = 1 − nξ + R₂` -/

namespace Normalise

variable {ξ : ℝ}

/-- `S_m(ξ) = ∑_{j=1}^m (1+ξ)^{-j}` -/
def geoInv (ξ : ℝ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, ((1 + ξ)⁻¹) ^ (j + 1)

/-- `Q_n(ξ) = ∑_{k=1}^n S_k(ξ)` -/
def Qn (n : ℕ) (ξ : ℝ) : ℝ := ∑ k ∈ Finset.range n, geoInv ξ (k + 1)

/-- the remainder: `(1+ξ)^{-n} = 1 − nξ + R₂(ξ)` -/
def R2 (n : ℕ) (ξ : ℝ) : ℝ := ((1 + ξ) ^ n)⁻¹ - (1 - n * ξ)

theorem inv_one_add_sub (hξ : 1 + ξ ≠ 0) : 1 - (1 + ξ)⁻¹ = ξ * (1 + ξ)⁻¹ := by
  field_simp
  ring

theorem one_sub_inv_pow (hξ : 1 + ξ ≠ 0) (m : ℕ) :
    1 - ((1 + ξ) ^ m)⁻¹ = ξ * geoInv ξ m := by
  induction m with
  | zero => simp [geoInv]
  | succ m ih =>
    have h1 := inv_one_add_sub hξ
    have h2 : ((1 + ξ) ^ (m + 1))⁻¹ = ((1 + ξ) ^ m)⁻¹ * (1 + ξ)⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : geoInv ξ (m + 1) = geoInv ξ m + ((1 + ξ)⁻¹) ^ (m + 1) := by
      simp [geoInv, Finset.sum_range_succ]
    have h4 : ((1 + ξ) ^ m)⁻¹ = ((1 + ξ)⁻¹) ^ m := (inv_pow _ _).symm
    calc 1 - ((1 + ξ) ^ (m + 1))⁻¹
        = (1 - ((1 + ξ) ^ m)⁻¹) + ((1 + ξ) ^ m)⁻¹ * (1 - (1 + ξ)⁻¹) := by rw [h2]; ring
      _ = ξ * geoInv ξ (m + 1) := by
        rw [ih, h1, h3, h4]; ring

/-- the exact identity `(1+ξ)^{-n} = 1 − nξ + ξ² Q_n(ξ)` -/
theorem R2_eq (hξ : 1 + ξ ≠ 0) (n : ℕ) : R2 n ξ = ξ ^ 2 * Qn n ξ := by
  induction n with
  | zero => simp [R2, Qn]
  | succ n ih =>
    have h1 := inv_one_add_sub hξ
    have h2 : ((1 + ξ) ^ (n + 1))⁻¹ = ((1 + ξ) ^ n)⁻¹ - ξ * ((1 + ξ) ^ (n + 1))⁻¹ := by
      rw [pow_succ, mul_inv]
      have : (1 + ξ)⁻¹ = 1 - ξ * (1 + ξ)⁻¹ := by linarith
      calc ((1 + ξ) ^ n)⁻¹ * (1 + ξ)⁻¹ = ((1 + ξ) ^ n)⁻¹ * (1 - ξ * (1 + ξ)⁻¹) := by rw [← this]
        _ = _ := by ring
    have h3 := one_sub_inv_pow hξ (n + 1)
    have h4 : Qn (n + 1) ξ = Qn n ξ + geoInv ξ (n + 1) := by
      simp [Qn, Finset.sum_range_succ]
    unfold R2 at ih ⊢
    rw [h4]
    push_cast
    have h5 : ((1 + ξ) ^ (n + 1))⁻¹ = 1 - ξ * geoInv ξ (n + 1) := by linarith
    linear_combination h2 + ih - ξ * h5

theorem geoInv_nonneg (hξ : 0 < 1 + ξ) (m : ℕ) : 0 ≤ geoInv ξ m :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 hξ.le) _

theorem Qn_nonneg (hξ : 0 < 1 + ξ) (n : ℕ) : 0 ≤ Qn n ξ :=
  Finset.sum_nonneg fun _ _ => geoInv_nonneg hξ _

/-- `R₂ ≥ 0` for `ξ > −1` (convexity of `y ↦ y^{-n}`) -/
theorem R2_nonneg (hξ : 0 < 1 + ξ) (n : ℕ) : 0 ≤ R2 n ξ := by
  rw [R2_eq hξ.ne', ]
  exact mul_nonneg (sq_nonneg _) (Qn_nonneg hξ n)

theorem geoInv_le (hξ : |ξ| ≤ 1 / 2) (m : ℕ) : geoInv ξ m ≤ m * 2 ^ m := by
  have hpos : 0 < 1 + ξ := by linarith [(abs_le.1 hξ).1]
  have hw : (1 + ξ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith [(abs_le.1 hξ).1]
  calc geoInv ξ m ≤ ∑ j ∈ Finset.range m, ((2 : ℝ) ^ m) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j + 1 ≤ m := Finset.mem_range.1 hj
        calc ((1 + ξ)⁻¹) ^ (j + 1) ≤ 2 ^ (j + 1) := pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hw _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj'
    _ = m * 2 ^ m := by simp

/-- the constant `C_n = n² 2ⁿ` -/
def CR (n : ℕ) : ℝ := (n : ℝ) ^ 2 * 2 ^ n

/-- `R₂ ≤ C_n ξ²` for `|ξ| ≤ 1/2`, `C_n = n² 2ⁿ` (so also `≤ n(n+1)2^{n+2} ξ²`) -/
theorem R2_le (hξ : |ξ| ≤ 1 / 2) (n : ℕ) : R2 n ξ ≤ CR n * ξ ^ 2 := by
  have hpos : 0 < 1 + ξ := by linarith [(abs_le.1 hξ).1]
  rw [R2_eq hpos.ne', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold Qn CR
  calc ∑ k ∈ Finset.range n, geoInv ξ (k + 1) ≤ ∑ k ∈ Finset.range n, ((n : ℝ) * 2 ^ n) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
        calc geoInv ξ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1) := geoInv_le hξ _
          _ ≤ (n : ℝ) * 2 ^ n := by
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk'
            have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk'
            exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 * 2 ^ n := by simp; ring

end Normalise

/-- `mt` is invariant under nonzero real rescaling -/
theorem mt_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (k : ℕ) (Y : Mat d) : mt k (c • Y) = mt k Y := by
  unfold mt
  rw [smul_pow, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul,
    smul_eq_mul, mul_pow, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero k hc)]

open Normalise (R2 CR)

/-! ## The functions `ξ(U)`, `L_mon(U)` -/

variable {d : ℕ}

/-- `ξ(U) = re tr(C · U†ρU)` -/
def xi (ρ C : Mat d) (U : UG d) : ℝ :=
  (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace.re

/-- `L_mon(U) = 2n d^{n-1} re tr(A σ_U^n)`, `σ_U = U†ρU` -/
def lmon (n : ℕ) (ρ A : Mat d) (U : UG d) : ℝ :=
  2 * n * (d : ℝ) ^ (n - 1) *
    (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)) ^ n).trace.re

/-- `(U†ρU)^n = U†ρⁿU` -/
theorem conjV_pow (U : UG d) (ρ : Mat d) (n : ℕ) :
    (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)) ^ n
      = star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Unitary.coe_mul_star_self U
    rw [pow_succ, ih, pow_succ]
    calc star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ)
          * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))
        = star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n
            * ((U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ))
            * ρ * (U : Matrix (Fin d) (Fin d) ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix (Fin d) (Fin d) ℂ) * (ρ ^ n * ρ) * (U : Matrix (Fin d) (Fin d) ℂ) := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem herm_conjV {ρ : Mat d} (hρ : ρ.IsHermitian) (U : UG d) :
    (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix (Fin d) (Fin d) ℂ) hρ

theorem continuous_xi (ρ C : Mat d) : Continuous (xi ρ C) :=
  Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V ρ)))

theorem continuous_lmon (n : ℕ) (ρ A : Mat d) : Continuous (lmon n ρ A) := by
  have : lmon n ρ A = fun U : UG d => 2 * n * (d : ℝ) ^ (n - 1) *
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ))).trace.re := by
    funext U; simp only [lmon, conjV_pow]
  rw [this]
  exact continuous_const.mul
    (Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V _))))

theorem integral_re_complex {f : UG d → ℂ} (hf : Continuous f) :
    ∫ U, (f U).re ∂haarU = (∫ U, f U ∂haarU).re := by
  simpa using integral_re (integrable_haarU_of_continuous f hf)


/-! ## Haar identities for `ξ` -/

section Haar

variable {ρ C A : Mat d}

theorem trace_xi (hρ : ρ.IsHermitian) (hC : C.IsHermitian) (U : UG d) :
    (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ((xi ρ C U : ℝ) : ℂ) :=
  Rqc.trace_mul_eq_ofReal hC (herm_conjV hρ U)

/-- `E ξ = tr C · tr ρ / d` (real part), in particular `E ξ = 0` for `tr C = 0` -/
theorem integral_xi (hd : 0 < d) (hCt : C.trace = 0) : ∫ U, xi ρ C U ∂haarU = 0 := by
  have h := integral_trace_conj C ρ hd
  have hc : Continuous fun U : UG d =>
      (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V ρ))
  have h2 := integral_re_complex hc
  rw [h, hCt] at h2
  simpa [xi] using h2

/-- **`E ξ²`**: `E tr(Cσ)² = tr C² (d tr ρ² − 1)/(d(d²−1))` for `tr C = 0`, `tr ρ = 1`. -/
theorem integral_xi_sq (hd : 2 ≤ d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hC : C.IsHermitian)
    (hCt : C.trace = 0) :
    ∫ U, xi ρ C U ^ 2 ∂haarU
      = (C * C).trace.re * ((d : ℝ) * (ρ * ρ).trace.re - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have h := integral_trace_mul_trace C C ρ ρ hd
  have hc : Continuous fun U : UG d =>
      (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V ρ))).mul
      (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V ρ)))
  have h2 := integral_re_complex hc
  rw [h] at h2
  have hpt : ∀ U : UG d, xi ρ C U ^ 2 =
      ((C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace).re := by
    intro U
    rw [trace_xi hρ hC U, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  simp_rw [hpt]
  rw [h2]
  obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, (ρ * ρ).trace = (r2 : ℂ) := ⟨_, Rqc.trace_mul_eq_ofReal hρ hρ⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, (C * C).trace = (c2 : ℂ) := ⟨_, Rqc.trace_mul_eq_ofReal hC hC⟩
  have hr2' : (ρ * ρ).trace.re = r2 := by rw [hr2]; simp
  have hc2' : (C * C).trace.re = c2 := by rw [hc2]; simp
  rw [hr2', hc2', hCt, htr, hr2, hc2]
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  rw [← Complex.ofReal_re (c2 * ((d : ℝ) * r2 - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))]
  congr 1
  push_cast
  ring

/-- `E[ξ · re tr(Aσⁿ)] = (d tr ρ^{n+1} − tr ρⁿ) re tr(CA) / (d(d²−1))` (`tr C = 0`, `tr ρ = 1`) -/
theorem integral_xi_mul_trace (hd : 2 ≤ d) (n : ℕ) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hC : C.IsHermitian) (hCt : C.trace = 0) (hA : A.IsHermitian) :
    ∫ U, xi ρ C U * (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)) ^ n).trace.re
        ∂haarU
      = ((d : ℝ) * (ρ ^ (n + 1)).trace.re - (ρ ^ n).trace.re) * (C * A).trace.re
        / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have h := integral_trace_mul_trace C A ρ (ρ ^ n) hd
  have hc : Continuous fun U : UG d =>
      (C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V ρ))).mul
      (Continuous.matrix_trace (continuous_const.matrix_mul (continuous_V _)))
  have h2 := integral_re_complex hc
  rw [h] at h2
  have hpt : ∀ U : UG d,
      xi ρ C U * (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)) ^ n).trace.re
      = ((C * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ))).trace).re := by
    intro U
    have hA' : (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ((A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ ^ n * (U : Matrix (Fin d) (Fin d) ℂ))).trace.re : ℂ) := by
      refine Rqc.trace_mul_eq_ofReal hA ?_
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix (Fin d) (Fin d) ℂ) (hρ.pow n)
    rw [trace_xi hρ hC U, hA', ← Complex.ofReal_mul, Complex.ofReal_re, conjV_pow]
  simp_rw [hpt]
  rw [h2]
  have e1 : ρ * ρ ^ n = ρ ^ (n + 1) := (pow_succ' ρ n).symm
  rw [e1]
  obtain ⟨r1, hr1⟩ : ∃ r : ℝ, (ρ ^ (n + 1)).trace = (r : ℂ) := by
    have := Rqc.trace_mul_eq_ofReal hρ (hρ.pow n)
    rw [e1] at this
    exact ⟨_, this⟩
  obtain ⟨r0, hr0⟩ : ∃ r : ℝ, (ρ ^ n).trace = (r : ℂ) := by
    have := Rqc.trace_mul_eq_ofReal (hρ.pow n) (Matrix.isHermitian_one)
    rw [Matrix.mul_one] at this
    exact ⟨_, this⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, (C * A).trace = (c : ℂ) := ⟨_, Rqc.trace_mul_eq_ofReal hC hA⟩
  have hr1' : (ρ ^ (n + 1)).trace.re = r1 := by rw [hr1]; simp
  have hr0' : (ρ ^ n).trace.re = r0 := by rw [hr0]; simp
  have hc1' : (C * A).trace.re = c1 := by rw [hc1]; simp
  rw [hr1', hr0', hc1', hCt, htr, hr1, hr0, hc1]
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  rw [← Complex.ofReal_re (((d : ℝ) * r1 - r0) * c1 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))]
  congr 1
  push_cast
  ring

/-! ## Moments `m̃_k(ρ)` and Lemma 3 -/

theorem eig_sum (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) : ∑ i, hρ.eigenvalues i = 1 := by
  have h := trace_pow_eq_sum hρ 1
  rw [pow_one, htr] at h
  simpa using h.symm

theorem mt_eq_lc (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    mt k ρ = Rqc.LogConvex.momentMean (fun i => (d : ℝ) * hρ.eigenvalues i) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h1 : ρ.trace.re = 1 := by rw [htr]; simp
  unfold mt Rqc.LogConvex.momentMean
  rw [trace_pow_eq_sum hρ, h1]
  simp only [mul_pow, ← Finset.mul_sum, one_pow, div_one, Nat.add_sub_cancel]
  field_simp
  ring

theorem mt_one_eq (htr : ρ.trace = 1) : mt 1 ρ = 1 := by
  have h1 : ρ.trace.re = 1 := by rw [htr]; simp
  simp [mt, h1]

theorem lc_nonneg (hρ : ρ.PosSemidef) : ∀ i, 0 ≤ (d : ℝ) * hρ.1.eigenvalues i :=
  fun i => mul_nonneg (Nat.cast_nonneg d) (hρ.eigenvalues_nonneg i)

theorem lc_sum (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∑ i, (d : ℝ) * hρ.1.eigenvalues i = d := by
  rw [← Finset.mul_sum, eig_sum hρ.1 htr, mul_one]

theorem mt_nonneg' (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ mt k ρ := by
  rw [mt_eq_lc hρ.1 htr hd hk]
  exact Rqc.LogConvex.momentMean_nonneg (lc_nonneg hρ) k

/-- `m̃_k ≤ m̃_{k+1}` -/
theorem mt_le_succ (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    mt k ρ ≤ mt (k + 1) ρ := by
  rw [mt_eq_lc hρ.1 htr hd hk, mt_eq_lc hρ.1 htr hd (by omega : 1 ≤ k + 1)]
  exact Rqc.LogConvex.momentMean_mono hd (lc_nonneg hρ) (lc_sum hρ htr) k

/-- `m̃_{k+1} ≤ d · m̃_k` (Lemma 3(iii), `Rqc.LogConvex.momentMean_succ_le`) -/
theorem mt_succ_le_d (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    mt (k + 1) ρ ≤ d * mt k ρ := by
  rw [mt_eq_lc hρ.1 htr hd hk, mt_eq_lc hρ.1 htr hd (by omega : 1 ≤ k + 1)]
  exact Rqc.LogConvex.momentMean_succ_le hd (lc_nonneg hρ) (lc_sum hρ htr) k

theorem mt_two_le (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) : mt 2 ρ ≤ d := by
  have h := mt_succ_le_d hρ htr hd (le_refl 1)
  rwa [mt_one_eq htr, mul_one] at h

theorem one_le_mt' (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ mt k ρ := by
  rw [mt_eq_lc hρ.1 htr hd hk]
  exact Rqc.LogConvex.one_le_momentMean hd (lc_nonneg hρ) (lc_sum hρ htr) k


/-! ## The exact values in terms of `m̃_k`, and the bounds of Step 3 -/

theorem trace_sq_nonneg (hC : C.IsHermitian) : 0 ≤ (C * C).trace.re := by
  have h := Matrix.posSemidef_conjTranspose_mul_self C
  have h' : (C * C).PosSemidef := by simpa [hC.eq] using h
  exact (Complex.nonneg_iff.mp h'.trace_nonneg).1

theorem mt_two_eq (htr : ρ.trace = 1) : mt 2 ρ = d * (ρ * ρ).trace.re := by
  have h1 : ρ.trace.re = 1 := by rw [htr]; simp
  simp [mt, h1, pow_two]

/-- **`E ξ²`** in terms of `m̃_2`: `tr C² (m̃_2 − 1)/(d(d²−1))` -/
theorem integral_xi_sq_mt (hd : 2 ≤ d) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (hC : C.IsHermitian)
    (hCt : C.trace = 0) :
    ∫ U, xi ρ C U ^ 2 ∂haarU
      = (C * C).trace.re * (mt 2 ρ - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  rw [integral_xi_sq hd hρ htr hC hCt, mt_two_eq htr]

theorem den_pos (hd : 2 ≤ d) : 0 < (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- (3a): `E ξ² ≤ tr C²/(d²−1)` (`m̃_2 ≤ d`, `Rqc.LogConvex.momentMean_succ_le`) -/
theorem integral_xi_sq_le (hd : 2 ≤ d) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hC : C.IsHermitian)
    (hCt : C.trace = 0) :
    ∫ U, xi ρ C U ^ 2 ∂haarU ≤ (C * C).trace.re / ((d : ℝ) ^ 2 - 1) := by
  rw [integral_xi_sq_mt hd hρ.1 htr hC hCt]
  have h2 := mt_two_le hρ htr (by omega)
  have hc := trace_sq_nonneg hC
  have hden := den_pos hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [div_le_div_iff₀ hden hd2]
  nlinarith [mul_nonneg hc (sub_nonneg.2 h2)]

/-- (3c): `E[ξ L_mon] = 2n tr(CA) (m̃_{n+1} − m̃_n)/(d(d²−1))` -/
theorem integral_xi_lmon (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hC : C.IsHermitian) (hCt : C.trace = 0) (hA : A.IsHermitian) :
    ∫ U, xi ρ C U * lmon n ρ A U ∂haarU
      = 2 * n * (C * A).trace.re * (mt (n + 1) ρ - mt n ρ) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have h := integral_xi_mul_trace hd n hρ htr hC hCt hA
  have hpt : ∀ U : UG d, xi ρ C U * lmon n ρ A U
      = (2 * n * (d : ℝ) ^ (n - 1)) * (xi ρ C U *
        (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)) ^ n).trace.re) := by
    intro U; simp only [lmon]; ring
  simp_rw [hpt]
  rw [integral_const_mul, h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ρ.trace.re = 1 := by rw [htr]; simp
  have e1 : mt (m + 1 + 1) ρ = (d : ℝ) ^ (m + 1) * (ρ ^ (m + 1 + 1)).trace.re := by
    simp [mt, h1]
  have e2 : mt (m + 1) ρ = (d : ℝ) ^ m * (ρ ^ (m + 1)).trace.re := by
    simp [mt, h1]
  rw [e1, e2]
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- (3c) bound: `|E[ξ L_mon]| ≤ 2n|tr CA| m̃_n/(d²−1)` (`m̃_{n+1} − m̃_n ∈ [0, d m̃_n]`) -/
theorem abs_integral_xi_lmon_le (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hC : C.IsHermitian) (hCt : C.trace = 0) (hA : A.IsHermitian) :
    |∫ U, xi ρ C U * lmon n ρ A U ∂haarU|
      ≤ 2 * n * |(C * A).trace.re| * mt n ρ / ((d : ℝ) ^ 2 - 1) := by
  rw [integral_xi_lmon hd hn hρ.1 htr hC hCt hA]
  have hd' : 0 < d := by omega
  have hx0 : 0 ≤ mt (n + 1) ρ - mt n ρ := sub_nonneg.2 (mt_le_succ hρ htr hd' hn)
  have hm0 := mt_nonneg' hρ htr hd' hn
  have hx1 : mt (n + 1) ρ - mt n ρ ≤ d * mt n ρ := by
    linarith [mt_succ_le_d hρ htr hd' hn]
  have hden := den_pos hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd'
  have habs : |2 * (n : ℝ) * (C * A).trace.re * (mt (n + 1) ρ - mt n ρ) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))|
      = 2 * n * |(C * A).trace.re| * (mt (n + 1) ρ - mt n ρ) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
    rw [abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_of_nonneg hx0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
  rw [habs, div_le_div_iff₀ hden hd2]
  have : 0 ≤ 2 * (n : ℝ) * |(C * A).trace.re| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx1 this]


/-! ## Assembly of Step 3 -/

theorem integrable_of_abs_le {f : UG d → ℝ} (hf : AEStronglyMeasurable f haarU) {M : ℝ}
    (h : ∀ U, |f U| ≤ M) : Integrable f (haarU (d := d)) :=
  Integrable.of_bound hf M (ae_of_all _ fun U => by simpa [Real.norm_eq_abs] using h U)

/-- `|∫ f| ≤ M` if `|f| ≤ M` pathwise (Haar is a probability measure) -/
theorem abs_integral_le_of_abs_le {f : UG d → ℝ} {M : ℝ} (h : ∀ U, |f U| ≤ M) :
    |∫ U, f U ∂haarU| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := (haarU : Measure (UG d))) (f := f) (C := M)
    (ae_of_all _ fun U => by simpa [Real.norm_eq_abs] using h U)
  simpa [Real.norm_eq_abs] using this

theorem integrable_xi (ρ C : Mat d) : Integrable (xi ρ C) (haarU (d := d)) :=
  (continuous_xi ρ C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_xi_mul (ρ C : Mat d) {T : UG d → ℝ} (hTm : AEStronglyMeasurable T haarU) {M δ : ℝ}
    (hTM : ∀ U, |T U| ≤ M) (hξ : ∀ U, |xi ρ C U| ≤ δ) :
    Integrable (fun U => xi ρ C U * T U) (haarU (d := d)) :=
  integrable_of_abs_le ((continuous_xi ρ C).aestronglyMeasurable.mul hTm) (M := δ * M) fun U => by
    rw [abs_mul]
    exact mul_le_mul (hξ U) (hTM U) (abs_nonneg _) ((abs_nonneg _).trans (hξ U))

theorem hpos_of_xi {ρ C : Mat d} {δ : ℝ} (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2) (U : UG d) :
    0 < 1 + xi ρ C U := by
  linarith [(abs_le.1 (hξ U)).1]

theorem continuous_R2_xi {ρ C : Mat d} {δ : ℝ} (n : ℕ) (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2) :
    Continuous fun U : UG d => R2 n (xi ρ C U) := by
  have hxc := continuous_xi ρ C
  have hginv : Continuous fun U : UG d => ((1 + xi ρ C U) ^ n)⁻¹ :=
    (((continuous_const.add hxc).pow n)).inv₀ fun U => (pow_pos (hpos_of_xi hξ hδ U) n).ne'
  unfold Normalise.R2
  exact hginv.sub (continuous_const.sub (continuous_const.mul hxc))

theorem R2_xi_le {ρ C : Mat d} {δ : ℝ} (n : ℕ) (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2) (U : UG d) :
    R2 n (xi ρ C U) ≤ CR n * xi ρ C U ^ 2 := Normalise.R2_le ((hξ U).trans hδ) n

theorem integrable_R2_mul {ρ C : Mat d} {δ : ℝ} (n : ℕ) (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2)
    {T : UG d → ℝ} (hTm : AEStronglyMeasurable T haarU) {M : ℝ} (hTM : ∀ U, |T U| ≤ M) :
    Integrable (fun U => R2 n (xi ρ C U) * T U) (haarU (d := d)) := by
  have hR := continuous_R2_xi n hξ hδ
  refine integrable_of_abs_le (hR.aestronglyMeasurable.mul hTm) (M := (CR n * δ ^ 2) * M) fun U => ?_
  rw [abs_mul]
  have h0 := Normalise.R2_nonneg (hpos_of_xi hξ hδ U) n
  have h1 : R2 n (xi ρ C U) ≤ CR n * δ ^ 2 := by
    refine (R2_xi_le n hξ hδ U).trans ?_
    have : xi ρ C U ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ U) 2
    exact mul_le_mul_of_nonneg_left this (by unfold Normalise.CR; positivity)
  rw [abs_of_nonneg h0]
  exact mul_le_mul h1 (hTM U) (abs_nonneg _) (h0.trans h1)

/-- **Exact decomposition** (`E ξ = 0`): for bounded measurable `T` and `|ξ| ≤ δ ≤ 1/2`,
`E[T (1+ξ)^{-n}] = E T − n E[ξ (T − m)] + E[R₂(ξ) T]` for every constant `m`. -/
theorem integral_decomp (hd : 2 ≤ d) (n : ℕ) {ρ C : Mat d}
    (hCt : C.trace = 0) {T : UG d → ℝ} (hTm : AEStronglyMeasurable T haarU) {M : ℝ}
    (hTM : ∀ U, |T U| ≤ M) {δ : ℝ} (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2) (m : ℝ) :
    ∫ U, T U * ((1 + xi ρ C U) ^ n)⁻¹ ∂haarU
      = ∫ U, T U ∂haarU - n * ∫ U, xi ρ C U * (T U - m) ∂haarU
        + ∫ U, R2 n (xi ρ C U) * T U ∂haarU := by
  have hTi : Integrable T (haarU (d := d)) := integrable_of_abs_le hTm hTM
  have hxTi := integrable_xi_mul ρ C hTm hTM hξ
  have hxi := integrable_xi ρ C
  have hRTi := integrable_R2_mul n hξ hδ hTm hTM
  have hxm : ∫ U, xi ρ C U * (T U - m) ∂haarU = ∫ U, xi ρ C U * T U ∂haarU := by
    have : ∀ U : UG d, xi ρ C U * (T U - m) = xi ρ C U * T U - m * xi ρ C U := fun U => by ring
    simp_rw [this]
    rw [integral_sub hxTi (hxi.const_mul m), integral_const_mul, integral_xi (by omega) hCt]
    simp
  have hpt : ∀ U : UG d, T U * ((1 + xi ρ C U) ^ n)⁻¹
      = T U - n * (xi ρ C U * T U) + R2 n (xi ρ C U) * T U := fun U => by
    unfold Normalise.R2; ring
  simp_rw [hpt]
  have hA1 : Integrable (fun U : UG d => T U - n * (xi ρ C U * T U)) (haarU (d := d)) :=
    hTi.sub (hxTi.const_mul n)
  rw [integral_add hA1 hRTi, integral_sub hTi (hxTi.const_mul n), integral_const_mul, hxm]

/-- (3a): `0 ≤ E[R₂(ξ) T] ≤ K C_n m̃_n tr C²/(d²−1)` for `0 ≤ T ≤ K m̃_n`, `C_n = n² 2ⁿ`. -/
theorem integral_R2_mul_bounds (hd : 2 ≤ d) (n : ℕ) {ρ C : Mat d} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hC : C.IsHermitian) (hCt : C.trace = 0)
    {T : UG d → ℝ} (hTm : AEStronglyMeasurable T haarU) {K δ : ℝ}
    (hT0 : ∀ U, 0 ≤ T U) (hTK : ∀ U, T U ≤ K * mt n ρ)
    (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2) :
    0 ≤ ∫ U, R2 n (xi ρ C U) * T U ∂haarU ∧
    ∫ U, R2 n (xi ρ C U) * T U ∂haarU
      ≤ K * CR n * mt n ρ * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) := by
  have hpos := hpos_of_xi hξ hδ
  have hxc := continuous_xi ρ C
  have hTM : ∀ U, |T U| ≤ K * mt n ρ := fun U => by
    rw [abs_of_nonneg (hT0 U)]; exact hTK U
  have hKm : 0 ≤ K * mt n ρ := (hT0 1).trans (hTK 1)
  refine ⟨integral_nonneg fun U => mul_nonneg (Normalise.R2_nonneg (hpos U) n) (hT0 U), ?_⟩
  have hsq : Integrable (fun U => xi ρ C U ^ 2) (haarU (d := d)) :=
    (hxc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRTi := integrable_R2_mul n hξ hδ hTm hTM
  have hmono : ∫ U, R2 n (xi ρ C U) * T U ∂haarU
      ≤ ∫ U, (CR n * (K * mt n ρ)) * xi ρ C U ^ 2 ∂haarU := by
    refine integral_mono hRTi (hsq.const_mul _) fun U => ?_
    have h0 := Normalise.R2_nonneg (hpos U) n
    calc R2 n (xi ρ C U) * T U ≤ R2 n (xi ρ C U) * (K * mt n ρ) :=
          mul_le_mul_of_nonneg_left (hTK U) h0
      _ ≤ (CR n * xi ρ C U ^ 2) * (K * mt n ρ) :=
          mul_le_mul_of_nonneg_right (R2_xi_le n hξ hδ U) hKm
      _ = (CR n * (K * mt n ρ)) * xi ρ C U ^ 2 := by ring
  rw [integral_const_mul] at hmono
  have hCR : 0 ≤ CR n * (K * mt n ρ) := mul_nonneg (by unfold Normalise.CR; positivity) hKm
  have hsq' := integral_xi_sq_le hd hρ htr hC hCt
  calc _ ≤ (CR n * (K * mt n ρ)) * ∫ U, xi ρ C U ^ 2 ∂haarU := hmono
    _ ≤ (CR n * (K * mt n ρ)) * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left hsq' hCR
    _ = K * CR n * mt n ρ * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) := by ring

/-- (3b): replacing `T − m` by `L_mon` inside `E[ξ ·]`: if `|ξ| ≤ δ` and `|T − m − L_mon| ≤ B`
pathwise then `|E[ξ (T − m)] − E[ξ L_mon]| ≤ δ B`. -/
theorem abs_integral_xi_sub_le (n : ℕ) (ρ C A : Mat d) {T : UG d → ℝ}
    (hTm : AEStronglyMeasurable T haarU) {M δ B : ℝ} (hTM : ∀ U, |T U| ≤ M) (m : ℝ)
    (hξ : ∀ U, |xi ρ C U| ≤ δ) (hTL : ∀ U, |T U - m - lmon n ρ A U| ≤ B) :
    |∫ U, xi ρ C U * (T U - m) ∂haarU - ∫ U, xi ρ C U * lmon n ρ A U ∂haarU| ≤ δ * B := by
  have hxc := continuous_xi ρ C
  have hxTi := integrable_xi_mul ρ C hTm hTM hξ
  have hxi := integrable_xi ρ C
  have hLi : Integrable (fun U => xi ρ C U * lmon n ρ A U) (haarU (d := d)) :=
    (hxc.mul (continuous_lmon n ρ A)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun U => xi ρ C U * (T U - m)) (haarU (d := d)) := by
    have : (fun U => xi ρ C U * (T U - m)) = fun U => xi ρ C U * T U - m * xi ρ C U := by
      funext U; ring
    rw [this]; exact hxTi.sub (hxi.const_mul m)
  rw [← integral_sub h1 hLi]
  refine abs_integral_le_of_abs_le fun U => ?_
  have : xi ρ C U * (T U - m) - xi ρ C U * lmon n ρ A U
      = xi ρ C U * (T U - m - lmon n ρ A U) := by ring
  rw [this, abs_mul]
  exact mul_le_mul (hξ U) (hTL U) (abs_nonneg _) ((abs_nonneg _).trans (hξ U))

/-- **Lemma 5, Step 3.**  With `T ≥ 0` measurable, `T ≤ K m̃_n`, `|ξ| ≤ δ ≤ 1/2`,
`|T − m̃_n − L_mon| ≤ B` pathwise,
`|E[T(1+ξ)^{-n}] − E T| ≤ n (2n|tr CA| m̃_n/(d²−1) + δB) + K C_n m̃_n tr C²/(d²−1)`,
`C_n = n² 2ⁿ`. -/
theorem step3_bound (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) {ρ C A : Mat d} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hC : C.IsHermitian) (hCt : C.trace = 0) (hA : A.IsHermitian)
    {T : UG d → ℝ} (hTm : AEStronglyMeasurable T haarU) {K B δ : ℝ}
    (hT0 : ∀ U, 0 ≤ T U) (hTK : ∀ U, T U ≤ K * mt n ρ)
    (hξ : ∀ U, |xi ρ C U| ≤ δ) (hδ : δ ≤ 1 / 2)
    (hTL : ∀ U, |T U - mt n ρ - lmon n ρ A U| ≤ B) :
    |∫ U, T U * ((1 + xi ρ C U) ^ n)⁻¹ ∂haarU - ∫ U, T U ∂haarU|
      ≤ n * (2 * n * |(C * A).trace.re| * mt n ρ / ((d : ℝ) ^ 2 - 1) + δ * B)
        + K * CR n * mt n ρ * ((C * C).trace.re / ((d : ℝ) ^ 2 - 1)) := by
  have hTM : ∀ U, |T U| ≤ K * mt n ρ := fun U => by
    rw [abs_of_nonneg (hT0 U)]; exact hTK U
  have hdec := integral_decomp hd n hCt hTm hTM hξ hδ (mt n ρ)
  obtain ⟨hE3nn, hE3le⟩ := integral_R2_mul_bounds hd n hρ htr hC hCt hTm hT0 hTK hξ hδ
  have hE1E2 := abs_integral_xi_sub_le n ρ C A hTm hTM (mt n ρ) hξ hTL
  have hE2le := abs_integral_xi_lmon_le hd hn hρ htr hC hCt hA
  set E1 := ∫ U, xi ρ C U * (T U - mt n ρ) ∂haarU
  set E2 := ∫ U, xi ρ C U * lmon n ρ A U ∂haarU
  set E3 := ∫ U, R2 n (xi ρ C U) * T U ∂haarU
  have hE1le : |E1| ≤ 2 * n * |(C * A).trace.re| * mt n ρ / ((d : ℝ) ^ 2 - 1) + δ * B := by
    have : |E1| ≤ |E2| + |E1 - E2| := by
      calc |E1| = |E2 + (E1 - E2)| := by ring_nf
        _ ≤ |E2| + |E1 - E2| := abs_add_le _ _
    linarith
  rw [hdec]
  have : ∫ U, T U ∂haarU - n * E1 + E3 - ∫ U, T U ∂haarU = -(n * E1) + E3 := by ring
  rw [this]
  calc |-(n * E1) + E3| ≤ |-(n * E1)| + |E3| := abs_add_le _ _
    _ = n * |E1| + E3 := by
      rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hE3nn]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hE1le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith

end Haar

end NoisyA

#print axioms NoisyA.Normalise.R2_eq
#print axioms NoisyA.Normalise.R2_nonneg
#print axioms NoisyA.Normalise.R2_le
#print axioms NoisyA.mt_succ_le_d
#print axioms NoisyA.integral_xi
#print axioms NoisyA.integral_xi_sq
#print axioms NoisyA.integral_xi_sq_mt
#print axioms NoisyA.integral_xi_mul_trace
#print axioms NoisyA.integral_xi_lmon
#print axioms NoisyA.integral_xi_sq_le
#print axioms NoisyA.abs_integral_xi_lmon_le
#print axioms NoisyA.integral_decomp
#print axioms NoisyA.integral_R2_mul_bounds
#print axioms NoisyA.abs_integral_xi_sub_le
#print axioms NoisyA.step3_bound
