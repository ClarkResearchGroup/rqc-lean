import RqcLean.Spectral.Psi
import ExactEntropy.Analysis.DiffUnderIntegral
import ExactEntropy.EulerMaclaurin
import Mathlib.Analysis.Calculus.ParametricIntegral
import RqcLean.Matrix.Frobenius
import RqcLean.Analysis.EulerMaclaurin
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
* `X_mem_specIn`: the spectrum of `X_t` lies surely in the window `[winLo, winHi]`, `winLo > 0`;
  hence all spectral statistics with `f` continuous on `(0, ∞)` are continuous and integrable;
* `E_psi`: `E ψ_α(X_t) = ψ_α(A)^t` (Theorem mult in `psi` form);
* `E_trace_rpow` (`cor:moments`(i)): `E tr X_tⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(A)^t`, every real `n`;
* `EZ`, `EZsq`, `varZ`, `Em2sq_exact`, `zeta2_eq`, `zeta11_eq` (`cor:moments`(ii)–(v));
* `hasDerivAt_psi_shift`, `hasDerivAt_psi_first`: `n ↦ ψ_{δ+neₘ}(X)` is differentiable at `n = 1`
  with derivative `E_V πₘ log πₘ` (`π₀(V A V†) = (V A V†)₀₀`);
* `hasDerivAt_E_trace_rpow`: differentiation of `n ↦ E tr X_tⁿ` under `E` at `n = 1`;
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
  rw [Rqc.pivA_re_dot_self]
  obtain ⟨-, h2⟩ := X_quad_bounds B hB t U x
  refine ⟨?_, h2⟩
  have h := normSq_le_W B hB t U x
  rw [X_quad]
  have hq := Rqc.pivA_normSq_nonneg (W B t U *ᵥ x)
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

theorem integrable_specSum_X (hB : IsUnit B.det) (t : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) :
    Integrable (fun U => Rqc.specSum f (X B t U)) (P t) :=
  integrable_of_continuous_path (continuous_specSum_X B hB t hf)

theorem Moments_cont_rpow (n : ℝ) : ContinuousOn (fun x : ℝ => x ^ n) (Set.Ioi 0) :=
  continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx)

theorem Moments_cont_xlog : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ioi 0) :=
  continuousOn_id.mul (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)

theorem Moments_cont_rpow_log (n : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ n * Real.log x) (Set.Ioi 0) :=
  (Moments_cont_rpow n).mul (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)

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

theorem measurable_m2 (hB : IsUnit B.det) (t : ℕ) : Measurable (m2 B t) :=
  (continuous_m2 B hB t).measurable

theorem measurable_Dhat (hB : IsUnit B.det) (t : ℕ) : Measurable (Dhat B t) :=
  (continuous_Dhat B hB t).measurable

theorem integrable_Z (hB : IsUnit B.det) (t : ℕ) : Integrable (Z B t) (P t) :=
  integrable_of_continuous_path (continuous_Z B hB t)

theorem integrable_Z_sq (hB : IsUnit B.det) (t : ℕ) : Integrable (fun U => Z B t U ^ 2) (P t) :=
  integrable_of_continuous_path ((continuous_Z B hB t).pow 2)

theorem integrable_Dhat (hB : IsUnit B.det) (t : ℕ) : Integrable (Dhat B t) (P t) :=
  integrable_of_continuous_path (continuous_Dhat B hB t)

theorem integrable_specSum_rpow (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    Integrable (fun U => Rqc.specSum (fun x => x ^ n) (X B t U)) (P t) :=
  integrable_specSum_X B hB t (Moments_cont_rpow n)

/-! ## `E ψ_α(X_t) = ψ_α(A)^t` -/

theorem continuous_psi_X (hB : IsUnit B.det) (α : Fin d → ℝ) (t : ℕ) :
    Continuous fun U => Rqc.Spectral.psi α (X B t U) :=
  gs_continuous_T (fun i => α i - staircase d i) (continuous_W B t) (isUnit_det_W B hB t)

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

/-- **`cor:moments`(i)**: `E tr X_tⁿ = Σₘ cₘ(n) ψ_{δ+neₘ}(A)^t` for every real `n`. -/
theorem E_trace_rpow (H : Rqc.Spectral.HarishChandra d) (hB : IsUnit B.det) (t : ℕ) (n : ℝ) :
    ∫ U, Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t
      = ∑ m, Rqc.Spherical.cm d m n * Rqc.Spectral.psi (shift (staircase d) n m) (Bᴴ * B) ^ t := by
  have h : (fun U => Rqc.specSum (fun x => x ^ n) (X B t U))
      = fun U => ∑ m, Rqc.Spherical.cm d m n * Rqc.Spectral.psi (shift (staircase d) n m) (X B t U) :=
    funext fun U => Rqc.Spectral.master H (X_posDef B hB t U) n
  rw [h, E_sum_psi B hB t]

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

theorem Z_sq_eq (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det) (t : ℕ)
    (U : Fin t → Rqc.UG (k + 2)) :
    Z B t U ^ 2 = ∑ i : Fin 2, ![((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)),
        ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))] i
      * Rqc.Spectral.psi (![Rqc.partLabel (k + 2) [2], Rqc.partLabel (k + 2) [1, 1]] i)
          (X B t U) := by
  have hX := X_posDef B hB t U
  have h := Rqc.Spectral.trace_sq_eq_psi H hX
  rw [Z, Rqc.specSum_id hX.1, Moments_cast2, div_pow, h]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- **`E Z²`** (`cor:moments`(iii)): `E Z² = (d+1)/(2d) ζ_{(2)}^t + (d−1)/(2d) ζ_{(1,1)}^t`. -/
theorem EZsq (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, Z B t U ^ 2 ∂P t
      = ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) * zeta2 B ^ t
        + ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) * zeta11 B ^ t := by
  simp_rw [Z_sq_eq B H hB t]
  rw [E_sum_psi B hB t]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **`Var Z`** (`cor:moments`(iii)), with `tr A = d`:
`E (Z − 1)² = (d+1)/(2d) ζ_{(2)}^t + (d−1)/(2d) ζ_{(1,1)}^t − 1`. -/
theorem varZ (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det)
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
    integral_const_mul, EZ B (by omega) hB htr, EZsq B H hB t]
  simp
  ring

/-- `ζ_{(2)} = ((tr A)² + tr A²)/(d(d+1))` (`cor:moments`(iii)) -/
theorem zeta2_eq (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det) :
    zeta2 B = ((Bᴴ * B).trace.re ^ 2 + ((Bᴴ * B) ^ 2).trace.re)
      / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have hA := gs_posDef_of_isUnit hB
  have h1 := Rqc.Spectral.trace_sq_eq_psi H hA
  have h2 := Rqc.Spectral.specSum_sq_eq_psi H hA
  rw [Rqc.specSum_pow hA.1] at h2
  rw [h1, h2]
  have : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

/-- `ζ_{(1,1)} = ((tr A)² − tr A²)/(d(d−1))` (`cor:moments`(iii)) -/
theorem zeta11_eq (H : Rqc.Spectral.HarishChandra (k + 2)) (hB : IsUnit B.det) :
    zeta11 B = ((Bᴴ * B).trace.re ^ 2 - ((Bᴴ * B) ^ 2).trace.re)
      / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
  have hA := gs_posDef_of_isUnit hB
  have h1 := Rqc.Spectral.trace_sq_eq_psi H hA
  have h2 := Rqc.Spectral.specSum_sq_eq_psi H hA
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

theorem m2_sq_eq (H : Rqc.Spectral.HarishChandra (k + 4)) (hB : IsUnit B.det) (t : ℕ)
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
  rw [m2, div_pow, Rqc.Spectral.specSum_sq_sq_eq_psi H hX, hc]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  have : (k : ℝ) + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- **`E m̂₂²`** (`cor:moments`(v)): `d² E m̂₂² = Σ_{μ⊢4} χ_μ n_μ ζ_μ^t`. -/
theorem Em2sq_exact (H : Rqc.Spectral.HarishChandra (k + 4)) (hB : IsUnit B.det) (t : ℕ) :
    ∫ U, m2 B t U ^ 2 ∂P t
      = (1 / ((k : ℝ) + 4) ^ 2)
          * (Rqc.CharFormula.n4 k * zetaμ B [4] ^ t - Rqc.CharFormula.n31 k * zetaμ B [3, 1] ^ t
              + 2 * Rqc.CharFormula.n22 k * zetaμ B [2, 2] ^ t - Rqc.CharFormula.n211 k * zetaμ B [2, 1, 1] ^ t
              + Rqc.CharFormula.n1111 k * zetaμ B [1, 1, 1, 1] ^ t) := by
  simp_rw [m2_sq_eq B H hB t]
  rw [E_sum_psi B hB t]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons]
  ring

end Deg4

/-! ## Differentiation in the label -/

theorem Moments_psi_shift (m : Fin d) (n : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    Rqc.Spectral.psi (shift (staircase d) n m) X
      = ∫ V, pivots (Rqc.cj V X) m ^ n ∂Rqc.haarU := by
  rw [Rqc.Spectral.psi_def]
  congr 1
  funext V
  rw [Finset.prod_eq_single m]
  · simp [shift]
  · intro i _ hi
    simp [shift, hi]
  · simp

theorem Moments_continuous_pivot {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (m : Fin d) :
    Continuous fun V : Rqc.UG d => pivots (Rqc.cj V X) m := by
  have hc : Continuous fun V : Rqc.UG d => Rqc.cj V X := Rqc.continuous_conj X
  have e : (fun V : Rqc.UG d => pivots (Rqc.cj V X) m) = fun V =>
      gsDelta (m + 1) m.isLt (Rqc.cj V X) / gsDelta m m.isLt.le (Rqc.cj V X) :=
    funext fun V => pivots_eq (Rqc.cj_posDef hX V) m
  rw [e]
  exact (gs_continuous_delta hc _ _).div (gs_continuous_delta hc _ _) fun V =>
    (gs_det_topLeft_pos (Rqc.cj_posDef hX V) _ _).2.ne'

/-- **Label derivative**: for `X ≻ 0`, `n ↦ ψ_{δ+neₘ}(X) = E_V πₘ(V X V†)ⁿ` has derivative
`E_V πₘ log πₘ` at `n = 1` (dominated convergence; `πₘ` is continuous and positive on `U(d)`). -/
theorem hasDerivAt_psi_shift {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (m : Fin d) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase d) n m) X)
      (∫ V, pivots (Rqc.cj V X) m * Real.log (pivots (Rqc.cj V X) m)
        ∂Rqc.haarU) 1 := by
  set p : Rqc.UG d → ℝ := fun V => pivots (Rqc.cj V X) m with hp
  have hpc : Continuous p := Moments_continuous_pivot hX m
  have hpos : ∀ V, 0 < p V := fun V => pivots_pos (Rqc.cj_posDef hX V) m
  obtain ⟨V₀, -, hV₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hpc.continuousOn
  have hle : ∀ V, p V ≤ p V₀ := fun V => hV₀ (Set.mem_univ V)
  set R := p V₀
  set s : Set ℝ := Set.Ioo (1/2 : ℝ) (3/2) with hs_def
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hFc : ∀ n : ℝ, Continuous fun V => p V ^ n := fun n =>
    hpc.rpow_const fun V => Or.inl (hpos V).ne'
  have hF'c : ∀ n : ℝ, Continuous fun V => p V ^ n * Real.log (p V) := fun n =>
    (hFc n).mul (hpc.log fun V => (hpos V).ne')
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Rqc.haarU)
    (F := fun n V => p V ^ n) (x₀ := 1) (bound := fun _ => 2 + R ^ (2 : ℝ) * R) hs
    (Eventually.of_forall fun n => (hFc n).aestronglyMeasurable)
    (Rqc.integrable_of_continuous _ (hFc 1))
    (F' := fun n V => p V ^ n * Real.log (p V)) (hF'c 1).aestronglyMeasurable
    (Eventually.of_forall fun V x hx => by
      rw [Real.norm_eq_abs]
      exact HFDischarge.hfd_bound_deriv (hpos V) (hle V) hx)
    (integrable_const _)
    (Eventually.of_forall fun V x _ => (Real.hasStrictDerivAt_const_rpow (hpos V) x).hasDerivAt)
  obtain ⟨-, hderiv⟩ := hmain
  have e : (fun n => Rqc.Spectral.psi (shift (staircase d) n m) X) = fun n => ∫ V, p V ^ n
      ∂Rqc.haarU := funext fun n => Moments_psi_shift m n X
  rw [e]
  simpa only [Real.rpow_one] using hderiv

/-- `π₀(M) = M₀₀` -/
theorem pivots_zero (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    pivots M ⟨0, hd⟩ = (M ⟨0, hd⟩ ⟨0, hd⟩).re := by
  simp [pivots, Rqc.schurPivot, dotProduct]

/-- **`g₁`**: `∂_n ψ_{δ+ne₁}(X)|_{n=1} = E_V (V X V†)₁₁ log (V X V†)₁₁`. -/
theorem hasDerivAt_psi_first (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase d) n ⟨0, hd⟩) X)
      (∫ V, (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re * Real.log (Rqc.cj V X ⟨0, hd⟩ ⟨0, hd⟩).re
        ∂Rqc.haarU) 1 := by
  have h := hasDerivAt_psi_shift hX ⟨0, hd⟩
  simp_rw [pivots_zero hd] at h
  exact h

/-! ## Differentiation under `E` -/

/-- **`∂_n E tr X_tⁿ |_{n=1} = E tr X_t log X_t`** (dominated differentiation; the spectrum of `X_t`
lies surely in `(0, winHi]`). -/
theorem hasDerivAt_E_trace_rpow (hB : IsUnit B.det) (t : ℕ) :
    HasDerivAt (fun n : ℝ => ∫ U, Rqc.specSum (fun x => x ^ n) (X B t U) ∂P t)
      (∫ U, Rqc.specSum (fun x => x * Real.log x) (X B t U) ∂P t) 1 := by
  set R := winHi B t
  set s : Set ℝ := Set.Ioo (1/2 : ℝ) (3/2) with hs_def
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hW := X_mem_specIn B hB t
  have hsum : ∀ (U : Fin t → Rqc.UG d) (f : ℝ → ℝ),
      Rqc.specSum f (X B t U) = ∑ i, f ((hW U).1.eigenvalues i) :=
    fun U f => Rqc.specSum_of_isHermitian (hW U).1
  have hpos : ∀ U i, 0 < (hW U).1.eigenvalues i := fun U i =>
    (X_posDef B hB t U).eigenvalues_pos i
  have hle : ∀ U i, (hW U).1.eigenvalues i ≤ R := fun U i => (Rqc.eigenvalues_mem (hW U) i).2
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P t)
    (F := fun n U => Rqc.specSum (fun x => x ^ n) (X B t U)) (x₀ := 1)
    (bound := fun _ => ∑ _i : Fin d, (2 + R ^ (2 : ℝ) * R)) hs
    (Eventually.of_forall fun n => (continuous_specSum_X B hB t (Moments_cont_rpow n)).aestronglyMeasurable)
    (integrable_specSum_rpow B hB t 1)
    (F' := fun n U => Rqc.specSum (fun x => x ^ n * Real.log x) (X B t U))
    (continuous_specSum_X B hB t (Moments_cont_rpow_log 1)).aestronglyMeasurable
    (Eventually.of_forall fun U x hx => by
      rw [Real.norm_eq_abs, hsum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => HFDischarge.hfd_bound_deriv (hpos U i) (hle U i) hx))
    (integrable_const _)
    (Eventually.of_forall fun U x _ => by
      simp only [hsum]
      exact HasDerivAt.fun_sum fun i _ =>
        (Real.hasStrictDerivAt_const_rpow (hpos U i) x).hasDerivAt)
  obtain ⟨-, hderiv⟩ := hmain
  simpa only [Real.rpow_one] using hderiv

/-! ## `cor:ED`: `E D̂` exactly (`d = k + 1`) -/

theorem Moments_H_succ (n : ℕ) :
    Rqc.EulerMaclaurin.H (n + 1) = Rqc.EulerMaclaurin.H n + 1 / ((n : ℝ) + 1) := by
  unfold Rqc.EulerMaclaurin.H
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

/-- `Σ_{j<k} 1/(j+2) = H_{k+1} − 1` -/
theorem Moments_harm (k : ℕ) :
    ∑ j : Fin k, 1 / ((j : ℝ) + 2) = Rqc.EulerMaclaurin.H (k + 1) - 1 := by
  induction k with
  | zero => simp [Rqc.EulerMaclaurin.H]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Moments_H_succ (n + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

section ED

variable {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem Moments_cm_succ_one (i : Fin k) : Rqc.Spherical.cm (k + 1) i.succ 1 = 0 := by
  rw [Rqc.Spherical.cm_succ]; ring

theorem Moments_cm_zero_one : Rqc.Spherical.cm (k + 1) 0 1 = (k : ℝ) + 1 := by
  rw [Rqc.Spherical.cm_zero_eq]; exact Rqc.Spherical.cOne_one k

/-- **Corollary ED** (`cor:ED`), `d = k + 1`, `tr A = d`, `g₁ = ∂_n ψ_{δ+ne₁}(A)|_{n=1}`:
`E D̂ = H_d − 1 + t g₁ − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) ζ_{j+1}^t`, `ζ_{j+1} = ψ_{δ+e_{j+1}}(A)`
(here `j = i + 1`, `i : Fin k`, and `ζ_{j+1}` is the label `shift δ 1 i.succ`, 0-indexed). -/
theorem E_Dhat (H : Rqc.Spectral.HarishChandra (k + 1)) (hB : IsUnit B.det)
    (htr : (Bᴴ * B).trace.re = (k + 1 : ℕ)) (t : ℕ) {g₁ : ℝ}
    (hg : HasDerivAt (fun n => Rqc.Spectral.psi (shift (staircase (k + 1)) n 0) (Bᴴ * B)) g₁ 1) :
    ∫ U, Dhat B t U ∂P t
      = Rqc.EulerMaclaurin.H (k + 1) - 1 + t * g₁
        - 1 / ((k : ℝ) + 1) * ∑ i : Fin k, (((k : ℝ) - i) / ((i : ℝ) + 1))
            * Rqc.Spectral.psi (shift (staircase (k + 1)) 1 i.succ) (Bᴴ * B) ^ t := by
  have hA := gs_posDef_of_isUnit hB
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
    have : Rqc.Spherical.cm (k + 1) 0 = Rqc.Spherical.cOne k := funext Rqc.Spherical.cm_zero_eq
    rw [this]; exact Rqc.Spherical.cOne_hasDerivAt k
  have hterm0 : HasDerivAt (fun n => Rqc.Spherical.cm (k + 1) 0 n * ψ 0 n ^ t)
      ((((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) * ψ 0 1 ^ t
        + Rqc.Spherical.cm (k + 1) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * g₁)) 1 :=
    hc0.mul (hg.pow t)
  have htermS : ∀ i : Fin k, HasDerivAt (fun n => Rqc.Spherical.cm (k + 1) i.succ n * ψ i.succ n ^ t)
      (-(Rqc.Spherical.Rfac k i 1) * ψ i.succ 1 ^ t
        + Rqc.Spherical.cm (k + 1) i.succ 1 * ((t : ℝ) * ψ i.succ 1 ^ (t - 1)
          * deriv (ψ i.succ) 1)) 1 :=
    fun i => (Rqc.Spherical.cm_succ_hasDerivAt i).mul ((hψd i.succ).differentiableAt.hasDerivAt.pow t)
  have hRHS : HasDerivAt (fun n => ∑ m, Rqc.Spherical.cm (k + 1) m n * ψ m n ^ t)
      (((((k : ℝ) + 1) * ∑ j : Fin k, 1 / ((j : ℝ) + 2)) * ψ 0 1 ^ t
        + Rqc.Spherical.cm (k + 1) 0 1 * ((t : ℝ) * ψ 0 1 ^ (t - 1) * g₁))
        + ∑ i : Fin k, (-(Rqc.Spherical.Rfac k i 1) * ψ i.succ 1 ^ t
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
    funext fun n => E_trace_rpow B H hB t n
  rw [hfun] at hLHS
  have hE := hLHS.unique hRHS
  -- assemble
  have hD : ∫ U, Dhat B t U ∂P t
      = (∫ U, Rqc.specSum (fun x => x * Real.log x) (X B t U) ∂P t) / ((k : ℝ) + 1) := by
    unfold Dhat
    rw [integral_div]
    push_cast; ring_nf
  rw [hD, hE, hψ0, Moments_cm_zero_one]
  simp only [Moments_cm_succ_one, zero_mul, add_zero, one_pow, mul_one, Rqc.Spherical.Rfac_one',
    Moments_harm]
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
  obtain ⟨-, him⟩ := Complex.pos_iff.1 (gs_posDef_of_isUnit hB).det_pos
  have e : (Bᴴ * B).det = (((Bᴴ * B).det.re : ℝ) : ℂ) := Complex.ext (by rw [Complex.ofReal_re])
    (by rw [Complex.ofReal_im]; exact him.symm)
  rw [e, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re, Real.log_pow]

end Walk

#print axioms Walk.X_mem_specIn
#print axioms Walk.integrable_Dhat
#print axioms Walk.E_psi
#print axioms Walk.E_trace_rpow
#print axioms Walk.EZ
#print axioms Walk.EZsq
#print axioms Walk.varZ
#print axioms Walk.zeta2_eq
#print axioms Walk.zeta11_eq
#print axioms Walk.Em2sq_exact
#print axioms Walk.hasDerivAt_psi_shift
#print axioms Walk.hasDerivAt_psi_first
#print axioms Walk.hasDerivAt_E_trace_rpow
#print axioms Walk.E_Dhat
#print axioms Walk.log_det_X
