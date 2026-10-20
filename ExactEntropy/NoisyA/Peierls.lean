import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# NoisyA/Peierls: feasibility probe for the pathwise trace bounds of Theorem A

The pathwise estimates of Lemmas 2, 5, 6 of `moment_theorem.tex` use Schatten–Hölder, which Mathlib does not have.
The replacement planned in `thmA_formal_plan.md` (§3) rests on one primitive, proved here:

* **`peierls`** (Peierls–Jensen): for `Y ⪰ 0`, a vector `u` and `n ≥ 1`,
  `(u†Yu)ⁿ ≤ (u†u)ⁿ⁻¹ · u†Yⁿu`
  (eigen-decomposition `Y = V diag(λ) V†` + the weighted power-mean inequality).

and its first consequence

* **`trace_pow_mono`**: `0 ⪯ X ⪯ Y` ⇒ `tr Xⁿ ≤ tr Yⁿ` (evaluate both quadratic forms on the eigenvectors of `X`).

The same two-line pattern gives the noise bound `tr 𝒩(σ)ⁿ ≤ ηⁿ tr σⁿ` for a CP map `𝒩` (in place of
Russo–Dye + interpolation), PSD Minkowski `‖X+Y‖ₙ ≤ ‖X‖ₙ + ‖Y‖ₙ` and the PSD Hölder pair
`tr(Pⁿ⁻¹Q) ≤ (tr Pⁿ)^{(n−1)/n} (tr Qⁿ)^{1/n}` (with `Real.inner_le_Lp_mul_Lq`, `Real.Lp_add_le`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace NoisyA

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem conj_diag_pow {V : Mat} (hV : V ∈ unitaryGroup (Fin d) ℂ) (D : Mat) (n : ℕ) :
    (V * D * star V) ^ n = V * D ^ n * star V := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  induction n with
  | zero => simp [h2]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ n * star V * (V * D * star V) = V * D ^ n * (star V * V) * D * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ n * D) * star V := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- the quadratic form of `V diag(y) V†` in the coordinates `w = V† u` -/
theorem quad_conj_diag (V : Mat) (y : Fin d → ℂ) (u : Fin d → ℂ) :
    star u ⬝ᵥ ((V * diagonal y * star V) *ᵥ u)
      = ∑ j, y j * (star (star V *ᵥ u) j * (star V *ᵥ u) j) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hs : star u ᵥ* V = star (star V *ᵥ u) := by
    rw [star_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [hs, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_diagonal]
  ring

/-- `star z * z = ‖z‖²` -/
theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- the weighted power-mean inequality in the form `(∑ cⱼλⱼ)ⁿ ≤ (∑ cⱼ)ⁿ⁻¹ ∑ cⱼλⱼⁿ` -/
theorem pow_mean_weighted {ι : Type*} [Fintype ι] (c l : ι → ℝ) (hc : ∀ j, 0 ≤ c j) (hl : ∀ j, 0 ≤ l j)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ j, c j * l j) ^ n ≤ (∑ j, c j) ^ (n - 1) * ∑ j, c j * l j ^ n := by
  set S := ∑ j, c j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hc j
  rcases hS0.eq_or_lt with hS | hS
  · -- all weights vanish
    have hc0 : ∀ j, c j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp hS.symm j (Finset.mem_univ j)
    simp [hc0, zero_pow (by omega : n ≠ 0)]
  · have hw : ∑ j, c j / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
    have key := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ) (fun j => c j / S) l
      (fun j _ => div_nonneg (hc j) hS.le) hw (fun j _ => hl j) n
    have e1 : ∑ j, c j / S * l j = (∑ j, c j * l j) / S := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, c j / S * l j ^ n = (∑ j, c j * l j ^ n) / S := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, div_pow] at key
    have hSn : 0 < S ^ n := pow_pos hS n
    rw [div_le_div_iff₀ hSn hS] at key
    have e3 : S ^ n = S ^ (n - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [e3] at key
    have hSn1 : 0 < S ^ (n - 1) := pow_pos hS _
    nlinarith

/-- **Peierls–Jensen.** For `Y ⪰ 0`, any `u` and `n ≥ 1`: `(re u†Yu)ⁿ ≤ (re u†u)ⁿ⁻¹ · re u†Yⁿu`. -/
theorem peierls {Y : Mat} (hY : Y.PosSemidef) (u : Fin d → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (star u ⬝ᵥ (Y *ᵥ u)).re ^ n ≤ (star u ⬝ᵥ u).re ^ (n - 1) * (star u ⬝ᵥ ((Y ^ n) *ᵥ u)).re := by
  set V : Mat := (hY.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hY.1.eigenvectorUnitary).2
  set lam := hY.1.eigenvalues
  have hYeq : Y = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hY.1]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hYn : Y ^ n = V * diagonal (fun i => ((lam i ^ n : ℝ) : ℂ)) * star V := by
    rw [hYeq, conj_diag_pow hV, diagonal_pow]; congr 2; ext i; push_cast; rfl
  have h1 : (1 : Mat) = V * diagonal (fun _ => (1 : ℂ)) * star V := by
    rw [diagonal_one, Matrix.mul_one, mem_unitaryGroup_iff.mp hV]
  set w := star V *ᵥ u
  have hq : ∀ y : Fin d → ℝ, (star u ⬝ᵥ ((V * diagonal (fun i => ((y i : ℝ) : ℂ)) * star V) *ᵥ u)).re
      = ∑ j, ‖w j‖ ^ 2 * y j := by
    intro y
    rw [quad_conj_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, star_mul_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have huu : (star u ⬝ᵥ u).re = ∑ j, ‖w j‖ ^ 2 := by
    have := hq (fun _ => 1)
    simp only [Complex.ofReal_one, mul_one] at this
    rw [← this, ← h1, Matrix.one_mulVec]
  rw [hYn, hYeq, hq, hq, huu]
  exact pow_mean_weighted _ _ (fun j => by positivity) (fun j => hY.eigenvalues_nonneg j) hn

/-! ## First consequence: monotonicity of `tr Xⁿ` in the Loewner order -/

/-- `tr Xⁿ = ∑ λᵢⁿ` for Hermitian `X` -/
theorem trace_pow_eq_sum {X : Mat} (hX : X.IsHermitian) (n : ℕ) :
    (X ^ n).trace.re = ∑ i, hX.eigenvalues i ^ n := by
  set V : Mat := (hX.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hX.eigenvectorUnitary).2
  have hXeq : X = V * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have e : X ^ n = (V * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star V) ^ n := by rw [← hXeq]
  rw [e, conj_diag_pow hV, diagonal_pow, trace_mul_cycle, mem_unitaryGroup_iff'.mp hV, Matrix.one_mul,
    trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Complex.ofReal_pow]

/-- diagonal entries of `V† Z V` are quadratic forms on the columns of `V` -/
theorem diag_conj_eq_quad (V Z : Mat) (i : Fin d) :
    (star V * Z * V) i i = star (fun k => V k i) ⬝ᵥ (Z *ᵥ fun k => V k i) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, Matrix.star_apply, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Peierls–Jensen, diagonal form**: in any orthonormal basis (columns of a unitary `V`),
`((V†YV)ᵢᵢ)ⁿ ≤ (V†YⁿV)ᵢᵢ` for `Y ⪰ 0`. -/
theorem peierls_diag {Y V : Mat} (hY : Y.PosSemidef) (hV : V ∈ unitaryGroup (Fin d) ℂ) (i : Fin d) {n : ℕ}
    (hn : 1 ≤ n) : ((star V * Y * V) i i).re ^ n ≤ ((star V * Y ^ n * V) i i).re := by
  have hu : (star (fun k => V k i) ⬝ᵥ (fun k => V k i)).re = 1 := by
    have := diag_conj_eq_quad V 1 i
    rw [Matrix.mul_one, mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec] at this
    rw [← this]; simp
  rw [diag_conj_eq_quad, diag_conj_eq_quad]
  have := peierls hY (fun k => V k i) hn
  rwa [hu, one_pow, one_mul] at this

/-- **Monotonicity of `tr Xⁿ`**: `0 ⪯ X ⪯ Y` ⇒ `tr Xⁿ ≤ tr Yⁿ`. -/
theorem trace_pow_mono {X Y : Mat} (hX : X.PosSemidef) (hXY : (Y - X).PosSemidef) (n : ℕ) :
    (X ^ n).trace.re ≤ (Y ^ n).trace.re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hY : Y.PosSemidef := by simpa using hX.add hXY
  set V : Mat := (hX.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hX.1.eigenvectorUnitary).2
  set lam := hX.1.eigenvalues
  have hXeq : X = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX.1]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hdiagX : ∀ i, ((star V * X * V) i i).re = lam i := by
    intro i
    have : star V * X * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
      rw [hXeq]
      calc star V * (V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V) * V
          = (star V * V) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (star V * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [this, diagonal_apply_eq, Complex.ofReal_re]
  have hle : ∀ i, lam i ≤ ((star V * Y * V) i i).re := by
    intro i
    have h0 : 0 ≤ (star V * (Y - X) * V) i i := by
      rw [diag_conj_eq_quad]; exact hXY.dotProduct_mulVec_nonneg _
    have e : star V * (Y - X) * V = star V * Y * V - star V * X * V := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [e, Matrix.sub_apply] at h0
    have := (Complex.nonneg_iff.mp h0).1
    rw [Complex.sub_re, hdiagX] at this
    linarith
  have htrY : (Y ^ n).trace.re = ∑ i, ((star V * Y ^ n * V) i i).re := by
    rw [← Complex.re_sum]
    congr 1
    rw [show (∑ i, (star V * Y ^ n * V) i i) = (star V * Y ^ n * V).trace from rfl, trace_mul_cycle,
      mem_unitaryGroup_iff.mp hV, Matrix.one_mul]
  rw [trace_pow_eq_sum hX.1, htrY]
  refine Finset.sum_le_sum fun i _ => ?_
  calc lam i ^ n ≤ ((star V * Y * V) i i).re ^ n := pow_le_pow_left₀ (hX.eigenvalues_nonneg i) (hle i) n
    _ ≤ ((star V * Y ^ n * V) i i).re := peierls_diag hY hV i hn

end NoisyA

#print axioms NoisyA.peierls
#print axioms NoisyA.trace_pow_mono
