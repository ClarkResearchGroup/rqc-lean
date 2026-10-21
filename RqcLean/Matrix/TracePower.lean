import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Trace powers of positive semidefinite matrices (Peierls, Minkowski, Hölder)

* `Rqc.peierls`, `Rqc.peierls_diag`, `Rqc.trace_pow_mono`: `tr (A^p) ≥ Σ (A_ii)^p`-type bounds and monotonicity of
  `tr (·)ⁿ` in the Loewner order;
* `Rqc.diag_conj_re_nonneg`, `Rqc.conj_eigen_pow : Vᴴ Xᵏ V = diag λᵏ`, `Rqc.trace_pow_*`;
* `Rqc.noise_pow_le`, `Rqc.noise_cross_le`, `Rqc.noise_add_le` (Kraus-type sums), `Rqc.psd_minkowski`,
  `Rqc.psd_holder_pair`, `Rqc.psd_holder_le`, `Rqc.psd_minkowski_le`.

Mathlib only.
-/

noncomputable section

namespace Rqc

section
open Matrix
open scoped ComplexOrder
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

end

section
open Matrix Finset
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## A scalar Hölder-type inequality -/

/-- `(∑ aᵢ)ⁿ ≤ (∑ cᵢ)ⁿ⁻¹ ∑ bᵢ` whenever `aᵢⁿ ≤ cᵢⁿ⁻¹ bᵢ` (all terms nonnegative). -/
theorem pow_sum_le_of_pow_le {ι : Type*} [Fintype ι] (a c b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ b i) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ i, a i ^ n ≤ c i ^ (n - 1) * b i) :
    (∑ i, a i) ^ n ≤ (∑ i, c i) ^ (n - 1) * ∑ i, b i := by
  rcases hn.eq_or_lt with rfl | hn2
  · simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at h ⊢
    exact Finset.sum_le_sum fun i _ => h i
  set l : ι → ℝ := fun i => a i / c i
  have hl : ∀ i, 0 ≤ l i := fun i => div_nonneg (ha i) (hc i)
  have hca : ∀ i, c i * l i = a i := by
    intro i
    by_cases h0 : c i = 0
    · have h1 : a i ^ n ≤ 0 := by
        have := h i; rwa [h0, zero_pow (by omega), zero_mul] at this
      have ha0 : a i = 0 := by
        by_contra hne
        have := pow_pos (lt_of_le_of_ne (ha i) (Ne.symm hne)) n
        linarith
      simp [l, h0, ha0]
    · exact mul_div_cancel₀ _ h0
  have hcb : ∀ i, c i * l i ^ n ≤ b i := by
    intro i
    by_cases h0 : c i = 0
    · rw [h0, zero_mul]; exact hb i
    · have hcpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h0)
      have hp : 0 < c i ^ (n - 1) := pow_pos hcpos _
      have hcc : c i ^ (n - 1) * c i = c i ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      have e : c i * l i ^ n * c i ^ (n - 1) = a i ^ n := by
        calc c i * l i ^ n * c i ^ (n - 1) = (c i ^ (n - 1) * c i) * l i ^ n := by ring
          _ = a i ^ n := by rw [hcc, ← mul_pow, hca]
      have := h i
      rw [← e, mul_comm (c i ^ (n - 1)) (b i)] at this
      exact le_of_mul_le_mul_right this hp
  calc (∑ i, a i) ^ n = (∑ i, c i * l i) ^ n := by simp only [hca]
    _ ≤ (∑ i, c i) ^ (n - 1) * ∑ i, c i * l i ^ n := pow_mean_weighted c l hc hl hn
    _ ≤ (∑ i, c i) ^ (n - 1) * ∑ i, b i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcb i)
        (pow_nonneg (Finset.sum_nonneg fun i _ => hc i) _)

/-! ## Eigenbasis bookkeeping -/

/-- the trace in an orthonormal basis (columns of a unitary `V`) -/
theorem trace_re_eq_sum_diag {V : Mat} (hV : V ∈ unitaryGroup (Fin d) ℂ) (Z : Mat) :
    Z.trace.re = ∑ i, ((star V * Z * V) i i).re := by
  rw [← Complex.re_sum]
  congr 1
  rw [show (∑ i, (star V * Z * V) i i) = (star V * Z * V).trace from rfl, trace_mul_cycle,
    mem_unitaryGroup_iff.mp hV, Matrix.one_mul]

theorem diag_conj_re_nonneg {Q : Mat} (hQ : Q.PosSemidef) (V : Mat) (i : Fin d) :
    0 ≤ ((star V * Q * V) i i).re := by
  rw [diag_conj_eq_quad]; exact (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg _)).1

/-- `V† Xᵏ V = diag(λᵏ)` for the eigenvector unitary `V` of a Hermitian `X` -/
theorem conj_eigen_pow {X : Mat} (hX : X.IsHermitian) (k : ℕ) :
    star (hX.eigenvectorUnitary : Mat) * X ^ k * (hX.eigenvectorUnitary : Mat)
      = diagonal (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ)) := by
  set V : Mat := (hX.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hX.eigenvectorUnitary).2
  set lam := hX.eigenvalues
  have hXeq : X = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star V := by
    conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  rw [hXeq, conj_diag_pow hV, diagonal_pow]
  calc star V * (V * diagonal ((fun i => ((lam i : ℝ) : ℂ)) ^ k) * star V) * V
      = (star V * V) * diagonal ((fun i => ((lam i : ℝ) : ℂ)) ^ k) * (star V * V) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]; congr 1; ext i; simp

/-- `tr(Xᵏ Q) = ∑ᵢ λᵢᵏ (V†QV)ᵢᵢ` in the eigenbasis of a Hermitian `X` -/
theorem trace_pow_mul_re {X : Mat} (hX : X.IsHermitian) (Q : Mat) (k : ℕ) :
    (X ^ k * Q).trace.re = ∑ i, hX.eigenvalues i ^ k *
      ((star (hX.eigenvectorUnitary : Mat) * Q * (hX.eigenvectorUnitary : Mat)) i i).re := by
  set V : Mat := (hX.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hX.eigenvectorUnitary).2
  rw [trace_re_eq_sum_diag hV]
  have e : star V * (X ^ k * Q) * V = (star V * X ^ k * V) * (star V * Q * V) := by
    calc star V * (X ^ k * Q) * V = star V * X ^ k * (V * star V) * Q * V := by
          rw [mem_unitaryGroup_iff.mp hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e, conj_eigen_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_mul, Complex.re_ofReal_mul]

theorem trace_pow_nonneg {X : Mat} (hX : X.PosSemidef) (n : ℕ) : 0 ≤ (X ^ n).trace.re := by
  rw [trace_pow_eq_sum hX.1]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hX.eigenvalues_nonneg i) n

/-- `0 ≤ tr(Pᵏ Q)` for `P, Q ⪰ 0` -/
theorem trace_pow_mul_nonneg {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (k : ℕ) :
    0 ≤ (P ^ k * Q).trace.re := by
  rw [trace_pow_mul_re hP.1]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hP.eigenvalues_nonneg i) k) (diag_conj_re_nonneg hQ _ i)

/-- `tr(P M) ≤ η tr P` for `P ⪰ 0` and `M ⪯ η` -/
theorem trace_mul_le_of_le {P M : Mat} (hP : P.PosSemidef) {η : ℝ}
    (hM : (η • (1 : Mat) - M).PosSemidef) : (P * M).trace.re ≤ η * P.trace.re := by
  have h := trace_pow_mul_nonneg hP hM 1
  rw [pow_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at h
  linarith

/-- `⟨v, M v⟩ ≤ η ⟨v, v⟩` for `M ⪯ η` -/
theorem quad_le_of_le {M : Mat} {η : ℝ} (hM : (η • (1 : Mat) - M).PosSemidef) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ η * (star v ⬝ᵥ v).re := by
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul] at h
  linarith

/-! ## Noise bound -/

/-- `⟨v, K M K† v⟩ = ⟨K†v, M K†v⟩` -/
theorem quad_kraus (K M : Mat) (v : Fin d → ℂ) :
    star v ⬝ᵥ ((K * M * Kᴴ) *ᵥ v) = star (Kᴴ *ᵥ v) ⬝ᵥ (M *ᵥ (Kᴴ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

theorem quad_kraus_sum {ι : Type*} [Fintype ι] (K : ι → Mat) (M : Mat) (v : Fin d → ℂ) :
    (star v ⬝ᵥ ((∑ i, K i * M * (K i)ᴴ) *ᵥ v)).re
      = ∑ i, (star ((K i)ᴴ *ᵥ v) ⬝ᵥ (M *ᵥ ((K i)ᴴ *ᵥ v))).re := by
  rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
  simp only [quad_kraus]

/-- **Noise bound.** For `𝒩(σ) = ∑ᵢ Kᵢ σ Kᵢ†` with `𝒩(1) = ∑ KᵢKᵢ† ⪯ η` (`h₁`) and `𝒩*(1) = ∑ Kᵢ†Kᵢ ⪯ η` (`h₂`):
`tr 𝒩(σ)ⁿ ≤ ηⁿ tr σⁿ` for `σ ⪰ 0`, `n ≥ 1`. -/
theorem noise_pow_le {ι : Type*} [Fintype ι] (K : ι → Mat) {σ : Mat} (hσ : σ.PosSemidef) {η : ℝ}
    (hη : 0 ≤ η) (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i, K i * σ * (K i)ᴴ) ^ n).trace.re ≤ η ^ n * (σ ^ n).trace.re := by
  set N := ∑ i, K i * σ * (K i)ᴴ with hNdef
  have hN : N.PosSemidef := posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  set V : Mat := (hN.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hN.1.eigenvectorUnitary).2
  set μ := hN.1.eigenvalues
  set Nn := ∑ i, K i * σ ^ n * (K i)ᴴ
  have hstep : ∀ j, μ j ^ n ≤ η ^ (n - 1) * ((star V * Nn * V) j j).re := by
    intro j
    set v : Fin d → ℂ := fun k => V k j
    have hvv : (star v ⬝ᵥ v).re = 1 := by
      have := diag_conj_eq_quad V 1 j
      rw [Matrix.mul_one, mem_unitaryGroup_iff'.mp hV, Matrix.one_mulVec] at this
      rw [← this]; simp
    set u : ι → Fin d → ℂ := fun i => (K i)ᴴ *ᵥ v
    have hμ : μ j = ∑ i, (star (u i) ⬝ᵥ (σ *ᵥ u i)).re := by
      have e := congrFun (congrFun (conj_eigen_pow hN.1 1) j) j
      rw [pow_one, diagonal_apply_eq, diag_conj_eq_quad] at e
      rw [← quad_kraus_sum, ← hNdef, e, pow_one, Complex.ofReal_re]
    have hc : ∑ i, (star (u i) ⬝ᵥ u i).re ≤ η := by
      have := quad_le_of_le h₁ v
      rw [hvv, mul_one] at this
      have e := quad_kraus_sum K 1 v
      simp only [Matrix.mul_one, Matrix.one_mulVec] at e
      rw [e] at this
      exact this
    have hb : ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re = ((star V * Nn * V) j j).re := by
      rw [diag_conj_eq_quad, quad_kraus_sum]
    have hquad : ∀ (Y : Mat), Y.PosSemidef → ∀ i, 0 ≤ (star (u i) ⬝ᵥ (Y *ᵥ u i)).re :=
      fun Y hY i => (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg (u i))).1
    have hc0 : ∀ i, 0 ≤ (star (u i) ⬝ᵥ u i).re := fun i => by
      simpa using hquad 1 PosSemidef.one i
    rw [hμ, ← hb]
    calc (∑ i, (star (u i) ⬝ᵥ (σ *ᵥ u i)).re) ^ n
        ≤ (∑ i, (star (u i) ⬝ᵥ u i).re) ^ (n - 1) * ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re :=
          pow_sum_le_of_pow_le _ _ _ (hquad σ hσ) hc0 (hquad _ (hσ.pow n)) hn
            fun i => peierls hσ (u i) hn
      _ ≤ η ^ (n - 1) * ∑ i, (star (u i) ⬝ᵥ ((σ ^ n) *ᵥ u i)).re :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hc0 i) hc _)
            (Finset.sum_nonneg fun i _ => hquad _ (hσ.pow n) i)
  have htrNn : Nn.trace.re ≤ η * (σ ^ n).trace.re := by
    have e : Nn.trace = (σ ^ n * ∑ i, (K i)ᴴ * K i).trace := by
      rw [Matrix.mul_sum, trace_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_cycle, trace_mul_comm]
    rw [e]
    exact trace_mul_le_of_le (hσ.pow n) h₂
  calc (N ^ n).trace.re = ∑ j, μ j ^ n := trace_pow_eq_sum hN.1 n
    _ ≤ ∑ j, η ^ (n - 1) * ((star V * Nn * V) j j).re := Finset.sum_le_sum fun j _ => hstep j
    _ = η ^ (n - 1) * Nn.trace.re := by rw [← Finset.mul_sum, ← trace_re_eq_sum_diag hV]
    _ ≤ η ^ (n - 1) * (η * (σ ^ n).trace.re) := mul_le_mul_of_nonneg_left htrNn (pow_nonneg hη _)
    _ = η ^ n * (σ ^ n).trace.re := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-! ## PSD Minkowski -/

/-- **PSD Minkowski**: `(tr(X+Y)ⁿ)^{1/n} ≤ (tr Xⁿ)^{1/n} + (tr Yⁿ)^{1/n}` for `X, Y ⪰ 0`, `n ≥ 1`. -/
theorem psd_minkowski {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    ((X + Y) ^ n).trace.re ^ (1 / (n : ℝ)) ≤
      (X ^ n).trace.re ^ (1 / (n : ℝ)) + (Y ^ n).trace.re ^ (1 / (n : ℝ)) := by
  have hS : (X + Y).PosSemidef := hX.add hY
  set V : Mat := (hS.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hS.1.eigenvectorUnitary).2
  set x : Fin d → ℝ := fun j => ((star V * X * V) j j).re
  set y : Fin d → ℝ := fun j => ((star V * Y * V) j j).re
  have hx0 : ∀ j, 0 ≤ x j := fun j => diag_conj_re_nonneg hX V j
  have hy0 : ∀ j, 0 ≤ y j := fun j => diag_conj_re_nonneg hY V j
  have hμ : ∀ j, hS.1.eigenvalues j = x j + y j := by
    intro j
    have e := congrFun (congrFun (conj_eigen_pow hS.1 1) j) j
    simp only [pow_one, diagonal_apply_eq, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply] at e
    have := congrArg Complex.re e
    rw [Complex.add_re, Complex.ofReal_re] at this
    exact this.symm
  have hsum : ((X + Y) ^ n).trace.re = ∑ j, (x j + y j) ^ (n : ℝ) := by
    rw [trace_pow_eq_sum hS.1]
    exact Finset.sum_congr rfl fun j _ => by rw [hμ, Real.rpow_natCast]
  have hle : ∀ (Z : Mat), Z.PosSemidef →
      ∑ j, ((star V * Z * V) j j).re ^ (n : ℝ) ≤ (Z ^ n).trace.re := by
    intro Z hZ
    rw [trace_re_eq_sum_diag hV]
    exact Finset.sum_le_sum fun j _ => by rw [Real.rpow_natCast]; exact peierls_diag hZ hV j hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key := Real.Lp_add_le_of_nonneg Finset.univ hn1 (fun j _ => hx0 j) (fun j _ => hy0 j)
  have hr : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [hsum]
  refine key.trans (add_le_add ?_ ?_)
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hx0 j) _) (hle X hX) hr
  · exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hy0 j) _) (hle Y hY) hr

/-- Minkowski with a common scale: `tr Xⁿ ≤ aⁿT`, `tr Yⁿ ≤ bⁿT` ⇒ `tr(X+Y)ⁿ ≤ (a+b)ⁿT`. -/
theorem psd_minkowski_le {X Y : Mat} (hX : X.PosSemidef) (hY : Y.PosSemidef) {n : ℕ} (hn : 1 ≤ n)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hXT : (X ^ n).trace.re ≤ a ^ n * T) (hYT : (Y ^ n).trace.re ≤ b ^ n * T) :
    ((X + Y) ^ n).trace.re ≤ (a + b) ^ n * T := by
  have hn0 : n ≠ 0 := by omega
  have hm := psd_minkowski hX hY hn
  rw [one_div] at hm
  have hroot : ∀ (Z : Mat), Z.PosSemidef → ∀ c : ℝ, 0 ≤ c → (Z ^ n).trace.re ≤ c ^ n * T →
      (Z ^ n).trace.re ^ ((n : ℝ)⁻¹) ≤ c * T ^ ((n : ℝ)⁻¹) := by
    intro Z hZ c hc hZT
    calc (Z ^ n).trace.re ^ ((n : ℝ)⁻¹) ≤ (c ^ n * T) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (trace_pow_nonneg hZ n) hZT (by positivity)
      _ = c * T ^ ((n : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hT, Real.pow_rpow_inv_natCast hc hn0]
  have h1 : ((X + Y) ^ n).trace.re ^ ((n : ℝ)⁻¹) ≤ (a + b) * T ^ ((n : ℝ)⁻¹) := by
    rw [add_mul]; exact hm.trans (add_le_add (hroot X hX a ha hXT) (hroot Y hY b hb hYT))
  have h0 := trace_pow_nonneg (hX.add hY) n
  calc ((X + Y) ^ n).trace.re = (((X + Y) ^ n).trace.re ^ ((n : ℝ)⁻¹)) ^ n :=
        (Real.rpow_inv_natCast_pow h0 hn0).symm
    _ ≤ ((a + b) * T ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h1 n
    _ = (a + b) ^ n * T := by rw [mul_pow, Real.rpow_inv_natCast_pow hT hn0]

/-! ## PSD Hölder pair -/

/-- **PSD Hölder pair, power form**: `(tr Pⁿ⁻¹Q)ⁿ ≤ (tr Pⁿ)ⁿ⁻¹ tr Qⁿ` for `P, Q ⪰ 0`, `n ≥ 1`. -/
theorem psd_holder_pow {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    (P ^ (n - 1) * Q).trace.re ^ n ≤ (P ^ n).trace.re ^ (n - 1) * (Q ^ n).trace.re := by
  set V : Mat := (hP.1.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := (hP.1.eigenvectorUnitary).2
  set lam := hP.1.eigenvalues
  have hl0 : ∀ j, 0 ≤ lam j := hP.eigenvalues_nonneg
  have hq0 : ∀ j, 0 ≤ ((star V * Q * V) j j).re := diag_conj_re_nonneg hQ V
  rw [trace_pow_mul_re hP.1 Q (n - 1), trace_pow_eq_sum hP.1 n]
  calc (∑ j, lam j ^ (n - 1) * ((star V * Q * V) j j).re) ^ n
      ≤ (∑ j, lam j ^ n) ^ (n - 1) * ∑ j, ((star V * Q * V) j j).re ^ n :=
        pow_sum_le_of_pow_le _ _ _ (fun j => mul_nonneg (pow_nonneg (hl0 j) _) (hq0 j))
          (fun j => pow_nonneg (hl0 j) _) (fun j => pow_nonneg (hq0 j) _) hn
          (fun j => le_of_eq (by ring))
    _ ≤ (∑ j, lam j ^ n) ^ (n - 1) * (Q ^ n).trace.re := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Finset.sum_nonneg fun j _ =>
          pow_nonneg (hl0 j) _) _)
        rw [trace_re_eq_sum_diag hV]
        exact Finset.sum_le_sum fun j _ => peierls_diag hQ hV j hn

/-- **PSD Hölder pair**: `tr(Pⁿ⁻¹Q) ≤ (tr Pⁿ)^{(n−1)/n} (tr Qⁿ)^{1/n}` for `P, Q ⪰ 0`, `n ≥ 1`. -/
theorem psd_holder_pair {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {n : ℕ} (hn : 1 ≤ n) :
    (P ^ (n - 1) * Q).trace.re ≤
      (P ^ n).trace.re ^ (((n : ℝ) - 1) / n) * (Q ^ n).trace.re ^ (1 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hx := trace_pow_mul_nonneg hP hQ (n - 1)
  have hA := trace_pow_nonneg hP n
  have hB := trace_pow_nonneg hQ n
  calc (P ^ (n - 1) * Q).trace.re = ((P ^ (n - 1) * Q).trace.re ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hx hn0).symm
    _ ≤ ((P ^ n).trace.re ^ (n - 1) * (Q ^ n).trace.re) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx n) (psd_holder_pow hP hQ hn) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow (pow_nonneg hA _) hB, ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul hA,
          one_div, Nat.cast_sub hn, Nat.cast_one, div_eq_mul_inv]

/-- Hölder pair with a common scale: `tr Pⁿ ≤ aⁿT`, `tr Qⁿ ≤ bⁿT` ⇒ `tr(Pⁿ⁻¹Q) ≤ aⁿ⁻¹ b T`. -/
theorem psd_holder_le {P Q : Mat} (hP : P.PosSemidef) (hQ : Q.PosSemidef) {n : ℕ} (hn : 1 ≤ n)
    {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hPT : (P ^ n).trace.re ≤ a ^ n * T) (hQT : (Q ^ n).trace.re ≤ b ^ n * T) :
    (P ^ (n - 1) * Q).trace.re ≤ a ^ (n - 1) * b * T := by
  have hx := trace_pow_mul_nonneg hP hQ (n - 1)
  have hA := trace_pow_nonneg hP n
  have hB := trace_pow_nonneg hQ n
  have h : (P ^ (n - 1) * Q).trace.re ^ n ≤ (a ^ (n - 1) * b * T) ^ n := by
    calc _ ≤ _ := psd_holder_pow hP hQ hn
      _ ≤ (a ^ n * T) ^ (n - 1) * (b ^ n * T) :=
          mul_le_mul (pow_le_pow_left₀ hA hPT _) hQT hB (by positivity)
      _ = (a ^ (n - 1) * b * T) ^ n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
  exact (pow_le_pow_iff_left₀ hx (by positivity) (by omega)).mp h

/-! ## Corollaries for the one-step expansion -/

/-- `tr (BσB†)ⁿ ≤ βⁿ tr σⁿ` when `BB† ⪯ β` and `B†B ⪯ β` (single-Kraus case of `noise_pow_le`). -/
theorem conj_pow_le (B : Mat) {σ : Mat} (hσ : σ.PosSemidef) {β : ℝ} (hβ : 0 ≤ β)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) : ((B * σ * Bᴴ) ^ n).trace.re ≤ β ^ n * (σ ^ n).trace.re := by
  simpa using noise_pow_le (fun _ : Unit => B) hσ hβ (by simpa using hB₁) (by simpa using hB₂) hn

/-- **Cross term** (plan §3 item 3): `0 ≤ tr((BσB†)ⁿ⁻¹ 𝒩(σ)) ≤ βⁿ⁻¹ η tr σⁿ`. -/
theorem noise_cross_le {ι : Type*} [Fintype ι] (K : ι → Mat) (B : Mat) {σ : Mat} (hσ : σ.PosSemidef)
    {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ((B * σ * Bᴴ) ^ (n - 1) * ∑ i, K i * σ * (K i)ᴴ).trace.re ∧
      ((B * σ * Bᴴ) ^ (n - 1) * ∑ i, K i * σ * (K i)ᴴ).trace.re ≤ β ^ (n - 1) * η * (σ ^ n).trace.re := by
  have hZ := hσ.mul_mul_conjTranspose_same B
  have hN : (∑ i, K i * σ * (K i)ᴴ).PosSemidef :=
    posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  exact ⟨trace_pow_mul_nonneg hZ hN _,
    psd_holder_le hZ hN hn hβ hη (trace_pow_nonneg hσ n) (conj_pow_le B hσ hβ hB₁ hB₂ hn)
      (noise_pow_le K hσ hη h₁ h₂ hn)⟩

/-- **Monitoring + noise** (plan §3 item 2): `tr(BσB† + s𝒩(σ))ⁿ ≤ (β + sη)ⁿ tr σⁿ` for `s ≥ 0`. -/
theorem noise_add_le {ι : Type*} [Fintype ι] (K : ι → Mat) (B : Mat) {σ : Mat} (hσ : σ.PosSemidef)
    {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (h₁ : (η • (1 : Mat) - ∑ i, K i * (K i)ᴴ).PosSemidef)
    (h₂ : (η • (1 : Mat) - ∑ i, (K i)ᴴ * K i).PosSemidef)
    (hB₁ : (β • (1 : Mat) - B * Bᴴ).PosSemidef) (hB₂ : (β • (1 : Mat) - Bᴴ * B).PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    ((B * σ * Bᴴ + s • ∑ i, K i * σ * (K i)ᴴ) ^ n).trace.re ≤ (β + s * η) ^ n * (σ ^ n).trace.re := by
  have hN : (∑ i, K i * σ * (K i)ᴴ).PosSemidef :=
    posSemidef_sum _ fun i _ => hσ.mul_mul_conjTranspose_same (K i)
  refine psd_minkowski_le (hσ.mul_mul_conjTranspose_same B) (hN.smul hs) hn hβ (mul_nonneg hs hη)
    (trace_pow_nonneg hσ n) (conj_pow_le B hσ hβ hB₁ hB₂ hn) ?_
  rw [smul_pow, trace_smul, Complex.smul_re, smul_eq_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (noise_pow_le K hσ hη h₁ h₂ hn) (pow_nonneg hs n)

end

end Rqc

end
