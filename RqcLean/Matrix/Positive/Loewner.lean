import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.Eigenvalues.TracePower
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Loewner-order micro-lemmas

Loewner order is never the matrix `≤`: it is `(B - A).PosSemidef`, `(c • 1 - H).PosSemidef`, `(H + c • 1).PosSemidef`.

* quadratic forms: `vecNormSq`, `re_quad_*`, `psd_of_re`, `re_dot_self`;
* eigen/diagonal bounds: `psd_sub_of_eig_ge`, `psd_sub_of_eig_le` (`λᵢ ≥ c ⇒ H − c ⪰ 0`, `λᵢ ≤ c ⇒ c − H ⪰ 0`), `eig_conj_add_smul`, `eig_conj_smul_sub`, `eig_abs_le`, `le_eigenvalues`, `diag_ge_of_psd`,
  `diag_le_of_psd`, `diag_conj_bounds`, `posDef_shift`, `posDef_one_add`, `posDef_mem_specIn`, `specIn_posDef`;
* `exists_pos_posSemidef_sub_smul_one_of_posDef`: `X ≻ 0 → ∃ r > 0, X − r ⪰ 0` (any finite index type), and the converse
  `posDef_of_posSemidef_sub_smul_one`; `StrongKDesign.posDef_sum_smul_one`: a finite convex combination of positive
  definite matrices is positive definite; `StrongKDesign.posSemidef_one_sub_of_proj`: `1 − P ⪰ 0` for an orthogonal
  projection `P`;
* squares and traces: `sq_le_of_bounds` (`−c ⪯ H ⪯ c ⇒ H² ⪯ c²`), `sq_le_of_abs_le`, `herm_sq_bounds`,
  `re_trace_nonneg`, `re_trace_smul_one`, `abs_re_trace_mul_le_of_bounds`, `re_trace_sq_le`, `trace_re_pos`,
  `trace_re_smul_sub`, `trace_re_sub_smul`; `abs_re_quad_le` (Cauchy-Schwarz `|re ⟨x, E x⟩| ≤ hs E ‖x‖²`).
-/

noncomputable section

namespace Rqc

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Quadratic-form toolkit -/

/-- squared Euclidean norm of a vector -/
def vecNormSq (x : Fin d → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem vecNormSq_nonneg (x : Fin d → ℂ) : 0 ≤ Rqc.vecNormSq x := sum_norm_sq_nonneg x

/-- `re ⟨x, x⟩ = ‖x‖²` -/
theorem re_dot_self (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = Rqc.vecNormSq x :=
  re_star_dotProduct_self x

theorem re_quad_one (x : Fin d → ℂ) : (star x ⬝ᵥ ((1 : Mat) *ᵥ x)).re = Rqc.vecNormSq x := by
  rw [one_mulVec, re_dot_self]

theorem quad_congr (K M : Mat) (x : Fin d → ℂ) :
    star x ⬝ᵥ ((Kᴴ * M * K) *ᵥ x) = star (K *ᵥ x) ⬝ᵥ (M *ᵥ (K *ᵥ x)) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

/-- an isometry `Kᴴ K = 1` preserves `‖x‖²` -/
theorem vecNormSq_mulVec_of_isometry {K : Mat} (hK : Kᴴ * K = 1) (x : Fin d → ℂ) :
    Rqc.vecNormSq (K *ᵥ x) = Rqc.vecNormSq x :=
  sum_norm_sq_mulVec_of_isometry K hK x

theorem re_quad_sub (M N : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((M - N) *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re - (star x ⬝ᵥ (N *ᵥ x)).re := by
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

theorem re_quad_add (M N : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((M + N) *ᵥ x)).re = (star x ⬝ᵥ (M *ᵥ x)).re + (star x ⬝ᵥ (N *ᵥ x)).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]

theorem re_quad_smul (c : ℝ) (M : Mat) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((c • M) *ᵥ x)).re = c * (star x ⬝ᵥ (M *ᵥ x)).re := by
  rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem re_quad_nonneg {M : Mat} (h : M.PosSemidef) (x : Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.1 (h.dotProduct_mulVec_nonneg x)).1

theorem psd_of_re {M : Mat} (hM : M.IsHermitian) (h : ∀ x, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun x =>
    Complex.nonneg_iff.2 ⟨h x, (hM.im_star_dotProduct_mulVec_self x).symm⟩

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## `−δ ⪯ Ξ ⪯ δ ⇒ tr(ρ Ξ²) ≤ δ²` -/

theorem isHermitian_real_smul_one (c : ℝ) : (c • (1 : Mat)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]

/-- diagonal of `Vᴴ (Ξ + c I) V` in the eigenbasis of `Ξ` -/
theorem eig_conj_add_smul {Ξ : Mat} (hΞ : Ξ.IsHermitian) (c : ℝ) (j : Fin d) :
    (((hΞ.eigenvectorUnitary : Mat)ᴴ * (Ξ + c • (1 : Mat)) *
      (hΞ.eigenvectorUnitary : Mat)) j j).re = hΞ.eigenvalues j + c := by
  rw [Matrix.mul_add, Matrix.add_mul, eig_conj_self hΞ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eig_unitary hΞ]
  simp

theorem eig_conj_smul_sub {Ξ : Mat} (hΞ : Ξ.IsHermitian) (c : ℝ) (j : Fin d) :
    (((hΞ.eigenvectorUnitary : Mat)ᴴ * (c • (1 : Mat) - Ξ) *
      (hΞ.eigenvectorUnitary : Mat)) j j).re = c - hΞ.eigenvalues j := by
  rw [Matrix.mul_sub, Matrix.sub_mul, eig_conj_self hΞ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eig_unitary hΞ]
  simp

end

section
open Matrix
open scoped ComplexOrder MatrixOrder
variable {d : ℕ} {ι : Type*} [Fintype ι]

/-! ## Trace inequalities for positive semidefinite matrices -/

/-- `-c ⪯ H ⪯ c` implies `H² ⪯ c²` -/
theorem sq_le_of_bounds {H : Matrix (Fin d) (Fin d) ℂ} {c : ℝ} (hlo : (H + c • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef) : ((c ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) - H * H).PosSemidef := by
  have e : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - H) * (H + c • (1 : Matrix (Fin d) (Fin d) ℂ)) = (c ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ) - H * H := by
    simp only [Matrix.mul_add, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, Matrix.one_mul]
    module
  have hc1 : Commute (c • (1 : Matrix (Fin d) (Fin d) ℂ)) H := (Commute.one_left H).smul_left c
  have hc : Commute (c • (1 : Matrix (Fin d) (Fin d) ℂ) - H) (H + c • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
    (hc1.sub_left (Commute.refl H)).add_right
      (Commute.sub_left (Commute.refl (c • (1 : Matrix (Fin d) (Fin d) ℂ))) hc1.symm)
  have h := Commute.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hhi)
    (Matrix.nonneg_iff_posSemidef.2 hlo) hc
  rw [e] at h
  exact Matrix.nonneg_iff_posSemidef.1 h

theorem re_trace_nonneg {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.mp hP.trace_nonneg).1

theorem re_trace_smul_one (c : ℝ) : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).trace.re = c * d := by
  simp [Matrix.trace_smul]

/-- `-c ⪯ H ⪯ c`, `Q ⪰ 0` imply `|re tr(HQ)| ≤ c · re tr Q` -/
theorem abs_re_trace_mul_le_of_bounds {H Q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ} (hlo : (H + c • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef) (hQ : Q.PosSemidef) :
    |(H * Q).trace.re| ≤ c * Q.trace.re := by
  have h1 := Rqc.re_trace_mul_nonneg hhi hQ
  have h2 := Rqc.re_trace_mul_nonneg hlo hQ
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, smul_mul_assoc,
    Matrix.one_mul, Matrix.trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re,
    smul_eq_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- `-c ⪯ H ⪯ c` implies `tr H² ≤ d c²` -/
theorem re_trace_sq_le {H : Matrix (Fin d) (Fin d) ℂ} {c : ℝ} (hlo : (H + c • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hhi : (c • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef) : (H * H).trace.re ≤ d * c ^ 2 := by
  have h := re_trace_nonneg (sq_le_of_bounds hlo hhi)
  rw [Matrix.trace_sub, Complex.sub_re, re_trace_smul_one] at h
  linarith

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem sq_le_of_abs_le {Ξ ρ : Mat} {δ : ℝ} (hlo : (Ξ + δ • (1 : Mat)).PosSemidef)
    (hhi : (δ • (1 : Mat) - Ξ).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) :
    (ρ * (Ξ * Ξ)).trace.re ≤ δ ^ 2 := by
  have h := Rqc.re_trace_mul_nonneg hρ (sq_le_of_bounds hlo hhi)
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, htr] at h
  linarith

end

section
open MeasureTheory Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem posDef_mem_specIn {X : Mat} (hX : X.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ X ∈ Rqc.specIn a b := by
  obtain ⟨V, hV, x, hx, rfl⟩ := exists_diag_pd hX
  set a : ℝ := (1 + ∑ i, (x i)⁻¹)⁻¹
  set b : ℝ := ∑ i, x i
  have hs0 : 0 ≤ ∑ i, (x i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hx i)).le
  have ha : 0 < a := inv_pos.2 (by linarith)
  have hai : ∀ i, a ≤ x i := by
    intro i
    have h1 : (x i)⁻¹ ≤ 1 + ∑ j, (x j)⁻¹ := by
      have := Finset.single_le_sum (f := fun j => (x j)⁻¹)
        (fun j _ => (inv_pos.2 (hx j)).le) (Finset.mem_univ i)
      linarith
    have := inv_anti₀ (inv_pos.2 (hx i)) h1
    rwa [inv_inv] at this
  have hbi : ∀ i, x i ≤ b := fun i =>
    Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ i)
  have hVs : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  have hdiag : ∀ c : ℝ, V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ - c • (1 : Mat)
      = V * diagonal (fun i => (((x i - c) : ℝ) : ℂ)) * Vᴴ := by
    intro c
    have : diagonal (fun i => (((x i - c) : ℝ) : ℂ)) =
        diagonal (fun i => ((x i : ℝ) : ℂ)) - c • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVs]
  have hdiag' : ∀ c : ℝ, c • (1 : Mat) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ
      = V * diagonal (fun i => (((c - x i) : ℝ) : ℂ)) * Vᴴ := by
    intro c
    have : diagonal (fun i => (((c - x i) : ℝ) : ℂ)) =
        c • (1 : Mat) - diagonal (fun i => ((x i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVs]
  have psd : ∀ y : Fin d → ℝ, (∀ i, 0 ≤ y i) →
      (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * Vᴴ).PosSemidef := by
    intro y hy
    have hD : (diagonal (fun i => ((y i : ℝ) : ℂ))).PosSemidef := by
      refine PosSemidef.diagonal ?_
      intro i; exact Complex.zero_le_real.mpr (hy i)
    exact hD.mul_mul_conjTranspose_same V
  have hlo := psd _ (fun i => sub_nonneg.2 (hai i))
  have hhi := psd _ (fun i => sub_nonneg.2 (hbi i))
  rw [← hdiag] at hlo
  rw [← hdiag'] at hhi
  refine ⟨a, b, ha, hX.1, fun y => ?_⟩
  have h1 := re_quad_nonneg hlo y
  have h2 := re_quad_nonneg hhi y
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h1
  rw [re_quad_sub, re_quad_smul, re_quad_one] at h2
  rw [re_dot_self]
  constructor <;> linarith

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

theorem specIn_posDef {a b : ℝ} (ha : 0 < a) {X : Mat} (hX : X ∈ Rqc.specIn a b) :
    X.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hX.1, fun x hx => ?_⟩
  have h := (hX.2 x).1
  have hxx : 0 < (star x ⬝ᵥ x).re := by
    have : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
    exact (Complex.pos_iff.mp this).1
  have hre : 0 < (star x ⬝ᵥ X *ᵥ x).re := lt_of_lt_of_le (mul_pos ha hxx) h
  have him : (star x ⬝ᵥ X *ᵥ x).im = 0 := by
    have := hX.1.im_star_dotProduct_mulVec_self x
    simpa using this
  exact Complex.pos_iff.mpr ⟨hre, him.symm⟩

end

section
open Matrix MeasureTheory Set
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- `H - c ⪰ 0 ⇒` all eigenvalues `≥ c` -/
theorem le_eigenvalues {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : (H - c • (1 : Mat)).PosSemidef) (k : Fin d) : c ≤ hH.eigenvalues k := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have h1 := h.conjTranspose_mul_mul_same V
  have e : Vᴴ * (H - c • (1 : Mat)) * V
      = diagonal (fun i => (hH.eigenvalues i : ℂ)) - c • (1 : Mat) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, eig_conj_self hH, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, eig_unitary hH]
  rw [e] at h1
  have := h1.diag_nonneg (i := k)
  simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq] at this
  have := Complex.nonneg_iff.mp this
  simp at this
  exact this

/-- `H - c ⪰ 0`, `c + u > 0 ⇒ H + u ≻ 0` -/
theorem posDef_shift {H : Mat} {c u : ℝ} (h : (H - c • (1 : Mat)).PosSemidef) (hcu : 0 < c + u) :
    (H + u • (1 : Mat)).PosDef := by
  have e : H + u • (1 : Mat) = (H - c • (1 : Mat)) + (c + u) • (1 : Mat) := by
    rw [add_smul]; abel
  rw [e]
  exact PosDef.posSemidef_add h (PosDef.one.smul hcu)

/-- `C ⪰ −ε` with `ε < 1` gives `1 + C ≻ 0` -/
theorem posDef_one_add {C : Mat} {ε : ℝ} (hε : ε < 1) (hlo : (C + ε • (1 : Mat)).PosSemidef) :
    (1 + C).PosDef := by
  have h := posDef_shift (H := C) (c := -ε) (u := 1) (by simpa [sub_eq_add_neg] using hlo)
    (by linarith)
  simpa [add_comm] using h

/-- eigenvalue bounds from `−ε ⪯ C ⪯ ε` -/
theorem eig_abs_le {C : Mat} (hC : C.IsHermitian) {ε : ℝ} (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) (i : Fin d) :
    -ε ≤ hC.eigenvalues i ∧ hC.eigenvalues i ≤ ε := by
  have h1 := (Complex.nonneg_iff.mp ((hlo.conjTranspose_mul_mul_same
    (hC.eigenvectorUnitary : Mat)).diag_nonneg (i := i))).1
  have h2 := (Complex.nonneg_iff.mp ((hhi.conjTranspose_mul_mul_same
    (hC.eigenvectorUnitary : Mat)).diag_nonneg (i := i))).1
  have e1 := eig_conj_add_smul hC ε i
  have e2 := eig_conj_smul_sub hC ε i
  rw [e1] at h1; rw [e2] at h2
  constructor <;> linarith

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- nonnegativity of the diagonal of a PSD diagonalised matrix -/
theorem psd_diag_nonneg {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) (y : Fin d → ℝ)
    (h : (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * Vᴴ).PosSemidef) (i : Fin d) :
    0 ≤ y i := by
  have h1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hV
  have h2 := h.conjTranspose_mul_mul_same V
  have : Vᴴ * (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * Vᴴ) * V =
      diagonal (fun i => ((y i : ℝ) : ℂ)) := by
    have h1' : Vᴴ * V = 1 := h1
    calc _ = (Vᴴ * V) * diagonal (fun i => ((y i : ℝ) : ℂ)) * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1']; simp
  rw [this, posSemidef_diagonal_iff] at h2
  have := h2 i
  simpa using this

/-- Loewner lower bound `X ⪰ c` transfers to the diagonal. -/
theorem diag_ge_of_psd {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) (c : ℝ)
    (h : (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ - c • (1 : 𝕄)).PosSemidef) (i : Fin d) :
    c ≤ x i := by
  have h2 : V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ - c • (1 : 𝕄) =
      V * diagonal (fun i => (((x i - c : ℝ)) : ℂ)) * Vᴴ := by
    have h1 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
    have hd : diagonal (fun i => (((x i - c : ℝ)) : ℂ)) =
        diagonal (fun i => ((x i : ℝ) : ℂ)) - (c : ℂ) • (1 : 𝕄) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
    simp [Complex.coe_smul]
  rw [h2] at h
  have := psd_diag_nonneg hV _ h i
  linarith

/-- Loewner upper bound `X ⪯ c` transfers to the diagonal. -/
theorem diag_le_of_psd {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) (c : ℝ)
    (h : (c • (1 : 𝕄) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ).PosSemidef)
    (i : Fin d) : x i ≤ c := by
  have h2 : c • (1 : 𝕄) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ =
      V * diagonal (fun i => (((c - x i : ℝ)) : ℂ)) * Vᴴ := by
    have h1 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
    have hd : diagonal (fun i => (((c - x i : ℝ)) : ℂ)) =
        (c : ℂ) • (1 : 𝕄) - diagonal (fun i => ((x i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
    simp [Complex.coe_smul]
  rw [h2] at h
  have := psd_diag_nonneg hV _ h i
  linarith

end

section
open Matrix BigOperators ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Loewner sandwich `a X ⪯ Y ⪯ b X` ⇒ bounds on diagonal entries after any congruence `V`. -/
theorem diag_conj_bounds {m : Type*} [Fintype m] {X Y : Matrix n n ℂ} {a b : ℝ}
    (ha : (Y - a • X).PosSemidef) (hb : (b • X - Y).PosSemidef) (V : Matrix n m ℂ) (j : m) :
    a * ((Vᴴ * X * V) j j).re ≤ ((Vᴴ * Y * V) j j).re ∧
      ((Vᴴ * Y * V) j j).re ≤ b * ((Vᴴ * X * V) j j).re := by
  have h1 := ((ha.conjTranspose_mul_mul_same V).diag_nonneg (i := j))
  have h2 := ((hb.conjTranspose_mul_mul_same V).diag_nonneg (i := j))
  have e1 : Vᴴ * (Y - a • X) * V = Vᴴ * Y * V - a • (Vᴴ * X * V) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Vᴴ * (b • X - Y) * V = b • (Vᴴ * X * V) - Vᴴ * Y * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e1] at h1
  rw [e2] at h2
  have r1 := (Complex.nonneg_iff.1 h1).1
  have r2 := (Complex.nonneg_iff.1 h2).1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at r1 r2
  constructor <;> linarith

end

section
open Matrix BigOperators
open scoped ComplexOrder

/-! ## One-sided Loewner bound -/

theorem trace_re_pos {d : ℕ} (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    0 < X.trace.re := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (Complex.pos_iff.mp hX.trace_pos).1

theorem trace_re_smul_sub {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} {a : ℝ}
    (h : (Y - a • X).PosSemidef) : a * X.trace.re ≤ Y.trace.re := by
  have := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at this
  linarith

theorem trace_re_sub_smul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} {b : ℝ}
    (h : (b • X - Y).PosSemidef) : Y.trace.re ≤ b * X.trace.re := by
  have := (Complex.nonneg_iff.mp h.trace_nonneg).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul] at this
  linarith

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Loewner bounds -/

/-- **Squares of Hermitian matrices**: `a ⪯ H ⪯ b` and `lo ≤ x² ≤ hi` on `[a, b]` ⇒ `lo ⪯ H² ⪯ hi`. -/
theorem herm_sq_bounds {H : Mat} (hH : H.IsHermitian) {a b lo hi : ℝ}
    (hlo : (H - a • (1 : Mat)).PosSemidef) (hhi : (b • (1 : Mat) - H).PosSemidef)
    (hp : ∀ x : ℝ, a ≤ x → x ≤ b → lo ≤ x ^ 2 ∧ x ^ 2 ≤ hi) :
    (H * H - lo • (1 : Mat)).PosSemidef ∧ (hi • (1 : Mat) - H * H).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  set lam := hH.eigenvalues
  have hV1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup (hH.eigenvectorUnitary).2
  have hV2 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup (hH.eigenvectorUnitary).2
  have hHeq : H = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ := Rqc.spec_eq hH
  have hD : Vᴴ * H * V = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    have := conj_eigen_pow hH 1
    simpa only [pow_one] using this
  -- eigenvalues in `[a, b]`
  have hconj : ∀ c : ℝ, Vᴴ * (c • (1 : Mat)) * V = c • (1 : Mat) := by
    intro c; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV1]
  have hab : ∀ i, a ≤ lam i ∧ lam i ≤ b := by
    intro i
    have h1 := diag_conj_re_nonneg hlo V i
    have h2 := diag_conj_re_nonneg hhi V i
    rw [Matrix.mul_sub, Matrix.sub_mul, hD, hconj] at h1
    rw [Matrix.mul_sub, Matrix.sub_mul, hD, hconj] at h2
    simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.ofReal_re, Complex.real_smul, mul_one] at h1 h2
    constructor <;> linarith
  have hsq : H * H = V * diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    rw [hHeq]
    calc V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ *
          (V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ)
        = V * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Vᴴ * V) *
          diagonal (fun i => ((lam i : ℝ) : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hV1, Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
  have hone : ∀ c : ℝ, c • (1 : Mat) = V * diagonal (fun _ => ((c : ℝ) : ℂ)) * Vᴴ := by
    intro c
    have : diagonal (fun _ => ((c : ℝ) : ℂ)) = c • (1 : Mat) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2]
  have hpsd : ∀ g : Fin d → ℝ, (∀ i, 0 ≤ g i) →
      (V * diagonal (fun i => ((g i : ℝ) : ℂ)) * Vᴴ).PosSemidef := by
    intro g hg
    exact (PosSemidef.diagonal (d := fun i => ((g i : ℝ) : ℂ)) (fun i => by
      simp only [Pi.zero_apply]; exact_mod_cast hg i)).mul_mul_conjTranspose_same V
  constructor
  · have e : H * H - lo • (1 : Mat) = V * diagonal (fun i => ((lam i ^ 2 - lo : ℝ) : ℂ)) * Vᴴ := by
      rw [hsq, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext i; push_cast; ring
    rw [e]; exact hpsd _ fun i => by linarith [(hp _ (hab i).1 (hab i).2).1]
  · have e : hi • (1 : Mat) - H * H = V * diagonal (fun i => ((hi - lam i ^ 2 : ℝ) : ℂ)) * Vᴴ := by
      rw [hsq, hone, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      congr 3; funext i; push_cast; ring
    rw [e]; exact hpsd _ fun i => by linarith [(hp _ (hab i).1 (hab i).2).2]

/-! ## Eigenvalue bounds to Loewner bounds, and the Cauchy-Schwarz quadratic-form bound -/

/-- `λᵢ(H) ≥ c` for all `i` gives `H − c ⪰ 0` -/
theorem psd_sub_of_eig_ge {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, c ≤ hH.eigenvalues i) : (H - c • (1 : Mat)).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  have e : H - c • (1 : Mat) =
      V * diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((hH.eigenvalues i - c : ℝ)) : ℂ)) =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

/-- `λᵢ(H) ≤ c` for all `i` gives `c − H ⪰ 0` -/
theorem psd_sub_of_eig_le {H : Mat} (hH : H.IsHermitian) {c : ℝ}
    (h : ∀ i, hH.eigenvalues i ≤ c) : (c • (1 : Mat) - H).PosSemidef := by
  set V : Mat := (hH.eigenvectorUnitary : Mat)
  have hV : V ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have h1 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  have e : c • (1 : Mat) - H =
      V * diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) * Vᴴ := by
    have hd : diagonal (fun i => (((c - hH.eigenvalues i : ℝ)) : ℂ)) =
        (c : ℂ) • (1 : Mat) - diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      h1]
    conv_lhs => rw [spec_eq hH]
    simp [Complex.coe_smul, V]
  rw [e]
  refine PosSemidef.mul_mul_conjTranspose_same ?_ V
  rw [posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

/-- Cauchy–Schwarz: `|re ⟨x, E x⟩| ≤ ‖E‖_HS ‖x‖²`. -/
theorem abs_re_quad_le (E : Mat) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ (E *ᵥ x)).re| ≤ hs E * Rqc.vecNormSq x := by
  have h1 : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
    exact le_of_eq (by ring)
  have h2 : ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖) ≤ hs E * Rqc.vecNormSq x := by
    calc ∑ i, ∑ j, ‖E i j‖ * (‖x i‖ * ‖x j‖)
        = ∑ p ∈ Finset.univ ×ˢ Finset.univ,
            (fun p : Fin d × Fin d => ‖E p.1 p.2‖) p *
              (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p := by
          rw [Finset.sum_product]
      _ ≤ Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, (fun p : Fin d × Fin d => ‖E p.1 p.2‖) p ^ 2) *
            Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ,
              (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = hs E * Rqc.vecNormSq x := by
          congr 1
          · rw [hs, Rqc.frobSq, Finset.sum_product]
          · have : ∑ p ∈ Finset.univ ×ˢ Finset.univ,
                (fun p : Fin d × Fin d => ‖x p.1‖ * ‖x p.2‖) p ^ 2 = Rqc.vecNormSq x ^ 2 := by
              rw [Finset.sum_product, Rqc.vecNormSq, sq (∑ i, ‖x i‖ ^ 2), Finset.sum_mul_sum]
              simp only [mul_pow]
            rw [this, Real.sqrt_sq (vecNormSq_nonneg x)]
  exact (Complex.abs_re_le_norm _).trans (h1.trans h2)

end

/-! ## Strictly positive matrices dominate a positive multiple of the identity -/

section PosDef
open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- A positive definite matrix dominates a positive multiple of the identity: `X ≻ 0 → ∃ r > 0, X − r ⪰ 0`. -/
theorem exists_pos_posSemidef_sub_smul_one_of_posDef {X : Matrix n n ℂ} (hX : X.PosDef) :
    ∃ r : ℝ, 0 < r ∧ (X - r • (1 : Matrix n n ℂ)).PosSemidef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, one_pos, ?_⟩
    have h0 : X - (1 : ℝ) • (1 : Matrix n n ℂ) = 0 := by
      ext i
      exact isEmptyElim i
    rw [h0]
    exact PosSemidef.zero
  · obtain ⟨r, hr, hle⟩ := (CFC.exists_pos_algebraMap_le_iff X hX.isHermitian.isSelfAdjoint).2
      fun x hx => hX.isStrictlyPositive.spectrum_pos hx
    refine ⟨r, hr, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hle
    exact Matrix.le_iff.1 hle

omit [Fintype n] in
/-- `X − c ⪰ 0` with `c > 0` gives `X ≻ 0`. -/
theorem posDef_of_posSemidef_sub_smul_one {X : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : (X - (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) : X.PosDef := by
  rw [Complex.coe_smul] at h
  have e : X = (X - c • (1 : Matrix n n ℂ)) + c • (1 : Matrix n n ℂ) := (sub_add_cancel _ _).symm
  rw [e]
  exact Matrix.PosDef.posSemidef_add h (Matrix.PosDef.one.smul hc)

end PosDef

end Rqc

/-! ## Convex combinations and projections -/

namespace StrongKDesign

open Matrix
open scoped ComplexOrder

/-- A finite convex combination of positive definite matrices (zero weights allowed) is positive definite. -/
theorem posDef_sum_smul_one {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (xs : κ → Matrix ι ι ℂ) (hc : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    (hx : ∀ i ∈ s, (xs i).PosDef) : (∑ i ∈ s, c i • xs i).PosDef := by
  classical
  obtain ⟨i0, hi0, hci0⟩ : ∃ i ∈ s, c i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hc1
    exact zero_ne_one hc1
  have hpos : 0 < c i0 := lt_of_le_of_ne (hc i0 hi0) (Ne.symm hci0)
  rw [← Finset.add_sum_erase s _ hi0]
  exact ((hx i0 hi0).smul hpos).add_posSemidef
    (posSemidef_sum _ fun i hi =>
      (hx i (Finset.mem_of_mem_erase hi)).posSemidef.smul (hc i (Finset.mem_of_mem_erase hi)))

section Proj

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a Hermitian idempotent `P`, `1 − P` is positive semidefinite. -/
theorem posSemidef_one_sub_of_proj {P : Matrix κ κ ℂ} (hh : Pᴴ = P) (hP : P * P = P) : (1 - P).PosSemidef := by
  have : (1 - P) = (1 - P)ᴴ * (1 - P) := by
    rw [conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, hP]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

end Proj

end StrongKDesign

end
