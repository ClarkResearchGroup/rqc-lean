import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.Positive.Loewner
import RqcLean.Matrix.HilbertSchmidt.Norm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The affine-invariant quadratic form `affSq X E = re tr(X⁻¹ E X⁻¹ E)`

Matrix-algebraic only.  Every estimate goes through the diagonal formula
`affSq X E = Σᵢⱼ |Fᵢⱼ|² /(xᵢ xⱼ)` for `X = V diag(x) Vᴴ`, `F = Vᴴ E V` (`affSq_diag_form`).
The Hilbert–Schmidt norm is `Rqc.frobSq`.

* `affSq_nonneg`, `diag_le_affSq`, `affSq_le_of_ge` (`X ⪰ c ⇒ affSq X E ≤ c⁻² ‖E‖²`), `affSq_congr`
  (congruence invariance), `frobSq_comm_le`, `frobSq_comm_le_of_bounds` (commutator estimate).
-/

noncomputable section

namespace Rqc

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `re tr(X⁻¹ E X⁻¹ E)` -/
noncomputable def affSq (X E : 𝕄) : ℝ := (trace (X⁻¹ * E * X⁻¹ * E)).re

theorem affSq_diag_form {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) {E : 𝕄} (hE : Eᴴ = E) :
    affSq (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ) E =
      ∑ i, ∑ j, ‖(Vᴴ * E * V) i j‖ ^ 2 / (x i * x j) := by
  have h1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hV
  set F : 𝕄 := Vᴴ * E * V with hFdef
  have hF : Fᴴ = F := by
    rw [hFdef]; simp [conjTranspose_mul, hE, Matrix.mul_assoc]
  set D : 𝕄 := diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) with hD
  have htr : trace ((V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ)⁻¹ * E *
      (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ)⁻¹ * E) = trace (D * F * D * F) := by
    rw [inv_diag hV (fun i => (hx i).ne'), ← hD]
    have : V * D * Vᴴ * E * (V * D * Vᴴ) * E = V * (D * F * D * (Vᴴ * E)) := by
      rw [hFdef]; simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm V, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [show Vᴴ * (E * V) = F from by rw [hFdef, Matrix.mul_assoc]]
  unfold affSq
  rw [htr, hD]
  have hji' : ∀ i j, F i j = star (F j i) := fun i j => by
    have := congrFun (congrFun hF i) j
    simpa [conjTranspose_apply] using this.symm
  have hji : ∀ i j, F j i = star (F i j) := fun i j => hji' j i
  have : trace (diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * F * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * F)
      = ∑ i, ∑ j, ((((x i)⁻¹ * (x j)⁻¹ * ‖F i j‖ ^ 2 : ℝ)) : ℂ) := by
    have hDFD : diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * F * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ))
        = Matrix.of fun i j => (((x i)⁻¹ : ℝ) : ℂ) * F i j * (((x j)⁻¹ : ℝ) : ℂ) := by
      ext i j; simp [diagonal_mul, mul_diagonal]
    rw [hDFD]
    simp only [trace, diag_apply, mul_apply, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hji i j]
    have hh : (F i j) * star (F i j) = ((‖F i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj']; simp
    push_cast at hh ⊢
    calc _ = (↑(x i))⁻¹ * (↑(x j))⁻¹ * (F i j * star (F i j)) := by ring
      _ = _ := by rw [hh]
  rw [this, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_re]
  field_simp

theorem affSq_nonneg {X E : 𝕄} (hX : X.PosDef) (hE : Eᴴ = E) : 0 ≤ affSq X E := by
  obtain ⟨V, hV, x, hx, rfl⟩ := exists_diag_pd hX
  rw [affSq_diag_form hV hx hE]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (mul_pos (hx i) (hx j)).le

theorem diag_le_affSq {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) {E : 𝕄} (hE : Eᴴ = E) :
    ∑ j, ‖(Vᴴ * E * V) j j‖ ^ 2 / x j ^ 2 ≤
      affSq (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ) E := by
  rw [affSq_diag_form hV hx hE]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Finset.single_le_sum (f := fun k => ‖(Vᴴ * E * V) j k‖ ^ 2 / (x j * x k))
    (fun k _ => div_nonneg (sq_nonneg _) (mul_pos (hx j) (hx k)).le) (Finset.mem_univ j)
  simpa [sq] using this

/-- `X ⪰ c` (Hermitian `X`, `c > 0`) gives `affSq X E ≤ c⁻² ‖E‖_HS²`. -/
theorem affSq_le_of_ge {X E : 𝕄} (hX : X.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hXc : (X - c • (1 : 𝕄)).PosSemidef) (hE : Eᴴ = E) :
    affSq X E ≤ (c⁻¹) ^ 2 * Rqc.frobSq E := by
  obtain ⟨V, hV, x, rfl⟩ : ∃ V : 𝕄, V ∈ unitaryGroup (Fin d) ℂ ∧ ∃ x : Fin d → ℝ,
      X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ :=
    ⟨_, (Matrix.IsHermitian.eigenvectorUnitary hX).2, _, spec_eq hX⟩
  have hxc : ∀ i, c ≤ x i := diag_ge_of_psd hV x c hXc
  have hx : ∀ i, 0 < x i := fun i => hc.trans_le (hxc i)
  rw [affSq_diag_form hV hx hE]
  have hF : Rqc.frobSq (Vᴴ * E * V) = Rqc.frobSq E := by
    rw [frobSq_mul_right hV, frobSq_mul_left (conjTranspose_mem_unitaryGroup hV)]
  rw [← hF, Rqc.frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [inv_pow, sq]
  exact inv_anti₀ (mul_pos hc hc) (mul_le_mul (hxc i) (hxc j) hc.le (hx i).le)

/-- congruence invariance -/
theorem affSq_congr {K : 𝕄} (hK : IsUnit K.det) (X E : 𝕄) :
    affSq (K * X * Kᴴ) (K * E * Kᴴ) = affSq X E := by
  have hKh : IsUnit (Kᴴ).det := by rw [det_conjTranspose]; exact hK.star
  have hKK : K⁻¹ * K = 1 := nonsing_inv_mul K hK
  have hKK' : K * K⁻¹ = 1 := mul_nonsing_inv K hK
  have hHH : Kᴴ * (Kᴴ)⁻¹ = 1 := mul_nonsing_inv _ hKh
  have hHH' : (Kᴴ)⁻¹ * Kᴴ = 1 := nonsing_inv_mul _ hKh
  have c1 : ∀ Y : 𝕄, K⁻¹ * (K * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, hKK, Matrix.one_mul]
  have c2 : ∀ Y : 𝕄, Kᴴ * ((Kᴴ)⁻¹ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]
  unfold affSq
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have : (Kᴴ)⁻¹ * (X⁻¹ * K⁻¹) * (K * E * Kᴴ) * ((Kᴴ)⁻¹ * (X⁻¹ * K⁻¹)) * (K * E * Kᴴ) =
      (Kᴴ)⁻¹ * (X⁻¹ * E * X⁻¹ * E) * Kᴴ := by
    simp only [Matrix.mul_assoc, c1, c2]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hHH, Matrix.one_mul]

/-- commutator estimate: `‖[Q, C]‖_HS ≤ 2 ε ‖Q‖_HS` when `C = V diag(γ) Vᴴ`, `|γ| ≤ ε`. -/
theorem frobSq_comm_le {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {γ : Fin d → ℝ} {ε : ℝ}
    (hγ : ∀ i, |γ i| ≤ ε) (Q : 𝕄) :
    Rqc.frobSq (Q * (V * diagonal (fun i => ((γ i : ℝ) : ℂ)) * Vᴴ) -
        (V * diagonal (fun i => ((γ i : ℝ) : ℂ)) * Vᴴ) * Q) ≤ (2 * ε) ^ 2 * Rqc.frobSq Q := by
  have h1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hV
  have h2 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  set Γ : 𝕄 := diagonal (fun i => ((γ i : ℝ) : ℂ)) with hΓ
  set N : 𝕄 := Vᴴ * Q * V with hN
  have c1 : ∀ Y : 𝕄, V * (Vᴴ * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have key : Q * (V * Γ * Vᴴ) - (V * Γ * Vᴴ) * Q = V * (N * Γ - Γ * N) * Vᴴ := by
    rw [hN]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, c1]
    simp only [h2, Matrix.mul_one]
  rw [key, frobSq_mul_right (conjTranspose_mem_unitaryGroup hV), frobSq_mul_left hV]
  have hNf : Rqc.frobSq N = Rqc.frobSq Q := by
    rw [hN, frobSq_mul_right hV, frobSq_mul_left (conjTranspose_mem_unitaryGroup hV)]
  rw [← hNf, Rqc.frobSq, Rqc.frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hent : (N * Γ - Γ * N) i j = N i j * (((γ j - γ i : ℝ)) : ℂ) := by
    simp [hΓ, Matrix.sub_apply, mul_diagonal, diagonal_mul]; ring
  rw [hent, norm_mul, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := (abs_sub _ _).trans (add_le_add (hγ j) (hγ i))
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2

/-- commutator estimate, Hermitian form: `‖[Q, C]‖_HS ≤ 2 ε ‖Q‖_HS` for Hermitian `C` with `−ε ⪯ C ⪯ ε`. -/
theorem frobSq_comm_le_of_bounds {C : 𝕄} {ε : ℝ} (hC : Cᴴ = C)
    (hup : (ε • (1 : 𝕄) - C).PosSemidef) (hlo : (ε • (1 : 𝕄) + C).PosSemidef) (Q : 𝕄) :
    Rqc.frobSq (Q * C - C * Q) ≤ (2 * ε) ^ 2 * Rqc.frobSq Q := by
  have hCe := spec_eq (show C.IsHermitian from hC)
  have hVu := (Matrix.IsHermitian.eigenvectorUnitary (show C.IsHermitian from hC)).2
  have hγ : ∀ i, |Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC) i| ≤ ε := by
    intro i
    have hd := diag_le_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
      ε (by rw [← hCe]; exact hup) i
    have hd2 := diag_ge_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
      (-ε) (by
        rw [← hCe]
        have : C - (-ε) • (1 : 𝕄) = ε • (1 : 𝕄) + C := by rw [neg_smul, sub_neg_eq_add, add_comm]
        rw [this]; exact hlo) i
    exact abs_le.mpr ⟨hd2, hd⟩
  have := frobSq_comm_le hVu hγ Q
  rw [← hCe] at this
  exact this

end

end Rqc

end
