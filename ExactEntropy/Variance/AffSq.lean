import ExactEntropy.Walk.Process
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# The affine-invariant quadratic form `affSq X E = re tr(X⁻¹ E X⁻¹ E)`

Matrix-algebraic only.  Every estimate goes through the diagonal formula
`affSq X E = Σᵢⱼ |Fᵢⱼ|² /(xᵢ xⱼ)` for `X = V diag(x) Vᴴ`, `F = Vᴴ E V`.
The Hilbert–Schmidt norm is `Walk.frobSq` (`hs = √frobSq`).
-/

open Matrix
open scoped ComplexOrder

namespace Variance

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `re tr(X⁻¹ E X⁻¹ E)` -/
noncomputable def affSq (X E : 𝕄) : ℝ := (trace (X⁻¹ * E * X⁻¹ * E)).re

/-- Hilbert–Schmidt norm -/
noncomputable def hs (E : 𝕄) : ℝ := Real.sqrt (Walk.frobSq E)

theorem hs_sq (E : 𝕄) : hs E ^ 2 = Walk.frobSq E :=
  Real.sq_sqrt (Walk.frobSq_nonneg E)

theorem hs_nonneg (E : 𝕄) : 0 ≤ hs E := Real.sqrt_nonneg _

/-! ## Frobenius norm facts -/

theorem trace_conjTranspose_mul_self_eq (M : 𝕄) :
    trace (Mᴴ * M) = ((Walk.frobSq M : ℝ) : ℂ) := by
  unfold Walk.frobSq
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, RCLike.star_def]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul']

theorem frobSq_mul_left {U : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (M : 𝕄) :
    Walk.frobSq (U * M) = Walk.frobSq M := by
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have h := trace_conjTranspose_mul_self_eq (U * M)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U M] at h
  rw [show Uᴴ * U = 1 from h1, Matrix.one_mul, trace_conjTranspose_mul_self_eq] at h
  exact_mod_cast h.symm

theorem frobSq_mul_right {U : 𝕄} (hU : U ∈ unitaryGroup (Fin d) ℂ) (M : 𝕄) :
    Walk.frobSq (M * U) = Walk.frobSq M := by
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h := trace_conjTranspose_mul_self_eq (M * U)
  rw [conjTranspose_mul, trace_mul_comm, Matrix.mul_assoc M U (Uᴴ * Mᴴ),
    ← Matrix.mul_assoc U Uᴴ Mᴴ, show U * Uᴴ = 1 from h1, Matrix.one_mul,
    trace_mul_comm, trace_conjTranspose_mul_self_eq] at h
  exact_mod_cast h.symm

theorem frobSq_neg (M : 𝕄) : Walk.frobSq (-M) = Walk.frobSq M := by
  simp [Walk.frobSq]

theorem hs_neg (M : 𝕄) : hs (-M) = hs M := by simp [hs, frobSq_neg]

theorem hs_sub_comm (M N : 𝕄) : hs (M - N) = hs (N - M) := by
  rw [← neg_sub, hs_neg]

/-! ## Diagonalisation -/

theorem spec_eq {X : 𝕄} (hX : X.IsHermitian) :
    X = (Matrix.IsHermitian.eigenvectorUnitary hX : 𝕄) *
      diagonal (fun i => ((Matrix.IsHermitian.eigenvalues hX i : ℝ) : ℂ)) *
      star (Matrix.IsHermitian.eigenvectorUnitary hX : 𝕄) := by
  conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

theorem star_mem {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) : star V ∈ unitaryGroup (Fin d) ℂ :=
  Unitary.star_mem hV

/-- nonnegativity of the diagonal of a PSD diagonalised matrix -/
theorem psd_diag_nonneg {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) (y : Fin d → ℝ)
    (h : (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * star V).PosSemidef) (i : Fin d) :
    0 ≤ y i := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 := h.conjTranspose_mul_mul_same V
  have : Vᴴ * (V * diagonal (fun i => ((y i : ℝ) : ℂ)) * star V) * V =
      diagonal (fun i => ((y i : ℝ) : ℂ)) := by
    have h1' : Vᴴ * V = 1 := h1
    calc _ = (Vᴴ * V) * diagonal (fun i => ((y i : ℝ) : ℂ)) * (Vᴴ * V) := by
          simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [h1']; simp
  rw [this, posSemidef_diagonal_iff] at h2
  have := h2 i
  simpa using this

/-- Loewner lower bound `X ⪰ c` transfers to the diagonal. -/
theorem diag_ge_of_psd {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) (c : ℝ)
    (h : (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V - c • (1 : 𝕄)).PosSemidef) (i : Fin d) :
    c ≤ x i := by
  have h2 : V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V - c • (1 : 𝕄) =
      V * diagonal (fun i => (((x i - c : ℝ)) : ℂ)) * star V := by
    have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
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
    (h : (c • (1 : 𝕄) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V).PosSemidef)
    (i : Fin d) : x i ≤ c := by
  have h2 : c • (1 : 𝕄) - V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V =
      V * diagonal (fun i => (((c - x i : ℝ)) : ℂ)) * star V := by
    have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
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

/-! ## The diagonal formula -/

theorem inv_diag {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V)⁻¹ =
      V * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * star V := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  refine Matrix.inv_eq_right_inv ?_
  have hd : diagonal (fun i => ((x i : ℝ) : ℂ)) * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    have := (hx i).ne'
    simp [this]
  calc V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V *
        (V * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * star V)
      = V * (diagonal (fun i => ((x i : ℝ) : ℂ)) * (star V * V) *
          diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ))) * star V := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, hd, Matrix.mul_one, h2]

theorem affSq_diag_form {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) {E : 𝕄} (hE : Eᴴ = E) :
    affSq (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V) E =
      ∑ i, ∑ j, ‖(star V * E * V) i j‖ ^ 2 / (x i * x j) := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  set F : 𝕄 := star V * E * V with hFdef
  have hF : Fᴴ = F := by
    rw [hFdef]; simp [Matrix.star_eq_conjTranspose, conjTranspose_mul, hE, Matrix.mul_assoc]
  set D : 𝕄 := diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) with hD
  have htr : trace ((V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V)⁻¹ * E *
      (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V)⁻¹ * E) = trace (D * F * D * F) := by
    rw [inv_diag hV hx, ← hD]
    have : V * D * star V * E * (V * D * star V) * E = V * (D * F * D * (star V * E)) := by
      rw [hFdef]; simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm V, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [show star V * (E * V) = F from by rw [hFdef, Matrix.mul_assoc]]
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

/-- PD matrices are unitarily diagonalisable with positive spectrum -/
theorem exists_diag_pd {X : 𝕄} (hX : X.PosDef) :
    ∃ V : 𝕄, V ∈ unitaryGroup (Fin d) ℂ ∧ ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧
      X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V :=
  ⟨_, (Matrix.IsHermitian.eigenvectorUnitary hX.1).2, _, hX.eigenvalues_pos, spec_eq hX.1⟩

theorem affSq_nonneg {X E : 𝕄} (hX : X.PosDef) (hE : Eᴴ = E) : 0 ≤ affSq X E := by
  obtain ⟨V, hV, x, hx, rfl⟩ := exists_diag_pd hX
  rw [affSq_diag_form hV hx hE]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (mul_pos (hx i) (hx j)).le

theorem diag_le_affSq {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) {E : 𝕄} (hE : Eᴴ = E) :
    ∑ j, ‖(star V * E * V) j j‖ ^ 2 / x j ^ 2 ≤
      affSq (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V) E := by
  rw [affSq_diag_form hV hx hE]
  refine Finset.sum_le_sum fun j _ => ?_
  have := Finset.single_le_sum (f := fun k => ‖(star V * E * V) j k‖ ^ 2 / (x j * x k))
    (fun k _ => div_nonneg (sq_nonneg _) (mul_pos (hx j) (hx k)).le) (Finset.mem_univ j)
  simpa [sq] using this

/-- `X ⪰ c` (Hermitian `X`, `c > 0`) gives `affSq X E ≤ c⁻² ‖E‖_HS²`. -/
theorem affSq_le_of_ge {X E : 𝕄} (hX : X.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hXc : (X - c • (1 : 𝕄)).PosSemidef) (hE : Eᴴ = E) :
    affSq X E ≤ (c⁻¹) ^ 2 * Walk.frobSq E := by
  obtain ⟨V, hV, x, rfl⟩ : ∃ V : 𝕄, V ∈ unitaryGroup (Fin d) ℂ ∧ ∃ x : Fin d → ℝ,
      X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * star V :=
    ⟨_, (Matrix.IsHermitian.eigenvectorUnitary hX).2, _, spec_eq hX⟩
  have hxc : ∀ i, c ≤ x i := diag_ge_of_psd hV x c hXc
  have hx : ∀ i, 0 < x i := fun i => hc.trans_le (hxc i)
  rw [affSq_diag_form hV hx hE]
  have hF : Walk.frobSq (star V * E * V) = Walk.frobSq E := by
    rw [frobSq_mul_right hV, frobSq_mul_left (star_mem hV)]
  rw [← hF, Walk.frobSq, Finset.mul_sum]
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
    Walk.frobSq (Q * (V * diagonal (fun i => ((γ i : ℝ) : ℂ)) * star V) -
        (V * diagonal (fun i => ((γ i : ℝ) : ℂ)) * star V) * Q) ≤ (2 * ε) ^ 2 * Walk.frobSq Q := by
  have h1 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  have h2 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  set Γ : 𝕄 := diagonal (fun i => ((γ i : ℝ) : ℂ)) with hΓ
  set N : 𝕄 := star V * Q * V with hN
  have c1 : ∀ Y : 𝕄, V * (star V * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have key : Q * (V * Γ * star V) - (V * Γ * star V) * Q = V * (N * Γ - Γ * N) * star V := by
    rw [hN]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, c1]
    simp only [h2, Matrix.mul_one]
  rw [key, frobSq_mul_right (star_mem hV), frobSq_mul_left hV]
  have hNf : Walk.frobSq N = Walk.frobSq Q := by
    rw [hN, frobSq_mul_right hV, frobSq_mul_left (star_mem hV)]
  rw [← hNf, Walk.frobSq, Walk.frobSq, Finset.mul_sum]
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

/-- Tier-2 step bound: `A = 1 + C`, `−ε ⪯ C ⪯ ε`, `R` unitary:
`affSq A (R A Rᴴ − A) ≤ (2 ε hs(R − 1)/(1−ε))²`. -/
theorem affSq_step {C R : 𝕄} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : 𝕄) - C).PosSemidef) (hlo : (ε • (1 : 𝕄) + C).PosSemidef)
    (hR : R ∈ unitaryGroup (Fin d) ℂ) :
    affSq (1 + C) (R * (1 + C) * Rᴴ - (1 + C)) ≤ (2 * ε * hs (R - 1) / (1 - ε)) ^ 2 := by
  have hR1 : R * star R = 1 := mem_unitaryGroup_iff.mp hR
  have hA : (1 + C)ᴴ = 1 + C := by rw [conjTranspose_add, conjTranspose_one, hC]
  have hE : (R * (1 + C) * Rᴴ - (1 + C))ᴴ = R * (1 + C) * Rᴴ - (1 + C) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA]
    simp [Matrix.mul_assoc]
  have h1ε : 0 < 1 - ε := by linarith
  have hge : ((1 + C) - (1 - ε) • (1 : 𝕄)).PosSemidef := by
    have : (1 + C) - (1 - ε) • (1 : 𝕄) = ε • (1 : 𝕄) + C := by
      rw [sub_smul, one_smul]; abel
    rw [this]; exact hlo
  have hA' : (1 + C).IsHermitian := hA
  have h := affSq_le_of_ge hA' h1ε hge hE
  -- diagonalise C
  have hEeq : R * (1 + C) * Rᴴ - (1 + C) = ((R - 1) * C - C * (R - 1)) * star R := by
    have : Rᴴ = star R := rfl
    rw [this]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hR1]
    abel
  have hfE : Walk.frobSq (R * (1 + C) * Rᴴ - (1 + C)) ≤ (2 * ε) ^ 2 * Walk.frobSq (R - 1) := by
    rw [hEeq, frobSq_mul_right (star_mem hR)]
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
    have := frobSq_comm_le hVu hγ (R - 1)
    rw [← hCe] at this
    exact this
  calc affSq (1 + C) _ ≤ ((1 - ε)⁻¹) ^ 2 * Walk.frobSq _ := h
    _ ≤ ((1 - ε)⁻¹) ^ 2 * ((2 * ε) ^ 2 * Walk.frobSq (R - 1)) :=
        mul_le_mul_of_nonneg_left hfE (sq_nonneg _)
    _ = (2 * ε * hs (R - 1) / (1 - ε)) ^ 2 := by
        rw [div_pow, mul_pow (2 * ε), hs_sq]; field_simp

/-- `hs(uᴴ v − 1) = hs(v − u)`, and the step bound in `u, v` form. -/
theorem hs_conj_sub {u v : 𝕄} (hu : u ∈ unitaryGroup (Fin d) ℂ) :
    hs (uᴴ * v - 1) = hs (u - v) := by
  have h1 : star u * u = 1 := mem_unitaryGroup_iff'.mp hu
  have : uᴴ * v - 1 = star u * (v - u) := by
    rw [Matrix.mul_sub, h1]; rfl
  rw [this, hs, frobSq_mul_left (star_mem hu), hs_sub_comm]; rfl

theorem affSq_step_uv {C u v : 𝕄} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : 𝕄) - C).PosSemidef) (hlo : (ε • (1 : 𝕄) + C).PosSemidef)
    (hu : u ∈ unitaryGroup (Fin d) ℂ) (hv : v ∈ unitaryGroup (Fin d) ℂ) :
    affSq (1 + C) ((uᴴ * v) * (1 + C) * (uᴴ * v)ᴴ - (1 + C)) ≤
      (2 * ε * hs (u - v) / (1 - ε)) ^ 2 := by
  have := affSq_step hε0 hε1 hC hup hlo (mul_mem (star_mem hu) hv)
  simp only [Matrix.star_eq_conjTranspose] at this
  rwa [hs_conj_sub hu] at this

end Variance

#print axioms Variance.affSq_nonneg
#print axioms Variance.affSq_congr
#print axioms Variance.diag_le_affSq
#print axioms Variance.affSq_le_of_ge
#print axioms Variance.affSq_step
#print axioms Variance.affSq_step_uv
