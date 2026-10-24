import RqcLean.Haar.MatrixIntegral
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# General Weingarten calculus: tensor powers, permutation operators, the degree-`k` twirl

This module fixes the objects and conventions of the degree-`k` Haar calculus (namespace
`Rqc.Weingarten`); the later modules of `RqcLean/Haar/Weingarten/` prove the first fundamental theorem
(the commutant of `U^{⊗k}` is spanned by the permutation operators; for all `k` and `d` in
`Weingarten/AllDegrees`, for `k ≤ d` by the elementary argument of `Weingarten/FirstFundamental`), the
Weingarten formula for the twirl and the resulting formula for the moments.

## Conventions (fixed once, used by all Weingarten modules)

* `Idx d k := Fin k → Fin d` is the index set of `(ℂ^d)^{⊗k}`; operators on it are
  `Matrix (Idx d k) (Idx d k) ℂ`.
* `tpow k A` is the `k`-fold Kronecker power, `(tpow k A) i j = ∏ m, A (i m) (j m)`; it is multiplicative
  (`tpow_mul`), compatible with `1`, `star` and unitarity.  The unitary `U : UG d` enters through the
  coercion `(U : Matrix (Fin d) (Fin d) ℂ)`.
* `permOp d σ` for `σ : Equiv.Perm (Fin k)` is the permutation operator
  `(permOp d σ) i j = if j = i ∘ σ then 1 else 0`.  Then `permOp d σ * permOp d τ = permOp d (σ * τ)`
  (`permOp_mul`, with `(σ * τ) m = σ (τ m)`), `permOp d 1 = 1` and `star (permOp d σ) = permOp d σ⁻¹`
  (`conjTranspose_permOp`); `permOp d σ` commutes with every `tpow k A` (`permOp_mul_tpow`).
* `InCommutant d k Z` says that `Z` commutes with `tpow k U` for every `U : UG d`.
* `twirlK k X` is the entrywise Haar integral `∫ tpow k U * X * (tpow k U)ᴴ dU`
  (`Matrix.of fun i j => ∫ U, (tpow k U * X * star (tpow k U)) i j ∂haarU`).
* `gram d k σ τ = trace ((permOp d σ)ᴴ * permOp d τ)` (`gram_apply`; it equals
  `d ^ #cycles(σ⁻¹ * τ)`), a matrix indexed by `Equiv.Perm (Fin k)`, and `Wg d k := (gram d k)⁻¹`
  (matrix inverse; the Weingarten matrix).  For `k ≤ d` the Gram matrix is invertible and `Wg d k` is
  its honest inverse; for `k > d` the permutation operators are linearly dependent (the antisymmetrizer
  on more than `d` tensor factors vanishes), the Gram matrix is singular, and Mathlib's `⁻¹` returns the
  junk value `0` (not a pseudo-inverse).  The first fundamental theorem and the Gram-system forms of the
  Weingarten and moment formulas (`Weingarten/AllDegrees`) hold for all `k` and `d`; only the formulas
  stated through `Wg` itself assume `k ≤ d`.
  Both `gram` and `Wg` are symmetric (`gram_symm`, `Wg_symm`) and invariant under simultaneous left
  multiplication of both arguments (`gram_mul_left`, `Wg_mul_left`), hence functions of `σ⁻¹ * τ`
  (`Wg_apply_eq_Wg_one`); these facts hold for all `d` and `k`.

## Main results of this module

* `tpow_mul`, `tpow_one`, `conjTranspose_tpow`, `conjTranspose_tpow_mul_tpow`, `tpow_mul_conjTranspose_tpow`,
  `tpow_mem_unitaryGroup`, `tpow_unitary_mul`: algebra of `tpow`; `continuous_tpow`,
  `continuous_tpow_conj`: continuity in `U`;
* `permOp_mul`, `permOp_one`, `conjTranspose_permOp`, `permOp_mul_tpow`, `permOp_unitary_comm`,
  `permOp_inCommutant`; `inCommutant_one` and closure of `InCommutant` under `+`, `-`, scalars, finite
  sums and `ᴴ` (`InCommutant.add`, `.smul`, `.sub`, `inCommutant_sum`, `InCommutant.conjTranspose`);
* `twirlK_inCommutant`: the twirl lies in the commutant;
* `twirlK_eq_self`: the twirl fixes the commutant;
* `trace_mul_twirlK`: `trace (Y * twirlK k X) = trace (Y * X)` for `Y` in the commutant, and its case
  `trace_conjTranspose_permOp_mul_twirlK`;
* `trace_conjTranspose_permOp_mul_single`, `twirlK_single_apply`: the pairing of `P_σ` with a matrix unit, and the
  entries of the twirl of a matrix unit (the moments `∫ ∏ U (i m) (j m) * conj (U (i' m) (j' m))`);
* `gram_eq_trace_permOp`, `trace_permOp`, `trace_permOp_inv`, `Wg_mul_gram`, `gram_mul_Wg` (the latter
  two assume `IsUnit (gram d k).det`; invertibility for `k ≤ d` is proved in a later module);
* `gram_symm`, `gram_mul_left`, `Wg_symm`, `Wg_mul_left`, `Wg_apply_eq_Wg_one`: symmetry and left
  invariance of the Gram and Weingarten matrices (all `d`, `k`).
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d : ℕ}

/-! ## Index set and tensor power -/

/-- the index set of `(ℂ^d)^{⊗k}`: functions `Fin k → Fin d` -/
abbrev Idx (d k : ℕ) : Type := Fin k → Fin d

/-- the `k`-fold Kronecker power of a `d × d` matrix: `(tpow k A) i j = ∏ m, A (i m) (j m)` -/
def tpow (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Idx d k) (Idx d k) ℂ :=
  Matrix.of fun i j => ∏ m, A (i m) (j m)

theorem tpow_apply (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (i j : Idx d k) :
    tpow k A i j = ∏ m, A (i m) (j m) := rfl

theorem tpow_mul (k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    tpow k (A * B) = tpow k A * tpow k B := by
  ext i j
  simp only [tpow, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact Finset.prod_mul_distrib

theorem tpow_one (k : ℕ) : tpow k (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  simp only [tpow, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])

theorem conjTranspose_tpow (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : (tpow k A)ᴴ = tpow k (Aᴴ) := by
  ext i j
  simp only [tpow, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem conjTranspose_tpow_mul_tpow (k : ℕ) (U : UG d) :
    (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ * tpow k (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [conjTranspose_tpow, ← tpow_mul, conjTranspose_mul_self_of_mem_unitaryGroup U.2, tpow_one]

theorem tpow_mul_conjTranspose_tpow (k : ℕ) (U : UG d) :
    tpow k (U : Matrix (Fin d) (Fin d) ℂ) * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1 := by
  rw [conjTranspose_tpow, ← tpow_mul, mul_conjTranspose_self_of_mem_unitaryGroup U.2, tpow_one]

/-- `tpow k` of a unitary matrix is unitary -/
theorem tpow_mem_unitaryGroup (k : ℕ) (U : UG d) :
    tpow k (U : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Idx d k) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (conjTranspose_tpow_mul_tpow k U)

theorem tpow_unitary_mul (k : ℕ) (V U : UG d) :
    tpow k ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ)
      = tpow k (V : Matrix (Fin d) (Fin d) ℂ) * tpow k (U : Matrix (Fin d) (Fin d) ℂ) := by
  rw [Submonoid.coe_mul, tpow_mul]

theorem continuous_tpow (k : ℕ) :
    Continuous fun U : UG d => tpow k (U : Matrix (Fin d) (Fin d) ℂ) :=
  continuous_matrix fun i j =>
    continuous_finsetProd (s := Finset.univ) (f := fun m (U : UG d) => (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
      fun m _ => continuous_coe.matrix_elem (i m) (j m)

theorem continuous_tpow_conj (k : ℕ) (X : Matrix (Idx d k) (Idx d k) ℂ) :
    Continuous fun U : UG d =>
      tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
  ((continuous_tpow k).matrix_mul continuous_const).matrix_mul (continuous_tpow k).matrix_conjTranspose

/-! ## Permutation operators -/

/-- the permutation operator of `σ` on `(ℂ^d)^{⊗k}`: `(permOp d σ) i j = 1` iff `j = i ∘ σ` -/
def permOp (d : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : Matrix (Idx d k) (Idx d k) ℂ :=
  Matrix.of fun i j => if j = i ∘ σ then 1 else 0

theorem permOp_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Idx d k) :
    permOp d σ i j = if j = i ∘ σ then 1 else 0 := rfl

theorem permOp_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    permOp d σ * permOp d τ = permOp d (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i ∘ σ)]
  · simp only [permOp_apply, ite_true, one_mul]
    congr 1
  · intro l _ hl
    simp [permOp_apply, hl]
  · simp

theorem permOp_one (k : ℕ) : permOp d (1 : Equiv.Perm (Fin k)) = 1 := by
  ext i j
  simp [permOp_apply, Matrix.one_apply, eq_comm]

theorem conjTranspose_permOp {k : ℕ} (σ : Equiv.Perm (Fin k)) : (permOp d σ)ᴴ = permOp d σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permOp_apply]
  have hiff : i = j ∘ σ ↔ j = i ∘ ⇑σ⁻¹ := by
    constructor
    · rintro rfl
      funext m
      simp
    · rintro rfl
      funext m
      simp
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

theorem permOp_mul_tpow {k : ℕ} (σ : Equiv.Perm (Fin k)) (A : Matrix (Fin d) (Fin d) ℂ) :
    permOp d σ * tpow k A = tpow k A * permOp d σ := by
  ext i j
  have hL : (permOp d σ * tpow k A) i j = ∏ m, A (i (σ m)) (j m) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i ∘ σ)]
    · simp [permOp_apply, tpow_apply]
    · intro l _ hl
      simp [permOp_apply, hl]
    · simp
  have hR : (tpow k A * permOp d σ) i j = ∏ m, A (i m) (j (σ⁻¹ m)) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (j ∘ ⇑σ⁻¹)]
    · have e : permOp d σ (j ∘ ⇑σ⁻¹) j = 1 := by simp [permOp_apply, funext_iff]
      rw [e, mul_one]
      rfl
    · intro l _ hl
      have : ¬ (j = l ∘ σ) := by
        rintro rfl
        apply hl
        funext m
        simp
      simp [permOp_apply, this]
    · simp
  rw [hL, hR]
  have := Equiv.prod_comp σ (fun m => A (i m) (j (σ⁻¹ m)))
  simpa using this

theorem permOp_unitary_comm {k : ℕ} (σ : Equiv.Perm (Fin k)) (U : UG d) :
    tpow k (U : Matrix (Fin d) (Fin d) ℂ) * permOp d σ
      = permOp d σ * tpow k (U : Matrix (Fin d) (Fin d) ℂ) :=
  (permOp_mul_tpow σ _).symm

/-! ## The commutant of `U^{⊗k}` -/

/-- `Z` is in the commutant of `{U^{⊗k} : U ∈ U(d)}` -/
def InCommutant (d k : ℕ) (Z : Matrix (Idx d k) (Idx d k) ℂ) : Prop :=
  ∀ U : UG d, tpow k (U : Matrix (Fin d) (Fin d) ℂ) * Z = Z * tpow k (U : Matrix (Fin d) (Fin d) ℂ)

theorem permOp_inCommutant {k : ℕ} (σ : Equiv.Perm (Fin k)) : InCommutant d k (permOp d σ) :=
  fun U => permOp_unitary_comm σ U

theorem inCommutant_one (k : ℕ) : InCommutant d k 1 := fun U => by
  rw [Matrix.mul_one, Matrix.one_mul]

theorem InCommutant.add {k : ℕ} {Z W : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) (hW : InCommutant d k W) : InCommutant d k (Z + W) := fun U => by
  rw [Matrix.mul_add, Matrix.add_mul, hZ U, hW U]

theorem InCommutant.smul {k : ℕ} {Z : Matrix (Idx d k) (Idx d k) ℂ} (c : ℂ)
    (hZ : InCommutant d k Z) : InCommutant d k (c • Z) := fun U => by
  rw [Matrix.mul_smul, Matrix.smul_mul, hZ U]

theorem InCommutant.sub {k : ℕ} {Z W : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) (hW : InCommutant d k W) : InCommutant d k (Z - W) := fun U => by
  rw [Matrix.mul_sub, Matrix.sub_mul, hZ U, hW U]

theorem inCommutant_sum {k : ℕ} {ι : Type*} (s : Finset ι) (Z : ι → Matrix (Idx d k) (Idx d k) ℂ)
    (h : ∀ a ∈ s, InCommutant d k (Z a)) : InCommutant d k (∑ a ∈ s, Z a) := fun U => by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => h a ha U

/-- `Zᴴ` is in the commutant when `Z` is. -/
theorem InCommutant.conjTranspose {k : ℕ} {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    InCommutant d k (Zᴴ) := fun U => by
  have h : ∀ V : UG d, Zᴴ * (tpow k (V : Matrix (Fin d) (Fin d) ℂ))ᴴ
      = (tpow k (V : Matrix (Fin d) (Fin d) ℂ))ᴴ * Zᴴ := fun V => by
    have := congrArg Matrix.conjTranspose (hZ V)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at this
  have h2 := h U⁻¹
  rw [coe_inv_unitaryGroup, conjTranspose_tpow, Matrix.conjTranspose_conjTranspose] at h2
  exact h2.symm

/-! ## The degree-`k` twirl -/

/-- The degree-`k` Haar twirl `X ↦ ∫ U^{⊗k} X (U^{⊗k})† dU`, as an entrywise integral over `haarU`. -/
def twirlK (k : ℕ) (X : Matrix (Idx d k) (Idx d k) ℂ) : Matrix (Idx d k) (Idx d k) ℂ :=
  Matrix.of fun i j => ∫ U : UG d,
    (tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) i j
      ∂haarU

theorem twirlK_apply (k : ℕ) (X : Matrix (Idx d k) (Idx d k) ℂ) (i j : Idx d k) :
    twirlK k X i j = ∫ U : UG d,
      (tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) i j
        ∂haarU := rfl

/-- the twirl is invariant under conjugation by every `U^{⊗k}`, i.e. lies in the commutant -/
theorem twirlK_inCommutant (k : ℕ) (X : Matrix (Idx d k) (Idx d k) ℂ) :
    InCommutant d k (twirlK k X) := by
  intro V
  have hinv := integral_conj_invariant (d := d)
    (fun U : UG d => tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X *
      (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ)
    (continuous_tpow_conj k X) (tpow k (V : Matrix (Fin d) (Fin d) ℂ)) V
    (fun U => by simp only [tpow_unitary_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc])
  set R := tpow k (V : Matrix (Fin d) (Fin d) ℂ) with hR
  set T := twirlK k X with hT
  have hinv' : R * T * Rᴴ = T := hinv
  calc R * T = R * T * (Rᴴ * R) := by rw [hR, conjTranspose_tpow_mul_tpow, Matrix.mul_one]
    _ = (R * T * Rᴴ) * R := by simp only [Matrix.mul_assoc]
    _ = T * R := by rw [hinv']

/-- the twirl fixes every element of the commutant -/
theorem twirlK_eq_self {k : ℕ} {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    twirlK k Z = Z := by
  ext i j
  have h : ∀ U : UG d, tpow k (U : Matrix (Fin d) (Fin d) ℂ) * Z *
      (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ = Z := fun U => by
    rw [hZ U, Matrix.mul_assoc, tpow_mul_conjTranspose_tpow, Matrix.mul_one]
  simp only [twirlK, Matrix.of_apply, h, integral_const, probReal_univ, one_smul]

/-- `trace (Y * twirlK k X) = trace (Y * X)` for `Y` in the commutant -/
theorem trace_mul_twirlK {k : ℕ} {Y : Matrix (Idx d k) (Idx d k) ℂ} (hY : InCommutant d k Y)
    (X : Matrix (Idx d k) (Idx d k) ℂ) : (Y * twirlK k X).trace = (Y * X).trace := by
  have hF := continuous_tpow_conj (d := d) k X
  change (Y * Matrix.of fun p q => ∫ U : UG d,
    (tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X * (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) p q
      ∂haarU).trace = _
  rw [mul_integral_entrywise Y hF, trace_integral_entrywise (continuous_const.matrix_mul hF)]
  have h : ∀ U : UG d, (Y * (tpow k (U : Matrix (Fin d) (Fin d) ℂ) * X *
      (tpow k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ)).trace = (Y * X).trace := fun U => by
    set R := tpow k (U : Matrix (Fin d) (Fin d) ℂ) with hR
    calc (Y * (R * X * Rᴴ)).trace = (Y * R * X * Rᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (R * Y * X * Rᴴ).trace := by rw [hR, ← hY U]
      _ = (Rᴴ * (R * Y * X)).trace := Matrix.trace_mul_comm _ _
      _ = (Rᴴ * R * Y * X).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * X).trace := by rw [hR, conjTranspose_tpow_mul_tpow, Matrix.one_mul]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- `trace ((permOp σ)ᴴ * twirlK k X) = trace ((permOp σ)ᴴ * X)` -/
theorem trace_conjTranspose_permOp_mul_twirlK {k : ℕ} (σ : Equiv.Perm (Fin k))
    (X : Matrix (Idx d k) (Idx d k) ℂ) :
    ((permOp d σ)ᴴ * twirlK k X).trace = ((permOp d σ)ᴴ * X).trace := by
  rw [conjTranspose_permOp]
  exact trace_mul_twirlK (permOp_inCommutant σ⁻¹) X

/-- the Hilbert–Schmidt pairing of `P_σ` with a matrix unit: `tr (P_σ† |j⟩⟨j'|) = [j' = j ∘ σ]` -/
theorem trace_conjTranspose_permOp_mul_single (σ : Equiv.Perm (Fin k)) (j j' : Idx d k) :
    trace ((permOp d σ)ᴴ * Matrix.single j j' (1 : ℂ)) = if j' = j ∘ ⇑σ then 1 else 0 := by
  rw [Matrix.trace_mul_single]
  simp [Matrix.conjTranspose_apply, permOp_apply]

/-- the entries of the twirl of a matrix unit are the moments `∫ ∏ U (i m) (j m) * conj (U (i' m) (j' m))` -/
theorem twirlK_single_apply (i i' j j' : Idx d k) :
    twirlK k (Matrix.single j j' (1 : ℂ)) i i'
      = ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
          * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU := by
  rw [twirlK_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Matrix.mul_apply, Matrix.single_apply, tpow_apply, Matrix.conjTranspose_apply, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, zero_mul,
    star_prod]

/-! ## The Gram matrix and the Weingarten matrix -/

/-- the Gram matrix of the permutation operators for the Hilbert-Schmidt inner product,
`gram d k σ τ = trace ((permOp d σ)ᴴ * permOp d τ) (= d ^ #cycles(σ⁻¹ * τ))`.  It is symmetric
(`gram_symm`) and `gram d k (ρ * σ) (ρ * τ) = gram d k σ τ` (`gram_mul_left`). -/
def gram (d k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  Matrix.of fun σ τ => ((permOp d σ)ᴴ * permOp d τ).trace

/-- the Weingarten matrix `Wg d k := (gram d k)⁻¹` (Mathlib's matrix inverse).

* For `k ≤ d` the Gram matrix is invertible (`isUnit_det_gram`) and `Wg d k` is its two-sided inverse
  (`Wg_mul_gram_of_le`, `gram_mul_Wg_of_le`).
* For `k > d` the permutation operators are linearly dependent, `gram d k` is singular, and Mathlib's
  `⁻¹` returns the junk value `0` (it is **not** a pseudo-inverse).  The formulas stated through `Wg`
  (Weingarten and moment formulas of `Weingarten/Formula`) need `k ≤ d`; for `d < k` use the
  Gram-system forms of `Weingarten/AllDegrees` (`twirlK_eq_sum_of_gram_mulVec_eq`,
  `integral_prod_mul_prod_star_of_gram_mulVec_eq`, valid for all `k` and `d`), and below only the formal
  symmetry facts are claimed for `Wg`.
* `Wg` is symmetric, `Wg d k σ τ = Wg d k τ σ` (`Wg_symm`), and invariant under left multiplication,
  `Wg d k (ρ * σ) (ρ * τ) = Wg d k σ τ` (`Wg_mul_left`); so it is a function of `σ⁻¹ * τ`:
  `Wg d k σ τ = Wg d k 1 (σ⁻¹ * τ)` (`Wg_apply_eq_Wg_one`).  These hold for all `d` and `k`. -/
def Wg (d k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ := (gram d k)⁻¹

theorem gram_apply {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    gram d k σ τ = ((permOp d σ)ᴴ * permOp d τ).trace := rfl

theorem gram_eq_trace_permOp {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    gram d k σ τ = (permOp d (σ⁻¹ * τ)).trace := by
  rw [gram_apply, conjTranspose_permOp, permOp_mul]

theorem trace_permOp {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permOp d σ).trace = ((Finset.univ.filter fun i : Idx d k => i = i ∘ σ).card : ℂ) := by
  simp [Matrix.trace, Matrix.diag, permOp_apply, Finset.sum_boole]

/-- `trace (permOp σ⁻¹) = trace (permOp σ)`: `i = i ∘ σ⁻¹` iff `i = i ∘ σ` -/
theorem trace_permOp_inv {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permOp d σ⁻¹).trace = (permOp d σ).trace := by
  rw [trace_permOp, trace_permOp]
  congr 2
  refine Finset.filter_congr fun i _ => ?_
  constructor
  · intro h
    funext m
    have := congrFun h (σ m)
    simpa using this.symm
  · intro h
    funext m
    have := congrFun h (σ⁻¹ m)
    simpa using this.symm

/-- the Gram matrix is symmetric (for all `d`, `k`) -/
theorem gram_symm {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : gram d k σ τ = gram d k τ σ := by
  rw [gram_eq_trace_permOp, gram_eq_trace_permOp, ← trace_permOp_inv, _root_.mul_inv_rev, inv_inv]

/-- the Gram matrix is invariant under multiplying both arguments from the left by `ρ` -/
theorem gram_mul_left {k : ℕ} (ρ σ τ : Equiv.Perm (Fin k)) :
    gram d k (ρ * σ) (ρ * τ) = gram d k σ τ := by
  rw [gram_eq_trace_permOp, gram_eq_trace_permOp, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem Wg_mul_gram {k : ℕ} (h : IsUnit (gram d k).det) : Wg d k * gram d k = 1 :=
  Matrix.nonsing_inv_mul _ h

theorem gram_mul_Wg {k : ℕ} (h : IsUnit (gram d k).det) : gram d k * Wg d k = 1 :=
  Matrix.mul_nonsing_inv _ h

/-- the Weingarten matrix is symmetric (for all `d`, `k`, including the singular case `k > d`) -/
theorem Wg_symm {k : ℕ} (σ τ : Equiv.Perm (Fin k)) : Wg d k σ τ = Wg d k τ σ := by
  have h : (gram d k)ᵀ = gram d k := by
    ext σ τ
    rw [Matrix.transpose_apply]
    exact gram_symm (d := d) τ σ
  have h2 : (Wg d k)ᵀ = Wg d k := by
    rw [Wg, Matrix.transpose_nonsing_inv, h]
  exact (congrFun (congrFun h2 σ) τ).symm

/-- the Weingarten matrix is invariant under multiplying both arguments from the left by `ρ`
(for all `d`, `k`) -/
theorem Wg_mul_left {k : ℕ} (ρ σ τ : Equiv.Perm (Fin k)) :
    Wg d k (ρ * σ) (ρ * τ) = Wg d k σ τ := by
  have h : (gram d k).submatrix (Equiv.mulLeft ρ) (Equiv.mulLeft ρ) = gram d k := by
    ext σ τ
    rw [Matrix.submatrix_apply]
    exact gram_mul_left (d := d) ρ σ τ
  have h2 : (Wg d k).submatrix (Equiv.mulLeft ρ) (Equiv.mulLeft ρ) = Wg d k := by
    rw [Wg, ← Matrix.inv_submatrix_equiv, h]
  exact congrFun (congrFun h2 σ) τ

/-- the Weingarten matrix is a function of `σ⁻¹ * τ` -/
theorem Wg_apply_eq_Wg_one {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    Wg d k σ τ = Wg d k 1 (σ⁻¹ * τ) := by
  rw [← Wg_mul_left σ⁻¹ σ τ, inv_mul_cancel]

end Rqc.Weingarten
