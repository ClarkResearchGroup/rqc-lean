import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Matrix.Basis
import RqcLean.Channel.Kraus

/-!
# Choi matrices, complete positivity and the CP order

Linear maps `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` between square complex matrices with arbitrary finite index types.

* `amplify R Φ = id_R ⊗ Φ`, acting on matrices indexed by `R × n` (ancilla first) by applying `Φ` to every
  `n × n` block `matBlock X r s`;
* `krausL K X = ∑ c, K c * X * (K c)ᴴ` for rectangular Kraus operators `K c : Matrix m n ℂ`, as a linear map
  (`krausL_eq_krausMap` identifies it with `krausMap` of `RqcLean/Channel/Kraus.lean` on `Fin d`);
* `choi Φ : Matrix (n × m) (n × m) ℂ`, `choi Φ (i, a) (j, b) = Φ (single i j 1) a b`, the Choi matrix
  `∑ᵢⱼ |i⟩⟨j| ⊗ Φ(|i⟩⟨j|) = (id_n ⊗ Φ)(|Ω⟩⟨Ω|)` (`choi_eq_amplify`), with `|Ω⟩ = ∑ᵢ |i⟩|i⟩` unnormalized;
* `IsCP Φ`: `id_{Fin k} ⊗ Φ` maps positive semidefinite matrices to positive semidefinite matrices for every `k`;
* `CPLe Φ Ψ` (`Φ ≤_CP Ψ`): `Ψ - Φ` is completely positive;
* `StrongKDesign.bellVec X = ∑ₓ eₓ ⊗ eₓ` and `StrongKDesign.bellOmega X = |v⟩⟨v|`, `v = bellVec X`: the unnormalized
  maximally entangled vector and state (`posSemidef_bellOmega`, `bellOmega_conj_apply`).

## Main results

* Choi's theorem: `isCP_iff_posSemidef_choi : IsCP Φ ↔ (choi Φ).PosSemidef`, and the Kraus form
  `IsCP.exists_krausL : IsCP Φ → ∃ r (K : Fin r → Matrix m n ℂ), Φ = krausL K` (from
  `exists_krausL_of_posSemidef_choi`); `isCP_krausL`; `choi_krausL` (the Choi matrix of a Kraus map is
  `∑ c, |vec K c⟩⟨vec K c|`);
* a linear map is determined by its Choi matrix: `apply_eq_sum_single`, `choi_injective`; `choi` is linear
  (`choi_add`, `choi_sub`, `choi_smul`, `choi_zero`);
* ancillas of any finite type: `IsCP.posSemidef_amplify` (for `R : Type*`), `IsCP.posSemidef_apply` (positivity);
* closure: `isCP_id`, `isCP_zero`, `IsCP.add`, `IsCP.smul`, `isCP_sum`, `IsCP.comp`, and `⊗ id_R`:
  `IsCP.amplify`, `amplify_krausL_eq` (`id_R ⊗ krausL K = krausL (1 ⊗ₖ K ·)`);
* the CP order: `cpLe_iff_posSemidef_choi`, `cpLe_iff_choi_le` (Loewner order of Choi matrices),
  `CPLe.refl`, `CPLe.trans`, `CPLe.antisymm`, `isCP_iff_zero_cpLe`, `CPLe.add`, `CPLe.smul`,
  stability under composition with CP maps (`CPLe.comp_left`, `CPLe.comp_right`, `CPLe.comp`) and under
  `⊗ id_R` (`CPLe.amplify`), and the consequences `CPLe.posSemidef_sub_apply`, `CPLe.posSemidef_sub_amplify`.

Mathlib's `CompletelyPositiveMap` (`Mathlib/Analysis/CStarAlgebra/CompletelyPositiveMap.lean`) is stated for
abstract C⋆-algebras through `CStarMatrix`, with no Choi matrix; this file works with plain matrices and
`Matrix.PosSemidef` throughout.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

variable {n m p : Type*}

/-! ## Blocks and amplification -/

/-- The `(r, s)` block of a matrix on `R × n`: `matBlock X r s i j = X (r, i) (s, j)`. -/
def matBlock {R ι : Type*} (X : Matrix (R × ι) (R × ι) ℂ) (r s : R) : Matrix ι ι ℂ :=
  Matrix.of fun i j => X (r, i) (s, j)

@[simp] theorem matBlock_apply {R ι : Type*} (X : Matrix (R × ι) (R × ι) ℂ) (r s : R) (i j : ι) :
    matBlock X r s i j = X (r, i) (s, j) := rfl

/-- `id_R ⊗ Φ`: apply `Φ` to every `n × n` block of a matrix on `R × n` (the ancilla `R` is the left factor). -/
def amplify (R : Type*) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (R × n) (R × n) ℂ →ₗ[ℂ] Matrix (R × m) (R × m) ℂ where
  toFun X := Matrix.of fun x y => Φ (matBlock X x.1 y.1) x.2 y.2
  map_add' X Y := by
    ext x y
    have h : matBlock (X + Y) x.1 y.1 = matBlock X x.1 y.1 + matBlock Y x.1 y.1 := by ext; rfl
    show Φ (matBlock (X + Y) x.1 y.1) x.2 y.2 =
      Φ (matBlock X x.1 y.1) x.2 y.2 + Φ (matBlock Y x.1 y.1) x.2 y.2
    rw [h, map_add]; rfl
  map_smul' c X := by
    ext x y
    have h : matBlock (c • X) x.1 y.1 = c • matBlock X x.1 y.1 := by ext; rfl
    show Φ (matBlock (c • X) x.1 y.1) x.2 y.2 = c * Φ (matBlock X x.1 y.1) x.2 y.2
    rw [h, map_smul]; rfl

@[simp] theorem amplify_apply (R : Type*) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix (R × n) (R × n) ℂ) (x y : R × m) :
    amplify R Φ X x y = Φ (matBlock X x.1 y.1) x.2 y.2 := rfl

section AmplifyAlgebra

variable (R : Type*) (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)

theorem amplify_add : amplify R (Φ + Ψ) = amplify R Φ + amplify R Ψ :=
  LinearMap.ext fun _ => by ext; rfl

theorem amplify_sub : amplify R (Φ - Ψ) = amplify R Φ - amplify R Ψ :=
  LinearMap.ext fun _ => by ext; rfl

theorem amplify_smul (c : ℂ) : amplify R (c • Φ) = c • amplify R Φ :=
  LinearMap.ext fun _ => by ext; rfl

theorem amplify_zero : amplify R (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) = 0 :=
  LinearMap.ext fun _ => by ext; rfl

theorem amplify_id : amplify R (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = LinearMap.id :=
  LinearMap.ext fun _ => by ext; rfl

theorem amplify_comp (Γ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ) :
    amplify R (Γ ∘ₗ Φ) = amplify R Γ ∘ₗ amplify R Φ :=
  LinearMap.ext fun _ => by ext; rfl

/-- Amplification commutes with relabelling the ancilla. -/
theorem amplify_submatrix {S : Type*} (f : R → S) (X : Matrix (S × n) (S × n) ℂ) :
    amplify R Φ (X.submatrix (Prod.map f id) (Prod.map f id)) =
      (amplify S Φ X).submatrix (Prod.map f id) (Prod.map f id) := by
  ext; rfl

end AmplifyAlgebra

/-- `Φ` is completely positive: `id_{Fin k} ⊗ Φ` preserves positive semidefiniteness for every `k`
(`IsCP.posSemidef_amplify` gives every finite ancilla type). -/
def IsCP (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × n) (Fin k × n) ℂ), X.PosSemidef → (amplify (Fin k) Φ X).PosSemidef

theorem isCP_id : IsCP (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := fun k X hX => by
  rw [amplify_id]; exact hX

theorem isCP_zero : IsCP (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) := fun k X _ => by
  rw [amplify_zero]; exact PosSemidef.zero

theorem IsCP.add {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (Φ + Ψ) :=
  fun k X hX => by rw [amplify_add]; exact (hΦ k X hX).add (hΨ k X hX)

theorem IsCP.smul {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsCP Φ) {c : ℂ} (hc : 0 ≤ c) :
    IsCP (c • Φ) :=
  fun k X hX => by rw [amplify_smul]; exact (hΦ k X hX).smul hc

theorem isCP_sum {ι : Type*} (s : Finset ι) {Φ : ι → Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h : ∀ i ∈ s, IsCP (Φ i)) : IsCP (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCP_zero : IsCP (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsCP.comp {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {Γ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ}
    (hΓ : IsCP Γ) (hΦ : IsCP Φ) : IsCP (Γ ∘ₗ Φ) :=
  fun k X hX => by rw [amplify_comp]; exact hΓ k _ (hΦ k X hX)

/-! ## The CP order -/

/-- The CP order `Φ ≤_CP Ψ`: `Ψ - Φ` is completely positive. -/
def CPLe (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop := IsCP (Ψ - Φ)

section CPOrderAlgebra

variable {Φ Ψ Θ Φ' Ψ' : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}

theorem isCP_iff_zero_cpLe : IsCP Φ ↔ CPLe 0 Φ := by rw [CPLe, sub_zero]

theorem CPLe.refl (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : CPLe Φ Φ := by
  rw [CPLe, sub_self]; exact isCP_zero

theorem CPLe.trans (h₁ : CPLe Φ Ψ) (h₂ : CPLe Ψ Θ) : CPLe Φ Θ := by
  have := IsCP.add h₂ h₁
  rwa [sub_add_sub_cancel] at this

theorem CPLe.add (h : CPLe Φ Ψ) (h' : CPLe Φ' Ψ') : CPLe (Φ + Φ') (Ψ + Ψ') := by
  rw [CPLe, add_sub_add_comm]; exact IsCP.add h h'

theorem CPLe.smul (h : CPLe Φ Ψ) {c : ℂ} (hc : 0 ≤ c) : CPLe (c • Φ) (c • Ψ) := by
  have := IsCP.smul h hc
  rwa [smul_sub] at this

/-- Post-composition with a CP map preserves the CP order. -/
theorem CPLe.comp_left {Γ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ} (hΓ : IsCP Γ) (h : CPLe Φ Ψ) :
    CPLe (Γ ∘ₗ Φ) (Γ ∘ₗ Ψ) := by
  rw [CPLe, ← LinearMap.comp_sub]; exact hΓ.comp h

/-- Pre-composition with a CP map preserves the CP order. -/
theorem CPLe.comp_right {Γ : Matrix p p ℂ →ₗ[ℂ] Matrix n n ℂ} (hΓ : IsCP Γ) (h : CPLe Φ Ψ) :
    CPLe (Φ ∘ₗ Γ) (Ψ ∘ₗ Γ) := by
  rw [CPLe, ← LinearMap.sub_comp]; exact IsCP.comp h hΓ

/-- Monotonicity of composition in both arguments, for CP maps. -/
theorem CPLe.comp {Γ Δ : Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ} (hΔ : IsCP Δ) (hΦ : IsCP Φ)
    (hΓΔ : CPLe Γ Δ) (h : CPLe Φ Ψ) : CPLe (Γ ∘ₗ Φ) (Δ ∘ₗ Ψ) :=
  (CPLe.comp_right hΦ hΓΔ).trans (CPLe.comp_left hΔ h)

end CPOrderAlgebra

/-! ## Kraus maps as linear maps -/

section Kraus

variable [Fintype n] {κ : Type*} [Fintype κ]

/-- The Kraus map `X ↦ ∑ c, K c * X * (K c)ᴴ` with rectangular Kraus operators `K c : Matrix m n ℂ`. -/
def krausL (K : κ → Matrix m n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ∑ c, K c * X * (K c)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a X := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem krausL_apply (K : κ → Matrix m n ℂ) (X : Matrix n n ℂ) :
    krausL K X = ∑ c, K c * X * (K c)ᴴ := rfl

/-- On `Fin d`, `krausL` is the map `krausMap` of `RqcLean/Channel/Kraus.lean`. -/
theorem krausL_eq_krausMap {d : ℕ} (K : κ → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    krausL K X = krausMap K X := rfl

theorem posSemidef_krausL [Fintype m] (K : κ → Matrix m n ℂ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (krausL K X).PosSemidef :=
  posSemidef_sum _ fun _ _ => hX.mul_mul_conjTranspose_same _

theorem one_kronecker_mul_apply_rect (R : Type*) [Fintype R] [DecidableEq R] (K : Matrix m n ℂ)
    {ι : Type*} (Y : Matrix (R × n) ι ℂ) (r : R) (a : m) (y : ι) :
    (((1 : Matrix R R ℂ) ⊗ₖ K) * Y) (r, a) y = ∑ i, K a i * Y (r, i) y := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, one_apply, ite_mul]

theorem mul_one_kronecker_conjTranspose_apply (R : Type*) [Fintype R] [DecidableEq R] (K : Matrix m n ℂ)
    {ι : Type*} (Y : Matrix ι (R × n) ℂ) (x : ι) (s : R) (b : m) :
    (Y * ((1 : Matrix R R ℂ) ⊗ₖ K)ᴴ) x (s, b) = ∑ j, Y x (s, j) * star (K b j) := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, kroneckerMap_apply, one_apply, mul_ite]

/-- `id_R ⊗ krausL K` has the Kraus operators `1_R ⊗ K c`. -/
theorem amplify_krausL (R : Type*) [Fintype R] [DecidableEq R] (K : κ → Matrix m n ℂ)
    (X : Matrix (R × n) (R × n) ℂ) :
    amplify R (krausL K) X = ∑ c, ((1 : Matrix R R ℂ) ⊗ₖ K c) * X * ((1 : Matrix R R ℂ) ⊗ₖ K c)ᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [amplify_apply, krausL_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_one_kronecker_conjTranspose_apply]
  simp only [one_kronecker_mul_apply_rect]
  simp only [Matrix.mul_apply, conjTranspose_apply, matBlock_apply]

theorem amplify_krausL_eq (R : Type*) [Fintype R] [DecidableEq R] (K : κ → Matrix m n ℂ) :
    amplify R (krausL K) = krausL fun c => (1 : Matrix R R ℂ) ⊗ₖ K c :=
  LinearMap.ext fun X => amplify_krausL R K X

theorem isCP_krausL [Fintype m] (K : κ → Matrix m n ℂ) : IsCP (krausL K) := fun k X hX => by
  rw [amplify_krausL]
  exact posSemidef_sum _ fun _ _ => hX.mul_mul_conjTranspose_same _

end Kraus

section Choi

variable [DecidableEq n]

/-! ## The Choi matrix -/

/-- The Choi matrix `∑ᵢⱼ |i⟩⟨j| ⊗ Φ(|i⟩⟨j|)` (input factor first). -/
def choi (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun x y => Φ (single x.1 y.1 1) x.2 y.2

@[simp] theorem choi_apply (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (x y : n × m) :
    choi Φ x y = Φ (single x.1 y.1 1) x.2 y.2 := rfl

section ChoiAlgebra

variable (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)

theorem choi_add : choi (Φ + Ψ) = choi Φ + choi Ψ := by ext; rfl

theorem choi_sub : choi (Φ - Ψ) = choi Φ - choi Ψ := by ext; rfl

theorem choi_smul (c : ℂ) : choi (c • Φ) = c • choi Φ := by ext; rfl

theorem choi_zero : choi (0 : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) = 0 := by ext; rfl

end ChoiAlgebra

/-- The unnormalized maximally entangled vector `|Ω⟩ = ∑ᵢ |i⟩|i⟩` on `n × n`. -/
def omegaVec (n : Type*) [DecidableEq n] : n × n → ℂ := fun x => if x.1 = x.2 then 1 else 0

/-- `|Ω⟩⟨Ω|` -/
def maxEnt (n : Type*) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  vecMulVec (omegaVec n) (star (omegaVec n))

theorem matBlock_maxEnt (i j : n) : matBlock (maxEnt n) i j = single i j 1 := by
  ext a b
  by_cases hi : i = a <;> by_cases hj : j = b <;>
    simp [maxEnt, omegaVec, vecMulVec_apply, hi, hj]

/-- `choi Φ = (id ⊗ Φ)(|Ω⟩⟨Ω|)`. -/
theorem choi_eq_amplify (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : choi Φ = amplify n Φ (maxEnt n) := by
  ext x y
  rw [choi_apply, amplify_apply, matBlock_maxEnt]

/-! ### Finite input -/

variable [Fintype n]

section ChoiFinite

variable (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)

/-- A linear map on matrices is determined by its values on the matrix units. -/
theorem apply_eq_sum_single (X : Matrix n n ℂ) :
    Φ X = ∑ i, ∑ j, X i j • Φ (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

/-- A linear map on matrices is determined by its Choi matrix. -/
theorem choi_injective : Function.Injective (choi : (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) → _) := by
  intro Φ Ψ h
  have hs : ∀ i j, Φ (single i j 1) = Ψ (single i j 1) := fun i j => by
    ext a b
    simpa using congrFun (congrFun h (i, a)) (j, b)
  exact LinearMap.ext fun X => by rw [apply_eq_sum_single Φ, apply_eq_sum_single Ψ]; simp only [hs]

end ChoiFinite

theorem posSemidef_maxEnt : (maxEnt n).PosSemidef := posSemidef_vecMulVec_self_star _

/-- `vec K (i, a) = K a i`: the vectorization of `K : Matrix m n ℂ` as a vector on `n × m`. -/
def vecK (K : Matrix m n ℂ) : n × m → ℂ := fun x => K x.2 x.1

/-- The Choi matrix of a Kraus map is `∑ c, |vec K c⟩⟨vec K c|`. -/
theorem choi_krausL {κ : Type*} [Fintype κ] (K : κ → Matrix m n ℂ) :
    choi (krausL K) = ∑ c, vecMulVec (vecK (K c)) (star (vecK (K c))) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choi_apply, krausL_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.mul_apply, single_apply, vecMulVec_apply, vecK, ite_and, mul_ite, ite_mul]

/-- The easy direction of Choi's theorem. -/
theorem IsCP.posSemidef_choi {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsCP Φ) : (choi Φ).PosSemidef := by
  have e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have h1 := h _ _ ((posSemidef_maxEnt (n := n)).submatrix (Prod.map e.symm id))
  rw [amplify_submatrix, ← choi_eq_amplify] at h1
  have h2 := h1.submatrix (Prod.map e id)
  have he : (Prod.map e.symm id ∘ Prod.map e id : n × m → n × m) = id := by
    funext ⟨a, b⟩; simp
  rwa [submatrix_submatrix, he, submatrix_id_id] at h2

/-! ### Choi's theorem and the Kraus form -/

variable [Fintype m]

/-- The hard direction of Choi's theorem: a positive semidefinite Choi matrix gives a Kraus form. -/
theorem exists_krausL_of_posSemidef_choi {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h : (choi Φ).PosSemidef) : ∃ (r : ℕ) (K : Fin r → Matrix m n ℂ), Φ = krausL K := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  refine ⟨r, fun c => Matrix.of fun a i => v c (i, a), choi_injective ?_⟩
  rw [hv, choi_krausL]
  rfl

theorem IsCP.exists_krausL {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsCP Φ) :
    ∃ (r : ℕ) (K : Fin r → Matrix m n ℂ), Φ = krausL K :=
  exists_krausL_of_posSemidef_choi h.posSemidef_choi

/-- **Choi's theorem.** -/
theorem isCP_iff_posSemidef_choi {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    IsCP Φ ↔ (choi Φ).PosSemidef := by
  refine ⟨IsCP.posSemidef_choi, fun h => ?_⟩
  obtain ⟨r, K, rfl⟩ := exists_krausL_of_posSemidef_choi h
  exact isCP_krausL K

theorem isCP_iff_exists_krausL {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} :
    IsCP Φ ↔ ∃ (r : ℕ) (K : Fin r → Matrix m n ℂ), Φ = krausL K :=
  ⟨IsCP.exists_krausL, fun ⟨_, K, h⟩ => h ▸ isCP_krausL K⟩

/-- Complete positivity with an ancilla of any finite type. -/
theorem IsCP.posSemidef_amplify {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsCP Φ)
    (R : Type*) [Fintype R] [DecidableEq R] {X : Matrix (R × n) (R × n) ℂ} (hX : X.PosSemidef) :
    (amplify R Φ X).PosSemidef := by
  obtain ⟨r, K, rfl⟩ := h.exists_krausL
  rw [amplify_krausL]
  exact posSemidef_sum _ fun _ _ => hX.mul_mul_conjTranspose_same _

/-- A completely positive map is positive. -/
theorem IsCP.posSemidef_apply {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsCP Φ) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  obtain ⟨r, K, rfl⟩ := h.exists_krausL
  exact posSemidef_krausL K hX

/-- `id_R ⊗ Φ` is completely positive when `Φ` is. -/
theorem IsCP.amplify {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsCP Φ) (R : Type*) [Fintype R]
    [DecidableEq R] : IsCP (Rqc.amplify R Φ) := by
  obtain ⟨r, K, rfl⟩ := h.exists_krausL
  rw [amplify_krausL_eq]
  exact isCP_krausL _

section CPOrderChoi

variable {Φ Ψ Θ Φ' Ψ' : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}

theorem cpLe_iff_posSemidef_choi : CPLe Φ Ψ ↔ (choi Ψ - choi Φ).PosSemidef := by
  rw [CPLe, isCP_iff_posSemidef_choi, choi_sub]

open MatrixOrder in
/-- `Φ ≤_CP Ψ` iff the Choi matrices are ordered in the Loewner order. -/
theorem cpLe_iff_choi_le : CPLe Φ Ψ ↔ choi Φ ≤ choi Ψ := by
  rw [cpLe_iff_posSemidef_choi, Matrix.le_iff]

open MatrixOrder in
theorem CPLe.antisymm (h₁ : CPLe Φ Ψ) (h₂ : CPLe Ψ Φ) : Φ = Ψ :=
  choi_injective (le_antisymm (cpLe_iff_choi_le.mp h₁) (cpLe_iff_choi_le.mp h₂))

/-- `⊗ id_R` preserves the CP order. -/
theorem CPLe.amplify (h : CPLe Φ Ψ) (R : Type*) [Fintype R] [DecidableEq R] :
    CPLe (Rqc.amplify R Φ) (Rqc.amplify R Ψ) := by
  rw [CPLe, ← amplify_sub]; exact IsCP.amplify h R

theorem CPLe.posSemidef_sub_apply (h : CPLe Φ Ψ) {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (Ψ X - Φ X).PosSemidef :=
  IsCP.posSemidef_apply h hX

theorem CPLe.posSemidef_sub_amplify (h : CPLe Φ Ψ) (R : Type*) [Fintype R] [DecidableEq R]
    {X : Matrix (R × n) (R × n) ℂ} (hX : X.PosSemidef) :
    (Rqc.amplify R Ψ X - Rqc.amplify R Φ X).PosSemidef := by
  have := IsCP.posSemidef_amplify h R hX
  rwa [amplify_sub] at this

end CPOrderChoi

end Choi

end Rqc

/-! ## The maximally entangled state -/

namespace StrongKDesign

noncomputable section

/-- The unnormalized maximally entangled vector `∑ₓ eₓ ⊗ eₓ`. -/
def bellVec (X : Type*) [DecidableEq X] (x : X × X) : ℂ := if x.1 = x.2 then 1 else 0

/-- The unnormalized maximally entangled state `|v⟩⟨v|`, `v = bellVec X`. -/
def bellOmega (X : Type*) [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  Matrix.vecMulVec (bellVec X) (star (bellVec X))

/-- The entangled state is positive semidefinite. -/
theorem posSemidef_bellOmega (X : Type*) [Fintype X] [DecidableEq X] : (bellOmega X).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- `M ⊗ 1` maps the entangled vector to the vector of the entries of `M`. -/
theorem kron_one_mulVec_bellVec {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ bellVec X) s = M s.1 s.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, bellVec, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  simp

/-- Conjugation of the entangled state by `M ⊗ 1` has the entries `M_s conj M_{s'}`. -/
theorem bellOmega_conj_apply {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) (s s' : X × X) :
    ((M ⊗ₖ (1 : Matrix X X ℂ)) * bellOmega X * (M ⊗ₖ (1 : Matrix X X ℂ))ᴴ : Matrix (X × X) (X × X) ℂ) s s' =
      M s.1 s.2 * star (M s'.1 s'.2) := by
  rw [bellOmega, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.vecMulVec_apply,
    Pi.star_apply, kron_one_mulVec_bellVec, kron_one_mulVec_bellVec]

end

end StrongKDesign
