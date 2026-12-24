import PathGap.Sector.CrossSums

/-!
# The parts of the Casimir operator on two vectors fixed by site subgroups

Let `R` be a representation on `W` of the matrices on `ℂ^α ⊗ ℂ^μ ⊗ ℂ^γ`, with legs of dimensions `a, m, c`. Let `v` be
killed by `ρ(B ⊗ 1)` and `ρ(1 ⊗ Y)`, let `y` be killed by `ρ(B ⊗ M ⊗ 1)` and `ρ(1 ⊗ 1 ⊗ C)`, and let both be
eigenvectors of the Casimir operator with eigenvalue `L`.

* `LieRep.XAM_isSymmetric`, `LieRep.XMC_isSymmetric`, `LieRep.XAC_isSymmetric`, `LieRep.XAMC_isSymmetric`;
* `LieRep.XMC_eq_zero`, `LieRep.XAM_eq_zero`: `XMC v = 0` and `XAM y = 0`;
* `LieRep.sum_parts_left`, `LieRep.sum_parts_right`: `(XAM + XAC + XAMC) v = L v`, `(XMC + XAC + XAMC) y = L y`;
* `LieRep.inner_XAMC`: `⟪y, XAMC v⟫ = L ⟪y, v⟫ - ⟪y, XAC v⟫`;
* `LieRep.inner_XMC_XAM`, `LieRep.inner_XMC_XAC`, `LieRep.inner_XAC_XAM`: the inner products `⟪XMC y, XAM v⟫`,
  `⟪XMC y, XAC v⟫` and `⟪XAC y, XAM v⟫` in terms of `⟪y, XAC v⟫` and `⟪y, XAMC v⟫`.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

open PathGap.Cross

variable {ι ι' α μ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype α] [DecidableEq α]
  [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

namespace LieRep

/-! ### Symmetry -/

theorem inner_sq (R : LieRep ι W) {X Y : Matrix ι ι ℂ} (h : Xᴴ = Y) (u w : W) :
    inner ℂ (R.ρ X (R.ρ Y u)) w = inner ℂ u (R.ρ X (R.ρ Y w)) := by
  rw [R.adj, R.adj, h, ← h, Matrix.conjTranspose_conjTranspose]

theorem XAM_isSymmetric (R : LieRep (α × μ × γ) W) : R.XAM.IsSymmetric := by
  intro u w
  simp only [XAM, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, map_inv₀, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, conjTranspose_tl]) u w

theorem XMC_isSymmetric (R : LieRep (α × μ × γ) W) : R.XMC.IsSymmetric := by
  intro u w
  simp only [XMC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, map_inv₀, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, conjTranspose_tl]) u w

theorem XAC_isSymmetric (R : LieRep (α × μ × γ) W) : R.XAC.IsSymmetric := by
  intro u w
  simp only [XAC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, map_inv₀, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, conjTranspose_tl]) u w

theorem XAMC_isSymmetric (R : LieRep (α × μ × γ) W) : R.XAMC.IsSymmetric := by
  intro u w
  simp only [XAMC, LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, conjTranspose_tl]) u w

/-! ### The Casimir operator as a sum over the legs -/

/-- `(X, X') ↦ ρ(X ⊗ M ⊗ C) ρ(X' ⊗ M' ⊗ C') w`. -/
def formA (R : LieRep (α × μ × γ) W) (w : W) (M M' : Matrix μ μ ℂ) (C C' : Matrix γ γ ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun X X' => R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w))
    (by intros; simp [add_kronecker]) (by intros; simp [smul_kronecker])
    (by intros; simp [add_kronecker]) (by intros; simp [smul_kronecker])

/-- `(M, M') ↦ ρ(X ⊗ M ⊗ C) ρ(X' ⊗ M' ⊗ C') w`. -/
def formM (R : LieRep (α × μ × γ) W) (w : W) (X X' : Matrix α α ℂ) (C C' : Matrix γ γ ℂ) :
    Matrix μ μ ℂ →ₗ[ℂ] Matrix μ μ ℂ →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun M M' => R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w))
    (by intros; simp [add_kronecker, kronecker_add]) (by intros; simp [smul_kronecker, kronecker_smul])
    (by intros; simp [add_kronecker, kronecker_add]) (by intros; simp [smul_kronecker, kronecker_smul])

/-- `(C, C') ↦ ρ(X ⊗ M ⊗ C) ρ(X' ⊗ M' ⊗ C') w`. -/
def formC (R : LieRep (α × μ × γ) W) (w : W) (X X' : Matrix α α ℂ) (M M' : Matrix μ μ ℂ) :
    Matrix γ γ ℂ →ₗ[ℂ] Matrix γ γ ℂ →ₗ[ℂ] W :=
  LinearMap.mk₂ ℂ (fun C C' => R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w))
    (by intros; simp [kronecker_add]) (by intros; simp [kronecker_smul])
    (by intros; simp [kronecker_add]) (by intros; simp [kronecker_smul])

theorem formA_apply (R : LieRep (α × μ × γ) W) (w : W) (M M' : Matrix μ μ ℂ) (C C' : Matrix γ γ ℂ)
    (X X' : Matrix α α ℂ) :
    R.formA w M M' C C' X X' = R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w) := rfl

theorem formM_apply (R : LieRep (α × μ × γ) W) (w : W) (M M' : Matrix μ μ ℂ) (C C' : Matrix γ γ ℂ)
    (X X' : Matrix α α ℂ) :
    R.formM w X X' C C' M M' = R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w) := rfl

theorem formC_apply (R : LieRep (α × μ × γ) W) (w : W) (M M' : Matrix μ μ ℂ) (C C' : Matrix γ γ ℂ)
    (X X' : Matrix α α ℂ) :
    R.formC w X X' M M' C C' = R.ρ (X ⊗ₖ (M ⊗ₖ C)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ C')) w) := rfl

/-- The Casimir operator as a sum over the matrix units of the three legs. -/
theorem casimir_eq_legs (R : LieRep (α × μ × γ) W) (w : W) :
    R.casimir w = ∑ i : α, ∑ i' : α, ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
      R.ρ (mu i i' ⊗ₖ (mu k k' ⊗ₖ mu l l')) (R.ρ (mu i' i ⊗ₖ (mu k' k ⊗ₖ mu l' l)) w) := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, Fintype.sum_prod_type, mu,
    single_kronecker_single, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc _ = ∑ k : μ, ∑ i' : α, ∑ l : γ, ∑ k' : μ, ∑ l' : γ,
        R.ρ (single (i, k, l) (i', k', l') 1) (R.ρ (single (i', k', l') (i, k, l) 1) w) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- The decomposition of the Casimir operator into its parts on one, two and three legs. -/
theorem casimir_decomp [Nonempty α] [Nonempty μ] [Nonempty γ] (R : LieRep (α × μ × γ) W) (w : W) :
    R.casimir w = R.XAMC w + R.XAM w + R.XMC w + R.XAC w
      + ((Fintype.card μ : ℂ)⁻¹ * (Fintype.card γ : ℂ)⁻¹) • ∑ i : α, ∑ i' : α,
          R.ρ (tl i i' ⊗ₖ 1) (R.ρ (tl i' i ⊗ₖ 1) w)
      + ((Fintype.card α : ℂ)⁻¹ * (Fintype.card γ : ℂ)⁻¹) • ∑ k : μ, ∑ k' : μ,
          R.ρ (1 ⊗ₖ (tl k k' ⊗ₖ 1)) (R.ρ (1 ⊗ₖ (tl k' k ⊗ₖ 1)) w)
      + ((Fintype.card α : ℂ)⁻¹ * (Fintype.card μ : ℂ)⁻¹) • ∑ l : γ, ∑ l' : γ,
          R.ρ (1 ⊗ₖ (1 ⊗ₖ tl l l')) (R.ρ (1 ⊗ₖ (1 ⊗ₖ tl l' l)) w) := by
  have hC : ∀ X X' M M', ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ (M ⊗ₖ mu l l')) (R.ρ (X' ⊗ₖ (M' ⊗ₖ mu l' l)) w) =
      ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ (M ⊗ₖ tl l l')) (R.ρ (X' ⊗ₖ (M' ⊗ₖ tl l' l)) w)
        + (Fintype.card γ : ℂ)⁻¹ • R.ρ (X ⊗ₖ (M ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ 1)) w) :=
    fun X X' M M' => sum_unit (R.formC w X X' M M')
  have hM : ∀ X X', ∑ k : μ, ∑ k' : μ, R.ρ (X ⊗ₖ (mu k k' ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (mu k' k ⊗ₖ 1)) w) =
      ∑ k : μ, ∑ k' : μ, R.ρ (X ⊗ₖ (tl k k' ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (tl k' k ⊗ₖ 1)) w)
        + (Fintype.card μ : ℂ)⁻¹ • R.ρ (X ⊗ₖ (1 ⊗ₖ (1 : Matrix γ γ ℂ))) (R.ρ (X' ⊗ₖ (1 ⊗ₖ 1)) w) :=
    fun X X' => sum_unit (R.formM w X X' 1 1)
  have hM' : ∀ X X', ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
      R.ρ (X ⊗ₖ (mu k k' ⊗ₖ tl l l')) (R.ρ (X' ⊗ₖ (mu k' k ⊗ₖ tl l' l)) w) =
      ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ (tl k k' ⊗ₖ tl l l')) (R.ρ (X' ⊗ₖ (tl k' k ⊗ₖ tl l' l)) w)
        + (Fintype.card μ : ℂ)⁻¹ • ∑ l : γ, ∑ l' : γ,
          R.ρ (X ⊗ₖ (1 ⊗ₖ tl l l')) (R.ρ (X' ⊗ₖ (1 ⊗ₖ tl l' l)) w) := by
    intro X X'
    have := sum_unit (∑ l : γ, ∑ l' : γ, R.formM w X X' (tl l l') (tl l' l))
    simpa only [LinearMap.sum_apply, formM_apply] using this
  have hA3 := sum_unit (∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ, R.formA w (tl k k') (tl k' k) (tl l l') (tl l' l))
  have hAC := sum_unit (∑ l : γ, ∑ l' : γ, R.formA w 1 1 (tl l l') (tl l' l))
  have hAM := sum_unit (∑ k : μ, ∑ k' : μ, R.formA w (tl k k') (tl k' k) 1 1)
  have hA := sum_unit (R.formA w 1 1 1 1)
  simp only [LinearMap.sum_apply, formA_apply] at hA3 hAC hAM hA
  simp only [one_kronecker_one] at hM hA
  rw [casimir_eq_legs]
  simp only [hC, Finset.sum_add_distrib, ← Finset.smul_sum, hM, hM', hA3, hAC, hAM, hA, XAMC, XAM, XMC, XAC,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, R.one,
    LinearMap.zero_apply]
  module

section Parts

variable {R : LieRep (α × μ × γ) W} {v y : W} {L : ℂ}

/-- `XMC v = 0` if `v` is killed by `ρ(1 ⊗ Y)` (`hMC`). -/
theorem XMC_eq_zero (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) : R.XMC v = 0 := by
  simp [XMC, LinearMap.sum_apply, hMC]

/-- `XAM y = 0` if `y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`). -/
theorem XAM_eq_zero
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0) : R.XAM y = 0 := by
  simp [XAM, LinearMap.sum_apply, hAM]

/-- `(XAM + XAC + XAMC) v = L v`. Hypotheses: `v` is killed by `ρ(B ⊗ 1)` (`hA`) and `ρ(1 ⊗ Y)` (`hMC`),
and `casimir v = L v` (`hL`). -/
theorem sum_parts_left [Nonempty α] [Nonempty μ] [Nonempty γ]
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) v = 0)
    (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) (hL : R.casimir v = L • v) :
    R.XAM v + R.XAC v + R.XAMC v = L • v := by
  rw [← hL, casimir_decomp, XMC_eq_zero hMC]
  simp only [hA, hMC, map_zero, Finset.sum_const_zero, smul_zero]
  abel

/-- `(XMC + XAC + XAMC) y = L y`. Hypotheses: `y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`) and `ρ(1 ⊗ 1 ⊗ C)` (`hC`),
and `casimir y = L y` (`hL`). -/
theorem sum_parts_right [Nonempty α] [Nonempty μ] [Nonempty γ]
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0)
    (hL : R.casimir y = L • y) :
    R.XMC y + R.XAC y + R.XAMC y = L • y := by
  have hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) y = 0 := fun B => by
    rw [← one_kronecker_one]; exact hAM B 1
  rw [← hL, casimir_decomp, XAM_eq_zero hAM]
  simp only [hA, hAM, hC, map_zero, Finset.sum_const_zero, smul_zero]
  abel

/-- `⟪y, XAMC v⟫ = L ⟪y, v⟫ - ⟪y, XAC v⟫`. Hypotheses: `v` is killed by `ρ(B ⊗ 1)` (`hA`) and `ρ(1 ⊗ Y)` (`hMC`),
`y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`), and `casimir v = L v` (`hL`). -/
theorem inner_XAMC [Nonempty α] [Nonempty μ] [Nonempty γ]
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) v = 0)
    (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0)
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0)
    (hL : R.casimir v = L • v) :
    inner ℂ y (R.XAMC v) = L * inner ℂ y v - inner ℂ y (R.XAC v) := by
  have h := congrArg (inner ℂ y) (sum_parts_left hA hMC hL)
  rw [inner_add_right, inner_add_right, inner_smul_right, ← R.XAM_isSymmetric, XAM_eq_zero hAM, inner_zero_left] at h
  linear_combination h

end Parts

/-! ### Sums over matrix units on two legs -/

/-- `∑ ρ(e ⊗ e' ⊗ 1) ρ(e* ⊗ e'* ⊗ 1)`, over the matrix units of the first two legs. -/
def uAM (R : LieRep (α × μ × γ) W) (w : W) : W :=
  ∑ i : α, ∑ i' : α, ∑ k : μ, ∑ k' : μ,
    R.ρ (mu i i' ⊗ₖ (mu k k' ⊗ₖ (1 : Matrix γ γ ℂ))) (R.ρ (mu i' i ⊗ₖ (mu k' k ⊗ₖ (1 : Matrix γ γ ℂ))) w)

/-- `∑ ρ(1 ⊗ e ⊗ e') ρ(1 ⊗ e* ⊗ e'*)`, over the matrix units of the last two legs. -/
def uMC (R : LieRep (α × μ × γ) W) : W →ₗ[ℂ] W :=
  ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
    R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (mu k k' ⊗ₖ mu l l')) ∘ₗ R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l))

theorem uMC_apply (R : LieRep (α × μ × γ) W) (w : W) :
    R.uMC w = ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
      R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (mu k k' ⊗ₖ mu l l')) (R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l)) w) := by
  simp only [uMC, LinearMap.sum_apply, LinearMap.comp_apply]

/-- `∑ ρ(e ⊗ 1 ⊗ e') ρ(e* ⊗ 1 ⊗ e'*)`, over the matrix units of the outer two legs. -/
def uAC (R : LieRep (α × μ × γ) W) (w : W) : W :=
  ∑ i : α, ∑ i' : α, ∑ l : γ, ∑ l' : γ,
    R.ρ (mu i i' ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ mu l l')) (R.ρ (mu i' i ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ mu l' l)) w)

theorem uAM_eq [Nonempty α] [Nonempty μ] [Nonempty γ] (R : LieRep (α × μ × γ) W) (w : W)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) w = 0)
    (hM : ∀ M : Matrix μ μ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) w = 0) :
    R.uAM w = (Fintype.card γ : ℂ) • R.XAM w := by
  have hc : (Fintype.card γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ X X', _ := fun X X' => sum_unit (R.formM w X X' 1 1)
  have h2 := sum_unit (∑ k : μ, ∑ k' : μ, R.formA w (tl k k') (tl k' k) 1 1)
  simp only [LinearMap.sum_apply, formA_apply, formM_apply, hA, hM, map_zero, Finset.sum_const_zero, smul_zero,
    add_zero] at h1 h2
  simp only [uAM, h1, h2, XAM, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem uMC_eq [Nonempty α] [Nonempty μ] [Nonempty γ] (R : LieRep (α × μ × γ) W) (w : W)
    (hM : ∀ M : Matrix μ μ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) w = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) w = 0) :
    R.uMC w = (Fintype.card α : ℂ) • R.XMC w := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ M M', _ := fun M M' => sum_unit (R.formC w 1 1 M M')
  have h2 := sum_unit (∑ l : γ, ∑ l' : γ, R.formM w 1 1 (tl l l') (tl l' l))
  simp only [LinearMap.sum_apply, formC_apply, formM_apply, hC, hM, map_zero, Finset.sum_const_zero, smul_zero,
    add_zero] at h1 h2
  simp only [uMC_apply, h1, h2, XMC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem uAC_eq [Nonempty α] [Nonempty μ] [Nonempty γ] (R : LieRep (α × μ × γ) W) (w : W)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) w = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) w = 0) :
    R.uAC w = (Fintype.card μ : ℂ) • R.XAC w := by
  have hc : (Fintype.card μ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ X X', _ := fun X X' => sum_unit (R.formC w X X' 1 1)
  have h2 := sum_unit (∑ l : γ, ∑ l' : γ, R.formA w 1 1 (tl l l') (tl l' l))
  simp only [LinearMap.sum_apply, formC_apply, formA_apply, hC, hA, map_zero, Finset.sum_const_zero, smul_zero,
    add_zero] at h1 h2
  simp only [uAC, h1, h2, XAC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem inner_uMC (R : LieRep (α × μ × γ) W) (u w : W) : inner ℂ (R.uMC u) w = inner ℂ u (R.uMC w) := by
  simp only [uMC_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, mu]) u w

theorem inner_uAM (R : LieRep (α × μ × γ) W) (u w : W) : inner ℂ (R.uAM u) w = inner ℂ u (R.uAM w) := by
  simp only [uAM, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp [conjTranspose_kronecker, mu]) u w

theorem inner_casimir (R : LieRep ι W) (u w : W) : inner ℂ (R.casimir u) w = inner ℂ u (R.casimir w) := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact R.inner_sq (by simp) u w

/-! ### The product of two parts on a vector killed by one of them -/

/-- Moving two operators that kill `w` through two others. -/
theorem commute_through (R : LieRep ι W) {F G D E : Matrix ι ι ℂ} {w : W} (hF : R.ρ F w = 0) (hG : R.ρ G w = 0) :
    R.ρ F (R.ρ G (R.ρ D (R.ρ E w))) =
      R.ρ (F * (G * D - D * G) - (G * D - D * G) * F) (R.ρ E w)
      + R.ρ D (R.ρ (F * (G * E - E * G) - (G * E - E * G) * F) w)
      + R.ρ (G * D - D * G) (R.ρ (F * E - E * F) w)
      + R.ρ (F * D - D * F) (R.ρ (G * E - E * G) w) := by
  simp only [R.lie]
  simp only [hF, hG, map_zero, map_sub, sub_zero]
  abel

/-- The double commutators of `B ⊗ M ⊗ 1` with the matrix units of the last two legs. -/
theorem sum_double_commutator_legs (B : Matrix α α ℂ) (M : Matrix μ μ ℂ) :
    ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
      ((1 : Matrix α α ℂ) ⊗ₖ (mu k k' ⊗ₖ mu l l') *
          ((1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l) * (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ)))
            - (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) * (1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l))
        - ((1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l) * (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ)))
            - (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) * (1 : Matrix α α ℂ) ⊗ₖ (mu k' k ⊗ₖ mu l' l)) *
          (1 : Matrix α α ℂ) ⊗ₖ (mu k k' ⊗ₖ mu l l')) =
      (2 * (Fintype.card μ * Fintype.card γ) : ℂ) • (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ)))
        - (2 * (M.trace * Fintype.card γ) : ℂ) • (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) := by
  have h := congrArg (fun Z => B ⊗ₖ Z) (sum_double_commutator (M ⊗ₖ (1 : Matrix γ γ ℂ)))
  simp only [Fintype.sum_prod_type, trace_kronecker, trace_one, Fintype.card_prod, Nat.cast_mul] at h
  have hs : ∀ (s : μ → γ → μ → γ → Matrix (μ × γ) (μ × γ) ℂ), B ⊗ₖ (∑ k, ∑ l, ∑ k', ∑ l', s k l k' l') =
      ∑ k, ∑ k', ∑ l, ∑ l', B ⊗ₖ s k l k' l' := by
    intro s
    simp only [← kronLeft_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hs] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun l' _ => ?_
    simp only [mu, single_kronecker_single, mul_one, ← mul_kronecker_mul, one_mul, ← kron_sub]
  · simp only [kron_sub, kronecker_smul, one_kronecker_one]

omit [DecidableEq μ] in
theorem commutator_legs (X : Matrix α α ℂ) (K M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ) :
    (1 : Matrix α α ℂ) ⊗ₖ (K ⊗ₖ C) * (X ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ)))
      - (X ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) * (1 : Matrix α α ℂ) ⊗ₖ (K ⊗ₖ C) = X ⊗ₖ ((K * M - M * K) ⊗ₖ C) := by
  simp only [← mul_kronecker_mul, one_mul, mul_one, sub_kron, kron_sub]

theorem uMC_apply_two (R : LieRep (α × μ × γ) W) (v : W)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0)
    (hMC : ∀ (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ), R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (M ⊗ₖ C)) v = 0)
    (X X' : Matrix α α ℂ) (M M' : Matrix μ μ ℂ) :
    R.uMC (R.ρ (X ⊗ₖ (M ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ 1)) v)) =
      (4 * (Fintype.card μ * Fintype.card γ) : ℂ) • R.ρ (X ⊗ₖ (M ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ 1)) v)
      - (2 * (M.trace * Fintype.card γ) : ℂ) • R.ρ (X ⊗ₖ (1 ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (M' ⊗ₖ 1)) v)
      + (2 : ℂ) • ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
          R.ρ (X ⊗ₖ ((mu k k' * M - M * mu k k') ⊗ₖ mu l l'))
            (R.ρ (X' ⊗ₖ ((mu k' k * M' - M' * mu k' k) ⊗ₖ mu l' l)) v) := by
  have e1 := congrArg (fun Z => R.ρ Z (R.ρ (X' ⊗ₖ (M' ⊗ₖ 1)) v)) (sum_double_commutator_legs (γ := γ) X M)
  have e2 := congrArg (fun Z => R.ρ (X ⊗ₖ (M ⊗ₖ 1)) (R.ρ Z v)) (sum_double_commutator_legs (γ := γ) X' M')
  simp only [map_sum, LinearMap.sum_apply] at e1 e2
  have e3 : ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ ((mu k' k * M - M * mu k' k) ⊗ₖ mu l' l))
        (R.ρ (X' ⊗ₖ ((mu k k' * M' - M' * mu k k') ⊗ₖ mu l l')) v) =
      ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ ((mu k k' * M - M * mu k k') ⊗ₖ mu l l'))
        (R.ρ (X' ⊗ₖ ((mu k' k * M' - M' * mu k' k) ⊗ₖ mu l' l)) v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => Finset.sum_comm
  simp only [uMC_apply, R.commute_through (hMC _ _) (hMC _ _), Finset.sum_add_distrib]
  rw [e1, e2]
  simp only [commutator_legs, e3]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hA, smul_zero, sub_zero]
  module

/-- The product of the sums over the last two and the first two legs, on a vector killed by `ρ(B ⊗ 1)` and
`ρ(1 ⊗ M ⊗ C)`. -/
theorem uMC_uAM (R : LieRep (α × μ × γ) W) (v : W)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0)
    (hMC : ∀ (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ), R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (M ⊗ₖ C)) v = 0) :
    R.uMC (R.uAM v) = (4 * (Fintype.card μ * Fintype.card γ) : ℂ) • R.uAM v + (4 : ℂ) • R.uAC v
      - (4 * Fintype.card μ : ℂ) • R.casimir v := by
  have ht : ∀ X X' : Matrix α α ℂ, ∑ r : μ, ∑ r' : μ, (2 * ((mu r r').trace * Fintype.card γ) : ℂ) •
      R.ρ (X ⊗ₖ (1 ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (mu r' r ⊗ₖ (1 : Matrix γ γ ℂ))) v) = 0 := by
    intro X X'
    have h1 : ∀ r r' : μ, (2 * ((mu r r').trace * Fintype.card γ) : ℂ) •
        R.ρ (X ⊗ₖ (1 ⊗ₖ 1)) (R.ρ (X' ⊗ₖ (mu r' r ⊗ₖ (1 : Matrix γ γ ℂ))) v) =
        if r = r' then (2 * Fintype.card γ : ℂ) • R.formM v X X' 1 1 1 (mu r r) else 0 := by
      intro r r'
      split_ifs with h
      · subst h; simp [mu, formM_apply]
      · simp [mu, Matrix.trace_single_eq_of_ne _ _ _ h]
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum, ← map_sum, sum_mu_diag]
    simp only [formM_apply, hA, map_zero, smul_zero]
  have hJ : ∀ X X' : Matrix α α ℂ, ∑ r : μ, ∑ r' : μ, ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
        R.ρ (X ⊗ₖ ((mu k k' * mu r r' - mu r r' * mu k k') ⊗ₖ mu l l'))
          (R.ρ (X' ⊗ₖ ((mu k' k * mu r' r - mu r' r * mu k' k) ⊗ₖ mu l' l)) v) =
      (2 : ℂ) • ∑ l : γ, ∑ l' : γ, R.ρ (X ⊗ₖ (1 ⊗ₖ mu l l')) (R.ρ (X' ⊗ₖ (1 ⊗ₖ mu l' l)) v)
      - (2 * Fintype.card μ : ℂ) • ∑ k : μ, ∑ k' : μ, ∑ l : γ, ∑ l' : γ,
          R.ρ (X ⊗ₖ (mu k k' ⊗ₖ mu l l')) (R.ρ (X' ⊗ₖ (mu k' k ⊗ₖ mu l' l)) v) := by
    intro X X'
    have h := sum_commutator (∑ l : γ, ∑ l' : γ, R.formM v X X' (mu l l') (mu l' l))
    simp only [LinearMap.sum_apply, formM_apply] at h
    rw [← h, sum_comm_pairs]
  simp only [uAM, map_sum, uMC_apply_two R v hA hMC, Finset.sum_add_distrib, Finset.sum_sub_distrib, ht,
    ← Finset.smul_sum, hJ, Finset.sum_const_zero, casimir_eq_legs, uAC]
  module

/-! ### Permutations of the legs -/

/-- The representation with relabelled indices. -/
def reindex (R : LieRep ι W) (e : ι' ≃ ι) : LieRep ι' W where
  ρ := R.ρ ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap
  lie X Y w := by
    simp [← R.lie, Matrix.submatrix_sub, Matrix.submatrix_mul_equiv]
  adj X w w' := by
    simp [R.adj, Matrix.conjTranspose_submatrix]
  one := by
    ext w
    simp [R.one]

theorem reindex_apply (R : LieRep ι W) (e : ι' ≃ ι) (X : Matrix ι' ι' ℂ) :
    (R.reindex e).ρ X = R.ρ (X.submatrix e.symm e.symm) := rfl

theorem reindex_casimir (R : LieRep ι W) (e : ι' ≃ ι) (w : W) : (R.reindex e).casimir w = R.casimir w := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, reindex_apply, Matrix.submatrix_single_equiv,
    Equiv.symm_symm]
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e fun j => R.ρ (single (e i) j 1) (R.ρ (single j (e i) 1) w)

/-- Exchange of the last two legs. -/
def swapLast (R : LieRep (α × μ × γ) W) : LieRep (α × γ × μ) W :=
  R.reindex ((Equiv.refl α).prodCongr (Equiv.prodComm γ μ))

/-- Cyclic permutation of the legs. -/
def rotate (R : LieRep (α × μ × γ) W) : LieRep (γ × α × μ) W :=
  R.reindex ((Equiv.prodComm γ (α × μ)).trans (Equiv.prodAssoc α μ γ))

theorem swapLast_apply (R : LieRep (α × μ × γ) W) (X : Matrix α α ℂ) (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ) :
    R.swapLast.ρ (X ⊗ₖ (C ⊗ₖ M)) = R.ρ (X ⊗ₖ (M ⊗ₖ C)) := by
  rw [swapLast, reindex_apply]
  congr 1
  ext ⟨i, k, l⟩ ⟨i', k', l'⟩
  simp [kroneckerMap_apply, mul_comm (C l l')]

theorem rotate_apply (R : LieRep (α × μ × γ) W) (X : Matrix α α ℂ) (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ) :
    R.rotate.ρ (C ⊗ₖ (X ⊗ₖ M)) = R.ρ (X ⊗ₖ (M ⊗ₖ C)) := by
  rw [rotate, reindex_apply]
  congr 1
  ext ⟨i, k, l⟩ ⟨i', k', l'⟩
  simp [kroneckerMap_apply, mul_comm (C l l'), mul_assoc]

theorem uMC_uAC (R : LieRep (α × μ × γ) W) (v : W)
    (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0)
    (hMC : ∀ (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ), R.ρ ((1 : Matrix α α ℂ) ⊗ₖ (M ⊗ₖ C)) v = 0) :
    R.uMC (R.uAC v) = (4 * (Fintype.card γ * Fintype.card μ) : ℂ) • R.uAC v + (4 : ℂ) • R.uAM v
      - (4 * Fintype.card γ : ℂ) • R.casimir v := by
  have h := uMC_uAM R.swapLast v (by simpa only [swapLast_apply] using hA)
    (fun C M => by rw [swapLast_apply]; exact hMC M C)
  have h1 : ∀ w, R.swapLast.uMC w = R.uMC w := fun w => by
    simp only [uMC_apply, swapLast_apply]; exact sum_comm_pairs _
  have h2 : R.swapLast.uAM v = R.uAC v := by simp only [uAM, uAC, swapLast_apply]
  have h3 : R.swapLast.uAC v = R.uAM v := by simp only [uAM, uAC, swapLast_apply]
  rwa [h1, h2, h3, swapLast, reindex_casimir] at h

theorem uAM_uAC (R : LieRep (α × μ × γ) W) (y : W)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0)
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0) :
    R.uAM (R.uAC y) = (4 * (Fintype.card α * Fintype.card μ) : ℂ) • R.uAC y + (4 : ℂ) • R.uMC y
      - (4 * Fintype.card α : ℂ) • R.casimir y := by
  have h := uMC_uAM R.rotate y (by simpa only [rotate_apply] using hC)
    (fun B M => by rw [rotate_apply]; exact hAM B M)
  have h1 : ∀ w, R.rotate.uMC w = R.uAM w := fun w => by simp only [uMC_apply, uAM, rotate_apply]
  have h2 : R.rotate.uAM y = R.uAC y := by
    simp only [uAM, uAC, rotate_apply]; exact sum_comm_pairs _
  have h3 : R.rotate.uAC y = R.uMC y := by
    simp only [uAC, uMC_apply, rotate_apply]; exact sum_comm_pairs _
  rwa [h1, h2, h3, rotate, reindex_casimir] at h

/-! ### The cross terms -/

section CrossTerms

variable [Nonempty α] [Nonempty μ] [Nonempty γ] {R : LieRep (α × μ × γ) W} {v y : W} {L : ℂ}

/-- `⟪XMC y, XAM v⟫ = -(4 m / (a c)) ⟪y, XAMC v⟫`.
Hypotheses: `v` is killed by `ρ(B ⊗ 1)` (`hA`) and `ρ(1 ⊗ Y)` (`hMC`),
`y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`) and `ρ(1 ⊗ 1 ⊗ C)` (`hC`), and `casimir v = L v` (`hL`). -/
theorem inner_XMC_XAM (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) v = 0)
    (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0)
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0)
    (hL : R.casimir v = L • v) :
    inner ℂ (R.XMC y) (R.XAM v) =
      -(4 * Fintype.card μ / (Fintype.card α * Fintype.card γ) : ℂ) * inner ℂ y (R.XAMC v) := by
  have ha : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (Fintype.card γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA' : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0 := fun B => by
    rw [one_kronecker_one]; exact hA B
  have h0 : inner ℂ y (R.XAM v) = 0 := by rw [← R.XAM_isSymmetric, XAM_eq_zero hAM, inner_zero_left]
  have h := congrArg (inner ℂ y) (uMC_uAM R v hA' fun M C => hMC _)
  rw [← inner_uMC, uMC_eq R y (hAM 1) hC, uAM_eq R v hA' fun M => hMC _, uAC_eq R v hA' fun C => hMC _, hL] at h
  simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_left, Complex.conj_natCast, h0] at h
  rw [inner_XAMC hA hMC hAM hL]
  field_simp
  linear_combination h

/-- `⟪XMC y, XAC v⟫ = (4 c (m² - 1) / (a m)) ⟪y, XAC v⟫ - (4 c / (a m)) ⟪y, XAMC v⟫`.
Hypotheses: `v` is killed by `ρ(B ⊗ 1)` (`hA`) and `ρ(1 ⊗ Y)` (`hMC`),
`y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`) and `ρ(1 ⊗ 1 ⊗ C)` (`hC`), and `casimir v = L v` (`hL`). -/
theorem inner_XMC_XAC (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) v = 0)
    (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0)
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0)
    (hL : R.casimir v = L • v) :
    inner ℂ (R.XMC y) (R.XAC v) =
      (4 * Fintype.card γ * (Fintype.card μ ^ 2 - 1) / (Fintype.card α * Fintype.card μ) : ℂ) * inner ℂ y (R.XAC v)
      - (4 * Fintype.card γ / (Fintype.card α * Fintype.card μ) : ℂ) * inner ℂ y (R.XAMC v) := by
  have ha : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card μ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA' : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0 := fun B => by
    rw [one_kronecker_one]; exact hA B
  have h0 : inner ℂ y (R.XAM v) = 0 := by rw [← R.XAM_isSymmetric, XAM_eq_zero hAM, inner_zero_left]
  have h := congrArg (inner ℂ y) (uMC_uAC R v hA' fun M C => hMC _)
  rw [← inner_uMC, uMC_eq R y (hAM 1) hC, uAM_eq R v hA' fun M => hMC _, uAC_eq R v hA' fun C => hMC _, hL] at h
  simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_left, Complex.conj_natCast, h0] at h
  rw [inner_XAMC hA hMC hAM hL]
  field_simp
  linear_combination h

/-- `⟪XAC y, XAM v⟫ = (4 a (m² - 1) / (c m)) ⟪y, XAC v⟫ - (4 a / (c m)) ⟪y, XAMC v⟫`.
Hypotheses: `v` is killed by `ρ(B ⊗ 1)` (`hA`) and `ρ(1 ⊗ Y)` (`hMC`),
`y` is killed by `ρ(B ⊗ M ⊗ 1)` (`hAM`) and `ρ(1 ⊗ 1 ⊗ C)` (`hC`), and `casimir v = L v` (`hL`). -/
theorem inner_XAC_XAM (hA : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix (μ × γ) (μ × γ) ℂ)) v = 0)
    (hMC : ∀ Y : Matrix (μ × γ) (μ × γ) ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0)
    (hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0)
    (hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0)
    (hL : R.casimir v = L • v) :
    inner ℂ (R.XAC y) (R.XAM v) =
      (4 * Fintype.card α * (Fintype.card μ ^ 2 - 1) / (Fintype.card γ * Fintype.card μ) : ℂ) * inner ℂ y (R.XAC v)
      - (4 * Fintype.card α / (Fintype.card γ * Fintype.card μ) : ℂ) * inner ℂ y (R.XAMC v) := by
  have hc : (Fintype.card γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card μ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA' : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ (1 : Matrix γ γ ℂ))) v = 0 := fun B => by
    rw [one_kronecker_one]; exact hA B
  have h0 : inner ℂ (R.XMC y) v = 0 := by rw [R.XMC_isSymmetric, XMC_eq_zero hMC, inner_zero_right]
  have h := congrArg (fun w => inner ℂ w v) (uAM_uAC R y hC hAM)
  simp only [inner_uAM] at h
  rw [uMC_eq R y (hAM 1) hC, uAM_eq R v hA' fun M => hMC _, uAC_eq R y (fun B => hAM B 1) hC] at h
  simp only [inner_sub_left, inner_add_left, inner_smul_right, inner_smul_left, map_mul, map_ofNat,
    Complex.conj_natCast, h0, inner_casimir, hL, R.XAC_isSymmetric y v] at h
  rw [inner_XAMC hA hMC hAM hL]
  field_simp
  linear_combination h

end CrossTerms

end LieRep

end PathGap

end
