import PathGap.Sector.ActionDefs
import RqcLean.Matrix.Basic
import RqcLean.Haar.Commutant

/-!
# The second moment `Θ` of a vector: linearity, equivariance and special values

For `R : LieRep (α × β) W` and `v : W`, `R.Theta v` is linear in its matrix argument and satisfies
`Θ(X ⊗ Y) = ∑_{ab} ρ(ê_{ab} ⊗ X) ρ(ê_{ba} ⊗ Y) v`.

* `LieRep.Theta_kronecker`: this formula; `LieRep.thetaL`: `Θ` as a linear map;
* `LieRep.Theta_equivariant`: if a linear map `g` fixes `v` and intertwines `ρ(X)` with `ρ((1 ⊗ u) X (1 ⊗ u)ᴴ)`, then
  `g Θ(Z) = Θ((u ⊗ u) Z (u ⊗ u)ᴴ)`;
* `LieRep.Theta_one`: `Θ(1) = 0` if `ρ(B ⊗ 1) v = 0` for all `B`;
* `LieRep.Theta_swap`: `Θ(F) = casimir v` for the swap `F`, if `ρ(1 ⊗ Y) v = 0` for all `Y`;
* `LieRep.Theta_swapFst`, `LieRep.Theta_swapSnd`: for `β = μ × γ`, the vectors `XAM v` and `XAC v` are the values of `Θ`
  at combinations of `1` and of the swap of the two copies of `μ`, of `γ`.
-/

open Matrix Kronecker Rqc

noncomputable section

namespace PathGap

variable {α β μ γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The swap of the two copies of `μ` in `(ℂ^μ ⊗ ℂ^γ) ⊗ (ℂ^μ ⊗ ℂ^γ)`. -/
def swapFst (μ γ : Type*) [DecidableEq μ] [DecidableEq γ] : Matrix ((μ × γ) × (μ × γ)) ((μ × γ) × (μ × γ)) ℂ :=
  Matrix.of fun x y => if y = ((x.2.1, x.1.2), (x.1.1, x.2.2)) then 1 else 0

/-- The swap of the two copies of `γ` in `(ℂ^μ ⊗ ℂ^γ) ⊗ (ℂ^μ ⊗ ℂ^γ)`. -/
def swapSnd (μ γ : Type*) [DecidableEq μ] [DecidableEq γ] : Matrix ((μ × γ) × (μ × γ)) ((μ × γ) × (μ × γ)) ℂ :=
  Matrix.of fun x y => if y = ((x.1.1, x.2.2), (x.2.1, x.1.2)) then 1 else 0

omit [DecidableEq β] in
/-- `∑ ê_{ij} ⊗ ê_{ji} = F − 1 / |β|`, entrywise -/
theorem sum_tl_mul_tl [DecidableEq β] (a b c d : β) :
    ∑ k, ∑ k', tl k k' a c * tl k' k b d
      = (if a = d ∧ b = c then 1 else 0) - (Fintype.card β : ℂ)⁻¹ * (if a = c ∧ b = d then 1 else 0) := by
  have hn : (Fintype.card β : ℂ) ≠ 0 := by
    have : Nonempty β := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  have e : ∀ k k' a c : β, tl k k' a c = (if k = a then 1 else 0) * (if k' = c then 1 else 0)
      - (if k = k' then 1 else 0) * ((Fintype.card β : ℂ)⁻¹ * if a = c then 1 else 0) := fun k k' a c => by
    simp only [tl, Matrix.sub_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_and]
    split_ifs <;> simp
  simp only [e, sub_mul, mul_sub, Finset.sum_sub_distrib]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : a = d <;> by_cases h4 : b = c <;>
    simp_all [eq_comm]

namespace LieRep

section Theta

variable (R : LieRep (α × β) W) (v : W)

/-- `R.Theta v` as a linear map. -/
def thetaL : Matrix (β × β) (β × β) ℂ →ₗ[ℂ] W where
  toFun := R.Theta v
  map_add' Z Z' := by simp only [Theta, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c Z := by simp only [Theta, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem thetaL_apply (Z : Matrix (β × β) (β × β) ℂ) : R.thetaL v Z = R.Theta v Z := rfl

/-- `Θ(X ⊗ Y) = ∑_{ab} ρ(ê_{ab} ⊗ X) ρ(ê_{ba} ⊗ Y) v` -/
theorem Theta_kronecker (X Y : Matrix β β ℂ) :
    R.Theta v (X ⊗ₖ Y) = ∑ a : α, ∑ b : α, R.ρ (tl a b ⊗ₖ X) (R.ρ (tl b a ⊗ₖ Y) v) := by
  have hρ : ∀ (A : Matrix α α ℂ) (X : Matrix β β ℂ) (w : W),
      R.ρ (A ⊗ₖ X) w = ∑ j, ∑ k, X j k • R.ρ (A ⊗ₖ Matrix.single j k 1) w := fun A X w => by
    have : A ⊗ₖ X = ∑ j, ∑ k, X j k • (A ⊗ₖ Matrix.single j k (1 : ℂ)) := by
      conv_lhs => rw [eq_sum_smul_single X]
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h1 : R.Theta v (X ⊗ₖ Y) = ∑ x : β × β, ∑ y : β × β, ∑ a : α, ∑ b : α,
      X x.1 y.1 • R.ρ (tl a b ⊗ₖ Matrix.single x.1 y.1 1)
        (Y x.2 y.2 • R.ρ (tl b a ⊗ₖ Matrix.single x.2 y.2 1) v) := by
    simp only [Theta, Matrix.kroneckerMap_apply, Finset.smul_sum, map_smul, smul_smul]
  rw [h1]
  calc _ = ∑ a : α, ∑ b : α, ∑ x : β × β, ∑ y : β × β,
      X x.1 y.1 • R.ρ (tl a b ⊗ₖ Matrix.single x.1 y.1 1)
        (Y x.2 y.2 • R.ρ (tl b a ⊗ₖ Matrix.single x.2 y.2 1) v) := by
        simp only [Finset.sum_comm (s := (Finset.univ : Finset (β × β))) (t := (Finset.univ : Finset α))]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hρ (tl a b) X, hρ (tl b a) Y]
        simp only [Fintype.sum_prod_type, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- `g Θ(Z) = Θ((u ⊗ u) Z (u ⊗ u)ᴴ)` if `g v = v` and `g` intertwines `ρ(X)` with `ρ((1 ⊗ u) X (1 ⊗ u)ᴴ)` -/
theorem Theta_equivariant {u : Matrix β β ℂ} (g : W →ₗ[ℂ] W) (hgv : g v = v)
    (hg : ∀ X w, g (R.ρ X w) = R.ρ (((1 : Matrix α α ℂ) ⊗ₖ u) * X * ((1 : Matrix α α ℂ) ⊗ₖ u)ᴴ) (g w))
    (Z : Matrix (β × β) (β × β) ℂ) : g (R.Theta v Z) = R.Theta v ((u ⊗ₖ u) * Z * (u ⊗ₖ u)ᴴ) := by
  have hc : ∀ (A : Matrix α α ℂ) (X : Matrix β β ℂ),
      ((1 : Matrix α α ℂ) ⊗ₖ u) * (A ⊗ₖ X) * ((1 : Matrix α α ℂ) ⊗ₖ u)ᴴ = A ⊗ₖ (u * X * uᴴ) := fun A X => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hk : ∀ X Y : Matrix β β ℂ, g (R.Theta v (X ⊗ₖ Y)) = R.Theta v ((u ⊗ₖ u) * (X ⊗ₖ Y) * (u ⊗ₖ u)ᴴ) := by
    intro X Y
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Theta_kronecker,
      Theta_kronecker]
    simp only [map_sum, hg, hc, hgv]
  have hs : ∀ x y : β × β, Matrix.single x y (1 : ℂ)
      = Matrix.single x.1 y.1 (1 : ℂ) ⊗ₖ Matrix.single x.2 y.2 (1 : ℂ) := fun x y => by
    rw [Matrix.single_kronecker_single, one_mul]
  rw [eq_sum_smul_single Z]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← thetaL_apply, map_sum, map_smul]
  simp only [thetaL_apply, hs, hk]

variable {v}

/-- `Θ(1) = 0` if `ρ(B ⊗ 1) v = 0` for all `B` -/
theorem Theta_one (hB : ∀ B : Matrix α α ℂ, R.ρ (B ⊗ₖ (1 : Matrix β β ℂ)) v = 0) : R.Theta v 1 = 0 := by
  rw [← Matrix.one_kronecker_one, Theta_kronecker]
  simp only [hB, map_zero, Finset.sum_const_zero]

/-- `Θ(F) = casimir v` if `ρ(1 ⊗ Y) v = 0` for all `Y` -/
theorem Theta_swap (hY : ∀ Y : Matrix β β ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ Y) v = 0) :
    R.Theta v swapOp = R.casimir v := by
  have hF : (swapOp : Matrix (β × β) (β × β) ℂ)
      = ∑ j, ∑ k, Matrix.single j k (1 : ℂ) ⊗ₖ Matrix.single k j (1 : ℂ) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [swapOp, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, ite_and,
      ite_mul, one_mul, zero_mul]
    by_cases h1 : a = d <;> by_cases h2 : b = c <;> simp_all [@eq_comm _ c b]
  have h1 : ∀ X Y : Matrix β β ℂ, ∑ a : α, ∑ b : α, R.ρ (tl a b ⊗ₖ X) (R.ρ (tl b a ⊗ₖ Y) v)
      = ∑ a : α, ∑ b : α, R.ρ (Matrix.single a b 1 ⊗ₖ X) (R.ρ (Matrix.single b a 1 ⊗ₖ Y) v) := by
    intro X Y
    have hk : ∀ (a b : α) (X : Matrix β β ℂ), tl a b ⊗ₖ X
        = Matrix.single a b 1 ⊗ₖ X - (if a = b then (Fintype.card α : ℂ)⁻¹ else 0) • ((1 : Matrix α α ℂ) ⊗ₖ X) := by
      intro a b X
      ext p q
      simp only [tl, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    have e1 : ∀ a b : α, R.ρ (tl b a ⊗ₖ Y) v = R.ρ (Matrix.single b a 1 ⊗ₖ Y) v := fun a b => by
      rw [hk, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hY, smul_zero, sub_zero]
    simp only [e1]
    have e2 : ∀ a b : α, ∀ w, R.ρ (tl a b ⊗ₖ X) w = R.ρ (Matrix.single a b 1 ⊗ₖ X) w
        - (if a = b then (Fintype.card α : ℂ)⁻¹ else 0) • R.ρ ((1 : Matrix α α ℂ) ⊗ₖ X) w := fun a b w => by
      rw [hk, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    simp only [e2, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e3 : ∑ a : α, R.ρ (Matrix.single a a 1 ⊗ₖ Y) v = 0 := by
      have : (1 : Matrix α α ℂ) ⊗ₖ Y = ∑ a : α, Matrix.single a a 1 ⊗ₖ Y := by
        ext p q
        rw [← Matrix.sum_single_one]
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      rw [← hY Y, this, map_sum, LinearMap.sum_apply]
    rw [← Finset.smul_sum, ← map_sum, e3, map_zero, smul_zero, sub_zero]
  rw [hF, ← thetaL_apply]
  simp only [map_sum, thetaL_apply, Theta_kronecker, h1]
  simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, Fintype.sum_prod_type,
    Matrix.single_kronecker_single, one_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end Theta

section ThreeLegs

variable (R : LieRep (α × μ × γ) W) (v : W)

/-- `XAM v = Θ(F_μ / |γ| − 1 / (|μ| |γ|))` -/
theorem Theta_swapFst : R.XAM v = R.Theta v ((Fintype.card γ : ℂ)⁻¹ • (swapFst μ γ - (Fintype.card μ : ℂ)⁻¹ • 1)) := by
  have h : swapFst μ γ - (Fintype.card μ : ℂ)⁻¹ • 1
      = ∑ k : μ, ∑ k' : μ, (tl k k' ⊗ₖ (1 : Matrix γ γ ℂ)) ⊗ₖ (tl k' k ⊗ₖ (1 : Matrix γ γ ℂ)) := by
    ext ⟨⟨a, p⟩, ⟨b, q⟩⟩ ⟨⟨c, r⟩, ⟨d, s⟩⟩
    have e : ∀ k k' : μ, tl k k' a c * (1 : Matrix γ γ ℂ) p r * (tl k' k b d * (1 : Matrix γ γ ℂ) q s)
        = tl k k' a c * tl k' k b d * ((1 : Matrix γ γ ℂ) p r * (1 : Matrix γ γ ℂ) q s) := fun k k' => by ring
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, e, ← Finset.sum_mul, sum_tl_mul_tl]
    simp only [swapFst, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      smul_eq_mul, eq_comm (a := c), eq_comm (a := d), eq_comm (a := r), eq_comm (a := s)]
    by_cases h1 : p = r <;> by_cases h2 : q = s <;> simp [h1, h2, and_comm]
  rw [h, ← thetaL_apply]
  simp only [map_smul, map_sum, thetaL_apply, Theta_kronecker]
  simp only [XAM, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  congr 1
  simp only [Finset.sum_comm (s := (Finset.univ : Finset μ)) (t := (Finset.univ : Finset α))]

/-- `XAC v = Θ(F_γ / |μ| − 1 / (|μ| |γ|))` -/
theorem Theta_swapSnd : R.XAC v = R.Theta v ((Fintype.card μ : ℂ)⁻¹ • (swapSnd μ γ - (Fintype.card γ : ℂ)⁻¹ • 1)) := by
  have h : swapSnd μ γ - (Fintype.card γ : ℂ)⁻¹ • 1
      = ∑ l : γ, ∑ l' : γ, ((1 : Matrix μ μ ℂ) ⊗ₖ tl l l') ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ tl l' l) := by
    ext ⟨⟨a, p⟩, ⟨b, q⟩⟩ ⟨⟨c, r⟩, ⟨d, s⟩⟩
    have e : ∀ l l' : γ, (1 : Matrix μ μ ℂ) a c * tl l l' p r * ((1 : Matrix μ μ ℂ) b d * tl l' l q s)
        = tl l l' p r * tl l' l q s * ((1 : Matrix μ μ ℂ) a c * (1 : Matrix μ μ ℂ) b d) := fun l l' => by ring
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, e, ← Finset.sum_mul, sum_tl_mul_tl]
    simp only [swapSnd, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      smul_eq_mul, eq_comm (a := c), eq_comm (a := d), eq_comm (a := r), eq_comm (a := s)]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, and_comm]
  rw [h, ← thetaL_apply]
  simp only [map_smul, map_sum, thetaL_apply, Theta_kronecker]
  simp only [XAC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  congr 1
  simp only [Finset.sum_comm (s := (Finset.univ : Finset γ)) (t := (Finset.univ : Finset α))]

end ThreeLegs

end LieRep

end PathGap

end
