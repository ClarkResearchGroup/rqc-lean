import PathGap.Sector.Cross
import PathGap.Sector.Quartic
import PathGap.Sector.Variance

/-!
# The Gram relations of a pair of fixed eigenvectors

Let `R` be a representation of the matrices on three legs `α, μ, γ` of the same dimension `q ≥ 2`. Let `v` be a fixed
eigenvector for the splitting `α | μ γ` and `y` one for the splitting `α μ | γ` (`LieRep.IsFixedEigenvector`, the second
for the representation with the outer legs exchanged), with the same Casimir eigenvalue and with overlap `z ≥ 0`.

* `LieRep.mirror`: the representation with the outer legs exchanged; `mirror_XAM`, `mirror_XAC`: its Casimir parts;
* `sectorGram_of_fixed`: `y`, `v` and their images under the Casimir parts on two legs satisfy `SectorGram`.
-/

open Matrix Kronecker

noncomputable section

namespace PathGap

open PathGap.Cross

variable {α μ γ : Type*} [Fintype α] [DecidableEq α] [Fintype μ] [DecidableEq μ] [Fintype γ] [DecidableEq γ]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The exchange of the outer legs. -/
def mirrorEquiv (α μ γ : Type*) : γ × μ × α ≃ α × μ × γ where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

namespace LieRep

/-- The representation with the outer legs exchanged. -/
def mirror (R : LieRep (α × μ × γ) W) : LieRep (γ × μ × α) W := R.reindex (mirrorEquiv α μ γ)

theorem mirror_apply (R : LieRep (α × μ × γ) W) (X : Matrix α α ℂ) (M : Matrix μ μ ℂ) (C : Matrix γ γ ℂ) :
    R.mirror.ρ (C ⊗ₖ (M ⊗ₖ X)) = R.ρ (X ⊗ₖ (M ⊗ₖ C)) := by
  rw [mirror, reindex_apply]
  congr 1
  ext ⟨i, k, l⟩ ⟨i', k', l'⟩
  simp only [mirrorEquiv, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, kroneckerMap_apply]
  ring

theorem mirror_XAM (R : LieRep (α × μ × γ) W) (w : W) : R.mirror.XAM w = R.XMC w := by
  simp only [XAM, XMC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, mirror_apply]
  congr 1
  exact sum_comm_pairs _

theorem mirror_XAC (R : LieRep (α × μ × γ) W) (w : W) : R.mirror.XAC w = R.XAC w := by
  simp only [XAC, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, mirror_apply]
  congr 1
  exact sum_comm_pairs _

end LieRep

/-- `(q² − 1) / (q⁴ − 1) = 1 / (q² + 1)`. -/
theorem theta_eq {q : ℝ} (hq : 2 ≤ q) : (q ^ 2 - 1) / ((q ^ 2) ^ 2 - 1) = theta q := by
  have h0 : 4 ≤ q ^ 2 := by nlinarith
  have h1 : (q ^ 2) ^ 2 - 1 ≠ 0 := by
    have : 0 < (q ^ 2) ^ 2 - 1 := by nlinarith
    exact this.ne'
  have h2 : q ^ 2 + 1 ≠ 0 := by positivity
  rw [theta, div_eq_div_iff h1 h2]
  ring

theorem varConst_eq (q : ℝ) :
    2 * (q ^ 2 - 1) * (q ^ 2 - 1) / ((q ^ 2) ^ 2 * ((q ^ 2) ^ 2 - 1)) = varConst q := by
  rw [varConst]
  congr 1 <;> ring

/-- The one-vector part of the relations: means, second moments and fourth-order bounds of a fixed eigenvector. -/
theorem fixed_relations {q : ℕ} (hq : 2 ≤ q) (hα : Fintype.card α = q) (hμ : Fintype.card μ = q)
    (hγ : Fintype.card γ = q) {R : LieRep (α × μ × γ) W} {v : W} {L : ℝ} (hv : R.IsFixedEigenvector v L) :
    (inner ℂ v (R.XAM v)).re = theta q * L ∧ (inner ℂ v (R.XAC v)).re = theta q * L ∧
    ‖R.XAM v‖ ^ 2 - (theta q * L) ^ 2
      = varConst q * (R.weightS v / ((q : ℝ) ^ 2 + 3) + R.weightA v / ((q : ℝ) ^ 2 - 3)) ∧
    ‖R.XAC v‖ ^ 2 - (theta q * L) ^ 2
      = varConst q * (R.weightS v / ((q : ℝ) ^ 2 + 3) + R.weightA v / ((q : ℝ) ^ 2 - 3)) ∧
    (inner ℂ (R.XAM v) (R.XAC v)).re - (theta q * L) ^ 2
      = varConst q * (R.weightS v / ((q : ℝ) ^ 2 + 3) - R.weightA v / ((q : ℝ) ^ 2 - 3)) ∧
    QuarticBounds q ((q : ℝ) ^ 2) L (R.weightS v) (R.weightA v) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (q : ℝ) ≠ 0 := by positivity
  have hn : 4 ≤ Fintype.card μ * Fintype.card γ := by rw [hμ, hγ]; nlinarith
  have hm : (q : ℝ) = Fintype.card μ := by rw [hμ]
  have hc : (q : ℝ) = Fintype.card γ := by rw [hγ]
  have hmc : (q : ℝ) ^ 2 = q * q := sq _
  have e1 := hv.re_inner_XAM hn hm hc hmc
  have e2 := hv.re_inner_XAC hn hm hc hmc
  have e3 := hv.norm_XAM_sq hn hm hc hmc
  have e4 := hv.norm_XAC_sq hn hm hc hmc
  have e5 := hv.re_inner_XAM_XAC hn hm hc hmc
  rw [theta_eq hq'] at e1 e2
  rw [theta_eq hq', varConst_eq, div_self h0, mul_one, ← mul_pow] at e3 e4
  rw [theta_eq hq', varConst_eq, ← sq, ← mul_pow] at e5
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have e6 := quarticBounds (by rw [Fintype.card_prod]; exact hn) R hv.norm_eq hv.left hv.right hv.casimir
  rw [Fintype.card_prod, hα, hμ, hγ, Nat.cast_mul, ← sq] at e6
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- **The Gram relations.** Hypotheses: the three legs have dimension `q ≥ 2`; `v` is a fixed eigenvector for `α | μ γ`
(`hv`) and `y` one for `γ | μ α` (`hy`), with the same Casimir eigenvalue `L`; their inner product is `z ≥ 0`. -/
theorem sectorGram_of_fixed {q : ℕ} (hq : 2 ≤ q) (hα : Fintype.card α = q) (hμ : Fintype.card μ = q)
    (hγ : Fintype.card γ = q) {R : LieRep (α × μ × γ) W} {v y : W} {L z : ℝ} (hv : R.IsFixedEigenvector v L)
    (hy : R.mirror.IsFixedEigenvector y L) (hz : 0 ≤ z) (hyv : inner ℂ y v = (z : ℂ)) :
    SectorGram q L z y v (R.XMC y) (R.XAC y) (R.XAM v) (R.XAC v) (R.weightS v) (R.weightA v)
      (R.mirror.weightS y) (R.mirror.weightA y) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty γ := Fintype.card_pos_iff.1 (by omega)
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fixed_relations hq hα hμ hγ hv
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := fixed_relations hq hγ hμ hα hy
  simp only [LieRep.mirror_XAM, LieRep.mirror_XAC] at b1 b2 b3 b4 b5
  have hAM : ∀ (B : Matrix α α ℂ) (M : Matrix μ μ ℂ), R.ρ (B ⊗ₖ (M ⊗ₖ (1 : Matrix γ γ ℂ))) y = 0 := fun B M => by
    rw [← LieRep.mirror_apply]; exact hy.right _
  have hC : ∀ C : Matrix γ γ ℂ, R.ρ ((1 : Matrix α α ℂ) ⊗ₖ ((1 : Matrix μ μ ℂ) ⊗ₖ C)) y = 0 := fun C => by
    rw [← LieRep.mirror_apply, one_kronecker_one]; exact hy.left C
  have c0 := LieRep.inner_XAMC hv.left hv.right hAM hv.casimir
  have c1 := LieRep.inner_XMC_XAM hv.left hv.right hAM hC hv.casimir
  have c2 := LieRep.inner_XMC_XAC hv.left hv.right hAM hC hv.casimir
  have c3 := LieRep.inner_XAC_XAM hv.left hv.right hAM hC hv.casimir
  rw [c0, hyv, hα, hμ, hγ] at c1 c2 c3
  exact
    { norm_y := hy.norm_eq
      norm_v := hv.norm_eq
      inner_y_v := hyv
      nonneg := hz
      inner_v_Mv := a1
      inner_v_Cv := a2
      inner_y_My := b1
      inner_y_Cy := b2
      inner_y_Mv := by rw [← R.XAM_isSymmetric, LieRep.XAM_eq_zero hAM, inner_zero_left]
      inner_My_v := by rw [R.XMC_isSymmetric, LieRep.XMC_eq_zero hv.right, inner_zero_right]
      inner_Cy_v := R.XAC_isSymmetric y v
      norm_Mv := a3
      norm_Cv := a4
      inner_Mv_Cv := a5
      norm_My := b3
      norm_Cy := b4
      inner_My_Cy := b5
      cross_My_Mv := by rw [c1]; push_cast; field_simp
      cross_My_Cv := by rw [c2]; push_cast; field_simp
      cross_Cy_Mv := by rw [c3]; push_cast; field_simp
      quartic_v := a6
      quartic_y := b6 }

end PathGap

end
