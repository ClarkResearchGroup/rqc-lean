import RqcLean.Channel.Cascade.Defs
import RqcLean.Channel.PolarIsometry
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# An equivariant state is made with one use of the representation

Let `φ : G → H → ℂ` be an equivariant state family whose entries are matrix coefficients of a unitary representation
`τ : G →* U(Y)`. Then there is one fixed vector `ψ` on `Y × Y` such that `g ↦ φ g` and `g ↦ (τ g ⊗ 1) ψ` have the
same inner products.

Proof: write `φ g = Φ (τ g ⊗ 1) v` with `v` the unnormalised maximally entangled vector. With `P` the projection on the
span of the orbit of `v`, the operator `A = P Φᴴ Φ P` commutes with `τ h ⊗ 1`; take `ψ = √A v`. No decomposition into
irreducible representations is used.

Source: Anthropic note 000117, "Two weak make one strong, against quantum queries"
(github.com/anthropics/crypto-notes, MIT / CC0), section 2.2 and `TwoWeak/Adaptive/Equivariance.lean`, from which
the argument is adapted.

## Main results

* `Equivariant.exists_input`: the fixed input `ψ`.
* `exists_commuting_gram`: for `g ↦ Φ (L g v)` equivariant there is a positive `A` commuting with every `L h` and
  giving the same inner products on the orbit of `v`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc.Cascade

section Commuting

variable {G X H : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype H]

/-- If `g ↦ Φ (L g v)` is equivariant for a unitary representation `L`, then there are `Ψ` and `A = Ψᴴ Ψ` with
`Ψ (L g v) = Φ (L g v)` for all `g` and `A` commuting with every `L h`. -/
theorem exists_commuting_gram (L : G → Matrix X X ℂ) (hmul : ∀ g h, L (g * h) = L g * L h)
    (hstar : ∀ g, (L g)ᴴ = L g⁻¹) (hunit : ∀ g, (L g)ᴴ * L g = 1) (v : X → ℂ) (Φ : Matrix H X ℂ)
    (hφ : Equivariant fun g => Φ *ᵥ (L g *ᵥ v)) :
    ∃ Ψ : Matrix H X ℂ, (∀ g, Ψ *ᵥ (L g *ᵥ v) = Φ *ᵥ (L g *ᵥ v)) ∧ ∀ h, Commute (Ψᴴ * Ψ) (L h) := by
  -- finitely many points of the orbit span it
  obtain ⟨f, hf, hspan, -⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range fun g => L g *ᵥ v)
  choose γ hγ using hf
  set B : Matrix X (Fin _) ℂ := of fun x j => (L (γ j) *ᵥ v) x with hB
  set P : Matrix X X ℂ := rangeProj B with hP
  have hPh : Pᴴ = P := conjTranspose_rangeProj B
  have hPB : P * B = B := rangeProj_mul_self B
  obtain ⟨C, hPC⟩ : ∃ C, P = B * C := ⟨_, rangeProj_eq_mul B⟩
  -- `P` fixes the orbit
  have fixes : ∀ g, P *ᵥ (L g *ᵥ v) = L g *ᵥ v := by
    intro g
    have hmem : L g *ᵥ v ∈ Submodule.span ℂ (Set.range f) := by
      rw [hspan]; exact Submodule.subset_span ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    have e : L g *ᵥ v = B *ᵥ c := by
      rw [← hc]
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, hB, of_apply, ← hγ]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e, mulVec_mulVec, hPB]
  have keeps : ∀ h, P * L h * P = L h * P := by
    intro h
    have hcol : P * (L h * B) = L h * B := by
      ext x j
      have : (fun x => (L h * B) x j) = L (h * γ j) *ᵥ v := by
        rw [hmul, ← mulVec_mulVec]; rfl
      change (P *ᵥ fun x => (L h * B) x j) x = (fun x => (L h * B) x j) x
      rw [this, fixes]
    have e : L h * P = L h * B * C := by rw [hPC, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc P, hcol]
  have commutes : ∀ h, P * L h = L h * P := by
    intro h
    have adj := congrArg conjTranspose (keeps h⁻¹)
    simp only [conjTranspose_mul, hPh, hstar, inv_inv, ← Matrix.mul_assoc] at adj
    rw [← adj, keeps]
  have invariant : ∀ h, P * ((Φ * L h)ᴴ * (Φ * L h)) * P = P * (Φᴴ * Φ) * P := by
    intro h
    have gram : (Φ * L h * B)ᴴ * (Φ * L h * B) = (Φ * B)ᴴ * (Φ * B) := by
      ext j k
      have col : ∀ j, (fun i => (Φ * L h * B) i j) = Φ *ᵥ (L (h * γ j) *ᵥ v) := by
        intro j
        rw [hmul, ← mulVec_mulVec, mulVec_mulVec _ Φ]; rfl
      have col' : ∀ j, (fun i => (Φ * B) i j) = Φ *ᵥ (L (γ j) *ᵥ v) := fun j => rfl
      change star (fun i => (Φ * L h * B) i j) ⬝ᵥ (fun i => (Φ * L h * B) i k)
        = star (fun i => (Φ * B) i j) ⬝ᵥ (fun i => (Φ * B) i k)
      rw [col, col, col', col']
      exact hφ h (γ j) (γ k)
    have sandwich : ∀ M : Matrix H X ℂ, P * (Mᴴ * M) * P = Cᴴ * ((M * B)ᴴ * (M * B)) * C := by
      intro M
      conv_lhs => rw [show P * (Mᴴ * M) * P = Pᴴ * (Mᴴ * M) * P by rw [hPh], hPC]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [sandwich, sandwich, gram]
  have gramPsi : (Φ * P)ᴴ * (Φ * P) = P * (Φᴴ * Φ) * P := by
    simp only [conjTranspose_mul, hPh, Matrix.mul_assoc]
  refine ⟨Φ * P, fun g => by rw [← mulVec_mulVec, fixes], fun h => ?_⟩
  rw [gramPsi]
  set A := P * (Φᴴ * Φ) * P with hA
  have conj : (L h)ᴴ * A * L h = A := by
    have e1 : (L h)ᴴ * P = P * (L h)ᴴ := by rw [hstar, commutes]
    calc (L h)ᴴ * A * L h = ((L h)ᴴ * P) * (Φᴴ * Φ) * (P * L h) := by simp only [hA, Matrix.mul_assoc]
      _ = P * ((Φ * L h)ᴴ * (Φ * L h)) * P := by
        rw [e1, commutes]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = A := invariant h
  have hunit' : L h * (L h)ᴴ = 1 := mul_eq_one_comm.1 (hunit h)
  calc A * L h = (L h * (L h)ᴴ) * (A * L h) := by rw [hunit', Matrix.one_mul]
    _ = L h * ((L h)ᴴ * A * L h) := by simp only [Matrix.mul_assoc]
    _ = L h * A := by rw [conj]

end Commuting

/-- **An equivariant state is made with one use of `τ`:** it has the inner products of `g ↦ (τ g ⊗ 1) ψ` for one fixed
vector `ψ` on `Y × Y`. -/
theorem Equivariant.exists_input {G Y H : Type} [Group G] [Fintype Y] [DecidableEq Y] [Fintype H]
    {τ : G →* unitaryGroup Y ℂ} {φ : G → H → ℂ} (hφ : Equivariant φ) (hc : IsCoeff τ φ) :
    ∃ ψ : Y × Y → ℂ, ∀ g g',
      star (φ g) ⬝ᵥ φ g' = star (repExt τ Y g *ᵥ ψ) ⬝ᵥ (repExt τ Y g' *ᵥ ψ) := by
  choose c hcoef using fun i => (mem_coeffs_iff τ).1 (hc i)
  -- one use of `τ` on the maximally entangled vector `v` lists the entries of `τ g`
  let v : Y × Y → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have entries : ∀ g, repExt τ Y g *ᵥ v = fun p => (τ g : Matrix Y Y ℂ) p.1 p.2 := by
    intro g
    funext p
    simp only [repExt, v, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have linear : φ = fun g => of c *ᵥ (repExt τ Y g *ᵥ v) := by
    funext g i
    rw [entries, hcoef]
    rfl
  obtain ⟨Φ, same, commutes⟩ := exists_commuting_gram (repExt τ Y) (repExt_mul τ) (conjTranspose_repExt τ)
    (conjTranspose_repExt_mul_self τ) v (of c) (linear ▸ hφ)
  set A := Φᴴ * Φ with hA
  have hApsd : A.PosSemidef := posSemidef_conjTranspose_mul_self Φ
  set S := cfc Real.sqrt A with hS
  have hSh : Sᴴ = S := (cfc_predicate Real.sqrt A : IsSelfAdjoint S)
  have hSS : S * S = A := by
    have hcont : ContinuousOn Real.sqrt (spectrum ℝ A) := (Matrix.finite_real_spectrum).continuousOn _
    have hsa : IsSelfAdjoint A := hApsd.isHermitian.isSelfAdjoint
    rw [hS, ← cfc_mul _ _ _ hcont hcont]
    conv_rhs => rw [← cfc_id' ℝ A]
    refine cfc_congr fun x hx => Real.mul_self_sqrt ?_
    rw [hApsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hApsd.eigenvalues_nonneg i
  have root : ∀ g, repExt τ Y g *ᵥ (S *ᵥ v) = S *ᵥ (repExt τ Y g *ᵥ v) := by
    intro g
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ v) ((commutes g).cfc_real Real.sqrt).eq.symm
  refine ⟨S *ᵥ v, fun g g' => ?_⟩
  have hg : ∀ g, φ g = Φ *ᵥ (repExt τ Y g *ᵥ v) := fun g => (congrFun linear g).trans (same g).symm
  have push : ∀ {K : Type} [Fintype K] (M : Matrix K (Y × Y) ℂ) (a b : Y × Y → ℂ),
      star (M *ᵥ a) ⬝ᵥ (M *ᵥ b) = star a ⬝ᵥ ((Mᴴ * M) *ᵥ b) := by
    intro K _ M a b
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [hg, hg, root, root, push, push, hSh, hSS]

end Rqc.Cascade
