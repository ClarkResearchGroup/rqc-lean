import Misc.Designs.Sharpenings.BurnIn.General

/-!
# The product of a burn-in and an independent second part

`isStrongRelativeDesign_of_burnIn` for the law of `U V` with independent `U ~ ν₂` and `V ~ ν₁`, where `V` acts first. The second part
enters through its twirl `X ↦ E_U (R(U) ⊗ 1) X (R(U) ⊗ 1)†` on the register and a reference.

## Main results

* `measChoi_mulLaw`: the twirl of `ν₂` maps the Choi matrix of `ν₁` to the one of the product;
* **`isStrongRelativeDesign_mulLaw`**: if `ν₁` is a weak `k`-design with relative error `1` and the twirl of `ν₂` is within `δ` of
  the one of Haar in Hilbert–Schmidt operator norm, the product is a strong `k`-design with relative error `q^(nk) √(2 k!) δ`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign)

variable {n q : ℕ} {p p' : ℕ}

/-- The law of `U V` for independent `U ~ ν₂` and `V ~ ν₁`. -/
def mulLaw (ν₂ ν₁ : Measure (UG (Reg n q))) : Measure (UG (Reg n q)) := (ν₂.prod ν₁).map fun x => x.1 * x.2

instance instIsProbabilityMeasureMulLaw (ν₂ ν₁ : Measure (UG (Reg n q))) [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure ν₁] : IsProbabilityMeasure (mulLaw ν₂ ν₁) :=
  inferInstanceAs (IsProbabilityMeasure ((ν₂.prod ν₁).map _))

theorem integral_mulLaw (ν₂ ν₁ : Measure (UG (Reg n q))) [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₁]
    {f : UG (Reg n q) → ℂ} (hf : Continuous f) : ∫ W, f W ∂mulLaw ν₂ ν₁ = ∫ U, ∫ V, f (U * V) ∂ν₁ ∂ν₂ := by
  have hc : Continuous fun x : UG (Reg n q) × UG (Reg n q) => f (x.1 * x.2) := hf.comp (continuous_fst.mul continuous_snd)
  have hm : Continuous fun x : UG (Reg n q) × UG (Reg n q) => x.1 * x.2 := continuous_fst.mul continuous_snd
  rw [mulLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (Rqc.integrable_of_continuous _ hc)

theorem integral_haar_mul (ν₁ : Measure (UG (Reg n q))) [IsProbabilityMeasure ν₁] {f : UG (Reg n q) → ℂ}
    (hf : Continuous f) : ∫ U, ∫ V, f (U * V) ∂ν₁ ∂haar (Reg n q) = ∫ U, f U ∂haar (Reg n q) := by
  have hc : Continuous fun x : UG (Reg n q) × UG (Reg n q) => f (x.1 * x.2) := hf.comp (continuous_fst.mul continuous_snd)
  rw [integral_integral_swap (f := fun U V => f (U * V)) (Rqc.integrable_of_continuous _ hc)]
  simp only [integral_mul_right_eq_self, integral_const, probReal_univ, one_smul]

/-- The twirl of a law on the register with reference `α`: `X ↦ E_U (R(U) ⊗ 1) X (R(U) ⊗ 1)†`. For Haar this is `haarCE`. -/
def lawTwirl (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  Rqc.groupTwirl ν (parRepA p p' α)

theorem lawTwirl_apply (α : Type*) [Fintype α] [DecidableEq α] (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν]
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : lawTwirl p p' α ν X = Rqc.mint ν fun U =>
      (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * X *
        (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))ᴴ := rfl

theorem continuous_measChoi_entry (s s' : PReg n q p p' × PReg n q p p') : Continuous fun U : UG (Reg n q) =>
    parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s.1 s.2 * star (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) s'.1 s'.2) :=
  (continuous_secChoi_entry p p' s s').comp continuous_subtype_val

/-- **The twirl of the second part maps the Choi matrix of the first part to the one of the product.** -/
theorem measChoi_mulLaw (ν₂ ν₁ : Measure (UG (Reg n q))) [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₁] :
    measChoi p p' (mulLaw ν₂ ν₁) = lawTwirl p p' (PReg n q p p') ν₂ (measChoi p p' ν₁) := by
  ext s s'
  rw [lawTwirl_apply]
  refine (integral_mulLaw ν₂ ν₁ (continuous_measChoi_entry s s')).trans (integral_congr_ae (.of_forall fun U => ?_))
  have hc := continuous_sectorOuter (n := n) (q := q) (p := p) (p' := p')
  dsimp only
  rw [measChoi_eq_mint, Rqc.mint_mul_left _ hc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hc)]
  refine integral_congr_ae (.of_forall fun V => ?_)
  dsimp only
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, kron_one_mulVec_sectorVec, ← parRep_mul]
  rfl

/-- The global twirl maps every such Choi matrix to the one of Haar. -/
theorem haarCE_measChoi (ν₁ : Measure (UG (Reg n q))) [IsProbabilityMeasure ν₁] :
    haarCE p p' (PReg n q p p') (measChoi p p' ν₁) = measChoi p p' (haar (Reg n q)) := by
  refine (measChoi_mulLaw (haar (Reg n q)) ν₁).symm.trans ?_
  ext s s'
  have hf := continuous_measChoi_entry (n := n) (q := q) s s'
  exact (integral_mulLaw _ _ hf).trans (integral_haar_mul ν₁ hf)

/-- **Strong relative error of a product of two independent parts.** The part that acts first is a weak `k`-design with
relative error `1`, and the twirl of the second part is within `δ` of the global twirl on `k` copies. Then the product is a
strong `k`-design with relative error `q^(nk) √(2 k!) δ`. -/
theorem isStrongRelativeDesign_mulLaw (hq : 1 ≤ q) {ν₂ ν₁ : Measure (UG (Reg n q))} [IsProbabilityMeasure ν₂] {k : ℕ}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hweak : IsRelativeDesign ν₁ k 1)
    (h : ∀ p p' : ℕ, p + p' ≤ k → ∀ X : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ,
      hsN (lawTwirl p p' (PReg n q p p') ν₂ X - haarCE p p' (PReg n q p p') X) ≤ δ ^ 2 * hsN X)
    (hε : (q : ℝ) ^ (k * n) * (√(2 * k.factorial) * δ) ≤ ε) : IsStrongRelativeDesign (mulLaw ν₂ ν₁) k ε := by
  have := hweak.1
  refine isStrongRelativeDesign_of_burnIn hq hδ hweak (fun p p' hp => ?_) hε
  have h1 := h p p' hp (measChoi p p' ν₁)
  rwa [haarCE_measChoi, ← measChoi_mulLaw] at h1

end StrongKDesign

end
