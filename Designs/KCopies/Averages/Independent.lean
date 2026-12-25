import RqcLean.Channel.PullTwirl
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions

/-!
# Forward, conjugate and independent region twirls on the lattice register

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, wave 5 step 3; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) Prop. 5.4, first line of (5.17), which glues the independent twirl from
its blocks. This file defines the twirls and proves the facts that the gluing uses; the gluing itself is
`Drel_latIndepCE_le_sum_blocksV` (`Designs/Strong/Additive/HigherMoments/Criteria/AdditiveGluing.lean`).

**Lattice twirls.** On the register `PReg n q p p' × α` of the sector `(p, p')`, `latFwdCE B` twirls the `p` forward
copies by a Haar unitary on the sites of `B`, and `latConjCE B` twirls the `p'` conjugate copies by an independent
Haar unitary on `B`. Each is an ordinary-sector region twirl read through a relabelling of the basis
(`fwdSplit`, `conjSplit`: the other family of copies goes into the reference), so the ordinary-sector gluing
applies to each family. The independent twirl is
`latIndepCE B = latConjCE B ∘ latFwdCE B`. Forward and conjugate twirls commute for any two regions
(`latFwdCE_latConjCE_comm`), since their representations are `(P ⊗ 1) ⊗ 1` and `(1 ⊗ Q) ⊗ 1`.

**Bridge.** `regionIndepCE e` (`RegionSplit.lean`) is the independent twirl pulled back along a region bridge
`e`. A `RegionMixedBridge` alone (an identity between mixed twirls) does not determine it, so statements about
`regionIndepCE e` need the extra identity `IndepBridge`: `regionIndepCE e = latIndepCE B`. For the natural bridge
(region configurations times the outside configurations and the reference) it holds by the same range argument as the
mixed bridge, one family at a time (`latFwdCE_eq_groupTwirl`, `coe_latFwdRep` give the representations); see
`IndependentSplit.lean`.

## Main definitions

* `fwdSplit`, `conjSplit`: the relabellings that move the conjugate (forward) copies into the reference;
* `latFwdCE B`, `latConjCE B`, `latIndepCE B`: forward, conjugate and independent region twirls on the lattice;
* `IndepBridge B e`: `regionIndepCE e = latIndepCE B` (hypothesis on a region bridge).

## Main results

* `Drel_submatrix_le`: data processing under a relabelling of the basis;
* `latFwdCE_latConjCE_comm`: forward and conjugate region twirls commute;
* `isCondExp_latFwdCE`, `isCondExp_latConjCE`, `isCondExp_latIndepCE`: the three twirls are conditional expectations;
* `Drel_latFwdCE_le_latIndepCE`, `Drel_latConjCE_le_latIndepCE`: `D(ρ‖F⁺_B ρ), D(ρ‖F⁻_B ρ) ≤ D(ρ‖F_B ρ)`;
* `latConjCE_univ_latConjCE`: the conjugate twirl of all sites absorbs that of any region.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## Forward and conjugate twirls on the lattice register -/

section Lattice

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The relabelling that moves the `p'` conjugate copies into the reference: sector `(p, p')` with reference `α`
becomes sector `(p, 0)` with reference `(Fin p' → StrongDesign.Reg n q) × α`. -/
def fwdSplit : PReg n q p p' × α ≃ PReg n q p 0 × ((Fin p' → StrongDesign.Reg n q) × α) where
  toFun z := ((z.1.1, Fin.elim0), (z.1.2, z.2))
  invFun w := ((w.1.1, w.2.1), w.2.2)
  left_inv _ := rfl
  right_inv _ := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl

/-- The relabelling that moves the `p` forward copies into the reference: sector `(p, p')` with reference `α`
becomes sector `(0, p')` with reference `(Fin p → StrongDesign.Reg n q) × α`. -/
def conjSplit : PReg n q p p' × α ≃ PReg n q 0 p' × ((Fin p → StrongDesign.Reg n q) × α) where
  toFun z := ((Fin.elim0, z.1.2), (z.1.1, z.2))
  invFun w := ((w.2.1, w.1.2), w.2.2)
  left_inv _ := rfl
  right_inv _ := Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl

/-- The forward region twirl: the `p` forward copies are twirled by a Haar unitary on the sites of `B`, the
conjugate copies and `α` are untouched. -/
def latFwdCE (B : Finset (Fin n)) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  pullMap (fwdSplit p p' α) (regionCE (q := q) p 0 ((Fin p' → StrongDesign.Reg n q) × α) B)

/-- The conjugate region twirl: the `p'` conjugate copies are twirled by a Haar unitary on the sites of `B`. -/
def latConjCE (B : Finset (Fin n)) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  pullMap (conjSplit p p' α) (regionCE (q := q) 0 p' ((Fin p → StrongDesign.Reg n q) × α) B)

/-- The independent region twirl `F_B = F⁻_B ∘ F⁺_B` (independent Haar unitaries on the forward and on the
conjugate copies of the sites of `B`). -/
def latIndepCE (B : Finset (Fin n)) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  latConjCE (q := q) p p' α B ∘ₗ latFwdCE p p' α B

theorem isCondExp_latFwdCE (B : Finset (Fin n)) : IsCondExp (latFwdCE (q := q) p p' α B) :=
  (isCondExp_regionCE _ _ _ B).pullMap _

theorem isCondExp_latConjCE (B : Finset (Fin n)) : IsCondExp (latConjCE (q := q) p p' α B) :=
  (isCondExp_regionCE _ _ _ B).pullMap _

/-- `∏_i U(x_i, y_i)` on `p` copies of the register. -/
def copyProd (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin p → StrongDesign.Reg n q) (Fin p → StrongDesign.Reg n q) ℂ :=
  Matrix.of fun x y => ∏ i, U (x i) (y i)

/-- `∏_i conj U(x_i, y_i)` on `p'` copies of the register. -/
def copyProdConj (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin p' → StrongDesign.Reg n q) (Fin p' → StrongDesign.Reg n q) ℂ :=
  Matrix.of fun x y => ∏ i, star (U (x i) (y i))

/-- The representation of the forward region twirl. -/
abbrev latFwdRep (B : Finset (Fin n)) : UG (↥B → Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ :=
  pullRep (fwdSplit p p' α) ((parRepA p 0 ((Fin p' → StrongDesign.Reg n q) × α)).comp (regionRep B))

/-- The representation of the conjugate region twirl. -/
abbrev latConjRep (B : Finset (Fin n)) : UG (↥B → Fin q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ :=
  pullRep (conjSplit p p' α) ((parRepA 0 p' ((Fin p → StrongDesign.Reg n q) × α)).comp (regionRep B))

theorem latFwdCE_eq_groupTwirl (B : Finset (Fin n)) :
    latFwdCE (q := q) p p' α B = groupTwirl (haar (↥B → Fin q)) (latFwdRep p p' α B) :=
  pullMap_groupTwirl _ _ _

theorem latConjCE_eq_groupTwirl (B : Finset (Fin n)) :
    latConjCE (q := q) p p' α B = groupTwirl (haar (↥B → Fin q)) (latConjRep p p' α B) :=
  pullMap_groupTwirl _ _ _

/-- The forward representation is `(∏_i u_B(x_i, y_i) ⊗ 1) ⊗ 1`. -/
theorem coe_latFwdRep (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    (latFwdRep p p' α B u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      (copyProd p (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ
        (1 : Matrix (Fin p' → StrongDesign.Reg n q) (Fin p' → StrongDesign.Reg n q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) := by
  show (parRep p 0 (embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ
    (1 : Matrix ((Fin p' → StrongDesign.Reg n q) × α) ((Fin p' → StrongDesign.Reg n q) × α) ℂ)).submatrix
      (fwdSplit p p' α) (fwdSplit p p' α) = _
  ext ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩
  simp only [submatrix_apply, kroneckerMap_apply, fwdSplit, Equiv.coe_fn_mk, parRep, copyProd, of_apply,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_apply, Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : a = b <;> simp [h1, h2]

/-- The conjugate representation is `(1 ⊗ ∏_j conj v_B(x_j, y_j)) ⊗ 1`. -/
theorem coe_latConjRep (B : Finset (Fin n)) (v : UG (↥B → Fin q)) :
    (latConjRep p p' α B v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      ((1 : Matrix (Fin p → StrongDesign.Reg n q) (Fin p → StrongDesign.Reg n q) ℂ) ⊗ₖ
        copyProdConj p' (embedRegion B (v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))) ⊗ₖ (1 : Matrix α α ℂ) := by
  show (parRep 0 p' (embedRegion B (v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ
    (1 : Matrix ((Fin p → StrongDesign.Reg n q) × α) ((Fin p → StrongDesign.Reg n q) × α) ℂ)).submatrix
      (conjSplit p p' α) (conjSplit p p' α) = _
  ext ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩
  simp only [submatrix_apply, kroneckerMap_apply, conjSplit, Equiv.coe_fn_mk, parRep, copyProdConj, of_apply,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul, one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : a = b <;> simp [h1, h2]

/-- **Forward and conjugate region twirls commute**, for any two regions `A`, `B`. -/
theorem latFwdCE_latConjCE_comm (A B : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α A (latConjCE p p' α B X) = latConjCE p p' α B (latFwdCE p p' α A X) := by
  rw [latFwdCE_eq_groupTwirl, latConjCE_eq_groupTwirl]
  refine groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  rw [coe_latFwdRep, coe_latConjRep, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem isCondExp_latIndepCE (B : Finset (Fin n)) : IsCondExp (latIndepCE (q := q) p p' α B) :=
  (isCondExp_latConjCE p p' α B).comp_of_comm (isCondExp_latFwdCE p p' α B)
    (fun X => (latFwdCE_latConjCE_comm p p' α B B X).symm)

end Lattice

/-! ## Comparison of the twirls -/

section Glue

variable {L D q k : ℕ} {θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

variable {p p' α}

/-- `D(ρ‖F⁺_B ρ) ≤ D(ρ‖F_B ρ)` for `ρ ≻ 0` of trace one. -/
theorem Drel_latFwdCE_le_latIndepCE {n : ℕ} (B : Finset (Fin n))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latFwdCE p p' α B ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α B ρ) := by
  have hF := isCondExp_latFwdCE (q := q) p p' α B
  have hG := isCondExp_latConjCE (q := q) p p' α B
  have e : latIndepCE p p' α B ρ = latFwdCE p p' α B (latConjCE p p' α B ρ) :=
    (latFwdCE_latConjCE_comm p p' α B B ρ).symm
  rw [e, hF.Drel_chain' ρ (latConjCE p p' α B ρ)]
  have h0 := Rqc.Drel_nonneg (hF.posDef hρ).posSemidef (hF.posDef (hG.posDef hρ))
    (by rw [hF.trace]; exact htr) (by rw [hF.trace, hG.trace]; exact htr)
  linarith

/-- `D(ρ‖F⁻_B ρ) ≤ D(ρ‖F_B ρ)` for `ρ ≻ 0` of trace one. -/
theorem Drel_latConjCE_le_latIndepCE {n : ℕ} (B : Finset (Fin n))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latConjCE p p' α B ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α B ρ) := by
  have hF := isCondExp_latFwdCE (q := q) p p' α B
  have hG := isCondExp_latConjCE (q := q) p p' α B
  have e : latIndepCE p p' α B ρ = latConjCE p p' α B (latFwdCE p p' α B ρ) := rfl
  rw [e, hG.Drel_chain' ρ (latFwdCE p p' α B ρ)]
  have h0 := Rqc.Drel_nonneg (hG.posDef hρ).posSemidef (hG.posDef (hF.posDef hρ))
    (by rw [hG.trace]; exact htr) (by rw [hG.trace, hF.trace]; exact htr)
  linarith

/-- **Absorption**: the conjugate twirl of all sites absorbs the conjugate twirl of any region,
`F⁻ (F⁻_B X) = F⁻ X`. -/
theorem latConjCE_univ_latConjCE {n : ℕ} (B : Finset (Fin n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α Finset.univ (latConjCE p p' α B X) = latConjCE p p' α Finset.univ X := by
  unfold latConjCE
  rw [pullMap_apply, pullMap_apply, pullMap_apply, submatrix_submatrix_symm, ← haarCE_eq_regionCE_univ,
    haarCE_regionCE]

/-! ## The pulled-back independent twirls -/

/-- **Independent bridge** (hypothesis of a precisely stated form on a region bridge `e` of the region `B`): the
independent twirl pulled back along `e` is the lattice independent twirl of `B`. For the natural bridge this follows
from `pullMap e (fwdCE …) = latFwdCE B` and `pullMap e (conjCE …) = latConjCE B` (range argument, as for
`RegionMixedBridge`). -/
def IndepBridge {n h : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (B : Finset (Fin n)) (e : PReg n q p p' × α ≃ MReg h p p' β) : Prop :=
  regionIndepCE e = latIndepCE p p' α B

end Glue

end StrongKDesign

end
