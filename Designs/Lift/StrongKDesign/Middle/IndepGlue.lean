import RqcLean.Channel.PullTwirl
import StrongKDesign.Middle.QSector

/-!
# Gluing of the independent twirl (the hypothesis `IndepGlue` of Prop 5.4)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, wave 5 step 3; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) Prop. 5.4, first line of (5.17). The hypothesis `IndepGlue`
(`Middle/QSector.lean`) asks for `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + β` for the independent twirls `F` (all sites) and
`F_i` (block `B_i`). Eisert proves the multiplicative form (coefficient 8) by applying Lemma 4.4 to `F` directly;
here the additive form with coefficient 1 is derived from the ordinary-sector gluing, without any gluing of mixed
twirls (Wave-3 audit, problem 1).

**Lattice twirls.** On the register `PReg n q p p' × α` of the sector `(p, p')`, `latFwdCE B` twirls the `p` forward
copies by a Haar unitary on the sites of `B`, and `latConjCE B` twirls the `p'` conjugate copies by an independent
Haar unitary on `B`. Each is an ordinary-sector region twirl read through a relabelling of the basis
(`fwdSplit`, `conjSplit`: the other family of copies goes into the reference), so the ordinary-sector gluing
`Drel_haarCE_le_sum_blocks_midEll` (`Middle/Gluing.lean`) applies to each family. The independent twirl is
`latIndepCE B = latConjCE B ∘ latFwdCE B`. Forward and conjugate twirls commute for any two regions
(`latFwdCE_latConjCE_comm`), since their representations are `(P ⊗ 1) ⊗ 1` and `(1 ⊗ Q) ⊗ 1`.

**Proof of the gluing.** Write `F⁺`, `F⁻` for the forward and conjugate twirls of all sites, `F⁺_i`, `F⁻_i` on the
block `B_i`, and `F_i = F⁻_i F⁺_i`. Then
* `D(ρ‖F⁻F⁺ρ) = D(ρ‖F⁻ρ) + D(F⁻ρ‖F⁺F⁻ρ)` (chain rule for the CE `F⁻`, and `F⁻F⁺ = F⁺F⁻`);
* `D(F⁻ρ‖F⁺F⁻ρ) ≤ Σ_i D(F⁻ρ‖F⁺_i F⁻ρ) + midTmin/16` (forward gluing applied to the state `F⁻ρ`), and
  `F⁻ρ = F⁻(F⁻_i ρ)` and `F⁺_i F⁻ρ = F⁻F⁺_i ρ = F⁻(F_i ρ)` (absorption `F⁻F⁻_i = F⁻`, commutation), so
  `D(F⁻ρ‖F⁺_i F⁻ρ) ≤ D(F⁻_i ρ‖F_i ρ)` (data processing under `F⁻`);
* `D(ρ‖F⁻ρ) ≤ Σ_i D(ρ‖F⁻_i ρ) + midTmin/16` (conjugate gluing);
* `D(ρ‖F⁻_i ρ) + D(F⁻_i ρ‖F_i ρ) = D(ρ‖F_i ρ)` (chain rule for the CE `F⁻_i`, `F_i = F⁻_i F⁺_i`).

Adding the two block terms gives `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + error`, with coefficient 1.

The error is `midTmin/16 + midTmin/16 = midTmin/8`, the value `QSector` requires.

**Bridge.** `QSector` states `IndepGlue` for `regionIndepCE e`, the independent twirl pulled back along a region
bridge `e`. A `RegionMixedBridge` alone (an identity between mixed twirls) does not determine `regionIndepCE e`, so
the transfer needs the extra identity `IndepBridge`: `regionIndepCE e = latIndepCE B`. For the natural bridge
(region configurations times the outside configurations and the reference) it holds by the same range argument as
the mixed bridge, one family at a time (`latFwdCE_eq_groupTwirl`, `coe_latFwdRep` give the representations).

## Main definitions

* `fwdSplit`, `conjSplit`: the relabellings that move the conjugate (forward) copies into the reference;
* `latFwdCE B`, `latConjCE B`, `latIndepCE B`: forward, conjugate and independent region twirls on the lattice;
* `IndepBridge B e`: `regionIndepCE e = latIndepCE B` (hypothesis on a region bridge).

## Main results

* `Drel_submatrix_le`: data processing under a relabelling of the basis;
* `latFwdCE_latConjCE_comm`: forward and conjugate region twirls commute;
* `Drel_latFwdCE_le_sum_blocks`, `Drel_latConjCE_le_sum_blocks`: the ordinary gluing for each family, error
  `midTmin/16`;
* **`Drel_latIndepCE_le_sum_blocks`**: `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + midTmin/8` for every `ρ ≻ 0` of trace one,
  on a large system (`2 midEll ≤ L^D`), `p + p' ≤ k`;
* **`indepGlue_of_bridges`**: `IndepGlue … (regionIndepCE e₀) (regionIndepCE ∘ e) (midTmin k θ / 8)`, given
  `IndepBridge` for the whole lattice and for each block.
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

/-! ## The gluing -/

section Glue

variable {L D q k : ℕ} {θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Ordinary gluing for the forward family** (conjugate copies in the reference): on a large system, for
`p ≤ k` and every `ρ ≻ 0` of trace one, `D(ρ‖F⁺ρ) ≤ Σ_i D(ρ‖F⁺_i ρ) + midTmin k θ / 16`. -/
theorem Drel_latFwdCE_le_sum_blocks (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (hp : p ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latFwdCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (latFwdCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) + midTmin k θ / 16 := by
  have hρ' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  have h := Drel_haarCE_le_sum_blocks_midEll hq hk hL hD hθ hθ2 hn p 0 (Or.inr rfl) (by omega)
    ((Fin p' → StrongDesign.Reg (L ^ D) q) × α) hρ' htr'
  rw [haarCE_eq_regionCE_univ] at h
  have hback : ∀ B : Finset (Fin (L ^ D)),
      (latFwdCE p p' α B ρ).submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm =
        regionCE p 0 ((Fin p' → StrongDesign.Reg (L ^ D) q) × α) B
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm) := fun B => by
    rw [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  have hfwd : ∀ B : Finset (Fin (L ^ D)), latFwdCE p p' α B ρ =
      (regionCE p 0 ((Fin p' → StrongDesign.Reg (L ^ D) q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)).submatrix (fwdSplit p p' α)
          (fwdSplit p p' α) := fun B => rfl
  have hstep1 : Rqc.Drel ρ (latFwdCE p p' α Finset.univ ρ) ≤
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg (L ^ D) q) × α) Finset.univ
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) := by
    have := Drel_submatrix_le (fwdSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ Finset.univ).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hfwd] at this
  have hstep2 : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg (L ^ D) q) × α) (blockSites L D (midEll L D q k θ) i)
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) ≤
        Rqc.Drel ρ (latFwdCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) := fun i => by
    rw [← hback]
    exact Drel_submatrix_le (fwdSplit p p' α).symm hρ ((isCondExp_latFwdCE p p' α _).posDef hρ)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep2 i]

/-- **Ordinary gluing for the conjugate family** (forward copies in the reference): on a large system, for
`p' ≤ k` and every `ρ ≻ 0` of trace one, `D(ρ‖F⁻ρ) ≤ Σ_i D(ρ‖F⁻_i ρ) + midTmin k θ / 16`. -/
theorem Drel_latConjCE_le_sum_blocks (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (hp' : p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (latConjCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) + midTmin k θ / 16 := by
  have hρ' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have htr' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']; exact htr
  have h := Drel_haarCE_le_sum_blocks_midEll hq hk hL hD hθ hθ2 hn 0 p' (Or.inl rfl) (by omega)
    ((Fin p → StrongDesign.Reg (L ^ D) q) × α) hρ' htr'
  rw [haarCE_eq_regionCE_univ] at h
  have hback : ∀ B : Finset (Fin (L ^ D)),
      (latConjCE p p' α B ρ).submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm =
        regionCE 0 p' ((Fin p → StrongDesign.Reg (L ^ D) q) × α) B
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm) := fun B => by
    rw [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  have hconj : ∀ B : Finset (Fin (L ^ D)), latConjCE p p' α B ρ =
      (regionCE 0 p' ((Fin p → StrongDesign.Reg (L ^ D) q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)).submatrix (conjSplit p p' α)
          (conjSplit p p' α) := fun B => rfl
  have hstep1 : Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) ≤
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg (L ^ D) q) × α) Finset.univ
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) := by
    have := Drel_submatrix_le (conjSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ Finset.univ).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hconj] at this
  have hstep2 : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg (L ^ D) q) × α) (blockSites L D (midEll L D q k θ) i)
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) ≤
        Rqc.Drel ρ (latConjCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) := fun i => by
    rw [← hback]
    exact Drel_submatrix_le (conjSplit p p' α).symm hρ ((isCondExp_latConjCE p p' α _).posDef hρ)
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep2 i]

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

/-- **Gluing of the independent twirl** (Eisert (5.17), first line, additive form): on a large system
(`2 midEll ≤ n = L^D`), for `p + p' ≤ k` and every `ρ ≻ 0` of trace one,
`D(ρ‖Fρ) ≤ Σ_{i < n/ℓ − 1} D(ρ‖F_{B_i} ρ) + midTmin k θ / 8`, `ℓ = midEll L D q k θ`,
`F = latIndepCE univ`, `F_{B_i} = latIndepCE (blockSites L D ℓ i)`. -/
theorem Drel_latIndepCE_le_sum_blocks (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (hpk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) ≤
      ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (latIndepCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) + midTmin k θ / 8 := by
  have hG := isCondExp_latConjCE (n := L ^ D) (q := q) p p' α Finset.univ
  have hGρ : (latConjCE p p' α Finset.univ ρ).PosDef := hG.posDef hρ
  have hGtr : (latConjCE p p' α Finset.univ ρ).trace.re = 1 := by rw [hG.trace]; exact htr
  -- chain rule for `F⁻`
  have hA : Rqc.Drel ρ (latIndepCE p p' α Finset.univ ρ) =
      Rqc.Drel ρ (latConjCE p p' α Finset.univ ρ) +
        Rqc.Drel (latConjCE p p' α Finset.univ ρ)
          (latFwdCE p p' α Finset.univ (latConjCE p p' α Finset.univ ρ)) := by
    rw [latFwdCE_latConjCE_comm]
    exact hG.Drel_chain' ρ (latFwdCE p p' α Finset.univ ρ)
  -- forward gluing on the state `F⁻ρ`
  have hB := Drel_latFwdCE_le_sum_blocks p p' α hq hk hL hD hθ hθ2 hn (by omega) hGρ hGtr
  -- conjugate gluing
  have hE := Drel_latConjCE_le_sum_blocks p p' α hq hk hL hD hθ hθ2 hn (by omega) hρ htr
  -- per block: `D(F⁻ρ‖F⁺_i F⁻ρ) + D(ρ‖F⁻_i ρ) ≤ D(ρ‖F_i ρ)`
  have hC : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      Rqc.Drel (latConjCE p p' α Finset.univ ρ)
        (latFwdCE p p' α (blockSites L D (midEll L D q k θ) i) (latConjCE p p' α Finset.univ ρ)) +
      Rqc.Drel ρ (latConjCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) ≤
        Rqc.Drel ρ (latIndepCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) := fun i => by
    set Bi := blockSites L D (midEll L D q k θ) i
    have hGi := isCondExp_latConjCE (n := L ^ D) (q := q) p p' α Bi
    have hFi := isCondExp_latFwdCE (n := L ^ D) (q := q) p p' α Bi
    have h1 : Rqc.Drel (latConjCE p p' α Finset.univ ρ) (latFwdCE p p' α Bi (latConjCE p p' α Finset.univ ρ)) =
        Rqc.Drel (latConjCE p p' α Finset.univ (latConjCE p p' α Bi ρ))
          (latConjCE p p' α Finset.univ (latConjCE p p' α Bi (latFwdCE p p' α Bi ρ))) := by
      rw [latFwdCE_latConjCE_comm, latConjCE_univ_latConjCE, latConjCE_univ_latConjCE]
    have h2 := hG.Drel_le (hGi.posDef hρ) (hGi.posDef (hFi.posDef hρ))
    have h3 := hGi.Drel_chain' ρ (latFwdCE p p' α Bi ρ)
    have e : latIndepCE p p' α Bi ρ = latConjCE p p' α Bi (latFwdCE p p' α Bi ρ) := rfl
    rw [e, h3, h1]
    linarith
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hC i
  rw [Finset.sum_add_distrib] at s1
  rw [hA]
  linarith

/-! ## Transfer to the pulled-back independent twirls of `QSector` -/

/-- **Independent bridge** (hypothesis of a precisely stated form on a region bridge `e` of the region `B`): the
independent twirl pulled back along `e` is the lattice independent twirl of `B`. For the natural bridge this follows
from `pullMap e (fwdCE …) = latFwdCE B` and `pullMap e (conjCE …) = latConjCE B` (range argument, as for
`RegionMixedBridge`). -/
def IndepBridge {n h : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (B : Finset (Fin n)) (e : PReg n q p p' × α ≃ MReg h p p' β) : Prop :=
  regionIndepCE e = latIndepCE p p' α B

/-- **`IndepGlue` from the independent bridges**: on a large system (`2 midEll ≤ L^D`) with `p + p' ≤ k`, if the
bridges `e₀` (all sites) and `e i` (blocks `B_i`) satisfy `IndepBridge`, then the hypothesis `IndepGlue` of
`Drel_brickState_le_qsector_explicit` holds with `β = midTmin k θ / 8`. -/
theorem indepGlue_of_bridges (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hn : 2 * midEll L D q k θ ≤ L ^ D) (hpk : p + p' ≤ k)
    {γ₀ : Type*} [Fintype γ₀] [DecidableEq γ₀] {h₀ : ℕ} {e₀ : PReg (L ^ D) q p p' × α ≃ MReg h₀ p p' γ₀}
    (hb₀ : IndepBridge p p' α Finset.univ e₀)
    {γ : Fin (L ^ D / midEll L D q k θ - 1) → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    {e : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      PReg (L ^ D) q p p' × α ≃ MReg (q ^ (blockSites L D (midEll L D q k θ) i).card) p p' (γ i)}
    (hb : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), IndepBridge p p' α (blockSites L D (midEll L D q k θ) i) (e i)) :
    IndepGlue p p' α L D q (midEll L D q k θ) (regionIndepCE e₀) (fun i => regionIndepCE (e i))
      (midTmin k θ / 8) := by
  intro ρ hρ htr
  rw [IndepBridge] at hb₀
  simp only [IndepBridge] at hb
  simp only [hb₀, hb]
  exact Drel_latIndepCE_le_sum_blocks hq hk hL hD hθ hθ2 hn hpk hρ htr

end Glue

end StrongKDesign

end
