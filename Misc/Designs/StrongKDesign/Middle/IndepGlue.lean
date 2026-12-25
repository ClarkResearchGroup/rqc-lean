import Designs.KCopies.Averages.Independent
import RqcLean.Channel.PullTwirl
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions
import Misc.Designs.StrongKDesign.Brickwork.Middle.Snake
import Misc.Designs.StrongKDesign.Middle.Gluing
import Misc.Designs.StrongKDesign.Middle.QSector

/-!
# Gluing of the independent twirl (the hypothesis `IndepGlue` of Prop 5.4): superseded part

The part of `Designs/KCopies/Averages/Independent.lean` that the main line does not use.

## Main declarations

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
