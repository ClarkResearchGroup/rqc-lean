import RqcLean.Entropy.Sector.MixedTwirl
import StrongKDesign.Middle.LawCERegion

/-!
# Eisert's Lemmas 5.1 and 5.3 on a region of the lattice register

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P8; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
§5.1–5.2. The mathematics is in the project tools (`StrongKDesign/Tools/`) and the core:

* Lemma 5.1 (`α P_B ⪯ Σ_{ij} Ω_{ij,B}`): `posSemidef_pairSum_sub_pairKerCompl`,
  `pairKerCompl_le_pairSum_div` (`RqcLean/Haar/Mixed/Pairing.lean`);
* `F_B(Ω_{ij,B}) = I/h²`: `indepCE_pairOp_kron_one` (`RqcLean/Haar/Mixed/IndependentTwirl.lean`);
* the positive lift (5.11): `Rqc.exists_posSemidef_lift` (`RqcLean/Entropy/Sector/PositiveLift.lean`);
* Lemma 5.3 on `(Idx h p × Idx h p') × β` (a region of Hilbert-space dimension `h` with `p` forward and `p'`
  conjugate replicas and an arbitrary spectator `β`, which here holds the other sites and the reference):
  `Drel_mixedCE_indepCE_le` (`RqcLean/Entropy/Sector/MixedTwirl.lean`), via the abstract form
  `Drel_condExp_sector_le` (`RqcLean/Entropy/Sector/CentralDefect.lean`), which uses joint convexity of the relative
  entropy (`Rqc.Drel_sum_smul_le_of_mem_stateSet`) for the two-sector mixture, as in the notes' (5.13).

This file moves Lemma 5.3 to the lattice register `PReg n q p p' × α`. A **region bridge** for a region `B` is a
relabelling `e : PReg n q p p' × α ≃ (Idx h p × Idx h p') × β` of the basis under which the region twirl
`regionCE B` is the mixed twirl `mixedCE h p p' β` (for `h = q^{|B|}`, `β` = configurations of the sites outside `B`
times `α`). The hypotheses of Lemma 5.3 transport along any relabelling (`SectorDefectData.pull`), so, given a
bridge, Lemma 5.3 holds for `regionCE B`, the pulled-back independent twirl `regionIndepCE` and the pulled-back
projector `regionPairKerProj` (`Drel_regionCE_le`). Here the bridge is a hypothesis of the form `RegionMixedBridge`;
it is constructed for every region `B` in `StrongKDesign/Middle/RegionBridge.lean` (`regionMixedBridge`, through the
splitting `Reg n q ≃ (↥B → Fin q) × (↥Bᶜ → Fin q)` and `Rqc.pullMap_groupTwirl`).

## Main definitions

* `RegionMixedBridge p p' α B h β e`: `regionCE p p' α B = pullMap e (mixedCE h p p' β)`;
* `regionIndepCE e`, `regionPairKerProj e`: the independent twirl `F_B` and the projector `Q_B` on the lattice
  register, pulled back along `e`.

## Main results

* **`Drel_regionCE_le`** (Lemma 5.3 on a region): `D(E_B ρ‖F_B ρ) ≤ w log h^{2(p+p')} − (1 − w) log(1 − ζ_h)`,
  `w = re tr((1 − Q_B) ρ)`, `ζ_h = p p'/(α_h h²)`, `α_h = 1 − (p + p' − 2)/h`;
* `Drel_regionCE_le'` (eq. (5.8) form): `≤ 2(p + p') log h · w − log(1 − ζ_h)`;
* `pairAlpha_ge_half`, `pairZeta_le`: for `2(p + p') ≤ h`, `α_h ≥ 1/2` and `ζ_h ≤ 2 p p'/h²` (explicit constants
  for the choice of block size in Prop. 5.4).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Constants -/

section Constants

/-- `α_h ≥ 1/2` once `2(p + p') ≤ h`. -/
theorem pairAlpha_ge_half {h p p' : ℕ} (hh : 2 * (p + p') ≤ h) : 1 / 2 ≤ pairAlpha h p p' := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    norm_num [pairAlpha]
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 hpos
  have h1 : (((p - 1 : ℕ) : ℝ) + ((p' - 1 : ℕ) : ℝ)) ≤ (p : ℝ) + p' := by
    have : (p - 1 : ℕ) ≤ p := Nat.sub_le _ _
    have : (p' - 1 : ℕ) ≤ p' := Nat.sub_le _ _
    exact_mod_cast Nat.add_le_add (Nat.sub_le p 1) (Nat.sub_le p' 1)
  have h2 : 2 * ((p : ℝ) + p') ≤ h := by exact_mod_cast hh
  rw [pairAlpha, le_sub_comm, div_le_iff₀ hhR]
  linarith

/-- `ζ_h ≤ 2 p p'/h²` once `2(p + p') ≤ h`. -/
theorem pairZeta_le {h p p' : ℕ} (hh : 2 * (p + p') ≤ h) (hpos : 0 < h) :
    pairZeta h p p' ≤ 2 * (p * p' : ℝ) / (h : ℝ) ^ 2 := by
  have hα := pairAlpha_ge_half hh
  have hh2 : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
  unfold pairZeta
  rw [div_le_div_iff₀ (mul_pos (by linarith) hh2) hh2]
  have : (0 : ℝ) ≤ p * p' := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hα) (mul_nonneg this hh2.le)]

end Constants

/-! ## Lemma 5.3 on a region -/

section Region

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (B : Finset (Fin n))
  (h : ℕ) (β : Type*) [Fintype β] [DecidableEq β]

/-- **Region bridge** (hypothesis of a precisely stated form): the relabelling `e` of the lattice register carries
the region twirl `regionCE B` to the mixed twirl on `(Idx h p × Idx h p') × β`. -/
def RegionMixedBridge (e : PReg n q p p' × α ≃ MReg h p p' β) : Prop :=
  regionCE p p' α B = pullMap e (mixedCE h p p' β)

variable {p p' α h β}

/-- The independent twirl `F_B` on the lattice register, pulled back along `e`. -/
def regionIndepCE (e : PReg n q p p' × α ≃ MReg h p p' β) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  pullMap e (indepCE h p p' β)

/-- The projector `Q_B` onto the common kernel of the pairing projectors of the region, pulled back along `e`. -/
def regionPairKerProj (e : PReg n q p p' × α ≃ MReg h p p' β) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  (pairKerProjA h p p' β).submatrix e e

/-- **Eisert's Lemma 5.3 on a region** (given a region bridge). For `p, p' ≥ 1`, `α_h > 0` and `ζ_h < 1`, every
positive definite state `ρ` of the lattice register with reference satisfies
`D(E_B ρ‖F_B ρ) ≤ w log h^{2(p+p')} − (1 − w) log(1 − ζ_h)`, `w = re tr((1 − Q_B) ρ)`. -/
theorem Drel_regionCE_le {e : PReg n q p p' × α ≃ MReg h p p' β} (hbr : RegionMixedBridge p p' α B h β e)
    [Nonempty β] (hh : 0 < h) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hα : 0 < pairAlpha h p p') (hζ : pairZeta h p p' < 1)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (regionCE p p' α B ρ) (regionIndepCE e ρ)
      ≤ ((1 - regionPairKerProj e) * ρ).trace.re * Real.log ((h : ℝ) ^ (2 * (p + p')))
        - (1 - ((1 - regionPairKerProj e) * ρ).trace.re) * Real.log (1 - pairZeta h p p') := by
  have hD := ((sectorDefectData_mixedCE (α := β) hh hp hp' hα hζ).pull e).Drel_le hρ htr
  rw [RegionMixedBridge] at hbr
  rw [hbr]
  exact hD

/-- **Lemma 5.3 on a region, eq. (5.8) form**: `D(E_B ρ‖F_B ρ) ≤ 2(p + p') log h · w − log(1 − ζ_h)`. -/
theorem Drel_regionCE_le' {e : PReg n q p p' × α ≃ MReg h p p' β} (hbr : RegionMixedBridge p p' α B h β e)
    [Nonempty β] (hh : 0 < h) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hα : 0 < pairAlpha h p p') (hζ : pairZeta h p p' < 1)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (regionCE p p' α B ρ) (regionIndepCE e ρ)
      ≤ 2 * (p + p') * Real.log h * ((1 - regionPairKerProj e) * ρ).trace.re - Real.log (1 - pairZeta h p p') := by
  have hD := Drel_regionCE_le B hbr hh hp hp' hα hζ hρ htr
  have hζ0 : 0 ≤ pairZeta h p p' := by unfold pairZeta; positivity
  have hlog : Real.log (1 - pairZeta h p p') ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hw : 0 ≤ ((1 - regionPairKerProj e) * ρ).trace.re := by
    have hPh : (1 - regionPairKerProj e)ᴴ = 1 - regionPairKerProj e := by
      rw [conjTranspose_sub, conjTranspose_one, regionPairKerProj, conjTranspose_submatrix,
        conjTranspose_pairKerProjA]
    have hPP : (1 - regionPairKerProj e) * (1 - regionPairKerProj e) = 1 - regionPairKerProj e := by
      have hQQ : regionPairKerProj e * regionPairKerProj e = regionPairKerProj e := by
        rw [regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA_mul_self]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
      abel
    have hPpsd : (1 - regionPairKerProj e).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - regionPairKerProj e); rwa [hPh, hPP] at this
    exact Rqc.re_trace_mul_nonneg hPpsd hρ.posSemidef
  rw [Real.log_pow] at hD
  push_cast at hD
  nlinarith

end Region

end StrongKDesign
