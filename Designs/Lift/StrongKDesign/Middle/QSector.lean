import StrongKDesign.Brickwork.Middle.Cor45
import StrongKDesign.Middle.MixedLemmas

/-!
# Eisert's Proposition 5.4: convergence of a mixed sector with small pairing weight

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P9; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
Proposition 5.4, eqs. (5.16)–(5.18). Sector `(p, p')` with `p, p' ≥ 1`, `p + p' ≤ k`, on the brickwork of
`n = L^D` sites, tile length `ℓ = midEll L D q k θ` and the snake blocks `B_i = blockSites L D ℓ i`.

Write `E = haarCE`, `E_i = regionCE B_i` (the mixed twirls, one unitary for both families), `F`, `F_i` for the
independent twirls (independent unitaries on the forward and on the conjugate copies) and
`x_s = D(ρ_s‖E ρ_s)` for the state `ρ_s` after `s` brickwork sweeps. The proof is Eisert's (5.17):

  `D(ρ‖Eρ) ≤ D(ρ‖Fρ)`                                  (`F = E F`, chain rule)
  `        ≤ Σ_i D(ρ‖F_i ρ) + β_glue`                  (gluing of the independent twirl, hypothesis `IndepGlue`)
  `        = Σ_i [D(ρ‖E_i ρ) + D(E_i ρ‖F_i ρ)] + β_glue` (`F_i = E_i F_i`, chain rule)
  `        ≤ 2 midKblk Σ_e D(ρ‖E_e ρ) + m (c w + δ) + β_glue`  (Lemma 4.3 on the blocks; Lemma 5.3),

where `m = n/ℓ − 1` is the number of blocks and `w` bounds the pairing weights `tr(P_{B_i} ρ_s)` along the
trajectory. With Lemma 4.2 (`edgeSum_le_midPsweep_mul`) this gives `x_{s+1} ≤ midA (x_s − x_{s+1}) + β`
(`midA = 2 midA0`, `midA0 = midKblk · midPsweep`), and the relaxation recursion (`midRec_le_half`) gives
`x_N ≤ midTmin` after `N ≥ midNord` sweeps.

**Hypotheses of this file** (each of a precisely stated form; all three are supplied for the concrete bridges
`regionMixedEquiv` in `RegionBridge.lean`, `IndepGlue.lean`, `RegionIndep.lean` and `Lemma52Bridge.lean`, and the
result is assembled in `Drel_brickState_le_qsector_glued` and `MixedDischarge.lean`):
* `IndepGlue`: Eisert Lemma 4.4 for the independent twirl, in additive form with coefficient 1:
  `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + β_glue`. Since `F = F^{fwd} F^{conj}` is a product of two commuting ordinary-sector
  twirls, this follows from the ordinary-sector gluing (`Drel_haarCE_le_sum_blocks_midEll`, one family at a time with
  the other family in the reference) and a data-processing argument that combines the two block terms into
  `D(ρ‖F_i ρ)` (`Middle/IndepGlue.lean`), with `β_glue = midTmin/8`. No tensor product of CP inequalities is needed
  (Wave-3 audit, problem 1).
* the region bridges `RegionMixedBridge` of `MixedLemmas.lean` for every block and for the whole lattice (they
  identify `regionCE` with `mixedCE` and define `F_i`, `F`, `Q_{B_i}` on the lattice register);
* Eisert Lemma 5.2 (pairing weights after a two-design prefix): the trajectory hypothesis
  `re tr((1 − Q_{B_i}) ρ_{s+1}) ≤ w` for all `s < N` and all blocks, with `96 k n log q · w ≤ midTmin`.

The Q-supported input of Eisert's statement enters only through Lemma 5.2, so the statements here hold for every
positive definite input state `ρ` (the state at the end of the prefix) that satisfies the weight hypothesis.

## Main definitions

* `IndepTwirlData`: the static data of (5.17) — CEs `F`, `F_i` with `E F = F`, `E_i F_i = F_i`, and the Lemma 5.3
  bound `D(E_i ρ‖F_i ρ) ≤ c · re tr(P_i ρ) + δ`;
* `IndepGlue`: the gluing hypothesis above.

## Main results

* `sum_Drel_regionCE_blocks_le`: Lemma 4.3 on the blocks, `Σ_i D(ρ‖E_i ρ) ≤ 2 midKblk Σ_e D(ρ‖E_e ρ)`;
* `Drel_haarCE_le_of_indep`: (5.17) for one state;
* **`Drel_brickState_le_qsector`**: Prop 5.4 with abstract data: if `m (c w + δ) + β_glue ≤ midTmin/2`, then
  `x_N ≤ midTmin` for `N ≥ midNord`;
* `indepTwirlData_of_bridges`: the data from the region bridges, with `c = 6 k ℓ log q` and
  `δ = 4 k²/q^{4ℓ}` (Lemma 5.3 via `Drel_regionCE_le'`, block size `2ℓ ≤ |B_i| < 3ℓ`);
* **`Drel_brickState_le_qsector_explicit`**: Prop 5.4 with explicit constants: `β_glue ≤ midTmin/8`,
  `96 k n log q · w ≤ midTmin`, `N ≥ midNord L D q k Δ θ` give `x_N ≤ midTmin k θ ≤ 2θ²`.

Throughout, `Δ` bounds the path gap for paths of ALL lengths (`PathGapGe q k Δ`), not just long ones. The sweep
constant `midPsweep` (inside `midA`, `midNord`) is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via
the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## Two elementary facts -/

/-- `−log(1 − ζ) ≤ 2ζ` for `0 ≤ ζ ≤ 1/2`. -/
theorem neg_log_one_sub_le_two_mul {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 2) : -Real.log (1 - ζ) ≤ 2 * ζ := by
  have hpos : 0 < 1 - ζ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at h
  have h2 : (1 - ζ)⁻¹ - 1 ≤ 2 * ζ := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ζ)]
  linarith

/-- The pairing weight `re tr((1 − Q_B) ρ)` of a positive semidefinite `ρ` is nonnegative. -/
theorem regionPairWeight_nonneg {n q p p' h : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : PReg n q p p' × α ≃ MReg h p p' β)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ ((1 - regionPairKerProj e) * ρ).trace.re := by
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
  exact Rqc.re_trace_mul_nonneg hPpsd hρ

/-- `F_B = E_B F_B` on the lattice register: the pulled-back mixed twirl fixes the pulled-back independent twirl. -/
theorem pullMap_mixedCE_regionIndepCE {n q p p' h : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : PReg n q p p' × α ≃ MReg h p p' β)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pullMap e (mixedCE h p p' β) (regionIndepCE e X) = regionIndepCE e X := by
  rw [regionIndepCE, pullMap_apply, pullMap_apply, submatrix_submatrix_symm, mixedCE_indepCE]

/-! ## The static inequality (5.17) -/

section Static

variable {L D q k : ℕ} {Δ θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Static data of Eisert (5.17)** at tile length `ℓ`: a CE `F` (the global independent twirl) with `E F = F`,
CEs `F_i` (the block independent twirls) with `E_i F_i = F_i` for `E_i = regionCE (blockSites L D ℓ i)`, and the
Lemma 5.3 bound `D(E_i ρ‖F_i ρ) ≤ c · re tr(P_i ρ) + δ` for every positive definite state `ρ`. -/
structure IndepTwirlData (L D q ℓ : ℕ)
    (F : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)
    (Fb : Fin (L ^ D / ℓ - 1) → (Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ))
    (P : Fin (L ^ D / ℓ - 1) → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ) (c δ : ℝ) : Prop where
  isCondExp : IsCondExp F
  haarCE_comp : ∀ X, haarCE p p' α (F X) = F X
  isCondExp_blk : ∀ i, IsCondExp (Fb i)
  regionCE_comp : ∀ (i : Fin (L ^ D / ℓ - 1)) X, regionCE p p' α (blockSites L D ℓ i) (Fb i X) = Fb i X
  defect : ∀ (i : Fin (L ^ D / ℓ - 1)) (ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ),
    ρ.PosDef → ρ.trace.re = 1 →
    Rqc.Drel (regionCE p p' α (blockSites L D ℓ i) ρ) (Fb i ρ) ≤ c * (P i * ρ).trace.re + δ

/-- **Gluing of the independent twirl** (Eisert Lemma 4.4 for `F`, additive form; hypothesis of a precisely stated
form): `D(ρ‖Fρ) ≤ Σ_i D(ρ‖F_i ρ) + β` for every positive definite state `ρ`. It follows from the route through
the two ordinary families (`F = F^{fwd} F^{conj}`, chain rule, ordinary-sector gluing for each family). -/
def IndepGlue (L D q ℓ : ℕ)
    (F : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)
    (Fb : Fin (L ^ D / ℓ - 1) → (Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)) (β : ℝ) : Prop :=
  ∀ ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ, ρ.PosDef → ρ.trace.re = 1 →
    Rqc.Drel ρ (F ρ) ≤ ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (Fb i ρ) + β

/-- **Lemma 4.3 on the blocks, every sector**: with `ℓ = midEll`, `p + p' ≤ k` and `PathGapGe q k Δ`, `Δ > 0`
(paths of ALL lengths), `Σ_i D(ρ‖E_{B_i} ρ) ≤ 2 midKblk Σ_{j < n − 1} D(ρ‖E_j ρ)` (each snake edge lies in at most
two blocks). -/
theorem sum_Drel_regionCE_blocks_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i : Fin (L ^ D / midEll L D q k θ - 1),
        Rqc.Drel ρ (regionCE p p' α (blockSites L D (midEll L D q k θ) i) ρ) ≤
      2 * midKblk L D q k Δ θ * edgeSum p p' α ρ := by
  set ℓ := midEll L D q k θ with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_midEll hq hk hL hD hθ hθ2
  set g : ℕ → ℝ := fun i =>
    ∑ j ∈ Finset.Ico (tileStart (L ^ D) ℓ i) (tileStart (L ^ D) ℓ (i + 2) - 1), snakeEdgeDrel p p' α ρ j
  have hblock : ∀ i : Fin (L ^ D / ℓ - 1),
      Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) ≤ midKblk L D q k Δ θ * g i := by
    intro i
    have hi : (i : ℕ) + 1 < L ^ D / ℓ := by have := i.2; omega
    have hsz := block_size (n := L ^ D) hℓ hi
    have hm : tileStart (L ^ D) ℓ i ≤ tileStart (L ^ D) ℓ (i + 2) := tileStart_mono (by omega)
    have hc : tileStart (L ^ D) ℓ (i + 2) ≤ L ^ D := tileStart_le _
    rw [blockSites, regionCE_pathSites_eq_blockTwirl p p' α hm hc]
    have h := Drel_blockTwirl_snakeInterval_le p p' α (k := k) (by omega) hΔ hgap hpk
      (show tileStart (L ^ D) ℓ i + (tileStart (L ^ D) ℓ (i + 2) - tileStart (L ^ D) ℓ i) ≤ L ^ D by omega)
      (by omega) (show _ ≤ 3 * ℓ by omega) hρ htr
    rwa [show tileStart (L ^ D) ℓ i + (tileStart (L ^ D) ℓ (i + 2) - tileStart (L ^ D) ℓ i) - 1 =
      tileStart (L ^ D) ℓ (i + 2) - 1 by omega] at h
  have hK : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  calc ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ)
      ≤ ∑ i : Fin (L ^ D / ℓ - 1), midKblk L D q k Δ θ * g i := Finset.sum_le_sum fun i _ => hblock i
    _ = midKblk L D q k Δ θ * ∑ i ∈ Finset.range (L ^ D / ℓ - 1), g i := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range g]
    _ ≤ midKblk L D q k Δ θ * (2 * edgeSum p p' α ρ) := by
      rw [edgeSum_eq_sum_range]
      exact mul_le_mul_of_nonneg_left
        (sum_blocks_le_two_mul (L ^ D) ℓ _ (fun j => snakeEdgeDrel_nonneg p p' α hρ htr j)) hK
    _ = 2 * midKblk L D q k Δ θ * edgeSum p p' α ρ := by ring

variable {p p' α}

/-- **Eisert (5.17) for one state**: given the static data and the gluing hypothesis, a positive definite state
`ρ` of trace one whose pairing weights satisfy `re tr(P_i ρ) ≤ w` obeys
`D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_i ρ) + (m (c w + δ) + β)`, `m = n/ℓ − 1` the number of blocks. -/
theorem Drel_haarCE_le_of_indep {ℓ : ℕ}
    {F : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ}
    {Fb : Fin (L ^ D / ℓ - 1) → (Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)}
    {P : Fin (L ^ D / ℓ - 1) → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} {c δ β w : ℝ}
    (hdat : IndepTwirlData p p' α L D q ℓ F Fb P c δ) (hglue : IndepGlue p p' α L D q ℓ F Fb β) (hc : 0 ≤ c)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ i, (P i * ρ).trace.re ≤ w) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) +
        (((L ^ D / ℓ - 1 : ℕ) : ℝ) * (c * w + δ) + β) := by
  have hE := isCondExp_haarCE (n := L ^ D) (q := q) p p' α
  have hFρ : (F ρ).PosDef := hdat.isCondExp.posDef hρ
  have hFtr : (F ρ).trace.re = 1 := by rw [hdat.isCondExp.trace]; exact htr
  have hEρ : (haarCE p p' α ρ).PosDef := hE.posDef hρ
  have hEtr : (haarCE p p' α ρ).trace.re = 1 := by rw [hE.trace]; exact htr
  have h1 : Rqc.Drel ρ (F ρ) = Rqc.Drel ρ (haarCE p p' α ρ) + Rqc.Drel (haarCE p p' α ρ) (F ρ) := by
    have := hE.Drel_chain' ρ (F ρ)
    rwa [hdat.haarCE_comp] at this
  have h2 := Rqc.Drel_nonneg hEρ.posSemidef hFρ hEtr hFtr
  have hblk : ∀ i, Rqc.Drel ρ (Fb i ρ) ≤
      Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) + (c * w + δ) := by
    intro i
    have hEi := isCondExp_regionCE (n := L ^ D) (q := q) p p' α (blockSites L D ℓ i)
    have hch := hEi.Drel_chain' ρ (Fb i ρ)
    rw [hdat.regionCE_comp] at hch
    rw [hch]
    have hd := hdat.defect i ρ hρ htr
    have := mul_le_mul_of_nonneg_left (hw i) hc
    linarith
  have hsum : ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (Fb i ρ) ≤
      ∑ i : Fin (L ^ D / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSites L D ℓ i) ρ) +
        ((L ^ D / ℓ - 1 : ℕ) : ℝ) * (c * w + δ) := by
    refine (Finset.sum_le_sum fun i _ => hblk i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg := hglue ρ hρ htr
  linarith

end Static

/-! ## Proposition 5.4 with abstract data -/

section Dynamic

variable {L D q k : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Eisert Prop 5.4, abstract form.** Let `ℓ = midEll L D q k θ`, `p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0`
(paths of ALL lengths), `σ` a brick order, and let `F, F_i, P_i` satisfy the static data `IndepTwirlData` (with
`c ≥ 0`) and the gluing hypothesis `IndepGlue` with error `β`. Suppose the pairing weights along the trajectory
satisfy `re tr(P_i ρ_{s+1}) ≤ w` for `s < N` (Eisert Lemma 5.2), and the total error
`β_tot = m (c w + δ) + β` (`m = n/ℓ − 1`) satisfies `0 ≤ β_tot ≤ midTmin/2`. Then after `N ≥ midNord` sweeps
`D(ρ_N‖E ρ_N) ≤ midTmin k θ`. The sweep constant `midPsweep` (inside `midNord`) is `4 (5 + (104/5) k ln q) g²`
(`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the
logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_qsector (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ)
    {F : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ}
    {Fb : Fin (L ^ D / midEll L D q k θ - 1) →
      (Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ →ₗ[ℂ]
        Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ)}
    {P : Fin (L ^ D / midEll L D q k θ - 1) → Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ}
    {c δ β w : ℝ} (hdat : IndepTwirlData p p' α L D q (midEll L D q k θ) F Fb P c δ)
    (hglue : IndepGlue p p' α L D q (midEll L D q k θ) F Fb β) (hc : 0 ≤ c)
    (hβ0 : 0 ≤ ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (c * w + δ) + β)
    (hβ : ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (c * w + δ) + β ≤ midTmin k θ / 2)
    {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i, (P i * brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  set βt := ((L ^ D / midEll L D q k θ - 1 : ℕ) : ℝ) * (c * w + δ) + β with hβt
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  set τ : ℕ → ℝ := fun s => edgeSum p p' α (brickState p p' α σ ρ (s + 1))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hP := midPsweep_pos (k := k) (by omega : 1 ≤ q) hD
  have hK : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have hsweep : ∀ s < N, τ s ≤ midPsweep D q k * (x s - x (s + 1)) := fun s _ =>
    edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
  have hmono : ∀ s < N, x (s + 1) ≤ x s := by
    intro s hs
    have h1 := hsweep s hs
    have h2 : 0 ≤ τ s := edgeSum_nonneg p p' α (hpd (s + 1)) (htrs (s + 1))
    by_contra hcon
    have : midPsweep D q k * (x s - x (s + 1)) < 0 := mul_neg_of_pos_of_neg hP (by linarith)
    linarith
  have hstat : ∀ s < N, x (s + 1) ≤ 2 * midKblk L D q k Δ θ * τ s + βt := by
    intro s hs
    have h1 := Drel_haarCE_le_of_indep hdat hglue hc (hpd (s + 1)) (htrs (s + 1)) (hw s hs)
    have h2 := sum_Drel_regionCE_blocks_le p p' α hq hk hL hD hθ hθ2 hΔ hgap hpk (hpd (s + 1)) (htrs (s + 1))
    show Rqc.Drel (brickState p p' α σ ρ (s + 1)) (haarCE p p' α (brickState p p' α σ ρ (s + 1))) ≤
      2 * midKblk L D q k Δ θ * edgeSum p p' α (brickState p p' α σ ρ (s + 1)) + βt
    linarith
  -- the per-sweep inequality with the rate `2 midA0 = midA`
  have hstep0 : ∀ s < N, x (s + 1) ≤ 2 * midA0 L D q k Δ θ * (x s - x (s + 1)) + βt := by
    intro s hs
    have h1 : 2 * midKblk L D q k Δ θ * τ s ≤ 2 * midKblk L D q k Δ θ * (midPsweep D q k * (x s - x (s + 1))) :=
      mul_le_mul_of_nonneg_left (hsweep s hs) (by linarith)
    have h4 : 2 * midA0 L D q k Δ θ * (x s - x (s + 1)) =
        2 * midKblk L D q k Δ θ * (midPsweep D q k * (x s - x (s + 1))) := by
      unfold midA0; ring
    linarith [hstat s hs]
  have hstep : ∀ s < N, x (s + 1) ≤ midA L D q k Δ θ * (x s - x (s + 1)) + βt := by
    intro s hs
    have hd : 0 ≤ x s - x (s + 1) := by linarith [hmono s hs]
    have := mul_le_mul_of_nonneg_right
      (two_mul_midA0_le_midA (L := L) (D := D) (q := q) (k := k) (Δ := Δ) (θ := θ)) hd
    linarith [hstep0 s hs]
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd 0).posSemidef ((isCondExp_haarCE p p' α).posDef (hpd 0)) (htrs 0)
    (by rw [(isCondExp_haarCE p p' α).trace]; exact htrs 0)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index p p' α (by omega : 1 ≤ q) (hpd 0) (htrs 0)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (p + p') : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (p + p') ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hA0 : 0 ≤ midA L D q k Δ θ := le_trans (midA0_nonneg hq hΔ) (midA0_le_midA hq hΔ)
  have hN' : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ N := le_trans le_midNord (by exact_mod_cast hN)
  have := midRec_le_half hq hk hL hD hθ hθ2 hA0 le_rfl hβ0 hx0 hxI hN' hstep
  linarith

end Dynamic

/-! ## The data from the region bridges, and Prop 5.4 with explicit constants -/

section Explicit

variable {L D q k : ℕ} {Δ θ : ℝ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 5.3 on a block with explicit constants.** For `q ≥ 2`, `k ≥ 1`, `p, p' ≥ 1`, `p + p' ≤ k`, a tile
length `ℓ` with `2k² ≤ q^ℓ`, a region `B` with `2ℓ ≤ |B| ≤ 3ℓ` and a region bridge `e` with `h = q^{|B|}`:
`D(E_B ρ‖F_B ρ) ≤ 6 k ℓ log q · re tr((1 − Q_B) ρ) + 4 k²/q^{4ℓ}`. -/
theorem Drel_regionCE_le_explicit {n q k p p' ℓ : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) (hQℓ : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ ℓ)
    {B : Finset (Fin n)} (hB1 : 2 * ℓ ≤ B.card) (hB2 : B.card ≤ 3 * ℓ)
    {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ] {e : PReg n q p p' × α ≃ MReg (q ^ B.card) p p' γ}
    (hbr : RegionMixedBridge p p' α B (q ^ B.card) γ e)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (regionCE p p' α B ρ) (regionIndepCE e ρ) ≤
      6 * k * ℓ * Real.log q * ((1 - regionPairKerProj e) * ρ).trace.re +
        4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hhpos : 0 < q ^ B.card := pow_pos (by omega) _
  have hhR : ((q ^ B.card : ℕ) : ℝ) = (q : ℝ) ^ B.card := Nat.cast_pow _ _
  have hpow4 : (q : ℝ) ^ (4 * ℓ) ≤ ((q ^ B.card : ℕ) : ℝ) ^ 2 := by
    rw [hhR, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hQ4 : 4 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ (4 * ℓ) := by
    have h4 : (q : ℝ) ^ (4 * ℓ) = (q : ℝ) ^ ℓ * (q : ℝ) ^ (3 * ℓ) := by rw [← pow_add]; ring_nf
    have h3 : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (3 * ℓ) := pow_le_pow_right₀ hq1 (by omega)
    have h5 : (2 : ℝ) ≤ (q : ℝ) ^ (3 * ℓ) := by nlinarith
    rw [h4]
    calc 4 * (k : ℝ) ^ 2 = 2 * (k : ℝ) ^ 2 * 2 := by ring
      _ ≤ (q : ℝ) ^ ℓ * (q : ℝ) ^ (3 * ℓ) := mul_le_mul hQℓ h5 (by norm_num) (by positivity)
  have hQ4pos : (0 : ℝ) < (q : ℝ) ^ (4 * ℓ) := pow_pos hq0 _
  -- `2(p + p') ≤ h`, so `α_h ≥ 1/2`
  have hpk2 : 2 * (p + p') ≤ q ^ B.card := by
    have h1 : 2 * ((p : ℝ) + p') ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((p : ℝ) + p') ≤ k := by exact_mod_cast hpk
      nlinarith
    have h2 : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ B.card := pow_le_pow_right₀ hq1 (by omega)
    have : ((2 * (p + p') : ℕ) : ℝ) ≤ ((q ^ B.card : ℕ) : ℝ) := by
      rw [hhR]; push_cast; linarith
    exact_mod_cast this
  have hα := pairAlpha_ge_half hpk2
  have hζ := pairZeta_le hpk2 hhpos
  have hpp : (p * p' : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (p : ℝ) ≤ k := by exact_mod_cast (by omega : p ≤ k)
    have h2 : (p' : ℝ) ≤ k := by exact_mod_cast (by omega : p' ≤ k)
    have : (0 : ℝ) ≤ p := by positivity
    have : (0 : ℝ) ≤ p' := by positivity
    nlinarith
  have hζ2 : 2 * (p * p' : ℝ) / ((q ^ B.card : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by
    have hh0 : (0 : ℝ) < ((q ^ B.card : ℕ) : ℝ) := by exact_mod_cast hhpos
    rw [div_le_div_iff₀ (pow_pos hh0 2) hQ4pos]
    nlinarith [mul_le_mul hpp hpow4 hQ4pos.le (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
  have hζhalf : pairZeta (q ^ B.card) p p' ≤ 1 / 2 := by
    have : 2 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hQ4pos]; linarith
    linarith
  have hζ0 : 0 ≤ pairZeta (q ^ B.card) p p' := by
    unfold pairZeta
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
  have hDr := Drel_regionCE_le' B hbr hhpos hp hp' (by linarith) (by linarith) hρ htr
  have hw0 := regionPairWeight_nonneg e hρ.posSemidef
  -- the coefficient `2(p + p') log h ≤ 6 k ℓ log q`
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlogh : Real.log ((q ^ B.card : ℕ) : ℝ) = B.card * Real.log q := by
    rw [hhR, Real.log_pow]
  have hcoef : 2 * ((p : ℝ) + p') * Real.log ((q ^ B.card : ℕ) : ℝ) ≤ 6 * k * ℓ * Real.log q := by
    rw [hlogh]
    have h1 : ((p : ℝ) + p') ≤ k := by exact_mod_cast hpk
    have h2 : (B.card : ℝ) ≤ 3 * ℓ := by exact_mod_cast hB2
    have h3 : (0 : ℝ) ≤ B.card := by positivity
    have := mul_le_mul h1 h2 h3 (by positivity)
    have h6 : 2 * ((p : ℝ) + p') * ((B.card : ℝ) * Real.log q) = 2 * (((p : ℝ) + p') * B.card) * Real.log q := by
      ring
    rw [h6]
    have h7 : 2 * (((p : ℝ) + p') * B.card) ≤ 6 * k * ℓ := by linarith
    exact mul_le_mul_of_nonneg_right h7 hlogq
  have hlogζ := neg_log_one_sub_le_two_mul hζ0 hζhalf
  have hfin : -Real.log (1 - pairZeta (q ^ B.card) p p') ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by
    have : 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) = 2 * (2 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) := by ring
    rw [this]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hw0
  linarith

/-- **The static data from the region bridges** (Eisert Lemma 5.3 on every block). With `ℓ = midEll`,
`p, p' ≥ 1`, `p + p' ≤ k`, a region bridge `e₀` for the whole lattice and region bridges `e i` for the blocks
(with `h_i = q^{|B_i|}`), the maps `F = regionIndepCE e₀`, `F_i = regionIndepCE (e i)` and the pairing projectors
`P_i = 1 − regionPairKerProj (e i)` satisfy `IndepTwirlData` with `c = 6 k ℓ log q` and `δ = 4 k²/q^{4ℓ}`. -/
theorem indepTwirlData_of_bridges (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {γ₀ : Type*} [Fintype γ₀] [DecidableEq γ₀] {h₀ : ℕ} {e₀ : PReg (L ^ D) q p p' × α ≃ MReg h₀ p p' γ₀}
    (hbr₀ : RegionMixedBridge p p' α Finset.univ h₀ γ₀ e₀)
    {γ : Fin (L ^ D / midEll L D q k θ - 1) → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    [∀ i, Nonempty (γ i)]
    {e : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      PReg (L ^ D) q p p' × α ≃ MReg (q ^ (blockSites L D (midEll L D q k θ) i).card) p p' (γ i)}
    (hbr : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), RegionMixedBridge p p' α (blockSites L D (midEll L D q k θ) i)
      (q ^ (blockSites L D (midEll L D q k θ) i).card) (γ i) (e i)) :
    IndepTwirlData p p' α L D q (midEll L D q k θ) (regionIndepCE e₀) (fun i => regionIndepCE (e i))
      (fun i => 1 - regionPairKerProj (e i)) (6 * k * midEll L D q k θ * Real.log q)
      (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * midEll L D q k θ)) where
  isCondExp := (isCondExp_indepCE h₀ p p' γ₀).pullMap e₀
  haarCE_comp X := by
    have hb : regionCE p p' α Finset.univ = pullMap e₀ (mixedCE h₀ p p' γ₀) := hbr₀
    rw [haarCE_eq_regionCE_univ, hb]
    exact pullMap_mixedCE_regionIndepCE e₀ X
  isCondExp_blk i := (isCondExp_indepCE _ p p' (γ i)).pullMap (e i)
  regionCE_comp i X := by
    have hb : regionCE p p' α (blockSites L D (midEll L D q k θ) i) =
        pullMap (e i) (mixedCE (q ^ (blockSites L D (midEll L D q k θ) i).card) p p' (γ i)) := hbr i
    rw [hb]
    exact pullMap_mixedCE_regionIndepCE (e i) X
  defect i ρ hρ htr := by
    have hℓ : 1 ≤ midEll L D q k θ := one_le_midEll hq hk hL hD hθ hθ2
    have hi : (i : ℕ) + 1 < L ^ D / midEll L D q k θ := by have := i.2; omega
    have hcard := card_blockSites (L := L) (D := D) hℓ hi
    exact Drel_regionCE_le_explicit hq hk hp hp' hpk (two_mul_sq_le_pow_midEll hq hk hL hD hθ hθ2)
      hcard.1 hcard.2.le (hbr i) hρ htr

/-- **Eisert Prop 5.4 with explicit constants.** Let `q ≥ 2`, `k ≥ 1`, `L ≥ 2`, `D ≥ 1`, `0 < θ ≤ 1/2`,
`ℓ = midEll L D q k θ`, `p, p' ≥ 1`, `p + p' ≤ k`, `PathGapGe q k Δ` with `Δ > 0` (paths of ALL lengths), and `σ`
a brick order. Assume:
* region bridges `e₀` (whole lattice) and `e i` (blocks `B_i`, `h_i = q^{|B_i|}`), `RegionMixedBridge`;
* gluing of the independent twirls (`IndepGlue`) with error `0 ≤ β ≤ midTmin/8`;
* pairing weights `re tr((1 − Q_{B_i}) ρ_{s+1}) ≤ w` for `s < N` and all blocks (Eisert Lemma 5.2), with `w ≥ 0`
  and `96 k n log q · w ≤ midTmin k θ` (`n = L^D`).
Then for every positive definite state `ρ` of trace one and `N ≥ midNord L D q k Δ θ` (for instance `N ≥ Nmid`),
`D(ρ_N‖E ρ_N) ≤ midTmin k θ`, where `ρ_N` is the state after the brickwork of depth `2DN`. The sweep constant
`midPsweep` (inside `midNord`) is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum
Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for
`ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_qsector_explicit (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {γ₀ : Type*} [Fintype γ₀] [DecidableEq γ₀] {h₀ : ℕ} {e₀ : PReg (L ^ D) q p p' × α ≃ MReg h₀ p p' γ₀}
    (hbr₀ : RegionMixedBridge p p' α Finset.univ h₀ γ₀ e₀)
    {γ : Fin (L ^ D / midEll L D q k θ - 1) → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    [∀ i, Nonempty (γ i)]
    {e : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      PReg (L ^ D) q p p' × α ≃ MReg (q ^ (blockSites L D (midEll L D q k θ) i).card) p p' (γ i)}
    (hbr : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), RegionMixedBridge p p' α (blockSites L D (midEll L D q k θ) i)
      (q ^ (blockSites L D (midEll L D q k θ) i).card) (γ i) (e i))
    {β w : ℝ}
    (hglue : IndepGlue p p' α L D q (midEll L D q k θ) (regionIndepCE e₀) (fun i => regionIndepCE (e i)) β)
    (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 8) (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * w ≤ midTmin k θ)
    {N : ℕ} (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i, ((1 - regionPairKerProj (e i)) * brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  set ℓ := midEll L D q k θ with hℓdef
  have hdat := indepTwirlData_of_bridges hq hk hL hD hθ hθ2 hp hp' hpk hbr₀ hbr
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  -- the number of blocks `m` satisfies `m ℓ ≤ n` and `m ≤ n`
  set m : ℕ := L ^ D / ℓ - 1 with hm
  have hmℓ : (m : ℝ) * ℓ ≤ (L : ℝ) ^ D := by
    have : m * ℓ ≤ L ^ D := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ (L : ℝ) ^ D := by
    have : m ≤ L ^ D := le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
    exact_mod_cast this
  -- the weight term: `m (6 k ℓ log q) w ≤ 6 k n log q w ≤ midTmin/8`
  have hT1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) ≤ midTmin k θ / 8 := by
    have h1 : (m : ℝ) * (6 * k * ℓ * Real.log q * w) = 6 * ((m : ℝ) * ℓ) * ((k : ℝ) * Real.log q * w) := by
      ring
    have h2 : 0 ≤ (k : ℝ) * Real.log q * w := mul_nonneg (mul_nonneg hk0 hlogq) hw0
    have h3 := mul_le_mul_of_nonneg_left hmℓ h2
    rw [h1]
    nlinarith
  -- the defect term: `m · 4k²/q^{4ℓ} ≤ 4 k² n / q^ℓ ≤ midTmin/8`
  have hT2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤ midTmin k θ / 8 := by
    have hQ := mul_le_midTmin_mul_pow_midEll (D := D) hq hk hL hθ
    have hQℓ : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos hq0 _
    have hpowℓ : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (4 * ℓ) := pow_le_pow_right₀ hq1 (by omega)
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have h1 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) ≤
        (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hQℓ hpowℓ) (by positivity)
    have h2 : (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ≤ midTmin k θ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ hQℓ (by norm_num)]
      have h5 := mul_le_mul_of_nonneg_left hmn hk2
      have h6 : 0 ≤ (k : ℝ) ^ 2 * (L : ℝ) ^ D := by positivity
      have : (m : ℝ) * (4 * (k : ℝ) ^ 2) * 8 ≤ 64 * (k : ℝ) ^ 2 * (L : ℝ) ^ D := by linarith
      linarith
    exact h1.trans h2
  have hdel0 : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ) := by positivity
  have hc0 : (0 : ℝ) ≤ 6 * k * ℓ * Real.log q := by positivity
  have hsplit : (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) + β =
      (m : ℝ) * (6 * k * ℓ * Real.log q * w) + (m : ℝ) * (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) + β := by
    ring
  have hβt0 : 0 ≤ (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) + β := by
    have : 0 ≤ 6 * k * ℓ * Real.log q * w := mul_nonneg hc0 hw0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact add_nonneg (mul_nonneg hm0 (add_nonneg this hdel0)) hβ0
  have hβt : (m : ℝ) * (6 * k * ℓ * Real.log q * w + 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (4 * ℓ)) + β ≤
      midTmin k θ / 2 := by
    rw [hsplit]; linarith
  exact Drel_brickState_le_qsector hq hk hL hD hθ hθ2 hΔ hgap hpk hσ hdat hglue hc0 hβt0 hβt hN hρ htr hw

/-- **Eisert Prop 5.4, `2θ²` form**: under the hypotheses of `Drel_brickState_le_qsector_explicit`,
`D(ρ_N‖E ρ_N) ≤ 2θ²` (the target of `EntropyLe`). -/
theorem Drel_brickState_le_two_sq_qsector (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    {γ₀ : Type*} [Fintype γ₀] [DecidableEq γ₀] {h₀ : ℕ} {e₀ : PReg (L ^ D) q p p' × α ≃ MReg h₀ p p' γ₀}
    (hbr₀ : RegionMixedBridge p p' α Finset.univ h₀ γ₀ e₀)
    {γ : Fin (L ^ D / midEll L D q k θ - 1) → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    [∀ i, Nonempty (γ i)]
    {e : ∀ i : Fin (L ^ D / midEll L D q k θ - 1),
      PReg (L ^ D) q p p' × α ≃ MReg (q ^ (blockSites L D (midEll L D q k θ) i).card) p p' (γ i)}
    (hbr : ∀ i : Fin (L ^ D / midEll L D q k θ - 1), RegionMixedBridge p p' α (blockSites L D (midEll L D q k θ) i)
      (q ^ (blockSites L D (midEll L D q k θ) i).card) (γ i) (e i))
    {β w : ℝ}
    (hglue : IndepGlue p p' α L D q (midEll L D q k θ) (regionIndepCE e₀) (fun i => regionIndepCE (e i)) β)
    (hβ0 : 0 ≤ β) (hβ : β ≤ midTmin k θ / 8) (hw0 : 0 ≤ w)
    (hwt : 96 * (k : ℝ) * (L : ℝ) ^ D * Real.log q * w ≤ midTmin k θ)
    {N : ℕ} (hN : Nmid L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hw : ∀ s < N, ∀ i, ((1 - regionPairKerProj (e i)) * brickState p p' α σ ρ (s + 1)).trace.re ≤ w) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ 2 * θ ^ 2 :=
  (Drel_brickState_le_qsector_explicit hq hk hL hD hθ hθ2 hΔ hgap hp hp' hpk hσ hbr₀ hbr hglue hβ0 hβ hw0 hwt
    (le_trans midNord_le_Nmid hN) hρ htr hw).trans (midTmin_le_two_sq hθ)

end Explicit

end StrongKDesign

end
