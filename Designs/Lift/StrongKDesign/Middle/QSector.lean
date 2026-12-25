import StrongKDesign.Brickwork.Middle.Cor45
import StrongKDesign.Middle.MixedLemmas

/-!
# Lemma 5.3 on a block with explicit constants

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P9; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
Lemma 5.3 and Proposition 5.4. Sector `(p, p')` with `p, p' ≥ 1`, `p + p' ≤ k`. For a region `B` with a region bridge
`e` (`RegionMixedBridge`, `MixedLemmas.lean`), `E_B = regionCE B` is the mixed twirl (one unitary for both families of
copies), `F_B = regionIndepCE e` the independent twirl (independent unitaries on the forward and on the conjugate
copies) and `Q_B = regionPairKerProj e` the projector without a local pair. This file bounds the defect
`D(E_B ρ‖F_B ρ)` by the pairing weight `re tr((1 − Q_B) ρ)`, with explicit constants for blocks of `2ℓ` to `3ℓ` sites.

The bound is one step of Eisert's (5.17), which proves Prop 5.4; (5.17) along a sequence of `g`-sweeps is in
`ArbQSector.lean`, and the version for brickwork in `Misc/Designs/StrongKDesign/Middle/QSector.lean`.

## Main results

* **`Drel_regionCE_le_explicit`**: `D(E_B ρ‖F_B ρ) ≤ 6 k ℓ log q · re tr((1 − Q_B) ρ) + 4 k²/q^{4ℓ}` for
  `2ℓ ≤ |B| ≤ 3ℓ` and `2k² ≤ q^ℓ`;
* `pullMap_mixedCE_regionIndepCE`: the pulled-back mixed twirl fixes the output of the pulled-back independent twirl.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## Elementary facts -/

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

/-! ## Lemma 5.3 with explicit constants -/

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

end Explicit

end StrongKDesign

end
