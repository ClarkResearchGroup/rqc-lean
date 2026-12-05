import StrongKDesign.BlockMiddle.Tv
import StrongKDesign.Middle.RegionIndep
import StrongKDesign.Middle.LocalProj

/-!
# The mixed block twirl against the independent one, in total variation

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, work package 5. For a region `B` of a mixed sector `(p, p')`
(`p, p' ≥ 1`) let `E_B = regionCE B` (the mixed twirl of the block), `F_B = latIndepCE B` (independent twirls of the
forward and conjugate copies) and `P_B = localPairProj B` (the local pairing projection, `Q_B = 1 − P_B`). For every
state `σ`,

  `TV(E_B σ, F_B σ) ≤ tr(P_B σ) + ζ`,   `ζ = pairZeta (q^{|B|}) p p'`   (`tvLe_regionCE_latIndepCE`).

Proof: `τ = E_B σ` commutes with `Q_B` (`Q_B` is central in the fixed algebra of `E_B`), so
`τ = Q_B τ Q_B + P_B τ P_B`, and `F_B σ = F_B τ`. On the `Q_B` part `F_B σ_Q ⪰ (1 − ζ) σ_Q`
(`posSemidef_map_sub_of_sector`, Eisert (5.11)), which costs `ζ tr σ_Q ≤ ζ`; the `P_B` part costs its weight
`tr(P_B τ) = tr(P_B σ)`. The hypotheses come from `sectorDefectData_mixedCE` pulled back along the region relabelling
(`SectorDefectData.pull`, `regionMixedBridge`, `indepBridge_regionMixedEquiv`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The bundled Lemma 5.3 hypotheses for `regionCE B`, `latIndepCE B` and `Q_B`. -/
theorem sectorDefectData_regionCE [Nonempty α] (hq : 0 < q) (hp : 1 ≤ p) (hp' : 1 ≤ p') (B : Finset (Fin n))
    (hα : 0 < pairAlpha (q ^ B.card) p p') (hζ : pairZeta (q ^ B.card) p p' < 1) :
    SectorDefectData (regionCE (q := q) p p' α B) (latIndepCE p p' α B)
      (regionPairKerProj (regionMixedEquiv (q := q) B p p' α)) (pairZeta (q ^ B.card) p p')
      ((q ^ B.card : ℕ) ^ (2 * (p + p')) : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have h := (sectorDefectData_mixedCE (α := RegionSpec q B p p' α) (pow_pos hq _) hp hp' hα hζ).pull
    (regionMixedEquiv (q := q) B p p' α)
  have h1 : pullMap (regionMixedEquiv (q := q) B p p' α) (mixedCE (q ^ B.card) p p' (RegionSpec q B p p' α)) =
      regionCE p p' α B := (regionMixedBridge B p p' α).symm
  have h2 : pullMap (regionMixedEquiv (q := q) B p p' α) (indepCE (q ^ B.card) p p' (RegionSpec q B p p' α)) =
      latIndepCE p p' α B := indepBridge_regionMixedEquiv B p p' α
  rw [h1, h2] at h
  exact h

/-- **`E_B` against `F_B` in total variation**: `TV(E_B σ, F_B σ) ≤ tr(P_B σ) + ζ` for every state `σ`. -/
theorem tvLe_regionCE_latIndepCE (hq : 0 < q) (hp : 1 ≤ p) (hp' : 1 ≤ p') (B : Finset (Fin n))
    (hα : 0 < pairAlpha (q ^ B.card) p p') (hζ : pairZeta (q ^ B.card) p p' < 1)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    TvLe (regionCE p p' α B σ) (latIndepCE p p' α B σ)
      ((localPairProj B p p' α * σ).trace.re + pairZeta (q ^ B.card) p p') := by
  have : Nonempty α := nonempty_of_trace_re_eq_one hσ.2
  have hD := sectorDefectData_regionCE (α := α) hq hp hp' B hα hζ
  set E := regionCE (q := q) p p' α B with hEdef
  set F := latIndepCE (q := q) p p' α B with hFdef
  set Q := regionPairKerProj (regionMixedEquiv (q := q) B p p' α) with hQdef
  set ζ := pairZeta (q ^ B.card) p p' with hζdef
  have hPB : localPairProj B p p' α = 1 - Q := rfl
  rw [hPB]
  set P := 1 - Q with hPdef
  have hζ0 : 0 ≤ ζ := by rw [hζdef, pairZeta]; positivity
  have hQh : Qᴴ = Q := hD.proj_herm
  have hQQ : Q * Q = Q := hD.proj_idem
  have hPh : Pᴴ = P := by rw [hPdef, conjTranspose_sub, conjTranspose_one, hQh]
  have hPP : P * P = P := by
    rw [hPdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  have hPQ : P * Q = 0 := by rw [hPdef, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]
  have hEQ : E Q = Q := hD.left_proj
  have hEP : E P = P := by rw [hPdef, map_sub, hD.condExp_left.map_one, hEQ]
  set τ := E σ with hτ
  have hτE : E τ = τ := hD.condExp_left.idem σ
  have hτps : τ.PosSemidef := hD.condExp_left.posSemidef σ hσ.1
  have hcQ : Commute Q τ := hD.central τ hτE
  -- the block decomposition of `τ`
  have hτdec : τ = Q * τ * Q + P * τ * P := by
    have hQτ : Q * τ = τ * Q := hcQ.eq
    have h1 : P * τ * P = τ - Q * τ - τ * Q + Q * τ * Q := by
      rw [hPdef]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [h1, hQτ, Matrix.mul_assoc, hQQ]
    abel
  have hFσ : F σ = F τ := (hD.right_comp_left σ).symm
  -- the `Q` part
  set σQ := Q * τ * Q with hσQ
  have hσQps : σQ.PosSemidef := by
    have := hτps.conjTranspose_mul_mul_same Q; rwa [hQh] at this
  have hσQE : E σQ = σQ := by
    rw [hσQ, hD.condExp_left.map_mul_mul_of_fixed hEQ hEQ, hτE]
  have hσQQ : Q * σQ * Q = σQ := by
    rw [hσQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ, Matrix.mul_assoc, Matrix.mul_assoc, hQQ,
      ← Matrix.mul_assoc]
  have hlow := posSemidef_map_sub_of_sector hD.condExp_right hD.left_comp_right hQh hQQ hD.central hD.compress
    hD.right_proj hD.zeta_lt hσQps hσQE hσQQ
  have hdQ := diffLe_of_lower hζ0 hlow hσQps (hD.condExp_right.trace σQ)
  -- the `P` part
  set σP := P * τ * P with hσP
  have hσPps : σP.PosSemidef := by
    have := hτps.conjTranspose_mul_mul_same P; rwa [hPh] at this
  have hdP := diffLe_sub_of_posSemidef hσPps (hD.condExp_right.posSemidef σP hσPps)
  rw [hD.condExp_right.trace σP] at hdP
  -- weights
  have htrP : σP.trace.re = (P * σ).trace.re := by
    rw [hσP, Matrix.trace_mul_cycle, hPP, hτ, ← hD.condExp_left.trace_mul, hEP]
  have htrsum : σQ.trace.re + σP.trace.re = 1 := by
    have := congrArg (fun M => M.trace.re) hτdec
    simp only [trace_add, Complex.add_re] at this
    rw [← this, hτ, hD.condExp_left.trace]; exact hσ.2
  have htrQ0 : 0 ≤ σP.trace.re := (Complex.le_def.1 hσPps.trace_nonneg).1
  -- assemble
  have hsum := hdQ.neg.add hdP
  have e : -(F σQ - σQ) + (σP - F σP) = τ - F σ := by
    rw [hFσ]; conv_rhs => rw [hτdec]
    rw [map_add]; abel
  rw [e] at hsum
  rw [tvLe_iff_diffLe]
  refine hsum.mono ?_
  rw [← htrP]
  have : ζ * σQ.trace.re ≤ ζ := by nlinarith
  linarith

end StrongKDesign
