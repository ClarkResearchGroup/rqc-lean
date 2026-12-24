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

end StrongKDesign
