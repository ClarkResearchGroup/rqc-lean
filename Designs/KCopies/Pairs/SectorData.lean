import Designs.KCopies.Averages.TotalVariation
import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Pairs.LocalPairs

/-!
# The hypotheses of Eisert Lemma 5.3 for the twirls of a region

For a region `B` of a mixed sector `(p, p')` (`p, p' ≥ 1`) let `E_B = regionCE B` (the mixed twirl of the block),
`F_B = latIndepCE B` (independent twirls of the forward and conjugate copies) and `Q_B` the projector onto "no pair on
`B`". `sectorDefectData_regionCE` states that `E_B`, `F_B`, `Q_B` satisfy `SectorDefectData` with
`ζ = pairZeta (q^{|B|}) p p'` and index constant `q^{2 (p + p') |B|}`. It is `sectorDefectData_mixedCE` pulled back
along the region relabelling (`SectorDefectData.pull`, `regionMixedBridge`, `indepBridge_regionMixedEquiv`). It is used
in `Designs/KCopies/Step5OneUnitaryOrTwo/Detect.lean`. The comparison of `E_B` and `F_B` in total variation
(`tvLe_regionCE_latIndepCE`) is in `Misc/Designs/StrongKDesign/BlockMiddle/MixedIndep.lean`.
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
