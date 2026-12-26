import RqcLean.Entropy.Pinching.Binary
import Designs.KCopies.Averages.Circuit

/-!
# Pinching and the global twirl

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) §6.2; roadmap milestone P10. Notation of
`Designs/KCopies/Averages/Circuit.lean`. Let `P` be an orthogonal projection on `PReg n q p p' × α` in the commutant of
the parallel representation (`R(U) P = P R(U)`; Eisert's paired-sector projection `P = 1 − Q` with the reference
attached), and `Z X = P X P + (1 − P) X (1 − P)` the global pinching (`Rqc.pinch`,
`RqcLean/Entropy/Pinching/Binary.lean`).

## Main results

* `haarCE_of_inRepCommutant`: the global twirl `E` fixes `P`;
* `haarCE_pinch`: if `P` is moreover central in the fixed algebra of `E` (Eisert (5.9)), then `E Z = E`.

Eisert's Lemma 6.2 and (6.13) are in `Misc/Designs/StrongKDesign/PairLevels/SectorLemmas.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A matrix in the commutant of the parallel representation is fixed by the global twirl. -/
theorem haarCE_of_inRepCommutant {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) : haarCE p p' α P = P :=
  Rqc.groupTwirl_of_inRepCommutant _ hP

/-- `E Z = E` when `P` is in the commutant and central in the fixed algebra of the global twirl. -/
theorem haarCE_pinch {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hPP : P * P = P)
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (hcent : ∀ Y, P * haarCE p p' α Y = haarCE p p' α Y * P)
    (X : Matrix (PReg n q p p' × α) _ ℂ) : haarCE p p' α (Rqc.pinch P X) = haarCE p p' α X :=
  Rqc.map_pinch_of_central (isCondExp_haarCE p p' α) hPP (haarCE_of_inRepCommutant hP) hcent X

end StrongKDesign
