import RqcLean.Entropy.Pinching.Binary
import Designs.KCopies.Averages.Circuit

/-!
# Pinching and the remaining coherence (Eisert Lemma 6.2)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) §6.2; roadmap milestone P10. Notation of
`Designs/KCopies/Averages/Circuit.lean`. Let `P` be an orthogonal projection on `PReg n q p p' × α` in the commutant of
the parallel representation (`R(U) P = P R(U)`; Eisert's paired-sector projection `P = 1 − Q` with the reference
attached), and `Z X = P X P + (1 − P) X (1 − P)` the global pinching (`Rqc.pinch`,
`RqcLean/Entropy/Pinching/Binary.lean`).

* `Z` commutes with every gate twirl and with every circuit channel (`pinch_gateCE`, `pinch_chanList`): the weights
  of the two sectors are unchanged by all gates.
* If `P` is moreover central in the fixed algebra of the global twirl `E` (Eisert (5.9): `P` is central in the
  global mixed commutant), then `E Z = E` (`haarCE_pinch`).
* **Lemma 6.2** (`Drel_pinch_le_binEntropy_of_block`): for a block conditional expectation `F` (any CE fixing `P`,
  for instance a block twirl) and the local pairing projection `R = P_B ≥ P` commuting with `Fρ`,
  `C(Fρ) = D(Fρ‖Z Fρ) ≤ h(q_B) ≤ h(τ)`, `q_B = Tr(Fρ (R − P)) = Tr(P_B Q Fρ)`, whenever `q_B ≤ τ ≤ 1/2`.
* **Eisert (6.13)** (`Drel_haarCE_le_block_add_binEntropy`):
  `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + h(τ) + D(Zρ‖E Zρ)`.

The facts about Eisert's specific projections (`P ≤ P_B`, `P_B` central in the fixed algebra of the block twirl,
`P` central in the global commutant, and the bound on `q_B` from the two-design prefix, Lemma 5.2) are hypotheses
here; they come from the mixed-commutant chain (P8/P9).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A matrix in the commutant of the parallel representation is fixed by every gate twirl. -/
theorem gateCE_of_inRepCommutant {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (e : Edge n) : gateCE p p' α e P = P :=
  Rqc.groupTwirl_of_inRepCommutant _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g))

/-- A matrix in the commutant of the parallel representation is fixed by the global twirl. -/
theorem haarCE_of_inRepCommutant {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) : haarCE p p' α P = P :=
  Rqc.groupTwirl_of_inRepCommutant _ hP

/-- The global pinching commutes with every gate twirl. -/
theorem pinch_gateCE {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (e : Edge n) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.pinch P (gateCE p p' α e X) = gateCE p p' α e (Rqc.pinch P X) :=
  Rqc.pinch_map_of_fixed (isCondExp_gateCE p p' α e) (gateCE_of_inRepCommutant hP e) X

/-- The global pinching commutes with every circuit channel. -/
theorem pinch_chanList {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (l : List (Edge n)) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.pinch P (chanList p p' α l X) = chanList p p' α l (Rqc.pinch P X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, pinch_gateCE hP]

/-- `E Z = E` when `P` is in the commutant and central in the fixed algebra of the global twirl. -/
theorem haarCE_pinch {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hPP : P * P = P)
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (hcent : ∀ Y, P * haarCE p p' α Y = haarCE p p' α Y * P)
    (X : Matrix (PReg n q p p' × α) _ ℂ) : haarCE p p' α (Rqc.pinch P X) = haarCE p p' α X :=
  Rqc.map_pinch_of_central (isCondExp_haarCE p p' α) hPP (haarCE_of_inRepCommutant hP) hcent X

/-- **Eisert Lemma 6.2** (pinching cost after one block twirl). Let `F` be a conditional expectation fixing the
global projection `P` (a block twirl), `R ≥ P` (`P R = P`) the local pairing projection, commuting with `Fρ`, and
`ρ ≻ 0` a state. If `q_B = Tr(Fρ (R − P)) ≤ τ ≤ 1/2`, then `C(Fρ) = D(Fρ‖Z Fρ) ≤ h(τ)`. -/
theorem Drel_pinch_le_binEntropy_of_block {F : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hF : Rqc.IsCondExp F)
    {P R : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (hRh : Rᴴ = R)
    (hRR : R * R = R) (hPR : P * R = P) {ρ : Matrix (PReg n q p p' × α) _ ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) (hFR : F ρ * R = R * F ρ) {τ : ℝ} (hqτ : (F ρ * (R - P)).trace.re ≤ τ)
    (hτ : τ ≤ 1 / 2) : Rqc.Drel (F ρ) (Rqc.pinch P (F ρ)) ≤ Real.binEntropy τ :=
  Rqc.Drel_pinch_le_binEntropy_of_le_of_le (hF.posDef hρ) (by rw [hF.trace]; exact htr) hPh hPP hRh hRR hPR hFR
    hqτ hτ

/-- **Eisert (6.13)**: the distance to the global twirl is at most the block term, plus the pinching cost `h(τ)`,
plus the distance of the pinched state: `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + h(τ) + D(Zρ‖E Zρ)`, under the hypotheses of
`Drel_pinch_le_binEntropy_of_block`, `P` in the commutant of the parallel representation and central in the fixed
algebra of `E`. -/
theorem Drel_haarCE_le_block_add_binEntropy {F : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hF : Rqc.IsCondExp F)
    {P R : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (hRh : Rᴴ = R)
    (hRR : R * R = R) (hPR : P * R = P) (hFP : F P = P) (hP : Rqc.InRepCommutant (parRepA p p' α) P)
    (hcent : ∀ Y, P * haarCE p p' α Y = haarCE p p' α Y * P) {ρ : Matrix (PReg n q p p' × α) _ ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (hFR : F ρ * R = R * F ρ) {τ : ℝ}
    (hqτ : (F ρ * (R - P)).trace.re ≤ τ) (hτ : τ ≤ 1 / 2) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      Rqc.Drel ρ (F ρ) + Real.binEntropy τ + Rqc.Drel (Rqc.pinch P ρ) (haarCE p p' α (Rqc.pinch P ρ)) :=
  Rqc.Drel_le_add_binEntropy_of_pinch (isCondExp_haarCE p p' α) hF hPh hPP hRh hRR hPR hFP
    (haarCE_of_inRepCommutant hP) hcent hρ htr hFR hqτ hτ

end StrongKDesign
