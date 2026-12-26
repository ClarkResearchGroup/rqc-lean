import RqcLean.Entropy.Pinching.BlockSum
import Designs.KCopies.Pairs.PairInsertion
import Designs.KCopies.Pairs.Pinching

/-!
# Sector bounds and the paired-sector projection

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P11; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
§6. Notation of `Designs/KCopies/Averages/Circuit.lean`; `E = haarCE` is the global twirl and `Φ = chanList l` the
channel of a gate list `l`.

For a mixed sector `(p, p') = (r + 1, r' + 1)` let `P = pairProj r r' α` be the range projection of Eisert's
`A = Σ_{ij} V_{ij}` (the paired sector `ran P`, `PairInsertion.lean`) and `Q = 1 − P`.

The main line puts a sector together from its harmonic parts (`Designs/KCopies/Step8PairsBack/Reassembly.lean`). The
inputs are proved elsewhere: `PairCentral` in `GlobalPairsCentral.lean`, `QSecLe` in
`Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean` and
`Designs/KCopies/Step7CloseRecursion/Decay.lean`. The induction on `min(p, p')` of Eisert's proof of Theorem 2.2 is in
`Misc/Designs/StrongKDesign/PairLevels/Levels.lean`, and for brickwork in
`Misc/Designs/StrongKDesign/Middle/SectorInduction.lean`.

## Main definitions

* `SecLe`: entropy bound with a raw target (`EntropyLe … θ` is `SecLe … (2θ²)`, `secLe_two_sq_iff`);
* `pairProj`: the projection `P`; `PairCentral`: `P` is central in the fixed algebra of the global twirl (Eisert (5.9));
* `QSecLe`: the entropy bound for `Q`-supported inputs.

## Main results

* `SecLe.append`, `QSecLe.append`: both bounds persist when gates are appended;
* `conjTranspose_pairProj`, `pairProj_mul_self`, `inRepCommutant_pairProj`: `P` is an orthogonal projection and commutes
  with the representation.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Definitions -/

section Defs

variable {n q : ℕ}

/-- Entropy bound of the sector `(p, p')` for the edge list `l` with a raw target `t`: for every finite reference
`α` and every positive definite state `ρ`, `D(Φρ‖E Φρ) ≤ t`, `Φ = chanList l`. `EntropyLe n q p p' l θ` is
`SecLe n q p p' l (2θ²)`. -/
def SecLe (n q p p' : ℕ) (l : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q p p' × α) → ρ.PosDef →
      Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ t

theorem secLe_two_sq_iff {p p' : ℕ} {l : List (Edge n)} {θ : ℝ} :
    SecLe n q p p' l (2 * θ ^ 2) ↔ EntropyLe n q p p' l θ := Iff.rfl

theorem SecLe.mono {p p' : ℕ} {l : List (Edge n)} {t t' : ℝ} (h : SecLe n q p p' l t) (ht : t ≤ t') :
    SecLe n q p p' l t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

theorem SecLe.entropyLe {p p' : ℕ} {l : List (Edge n)} {t : ℝ} (h : SecLe n q p p' l t) (ht : 0 ≤ t) :
    EntropyLe n q p p' l (Real.sqrt (t / 2)) := by
  have e : 2 * Real.sqrt (t / 2) ^ 2 = t := by rw [Real.sq_sqrt (by linarith)]; ring
  intro α _ _ ρ hρ hpd
  rw [e]
  exact h α ρ hρ hpd

/-- Eisert's paired-sector projection `P` of the sector `(r + 1, r' + 1)` with reference `α`: the range projection
of `A = Σ_{ij} V_{ij}` (`eprIso`, Eisert (6.4)). -/
def pairProj (r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  Rqc.rangeProj (eprIso (n := n) (q := q) r r' α)

/-- **Eisert (5.9), global form.** The paired-sector projection is central in the fixed algebra of the global twirl:
`P · E Y = E Y · P` for every `Y`. Proved for all `n q r r'` as `pairCentral`
(`GlobalPairsCentral.lean`). -/
def PairCentral (n q r r' : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    pairProj (n := n) (q := q) r r' α * haarCE (r + 1) (r' + 1) α Y =
      haarCE (r + 1) (r' + 1) α Y * pairProj (n := n) (q := q) r r' α

/-- **Hypothesis form of Eisert Prop 5.4** (the sector without a global pair). For every finite reference `α` and
every state `ρ` of the sector `(r + 1, r' + 1)` supported on `Q = 1 − P` (`Q ρ = ρ`), `D(Φρ‖E Φρ) ≤ t`,
`Φ = chanList l`. -/
def QSecLe (n q r r' : ℕ) (l : List (Edge n)) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      Rqc.Drel (chanList (r + 1) (r' + 1) α l ρ) (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α l ρ)) ≤ t

theorem QSecLe.mono {r r' : ℕ} {l : List (Edge n)} {t t' : ℝ} (h : QSecLe n q r r' l t) (ht : t ≤ t') :
    QSecLe n q r r' l t' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans ht

end Defs

/-! ## Facts about the paired-sector projection -/

section PairProj

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

theorem conjTranspose_pairProj : (pairProj (n := n) (q := q) r r' α)ᴴ = pairProj r r' α :=
  Rqc.conjTranspose_rangeProj _

theorem pairProj_mul_self : pairProj (n := n) (q := q) r r' α * pairProj r r' α = pairProj r r' α :=
  Rqc.rangeProj_mul_rangeProj _

theorem inRepCommutant_pairProj :
    Rqc.InRepCommutant (parRepA (r + 1) (r' + 1) α) (pairProj (n := n) (q := q) r r' α) :=
  inRepCommutant_rangeProj (isSectorIntertwiner_eprIso r r' α)

end PairProj

/-! ## Appending gates -/

section SecAppend

variable {n : ℕ}

theorem SecLe.append {q p p' : ℕ} {l : List (Edge n)} {t : ℝ} (h : SecLe n q p p' l t) (l' : List (Edge n)) :
    SecLe n q p p' (l ++ l') t := fun α _ _ ρ hρ hpd => by
  rw [chanList_append]
  refine (Drel_haarCE_chanList_le p p' α l' (posSemidef_chanList p p' α l hρ.1) ?_).trans (h α ρ hρ hpd)
  rw [trace_chanList]
  exact hρ.2

theorem QSecLe.append {q r r' : ℕ} {l : List (Edge n)} {t : ℝ} (h : QSecLe n q r r' l t) (l' : List (Edge n)) :
    QSecLe n q r r' (l ++ l') t := fun α _ _ ρ hρ hQ => by
  rw [chanList_append]
  refine (Drel_haarCE_chanList_le (r + 1) (r' + 1) α l' (posSemidef_chanList _ _ α l hρ.1) ?_).trans
    (h α ρ hρ hQ)
  rw [trace_chanList]
  exact hρ.2

end SecAppend

end StrongKDesign

end
