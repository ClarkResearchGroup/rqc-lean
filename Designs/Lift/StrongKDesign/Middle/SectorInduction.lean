import RqcLean.Entropy.BlockSum
import StrongKDesign.Brickwork.Middle.Cor45
import StrongKDesign.Middle.Iso
import StrongKDesign.Middle.Pinch

/-!
# The induction on `min(p, p')` (Eisert §6) and `MiddleBrickwork` with explicit constants

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestones P11 and P12; EIS (`Notes/strong_designs_lattice_rewrite.pdf`)
§6, proof of Theorem 2.2. Notation of `StrongKDesign/Middle/LawCE.lean`; `n = L^D`, `E = haarCE` (global twirl),
`ρ_s` the state after a prefix `l` and `s` brickwork sweeps. Throughout, `Δ` bounds the path gap for paths of ALL
lengths (`PathGapGe q k Δ`), not just long ones.

## The induction

For a mixed sector `(p, p') = (r + 1, r' + 1)` let `P = pairProj r r' α` be the range projection of Eisert's
`A = Σ_{ij} V_{ij}` (the paired sector `ran P`, `StrongKDesign/Middle/Iso.lean`), `Q = 1 − P`, and `Z` the pinching
`X ↦ P X P + Q X Q`. Let `F` be the region twirl of the first `2ℓ` snake positions (`ℓ = midEll`). Then
* **Step 1** (`Drel_pinch_chanList_le`, Eisert (6.9)): if the lower sector `(r, r')` is within `t` after the circuit
  (`SecLe`, transported to `ran P` by Lemma 6.1, `Drel_chanList_le_of_paired`) and the `Q` sector is within `t`
  (`QSecLe`, Prop 5.4), then `D(Zρ_s‖E Zρ_s) ≤ t` for every input. The pinched state is a mixture of a `P`- and a
  `Q`-supported state with the weights of the input, and `D` of a block sum is the weighted sum
  (`Rqc.IsCondExp.Drel_add_of_proj`, `Rqc.IsCondExp.Drel_smul`, `RqcLean/Entropy/BlockSum.lean`).
* **Steps 2–3** (`secLe_step`, Eisert (6.13)–(6.15)): `D(ρ‖Eρ) ≤ D(ρ‖Fρ) + D(Fρ‖Z Fρ) + D(Zρ‖E Zρ)`
  (`Rqc.Drel_le_add_pinch`), Lemma 4.3 on the single block (`D(ρ‖Fρ) ≤ midKblk Σ_e D(ρ‖E_e ρ)`) and Lemma 4.2 on the
  sweep give `x_{s+1} ≤ midA0 (x_s − x_{s+1}) + t/2` once the coherence `D(Fρ_s‖Z Fρ_s) ≤ t/4` (`CohLe`, Lemma 6.2)
  and the two diagonal sectors are within `t/4`; `midNq` further sweeps give `x ≤ t`.
* **Induction** (`secLe_level`): level `m = min(p, p')` reaches `4^m · midTmin` after `midNord + m · midNq` sweeps.
  Level 0 is the ordinary sector (Cor 4.5, `Drel_brickState_le_large_nord`). Since `m ≤ k/2 = midJ k`, every sector
  is within `4^{midJ k} midTmin = 2θ²` after `Nmid = midNord + midJ k · midNq` sweeps (`entropyLe_mixed`).

## The inputs of Eisert §5–6

The facts about Eisert's specific projections and the two-design prefix are collected in `MixedInputs`; this file
uses them as a hypothesis, and `mixedInputs_of_pathGap` (`StrongKDesign/Middle/MixedDischarge.lean`) proves
`MixedInputs L D q k Δ (etaMid L D q k)` from `0 < Δ` and `PathGapGe q k Δ`:
* `PairCentral` — `P` is central in the fixed algebra of the global twirl (Eisert (5.9), global form;
  `pairCentral`, `StrongKDesign/Middle/PairCentral.lean`);
* `QSecLe` — Prop 5.4 for `Q`-supported inputs. `StrongKDesign/Middle/QSector.lean` reduces it, for positive
  definite inputs, to `IndepGlue`, `RegionMixedBridge` and a trajectory bound on the pairing weights; these are
  discharged in `RegionBridge.lean`, `IndepGlue.lean`, `RegionIndep.lean` and (Lemma 5.2) `Lemma52Bridge.lean`, and
  the density step from positive definite to `Q`-supported inputs is `qsecLe_of_mErrLe` (`MixedDischarge.lean`);
* `CohLe` — Lemma 6.2 after the block twirl `F`; `cohLe_of_localProj` derives it from the local pairing projection
  `R = P_B` (`P ≤ R`, `R` central for `F`) and the weight bound `q_B ≤ τ` of Lemma 5.2
  (`mixedInputs_coherence_etaMid`, `StrongKDesign/Middle/Lemma52Bridge.lean`).
These three are required only after the prefix `W` (with `m(ν_W) ≤ η θ`) and at least `midNord` sweeps.

## Main results

* `SecLe` (entropy bound with a raw target; `EntropyLe … θ` is `SecLe … (2θ²)`), `pairProj`, `QSecLe`, `CohLe`,
  `PairCentral`, `MixedInputs`;
* `Drel_pinch_chanList_le` (Step 1), `secLe_step` (Steps 2–3), `cohLe_of_localProj` (Lemma 6.2 instance);
* `Drel_brickState_le_large_nord`: Cor 4.5 in the ordinary sectors after `midNord` sweeps;
* **`secLe_level`**, **`entropyLe_mixed`**: the induction;
* **`middleBrickwork_of_inputs`**, **`middleBrickwork_explicit`**: `MiddleBrickwork L D q k (Nmid L D q k Δ) η`
  (resp. `η = etaMid L D q k`) from `0 < Δ`, `PathGapGe q k Δ` and `MixedInputs`.

The sweep constant `midPsweep` inside `midA0`, `midA` and `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from
Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`).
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
(`StrongKDesign/Middle/PairCentral.lean`). -/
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

section DefsGrid

variable {L D q : ℕ}

/-- **Hypothesis form of Eisert Lemma 6.2 after the block twirl.** For the region twirl `F` of the snake positions
`[0, b)`, every finite reference `α` and every positive definite state `ρ`, the coherence of `F Φρ` between the
paired sector and its complement is at most `t`: `D(F Φρ‖Z F Φρ) ≤ t`, `Z` the pinching by `P = pairProj`. -/
def CohLe (L D q r r' b : ℕ) (l : List (Edge (L ^ D))) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ))
        (Rqc.pinch (pairProj r r' α)
          (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ))) ≤ t

theorem CohLe.mono {r r' b : ℕ} {l : List (Edge (L ^ D))} {t t' : ℝ} (h : CohLe L D q r r' b l t)
    (ht : t ≤ t') : CohLe L D q r r' b l t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

end DefsGrid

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

/-- Every region twirl fixes the paired-sector projection. -/
theorem regionCE_pairProj (B : Finset (Fin n)) :
    regionCE (q := q) (r + 1) (r' + 1) α B (pairProj r r' α) = pairProj r r' α :=
  Rqc.groupTwirl_of_inRepCommutant _ (π := (parRepA (r + 1) (r' + 1) α).comp (regionRep B))
    (fun u => inRepCommutant_pairProj α (regionRep B u))

end PairProj

/-! ## Step 1: the pinched state (Eisert (6.9)) -/

section Step1

variable {n q : ℕ}

/-- A positive semidefinite `X` of weight `w = re tr X`: if every normalization `c X` (`c > 0`, trace one) satisfies
`D(Φ(cX)‖E Φ(cX)) ≤ t`, then `D(ΦX‖E ΦX) ≤ w t`. -/
theorem Drel_chanList_le_weight {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (l : List (Edge n)) {t : ℝ}
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef)
    (h : ∀ c : ℝ, 0 < c → (c • X).trace.re = 1 →
      Rqc.Drel (chanList p p' α l (c • X)) (haarCE p p' α (chanList p p' α l (c • X))) ≤ t) :
    Rqc.Drel (chanList p p' α l X) (haarCE p p' α (chanList p p' α l X)) ≤ X.trace.re * t := by
  have hnn : 0 ≤ X.trace.re := (Complex.le_def.mp hX.trace_nonneg).1
  rcases hnn.eq_or_lt with h0 | hpos
  · have him : X.trace.im = 0 := ((Complex.le_def.mp hX.trace_nonneg).2).symm
    have hX0 : X = 0 := hX.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hX0
    simp [Rqc.Drel]
  · set w := X.trace.re with hw
    have hc : ((w⁻¹ : ℝ) • X).trace.re = 1 := by
      rw [trace_smul, Complex.smul_re, smul_eq_mul, ← hw, inv_mul_cancel₀ hpos.ne']
    have hΦX : chanList p p' α l X = w • chanList p p' α l ((w⁻¹ : ℝ) • X) := by
      rw [← LinearMap.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hherm : (chanList p p' α l ((w⁻¹ : ℝ) • X)).IsHermitian :=
      (posSemidef_chanList p p' α l (hX.smul (inv_nonneg.2 hpos.le))).isHermitian
    rw [hΦX, (isCondExp_haarCE p p' α).Drel_smul hherm hpos]
    exact mul_le_mul_of_nonneg_left (h _ (inv_pos.2 hpos) hc) hpos.le

/-- **Step 1 of Eisert's proof of Theorem 2.2 (eq. (6.9)).** If the lower sector `(r, r')` satisfies
`SecLe … l t` and the `Q`-supported states of the sector `(r + 1, r' + 1)` satisfy `QSecLe … l t`, then for every state
`ρ` of the sector `(r + 1, r' + 1)` (any reference, cross terms between `P` and `Q` allowed), the pinched output
satisfies `D(Z Φρ‖E Z Φρ) ≤ t`. The `P` part uses Lemma 6.1 (`Drel_chanList_le_of_paired`). -/
theorem Drel_pinch_chanList_le {r r' : ℕ} (l : List (Edge n)) {t : ℝ} (ht : 0 ≤ t)
    (hlow : SecLe n q r r' l t) (hQ : QSecLe n q r r' l t) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    Rqc.Drel (Rqc.pinch (pairProj r r' α) (chanList (r + 1) (r' + 1) α l ρ))
      (haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) (chanList (r + 1) (r' + 1) α l ρ))) ≤ t := by
  have hA := isSectorIntertwiner_eprIso (n := n) (q := q) r r' α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hEP : haarCE (r + 1) (r' + 1) α (pairProj r r' α) = pairProj (n := n) (q := q) r r' α :=
    haarCE_of_inRepCommutant hPc
  have hPl : ∀ X, pairProj r r' α * chanList (r + 1) (r' + 1) α l X =
      chanList (r + 1) (r' + 1) α l (pairProj r r' α * X) := fun X => rangeProj_mul_chanList hA l X
  have hPr : ∀ X, chanList (r + 1) (r' + 1) α l X * pairProj r r' α =
      chanList (r + 1) (r' + 1) α l (X * pairProj r r' α) := fun X => chanList_mul_rangeProj hA l X
  have hlow' := hlow.entropyLe ht
  have e2 : 2 * Real.sqrt (t / 2) ^ 2 = t := by rw [Real.sq_sqrt (by linarith)]; ring
  generalize hPdef : pairProj (n := n) (q := q) r r' α = P at hPh hPP hPc hEP hPl hPr ⊢
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hX0ps : (P * ρ * P).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same P
    rwa [hPh] at this
  have hY0ps : ((1 - P) * ρ * (1 - P)).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same (1 - P)
    rwa [hQh] at this
  -- the pinched output is `Φ(PρP) + Φ(QρQ)`, a block sum
  have hpin : Rqc.pinch P (chanList (r + 1) (r' + 1) α l ρ) =
      chanList (r + 1) (r' + 1) α l (P * ρ * P) + chanList (r + 1) (r' + 1) α l ((1 - P) * ρ * (1 - P)) := by
    rw [pinch_chanList hPc l ρ, Rqc.pinch_apply, map_add]
  have hXP1 : P * chanList (r + 1) (r' + 1) α l (P * ρ * P) = chanList (r + 1) (r' + 1) α l (P * ρ * P) := by
    rw [hPl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have hXP2 : chanList (r + 1) (r' + 1) α l (P * ρ * P) * P = chanList (r + 1) (r' + 1) α l (P * ρ * P) := by
    rw [hPr, Matrix.mul_assoc (P * ρ) P P, hPP]
  have hYP1 : P * chanList (r + 1) (r' + 1) α l ((1 - P) * ρ * (1 - P)) = 0 := by
    rw [hPl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul, map_zero]
  have hYP2 : chanList (r + 1) (r' + 1) α l ((1 - P) * ρ * (1 - P)) * P = 0 := by
    rw [hPr, Matrix.mul_assoc ((1 - P) * ρ) (1 - P) P, hQP, Matrix.mul_zero, map_zero]
  rw [hpin, hE.Drel_add_of_proj hPP hEP (posSemidef_chanList _ _ α l hX0ps).isHermitian
    (posSemidef_chanList _ _ α l hY0ps).isHermitian hXP1 hXP2 hYP1 hYP2]
  -- weights
  have htrP : (P * ρ * P).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hPP]
  have htrQ : ((1 - P) * ρ * (1 - P)).trace = ρ.trace - (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hQQ, Matrix.sub_mul, Matrix.one_mul, trace_sub]
  have hwsum : (P * ρ * P).trace.re + ((1 - P) * ρ * (1 - P)).trace.re = 1 := by
    rw [htrP, htrQ, Complex.sub_re, hρ.2]
    ring
  -- the `P` block: Lemma 6.1 applied to the normalized block
  have hb1 := Drel_chanList_le_weight l hX0ps (t := t) fun c hc htr1 => by
    have hσ : c • (P * ρ * P) ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := ⟨hX0ps.smul hc.le, htr1⟩
    have hsupp : Rqc.rangeProj (eprIso r r' α) * (c • (P * ρ * P)) = c • (P * ρ * P) := by
      show pairProj r r' α * _ = _
      rw [hPdef, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    have := Drel_chanList_le_of_paired l hlow' α hσ hsupp
    rwa [e2] at this
  -- the `Q` block: Prop 5.4 applied to the normalized block
  have hb2 := Drel_chanList_le_weight l hY0ps (t := t) fun c hc htr1 => by
    have hσ : c • ((1 - P) * ρ * (1 - P)) ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
      ⟨hY0ps.smul hc.le, htr1⟩
    have hsupp : (1 - pairProj r r' α) * (c • ((1 - P) * ρ * (1 - P))) = c • ((1 - P) * ρ * (1 - P)) := by
      rw [hPdef, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
    exact hQ α _ hσ hsupp
  calc _ ≤ (P * ρ * P).trace.re * t + ((1 - P) * ρ * (1 - P)).trace.re * t := add_le_add hb1 hb2
    _ = t := by rw [← add_mul, hwsum, one_mul]

end Step1

/-! ## Lemma 6.2 from the local pairing projection -/

section Coherence

variable {L D q : ℕ}

/-- **`CohLe` from Eisert Lemma 6.2.** Suppose that for every reference `α` there is an orthogonal projection `R`
(the local pairing projection `P_B` of the block) with `P R = P` (Eisert (6.8)) that commutes with every output of
the block twirl `F` (`P_B` is central in the fixed algebra of `F`), and that the weight `q_B = re tr(F Φρ (R − P))`
is at most `τ ≤ 1/2` for every positive definite input state (Eisert (6.10), from Lemma 5.2). If `h(τ) ≤ t`, then
`CohLe L D q r r' b l t`. -/
theorem cohLe_of_localProj {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ : τ ≤ 1 / 2)
    (hτt : Real.binEntropy τ ≤ t)
    (R : ∀ (α : Type) [Fintype α] [DecidableEq α],
      Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ)
    (hRh : ∀ (α : Type) [Fintype α] [DecidableEq α], (R α)ᴴ = R α)
    (hRR : ∀ (α : Type) [Fintype α] [DecidableEq α], R α * R α = R α)
    (hPR : ∀ (α : Type) [Fintype α] [DecidableEq α], pairProj r r' α * R α = pairProj r r' α)
    (hFR : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (X : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
      regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) X * R α = R α * regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) X)
    (hw : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg (L ^ D) q (r + 1) (r' + 1) × α) (PReg (L ^ D) q (r + 1) (r' + 1) × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg (L ^ D) q (r + 1) (r' + 1) × α) → ρ.PosDef →
        (regionCE (r + 1) (r' + 1) α (pathSites L D 0 b) (chanList (r + 1) (r' + 1) α l ρ) *
          (R α - pairProj r r' α)).trace.re ≤ τ) :
    CohLe L D q r r' b l t := by
  intro α _ _ ρ hρ hpd
  have h := Drel_pinch_le_binEntropy_of_block (isCondExp_regionCE (r + 1) (r' + 1) α (pathSites L D 0 b))
    (conjTranspose_pairProj α) (pairProj_mul_self α) (hRh α) (hRR α) (hPR α) (posDef_chanList _ _ α l hpd)
    (by rw [trace_chanList]; exact hρ.2) (hFR α _) (hw α ρ hρ hpd) hτ
  exact h.trans hτt

end Coherence

/-! ## Cor 4.5 in the ordinary sectors after `midNord` sweeps -/

section Ordinary

variable {L D q k : ℕ} {Δ θ : ℝ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Eisert Cor 4.5, ordinary sector, large system, after `midNord` sweeps.** As `Drel_brickState_le_large`, with
`N ≥ midNord` in place of `N ≥ Nmid`. `Δ` bounds the path gap for paths of ALL lengths. The sweep constant
`midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem Drel_brickState_le_large_nord (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) {N : ℕ}
    (hN : midNord L D q k Δ θ ≤ N)
    {ρ : Matrix (PReg (L ^ D) q p p' × α) (PReg (L ^ D) q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (brickState p p' α σ ρ N) (haarCE p p' α (brickState p p' α σ ρ N)) ≤ midTmin k θ := by
  set x : ℕ → ℝ := fun s => Rqc.Drel (brickState p p' α σ ρ s) (haarCE p p' α (brickState p p' α σ ρ s))
  set τ : ℕ → ℝ := fun s => edgeSum p p' α (brickState p p' α σ ρ (s + 1))
  have hpd := posDef_brickState p p' α σ hρ
  have htrs : ∀ s, (brickState p p' α σ ρ s).trace.re = 1 := fun s => by rw [trace_brickState]; exact htr
  have hsweep : ∀ s < N, τ s ≤ midPsweep D q k * (x s - x (s + 1)) := fun s _ =>
    edgeSum_le_midPsweep_mul p p' α hL (by omega) hpk hσ hρ htr s
  have hmono : ∀ s < N, x (s + 1) ≤ x s := by
    intro s hs
    have h1 := hsweep s hs
    have h2 : 0 ≤ τ s := edgeSum_nonneg p p' α (hpd (s + 1)) (htrs (s + 1))
    have hP := midPsweep_pos (k := k) (by omega : 1 ≤ q) hD
    by_contra hc
    have : midPsweep D q k * (x s - x (s + 1)) < 0 := mul_neg_of_pos_of_neg hP (by linarith)
    linarith
  have hglue : ∀ s < N, x (s + 1) ≤ 2 * midKblk L D q k Δ θ * τ s + midTmin k θ / 16 := fun s _ =>
    Drel_haarCE_le_edgeSum_large p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk (hpd (s + 1)) (htrs (s + 1))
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
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have ht := midTmin_pos (k := k) hθ
  have hN' : (1 + midA L D q k Δ θ) * midLam L D q k θ ≤ N := le_trans le_midNord (by exact_mod_cast hN)
  have hstep : ∀ s < N, x (s + 1) ≤ midA L D q k Δ θ * (x s - x (s + 1)) + midTmin k θ / 16 := fun s hs =>
    midStep_large hK0 le_rfl midPsweep_nonneg le_rfl (hmono s hs) (hglue s hs) (hsweep s hs)
  have hA0 : 0 ≤ midA L D q k Δ θ := le_trans (midA0_nonneg hq hΔ) (midA0_le_midA hq hΔ)
  have := midRec_le_half hq hk hL hD hθ hθ2 hA0 le_rfl (by linarith) hx0 hxI hN' hstep
  linarith

/-- The ordinary-sector bound in `SecLe` form, after any prefix `l` and `s ≥ midNord` sweeps. -/
theorem secLe_ordinary (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D)
    {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (l : List (Edge (L ^ D))) {s : ℕ} (hN : midNord L D q k Δ θ ≤ s) :
    SecLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ) := by
  intro α _ _ ρ hρ hpd
  rw [chanList_append]
  exact Drel_brickState_le_large_nord p p' α hq hk hL hD hθ hθ2 hΔ hgap hn hs hpk hσ hN
    (posDef_chanList p p' α l hpd) (by rw [trace_chanList]; exact hρ.2)

end Ordinary

/-! ## Steps 2–3: one level of the induction -/

section Step

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- **One level of Eisert's induction (Steps 2–3 of the proof of Theorem 2.2, eqs. (6.12)–(6.15)).** Let
`p = r + 1`, `p' = r' + 1`, `p + p' ≤ k`, on a large system (`2ℓ ≤ n`, `ℓ = midEll`), with `PathGapGe q k Δ`, `Δ > 0`
(paths of ALL lengths), `PairCentral`, and a target `t ≥ midTmin`. Suppose that from `N₁` sweeps on (after the prefix
`l`) the lower sector `(r, r')` and the `Q` sector are within `t/4` and the coherence after the block twirl of the
first `2ℓ` snake positions is at most `t/4`. Then after `N ≥ N₁ + midNq` sweeps the sector `(p, p')` is within `t`.
The rate is `midA0 = midKblk · midPsweep`; `midPsweep` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma
4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem secLe_step (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {r r' : ℕ} (hpk : r + r' + 2 ≤ k)
    {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D))) {t : ℝ} (ht : midTmin k θ ≤ t)
    (hcent : PairCentral (L ^ D) q r r') {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (t / 4))
    {N : ℕ} (hN : N₁ + midNq L D q k Δ θ ≤ N) :
    SecLe (L ^ D) q (r + 1) (r' + 1) (l ++ brickwork L D (2 * D * N) σ) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
  have hpk' : r + 1 + (r' + 1) ≤ k := by omega
  set ℓ := midEll L D q k θ with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_midEll hq hk hL hD hθ hθ2
  set ρ := chanList (r + 1) (r' + 1) α l ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_chanList _ _ α l hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_chanList]; exact hρ0.2
  have hst : ∀ s, chanList (r + 1) (r' + 1) α (l ++ brickwork L D (2 * D * s) σ) ρ0 =
      brickState (r + 1) (r' + 1) α σ ρ s := fun s => by rw [chanList_append]; rfl
  have hpd := posDef_brickState (r + 1) (r' + 1) α σ hρpd
  have htrs : ∀ s, (brickState (r + 1) (r' + 1) α σ ρ s).trace.re = 1 := fun s => by
    rw [trace_brickState]; exact hρtr
  -- the maps
  set F := regionCE (q := q) (r + 1) (r' + 1) α (pathSites L D 0 (2 * ℓ)) with hFdef
  have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) α _
  have hE := isCondExp_haarCE (n := L ^ D) (q := q) (r + 1) (r' + 1) α
  have hPh := conjTranspose_pairProj (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := L ^ D) (q := q) (r := r) (r' := r') α
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hFP : F (pairProj r r' α) = pairProj r r' α := regionCE_pairProj α _
  have hFZ : ∀ X, Rqc.pinch (pairProj r r' α) (F X) = F (Rqc.pinch (pairProj r r' α) X) := fun X =>
    Rqc.pinch_map_of_fixed hF hFP X
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) X) = haarCE (r + 1) (r' + 1) α X :=
    fun X => haarCE_pinch hPP hPc (hcent α) X
  -- the per-sweep inequality
  set x : ℕ → ℝ := fun j => Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))
    (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))) with hxdef
  have hK0 : 0 ≤ midKblk L D q k Δ θ := le_trans (by norm_num) (midKblk_ge_four hq hΔ)
  have hstep : ∀ j < N - N₁, x (j + 1) ≤ midA0 L D q k Δ θ * (x j - x (j + 1)) + t / 2 := by
    intro j _
    set s := N₁ + j + 1 with hs
    have hsx : x (j + 1) = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ s)
        (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ s)) := rfl
    have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ (hpd s) (htrs s)
    -- Lemma 4.3 on the block of the first `2ℓ` snake positions
    have hblock : Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ s) (F (brickState (r + 1) (r' + 1) α σ ρ s)) ≤
        midKblk L D q k Δ θ * edgeSum (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ s) := by
      rw [hFdef, regionCE_pathSites_eq_blockTwirl (r + 1) (r' + 1) α (Nat.zero_le _) hn]
      have h1 := Drel_blockTwirl_snakeInterval_le (r + 1) (r' + 1) α (by omega : 1 ≤ q) hΔ hgap hpk'
        (a := 0) (b := 2 * ℓ - 0) (ℓ := ℓ) (by omega) (by omega) (by omega) (hpd s) (htrs s)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [edgeSum_eq_sum_range, ← Finset.range_eq_Ico]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro j _ _
      exact snakeEdgeDrel_nonneg _ _ α (hpd s) (htrs s) j
    -- the coherence after the block twirl (Lemma 6.2)
    have hc := hcoh s (by omega) α ρ0 hρ0 hpd0
    rw [hst] at hc
    -- the pinched state (Step 1)
    have hz := Drel_pinch_chanList_le (l ++ brickwork L D (2 * D * s) σ) (by linarith) (hlow s (by omega))
      (hQ s (by omega)) α hρ0
    rw [hst] at hz
    -- Lemma 4.2 on the sweep
    have hsw := edgeSum_le_midPsweep_mul (r + 1) (r' + 1) α hL (by omega) hpk' hσ hρpd hρtr (N₁ + j)
    have hxj : x j = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))
        (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ (N₁ + j))) := rfl
    rw [← hxj, ← hs, ← hsx] at hsw
    rw [← hsx] at hdec
    have hmul := mul_le_mul_of_nonneg_left hsw hK0
    have hA0 : midA0 L D q k Δ θ = midKblk L D q k Δ θ * midPsweep D q k := rfl
    rw [hA0]
    nlinarith
  have hx0 : 0 ≤ x 0 := Rqc.Drel_nonneg (hpd _).posSemidef (hE.posDef (hpd _)) (htrs _)
    (by rw [hE.trace]; exact htrs _)
  have hxI : x 0 ≤ 2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q := by
    have h := Drel_haarCE_le_index (r + 1) (r' + 1) α (by omega : 1 ≤ q) (hpd (N₁ + 0)) (htrs _)
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hm : ((L ^ D * (r + 1 + (r' + 1)) : ℕ) : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ D := by
      have : L ^ D * (r + 1 + (r' + 1)) ≤ k * L ^ D := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hpk'
      exact_mod_cast this
    refine h.trans ?_
    nlinarith
  have hNq : (1 + midA0 L D q k Δ θ) * midLam L D q k θ ≤ (N - N₁ : ℕ) := le_of_midNq_le (by omega)
  have hrec := midRec_le_half hq hk hL hD hθ hθ2 (midA0_nonneg hq hΔ) le_rfl (by linarith) hx0 hxI hNq hstep
  have hNN : N₁ + (N - N₁) = N := by omega
  have hxN : x (N - N₁) = Rqc.Drel (brickState (r + 1) (r' + 1) α σ ρ N)
      (haarCE (r + 1) (r' + 1) α (brickState (r + 1) (r' + 1) α σ ρ N)) := by
    simp only [hxdef, hNN]
  rw [hst, ← hxN]
  linarith

end Step

/-! ## The induction on `min(p, p')` -/

section Induction

variable {L D q k : ℕ} {Δ θ : ℝ}

/-- **Eisert's induction on `min(p, p')`** (proof of Theorem 2.2), on a large system (`2ℓ ≤ n`). Under
`PathGapGe q k Δ`, `Δ > 0` (paths of ALL lengths), and, for every mixed sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`,
`PairCentral`, the `Q`-sector bound and the coherence bound (target `midTmin`, from `midNord` sweeps on, after the
prefix `l`): every sector with `min(p, p') = m`, `p + p' ≤ k` is within `4^m · midTmin k θ` after
`midNord + m · midNq` sweeps. The rates contain `midPsweep`, which is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from
Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem secLe_level (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D)))
    (hcent : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r')
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ)) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, midNord L D q k Δ θ + m * midNq L D q k Δ θ ≤ s →
      SecLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) (4 ^ m * midTmin k θ) := by
  intro m
  induction m with
  | zero =>
    intro p p' hm hpk s hs
    rw [pow_zero, one_mul]
    exact secLe_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (by omega) hpk hσ l (by simpa using hs)
  | succ m ih =>
    intro p p' hm hpk s hs
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', p' = r' + 1 := ⟨p' - 1, by omega⟩
    have hmin : min r r' = m := by omega
    have htm := midTmin_pos (k := k) hθ
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have ht4 : 4 ^ (m + 1) * midTmin k θ / 4 = 4 ^ m * midTmin k θ := by rw [pow_succ]; ring
    have hle : midTmin k θ ≤ 4 ^ m * midTmin k θ := le_mul_of_one_le_left htm.le h4
    have hle' : midTmin k θ ≤ 4 ^ (m + 1) * midTmin k θ :=
      le_mul_of_one_le_left htm.le (one_le_pow₀ (by norm_num))
    have hs' : midNord L D q k Δ θ + m * midNq L D q k Δ θ + midNq L D q k Δ θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine secLe_step hq hk hL hD hθ hθ2 hΔ hgap hn (by omega) hσ l hle' (hcent r r' (by omega))
      (N₁ := midNord L D q k Δ θ + m * midNq L D q k Δ θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' hs'
      rw [ht4]
      exact (hcoh r r' (by omega) s' (by omega)).mono hle

/-- **The mixed sectors** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large system, after `s ≥ Nmid` sweeps:
`EntropyLe (L^D) q p p' (l ++ brickwork L D (2Ds) σ) θ`, under the hypotheses of `secLe_level`. Here
`4^{min(p,p')} midTmin ≤ 4^{k/2} midTmin = 2θ²`. -/
theorem entropyLe_mixed (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hD : 1 ≤ D) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 * midEll L D q k θ ≤ L ^ D) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (l : List (Edge (L ^ D)))
    (hcent : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r')
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (l ++ brickwork L D (2 * D * s) σ) (midTmin k θ))
    {p p' : ℕ} (hpk : p + p' ≤ k) {s : ℕ} (hs : Nmid L D q k Δ θ ≤ s) :
    EntropyLe (L ^ D) q p p' (l ++ brickwork L D (2 * D * s) σ) θ := by
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have hNs : midNord L D q k Δ θ + min p p' * midNq L D q k Δ θ ≤ s := by
    have := Nat.mul_le_mul_right (midNq L D q k Δ θ) hmJ
    unfold Nmid at hs
    omega
  have h := secLe_level hq hk hL hD hθ hθ2 hΔ hgap hn hσ l hcent hQ hcoh (min p p') p p' rfl hpk s hNs
  refine h.mono ?_
  have h4 : (4 : ℝ) ^ min p p' ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ min p p' * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

end Induction

/-! ## `MiddleBrickwork` with explicit constants (P12) -/

section Explicit

/-- **The inputs of Eisert §5–6** for every mixed sector `(r + 1, r' + 1)`, `r + r' + 2 ≤ k`, on a large system
(`2 midEll ≤ L^D`), after a prefix `W` with `m(ν_W) ≤ η θ` and `s ≥ midNord` brickwork sweeps in any brick order:
* `central`: `PairCentral` (Eisert (5.9), global form);
* `qsector`: Prop 5.4 for `Q`-supported inputs, target `midTmin k θ` (`StrongKDesign/Middle/QSector.lean` reduces it,
  for positive definite inputs, to `IndepGlue`, `RegionMixedBridge` and the weight bound of Lemma 5.2; a density
  step passes to `Q`-supported inputs);
* `coherence`: Lemma 6.2 after the block twirl of the first `2 midEll` snake positions, target `midTmin k θ`
  (`cohLe_of_localProj` reduces it to the local pairing projection and Lemma 5.2).
The field `qsector` refers to `midNord L D q k Δ θ`, so it can only hold for a `Δ` that bounds the path gap: this
structure is meant to be discharged under `PathGapGe q k Δ`, which `mixedInputs_of_pathGap`
(`StrongKDesign/Middle/MixedDischarge.lean`) does for `η = etaMid L D q k` and `0 < Δ`. -/
structure MixedInputs (L D q k : ℕ) (Δ : ℝ) (η : ℝ → ℝ) : Prop where
  central : ∀ r r', r + r' + 2 ≤ k → PairCentral (L ^ D) q r r'
  qsector : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
    ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
    ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      QSecLe (L ^ D) q r r' (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ)
  coherence : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
    ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
    ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
      CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ)

variable {L D q k : ℕ} {Δ : ℝ}

/-- **`MiddleBrickwork` from the §5–6 inputs (P11 + P12).** With `PathGapGe q k Δ`, `Δ > 0` (`Δ` bounds the gap of
paths of ALL lengths) and `MixedInputs L D q k Δ η`: `MiddleBrickwork L D q k (Nmid L D q k Δ) η`. Small systems and
the ordinary sectors come from Cor 4.5 (`StrongKDesign/Middle/Cor45.lean`), the mixed sectors from the induction
`entropyLe_mixed`. The sweep constant `midPsweep` inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from
Eisert Lemma 4.2 via the quantum Jensen–Shannon divergence, Virosztek's metric theorem and the logarithmic comparison
`D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ` (`Rqc.Drel_le_log_mul_qjs`). -/
theorem middleBrickwork_of_inputs (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (η : ℝ → ℝ)
    (hin : MixedInputs L D q k Δ η) : MiddleBrickwork L D q k (Nmid L D q k Δ) η := by
  refine middleBrickwork_of_entropy _ η ?_
  intro hD hL hq θ hθ hθ2 σ hσ s hs a W hW p p' hpk
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · have hp : p = 0 := by omega
    have hp' : p' = 0 := by omega
    subst hp hp'
    exact entropyLe_zero_sector (by omega) _ θ
  rcases Nat.lt_or_ge (L ^ D) (2 * midEll L D q k θ) with hn | hn
  · exact entropyLe_brickwork_small hq hk hL hD hθ hθ2 hΔ hgap hn hpk hσ hs _
  rcases Nat.eq_zero_or_pos p with hp | hp
  · exact entropyLe_brickwork_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (Or.inl hp) hpk hσ hs _
  rcases Nat.eq_zero_or_pos p' with hp' | hp'
  · exact entropyLe_brickwork_ordinary hq hk hL hD hθ hθ2 hΔ hgap hn (Or.inr hp') hpk hσ hs _
  exact entropyLe_mixed hq hk hL hD hθ hθ2 hΔ hgap hn hσ (List.ofFn W) hin.central
    (hin.qsector hD hL hq θ hθ hθ2 hn σ hσ a W hW) (hin.coherence hD hL hq θ hθ hθ2 hn σ hσ a W hW) hpk hs

/-- **`MiddleBrickwork` with the explicit constants of `MiddleConstStatement.lean`**: `N = Nmid L D q k Δ`,
`η = etaMid L D q k`, from `0 < Δ`, `PathGapGe q k Δ` (`Δ` bounds the gap of paths of ALL lengths) and the §5–6 inputs
`MixedInputs L D q k Δ (etaMid L D q k)`. No slack was added to `Nmid` or `etaMid`. The sweep constant `midPsweep`
inside `Nmid` is `4 (5 + (104/5) k ln q) g²` (`g = 4D − 2`), from Eisert Lemma 4.2 via the quantum Jensen–Shannon
divergence, Virosztek's metric theorem and the logarithmic comparison `D ≤ (10 + (52/5) ln c) JS` for `ρ ≤ c σ`
(`Rqc.Drel_le_log_mul_qjs`). -/
theorem middleBrickwork_explicit (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hin : MixedInputs L D q k Δ (etaMid L D q k)) :
    MiddleBrickwork L D q k (Nmid L D q k Δ) (etaMid L D q k) :=
  middleBrickwork_of_inputs hΔ hgap _ hin

end Explicit

end StrongKDesign

end
