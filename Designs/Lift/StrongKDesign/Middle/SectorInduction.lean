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

## Main results

* `SecLe` (entropy bound with a raw target; `EntropyLe … θ` is `SecLe … (2θ²)`), `pairProj`, `QSecLe`, `CohLe`,
  `PairCentral`, `MixedInputs`;
* `Drel_pinch_chanList_le` (Step 1), `secLe_step` (Steps 2–3), `cohLe_of_localProj` (Lemma 6.2 instance);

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

end StrongKDesign

end
