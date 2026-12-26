import RqcLean.Channel.PolarIsometry
import RqcLean.Entropy.Pinching.Binary
import RqcLean.Entropy.Pinching.BlockSum
import Designs.KCopies.Averages.RegionSplit
import Designs.KCopies.Pairs.PairInsertion
import Designs.KCopies.Pairs.Pinching
import Designs.KCopies.Pairs.Sectors
import Designs.KCopies.Pairs.LocalPairs
import Designs.KCopies.Pairs.PairSupport
import Designs.KCopies.Pairs.NoPair

/-!
# The paired sector as a lower-order sector, and the pinching onto it

Facts about the paired-sector projection `P = pairProj r r' α` and about the projector `Q_J = latQ J` ("no pair on
`J`") that the removal of pairs one level at a time uses. The definitions and the facts that the main line uses are in
`Designs/KCopies/Pairs/`. References are to Eisert's notes (`Notes/strong_designs_lattice_rewrite.pdf`).

## Main results

* `polarIso_haarCE`, `polarIso_chanList`, `rangeProj_mul_chanList`, `chanList_mul_rangeProj`, `rangeProj_mul_haarCE`:
  the twirls and circuit channels under the polar isometry and the range projection of an intertwiner;
* `Drel_chanList_le_of_intertwiner`, `Drel_chanList_le_of_paired` (Lemma 6.1): the entropy bound of the sector
  `(r, r')` holds for every state of the sector `(r + 1, r' + 1)` supported in the paired sector;
* `pinch_chanList`: the pinching commutes with every circuit channel;
* `Drel_pinch_le_binEntropy_of_block` (Lemma 6.2), `Drel_haarCE_le_block_add_binEntropy` ((6.13));
* `Drel_chanList_le_weight`, `Drel_pinch_chanList_le` ((6.9)): the entropy bound for the pinched output state;
* `regionCE_pairProj`, `pairProj_mul_localPairProj` ((6.8), `P ≤ P_B`), `regionCE_localPairProj`,
  `weight_le_of_pairWeightLe`: the paired sector and the local pairing projection `P_B` of a region;
* `actsOn_latQ`, `commute_latQ_of_disjoint`, `pinch_latQ_regionCE`: `Q_J` acts on `J` only, and the pinching by `Q_J`
  fixes the range of the twirl of every region that contains `J`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

/-! ## Transport along an intertwiner (Lemma 6.1) -/

section Transport

open StrongDesign

variable {n q : ℕ} {p p' r r' : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {A : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ}

/-- The polar isometry transports the global twirl: `J (E X) J† = E' (J X J†)`. -/
theorem polarIso_haarCE (hA : IsSectorIntertwiner p p' r r' α β A) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * haarCE p p' α X * (Rqc.polarIso A)ᴴ =
      haarCE r r' β (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) :=
  Rqc.polarIso_groupTwirl _ (parRepA p p' α) (parRepA r r' β) hA X

/-- The polar isometry transports the circuit channel of every edge list. -/
theorem polarIso_chanList (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.polarIso A * chanList p p' α l X * (Rqc.polarIso A)ᴴ =
      chanList r r' β l (Rqc.polarIso A * X * (Rqc.polarIso A)ᴴ) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, polarIso_gateCE hA]

theorem rangeProj_mul_gateCE (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * gateCE p p' α e X = gateCE p p' α e (Rqc.rangeProj A * X) :=
  (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (gateRep e))
    (fun g => inRepCommutant_rangeProj hA (gateRep e g)) X).symm

theorem gateCE_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (e : Edge n)
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    gateCE p p' α e X * Rqc.rangeProj A = gateCE p p' α e (X * Rqc.rangeProj A) :=
  (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (gateRep e))
    (fun g => inRepCommutant_rangeProj hA (gateRep e g)) X).symm

/-- The circuit channels commute with left multiplication by `Π`. -/
theorem rangeProj_mul_chanList (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * chanList p p' α l X = chanList p p' α l (Rqc.rangeProj A * X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, rangeProj_mul_gateCE hA]

/-- The circuit channels commute with right multiplication by `Π`. -/
theorem chanList_mul_rangeProj (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) _ ℂ) :
    chanList p p' α l X * Rqc.rangeProj A = chanList p p' α l (X * Rqc.rangeProj A) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, ih, gateCE_mul_rangeProj hA]

/-- The global twirl commutes with left multiplication by `Π`. -/
theorem rangeProj_mul_haarCE (hA : IsSectorIntertwiner p p' r r' α β A) (X : Matrix (PReg n q p p' × α) _ ℂ) :
    Rqc.rangeProj A * haarCE p p' α X = haarCE p p' α (Rqc.rangeProj A * X) :=
  (Rqc.groupTwirl_mul_left _ (inRepCommutant_rangeProj hA) X).symm

/-- **Eisert Lemma 6.1, consequence.** If `A` intertwines the `(p, p')` representation with reference `α` and the
`(r, r')` representation with reference `β`, then an entropy bound of the lower sector at depth `l`
(`EntropyLe n q r r' l θ`) holds for every state `ρ` of the upper sector supported in `ran A` (`Π ρ = ρ`,
`Π = rangeProj A`): `D(Φρ‖EΦρ) ≤ 2θ²`. Internal coherences of `ran A` are included; no inverse-Gram bound enters. -/
theorem Drel_chanList_le_of_intertwiner (hA : IsSectorIntertwiner p p' r r' α β A) (l : List (Edge n))
    {θ : ℝ} (hlow : EntropyLe n q r r' l θ) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) (hsupp : Rqc.rangeProj A * ρ = ρ) :
    Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α (chanList p p' α l ρ)) ≤ 2 * θ ^ 2 := by
  set J := Rqc.polarIso A with hJ
  set Pr := Rqc.rangeProj A with hPr
  have hJJ : Jᴴ * J = Pr := Rqc.conjTranspose_polarIso_mul_polarIso A
  have hPrh : Prᴴ = Pr := Rqc.conjTranspose_rangeProj A
  have hρh : ρᴴ = ρ := hρ.1.isHermitian.eq
  have hsupp' : ρ * Pr = ρ := by
    have := congrArg conjTranspose hsupp
    rwa [conjTranspose_mul, hPrh, hρh] at this
  set X := chanList p p' α l ρ with hX
  set Y := haarCE p p' α X with hY
  have hXps : X.PosSemidef := posSemidef_chanList p p' α l hρ.1
  have hYps : Y.PosSemidef := (isCondExp_haarCE p p' α).posSemidef X hXps
  have hPrX : Pr * X = X := by rw [hX, hPr, rangeProj_mul_chanList hA, hsupp]
  have hXPr : X * Pr = X := by rw [hX, hPr, chanList_mul_rangeProj hA, hsupp']
  have hPrY : Pr * Y = Y := by rw [hY, hPr, rangeProj_mul_haarCE hA, ← hPr, hPrX]
  have hiso := Rqc.Drel_conj_of_supp (K := J) hXps.isHermitian hYps.isHermitian (by rw [hJJ, hPrX])
    (by rw [hJJ, hXPr]) (by rw [hJJ, hPrY])
  rw [← hiso, hY, polarIso_haarCE hA, hX, polarIso_chanList hA]
  -- the transported state is a state of the lower sector
  have hσ : J * ρ * Jᴴ ∈ Rqc.stateSet (PReg n q r r' × β) := by
    refine ⟨hρ.1.mul_mul_conjTranspose_same J, ?_⟩
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJJ, hsupp]
    exact hρ.2
  exact entropyLe_psd hlow β hσ

end Transport

section Paired

open StrongDesign

variable {n q : ℕ}

/-- **Eisert Lemma 6.1** (the paired sector as a lower-order sector). An entropy bound of the `(r, r')` sector at depth
`l` (`EntropyLe n q r r' l θ`, every reference) holds at the same depth for every state of the `(r+1, r'+1)` sector
(reference `α`) supported in the range of Eisert's `A` (`rangeProj (eprIso r r' α)`, the paired sector `ran P`). -/
theorem Drel_chanList_le_of_paired {r r' : ℕ} (l : List (Edge n)) {θ : ℝ} (hlow : EntropyLe n q r r' l θ)
    (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hsupp : Rqc.rangeProj (eprIso r r' α) * ρ = ρ) :
    Rqc.Drel (chanList (r + 1) (r' + 1) α l ρ) (haarCE (r + 1) (r' + 1) α (chanList (r + 1) (r' + 1) α l ρ))
      ≤ 2 * θ ^ 2 :=
  Drel_chanList_le_of_intertwiner (isSectorIntertwiner_eprIso r r' α) l hlow hρ hsupp

end Paired

/-! ## Pinching (Lemma 6.2) -/

section Pinching

open StrongDesign

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A matrix in the commutant of the parallel representation is fixed by every gate twirl. -/
theorem gateCE_of_inRepCommutant {P : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hP : Rqc.InRepCommutant (parRepA p p' α) P) (e : Edge n) : gateCE p p' α e P = P :=
  Rqc.groupTwirl_of_inRepCommutant _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g))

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

end Pinching

section PairProj

open StrongDesign StrongDesign.GridDBrick

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- Every region twirl fixes the paired-sector projection. -/
theorem regionCE_pairProj (B : Finset (Fin n)) :
    regionCE (q := q) (r + 1) (r' + 1) α B (pairProj r r' α) = pairProj r r' α :=
  Rqc.groupTwirl_of_inRepCommutant _ (π := (parRepA (r + 1) (r' + 1) α).comp (regionRep B))
    (fun u => inRepCommutant_pairProj α (regionRep B u))

end PairProj

/-! ## The pinched output state ((6.9)) -/

section Step1

open StrongDesign StrongDesign.GridDBrick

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

/-! ## The paired sector and the local pairing projection -/

section Insertion

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

variable {n q : ℕ} (B : Finset (Fin n))

theorem regionSplit_apply (x : StrongDesign.Reg n q) : regionSplit B x = (restrictB B x, restrictB Bᶜ x) := rfl

variable {h : ℕ} {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- The forward copies of a relabelled-back tuple whose local parts were updated at one slot. -/
theorem regionEquiv_symm_update_fst (φ : (↥B → Fin q) ≃ Fin h) (x : PReg n q (r + 1) (r' + 1)) (s : α)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (c : Fin h) :
    ((regionEquiv (p := r + 1) (p' := r' + 1) B φ).symm
        ((Function.update (fun m => φ (restrictB B (x.1 m))) i c,
          Function.update (fun m => φ (restrictB B (x.2 m))) j c),
          ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s))).1 =
      (Function.update x.1 i ((regionSplit B).symm (φ.symm c, restrictB Bᶜ (x.1 i))),
        Function.update x.2 j ((regionSplit B).symm (φ.symm c, restrictB Bᶜ (x.2 j)))) := by
  refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
  · show (regionSplit B).symm (φ.symm (Function.update (fun m => φ (restrictB B (x.1 m))) i c m),
      restrictB Bᶜ (x.1 m)) = _
    by_cases hm : m = i
    · subst hm; simp only [Function.update_self]
    · simp only [Function.update_of_ne hm, Equiv.symm_apply_apply, regionSplit_symm_restrictB]
  · show (regionSplit B).symm (φ.symm (Function.update (fun m => φ (restrictB B (x.2 m))) j c m),
      restrictB Bᶜ (x.2 m)) = _
    by_cases hm : m = j
    · subst hm; simp only [Function.update_self]
    · simp only [Function.update_of_ne hm, Equiv.symm_apply_apply, regionSplit_symm_restrictB]

/-- Two register configurations agree iff their parts in `B` (numbered by `φ`) and outside `B` agree. -/
theorem eq_iff_regionParts (φ : (↥B → Fin q) ≃ Fin h) (a b : StrongDesign.Reg n q) :
    a = b ↔ φ (restrictB B a) = φ (restrictB B b) ∧ restrictB Bᶜ a = restrictB Bᶜ b := by
  rw [φ.apply_eq_iff_eq, ← Prod.mk.injEq, ← regionSplit_apply, ← regionSplit_apply,
    (regionSplit B).apply_eq_iff_eq]

/-- **A global EPR insertion lies in the range of the local pair operator** (Eisert (6.8)): in the region
relabelling, `(pairOp h i j ⊗ 1) V_{ij} = h V_{ij}`, column by column of `A = eprIso`. -/
theorem localPairOp_mul_eprIso_apply (φ : (↥B → Fin q) ≃ Fin h) (z : PReg n q (r + 1) (r' + 1) × α)
    (y : PReg n q r r') (i : Fin (r + 1)) (j : Fin (r' + 1)) (t : α) :
    (((pairOp h i j ⊗ₖ (1 : Matrix (RegionSpec q B (r + 1) (r' + 1) α) (RegionSpec q B (r + 1) (r' + 1) α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ)) * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) z (y, ((i, j), t)) =
      (h : ℂ) * eprIso (n := n) (q := q) r r' α z (y, ((i, j), t)) := by
  set e := regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ with he
  obtain ⟨x, s⟩ := z
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp only [submatrix_apply, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- the row `(e (x, s)).1` of `pairOp h i j * N`
  have hpm := pairOp_mul_apply (d := h) i j
    (Matrix.of fun v (_ : Idx h (r + 1) × Idx h (r' + 1)) => eprIso (n := n) (q := q) r r' α
      (e.symm (v, (e (x, s)).2)) (y, ((i, j), t)))
    (e (x, s)).1.1 (e (x, s)).1.2 (e (x, s)).1
  rw [Matrix.mul_apply] at hpm
  simp only [of_apply] at hpm
  rw [show (e (x, s)).1 = ((e (x, s)).1.1, (e (x, s)).1.2) from rfl, hpm]
  -- evaluate the updated rows
  have hrow : ∀ c : Fin h, eprIso (n := n) (q := q) r r' α
      (e.symm ((Function.update (e (x, s)).1.1 i c, Function.update (e (x, s)).1.2 j c), (e (x, s)).2))
        (y, ((i, j), t)) =
      (if restrictB Bᶜ (x.1 i) = restrictB Bᶜ (x.2 j) ∧ Fin.removeNth i x.1 = y.1 ∧ Fin.removeNth j x.2 = y.2
        then eprCoef n q else 0) * (if s = t then 1 else 0) := by
    intro c
    have h1 := regionEquiv_symm_update_fst B α φ x s i j c
    simp only [eprIso, eprIns, of_apply]
    rw [show (e (x, s)).1.1 = fun m => φ (restrictB B (x.1 m)) from rfl,
      show (e (x, s)).1.2 = fun m => φ (restrictB B (x.2 m)) from rfl,
      show (e (x, s)).2 = ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s) from rfl, h1]
    have hs : (e.symm ((Function.update (fun m => φ (restrictB B (x.1 m))) i c,
        Function.update (fun m => φ (restrictB B (x.2 m))) j c),
          ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s))).2 = s := rfl
    rw [hs]
    simp only [Function.update_self, Fin.removeNth_update, (regionSplit B).symm.apply_eq_iff_eq, Prod.mk.injEq,
      true_and]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [eprIso, eprIns, of_apply]
  have hcond : x.1 i = x.2 j ↔ ((e (x, s)).1.1 i = (e (x, s)).1.2 j ∧ restrictB Bᶜ (x.1 i) = restrictB Bᶜ (x.2 j)) :=
    eq_iff_regionParts B φ (x.1 i) (x.2 j)
  simp only [hcond]
  by_cases hij : (e (x, s)).1.1 i = (e (x, s)).1.2 j
  · simp [hij]
  · simp [hij]

/-- **`Q_B A = 0`**: the common kernel projector of the local pair operators annihilates the range of Eisert's
`A = eprIso` (`h ≠ 0`). -/
theorem regionPairKerProj_mul_eprIso (φ : (↥B → Fin q) ≃ Fin h) (hh : (h : ℂ) ≠ 0) :
    regionPairKerProj (regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ) * eprIso (n := n) (q := q) r r' α
      = 0 := by
  ext z ⟨y, ⟨i, j⟩, t⟩
  set e := regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ with he
  set M := (pairOp h i j ⊗ₖ
    (1 : Matrix (RegionSpec q B (r + 1) (r' + 1) α) (RegionSpec q B (r + 1) (r' + 1) α) ℂ)).submatrix e e with hM
  have hQM : regionPairKerProj e * M = 0 := by
    rw [hM, regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA, ← mul_kronecker_mul,
      pairKerProj_mul_pairOp, zero_kronecker]
    rfl
  have hcol : ∀ w, eprIso (n := n) (q := q) r r' α w (y, ((i, j), t)) =
      (h : ℂ)⁻¹ * (M * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) w (y, ((i, j), t)) := by
    intro w
    rw [hM, localPairOp_mul_eprIso_apply B α φ w y i j t, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  rw [Matrix.zero_apply, Matrix.mul_apply, Finset.sum_congr rfl fun w _ => by rw [hcol w]]
  have : ∑ w, regionPairKerProj e z w * ((h : ℂ)⁻¹ * (M * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) w (y, ((i, j), t))) =
      (h : ℂ)⁻¹ * ((regionPairKerProj e * M) * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) z (y, ((i, j), t)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [this, hQM, Matrix.zero_mul, Matrix.zero_apply, mul_zero]

end Insertion

section LocalProj

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

variable {n q : ℕ} (B : Finset (Fin n)) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The block twirl fixes `Q_B`. -/
theorem regionCE_regionPairKerProj :
    regionCE p p' α B (regionPairKerProj (regionMixedEquiv (q := q) B p p' α)) =
      regionPairKerProj (regionMixedEquiv (q := q) B p p' α) := by
  rw [regionMixedBridge B p p' α, pullMap_apply, regionPairKerProj, submatrix_submatrix_symm,
    mixedCE_pairKerProjA]

/-- **The block twirl fixes `P_B`.** -/
theorem regionCE_localPairProj :
    regionCE p p' α B (localPairProj (q := q) B p p' α) = localPairProj B p p' α := by
  rw [localPairProj, map_sub, (isCondExp_regionCE p p' α B).map_one, regionCE_regionPairKerProj]

end LocalProj

section LocalPaired

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

variable {n q r r' : ℕ} (B : Finset (Fin n)) (α : Type) [Fintype α] [DecidableEq α]

/-- **`P ≤ P_B`** (Eisert (6.8)): `P · P_B = P` for the paired-sector projection `P = pairProj` and every region. -/
theorem pairProj_mul_localPairProj (hq : 0 < q) :
    pairProj (n := n) (q := q) r r' α * localPairProj B (r + 1) (r' + 1) α = pairProj r r' α := by
  have hh : ((q ^ B.card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne')
  have h1 : regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) *
      eprIso (n := n) (q := q) r r' α = 0 :=
    regionPairKerProj_mul_eprIso B α (regionFinEquiv B) hh
  have h2 : regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) *
      pairProj (n := n) (q := q) r r' α = 0 := by
    rw [pairProj, rangeProj_eq_mul, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have h3 : pairProj (n := n) (q := q) r r' α *
      regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) = 0 := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_pairProj, conjTranspose_regionPairKerProj, conjTranspose_zero] at this
  rw [localPairProj, Matrix.mul_sub, Matrix.mul_one, h3, sub_zero]

theorem localPairProj_mul_pairProj (hq : 0 < q) :
    localPairProj B (r + 1) (r' + 1) α * pairProj (n := n) (q := q) r r' α = pairProj r r' α := by
  have := congrArg conjTranspose (pairProj_mul_localPairProj (r := r) (r' := r') B α hq)
  rwa [conjTranspose_mul, conjTranspose_pairProj, conjTranspose_localPairProj] at this

end LocalPaired

section Weight

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

variable {n q r r' : ℕ}

/-- **The weight `q_B` of Lemma 6.2 from Lemma 5.2.** For a state `ρ`, `tr(F Φρ (P_B − P)) ≤ τ`, `F = regionCE B`,
given `PairWeightLe` with `τ ≥ 0`. Proof (`weight_le_of_supp`): `P_B − P = Q P_B Q` is fixed by `F`, so the weight
is `tr(Φρ · Q P_B Q) = tr(P_B Φ(QρQ))`, and `QρQ = w ρ_Q` with `w = tr(Qρ) ∈ [0, 1]` and `ρ_Q` a `Q`-supported
state. -/
theorem weight_le_of_pairWeightLe (hq : 0 < q) {B : Finset (Fin n)} {l : List (Edge n)} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hw : PairWeightLe n q r r' B l τ) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ) *
      (localPairProj B (r + 1) (r' + 1) α - pairProj r r' α)).trace.re ≤ τ :=
  weight_le_of_supp (isCondExp_regionCE _ _ α B) (conjTranspose_pairProj α) (pairProj_mul_self α)
    (pairProj_mul_localPairProj B α hq) (localPairProj_mul_pairProj B α hq) (regionCE_pairProj α B)
    (regionCE_localPairProj B (r + 1) (r' + 1) α)
    (fun Y => rangeProj_mul_chanList (isSectorIntertwiner_eprIso r r' α) l Y)
    (fun Y => chanList_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) l Y) hτ0
    (fun ρ₀ h₀ hQ => hw α ρ₀ h₀ hQ) hρ

end Weight

/-! ## The projector `Q_J` -/

section NoPair

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem actsOn_latQ (B : Finset (Fin n)) : ActsOn p p' α B (latQ (q := q) p p' α B) :=
  actsOn_locOp p p' α B (pairKerProj (q ^ B.card) p p')

variable {p p' α} in
/-- An operator on `B` commutes with `Q_J` for `J` disjoint from `B`. -/
theorem commute_latQ_of_disjoint {B J : Finset (Fin n)} (hd : Disjoint B J)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ActsOn p p' α B X) :
    Commute X (latQ p p' α J) :=
  hX.commute_of_disjoint hd (actsOn_latQ p p' α J)

/-- For `J ⊆ S` the pinching by `Q_J` fixes the range of the mixed twirl of `S`. -/
theorem pinch_latQ_regionCE (hq : 1 ≤ q) {J S : Finset (Fin n)} (h : J ⊆ S)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pinch (latQ p p' α J) (regionCE p p' α S X) = regionCE p p' α S X := by
  have hQQ := latQ_mul_self (q := q) p p' α J
  have hc := latQ_mul_regionCE_of_subset p p' α hq h X
  have hc' : (1 - latQ p p' α J) * regionCE p p' α S X = regionCE p p' α S X * (1 - latQ p p' α J) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc]
  have e1 : latQ p p' α J * regionCE p p' α S X * latQ p p' α J = regionCE p p' α S X * latQ p p' α J := by
    rw [hc, Matrix.mul_assoc, hQQ]
  have e2 : (1 - latQ p p' α J) * regionCE p p' α S X * (1 - latQ p p' α J) =
      regionCE p p' α S X * (1 - latQ p p' α J) := by
    rw [hc', Matrix.mul_assoc, compl_mul_compl hQQ]
  rw [pinch_apply, e1, e2, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

end NoPair

end StrongKDesign

end
