import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Designs.KCopies.Pairs.PairInsertion
import Designs.KCopies.Pairs.Pinching
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureError

/-!
# Mixtures of circuits: invariances

Notation of `Mixtures.lean`. The basic facts on `GateMix` (trace, positivity, dual) are in
`MixtureError.lean`. The theorem on two cliques joined by few edges, for which these tools were written, is in
`Misc/Designs/StrongKDesign/RandomEdge/Window/`.

## Main results

* A mixture maps states to states (`GateMix.mem_stateSet`, `GateMix.posDef`), is absorbed by the global twirl
  (`GateMix.haarCE_ev`), commutes with multiplication by commutant elements (`GateMix.mul_ev`, `GateMix.ev_mul`,
  `GateMix.pinch`) and with the transport to a lower sector (`GateMix.polarIso`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

section X2

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {a : WinAlg n} {c : ℝ}

local notation "SecM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

theorem GateMix.posDef (h : GateMix c a) (hc : 0 < c) {X : SecM} (hX : X.PosDef) : (winEv q p p' α a X).PosDef := by
  have h1 : GateMix 1 (c⁻¹ • a) := (h.smul (inv_nonneg.mpr hc.le)).congr (inv_mul_cancel₀ hc.ne')
  have h2 : (winEv q p p' α (c⁻¹ • a) X).PosDef :=
    Rqc.posDef_map_of_unital _ (fun _ hY => h1.posSemidef hY) (by rw [h1.map_one, Complex.ofReal_one, one_smul]) hX
  have h3 : a = c • c⁻¹ • a := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [h3, winEv_smul_apply]
  exact h2.smul hc

theorem GateMix.mem_stateSet (h : GateMix 1 a) {X : SecM} (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) :
    winEv q p p' α a X ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨h.posSemidef hX.1, by rw [h.re_trace, hX.2, one_mul]⟩

theorem GateMix.haarCE_ev (h : GateMix c a) (X : SecM) :
    haarCE p p' α (winEv q p p' α a X) = (c : ℂ) • haarCE p p' α X := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, haarCE_gateCE, Complex.ofReal_one, one_smul]
  | region S => rw [winEv_winR, haarCE_regionCE, Complex.ofReal_one, one_smul]
  | smul _ _ ih => rw [win_ev_smul, LinearMap.map_smul, ih, smul_smul, Complex.ofReal_mul]
  | add _ _ h1 h2 => rw [winEv_add_apply, map_add, h1, h2, Complex.ofReal_add, add_smul]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, h1, h2, smul_smul, Complex.ofReal_mul]

/-- Commutant elements pass through a mixture, on the left. -/
theorem GateMix.mul_ev {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    P * winEv q p p' α a X = winEv q p p' α a (P * X) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e =>
    rw [winEv_winG]
    exact (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g)) X).symm
  | region S =>
    rw [winEv_winR]
    exact (Rqc.groupTwirl_mul_left _ (π := (parRepA p p' α).comp (regionRep S)) (fun g => hP (regionRep S g)) X).symm
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.mul_smul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.mul_add, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

/-- Commutant elements pass through a mixture, on the right. -/
theorem GateMix.ev_mul {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    winEv q p p' α a X * P = winEv q p p' α a (X * P) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e =>
    rw [winEv_winG]
    exact (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (gateRep e)) (fun g => hP (gateRep e g)) X).symm
  | region S =>
    rw [winEv_winR]
    exact (Rqc.groupTwirl_mul_right _ (π := (parRepA p p' α).comp (regionRep S)) (fun g => hP (regionRep S g)) X).symm
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.smul_mul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.add_mul, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

/-- A mixture commutes with the pinching by a commutant element. -/
theorem GateMix.pinch {P : SecM} (hP : Rqc.InRepCommutant (parRepA p p' α) P) (h : GateMix c a) (X : SecM) :
    Rqc.pinch P (winEv q p p' α a X) = winEv q p p' α a (Rqc.pinch P X) := by
  have hQ : Rqc.InRepCommutant (parRepA p p' α) (1 - P) := fun g => by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP g]
  rw [Rqc.pinch_apply, Rqc.pinch_apply, map_add, h.mul_ev hP, h.ev_mul hP, h.mul_ev hQ, h.ev_mul hQ]

/-- The polar isometry of a sector intertwiner transports a mixture. -/
theorem GateMix.polarIso {r r' : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    {V : Matrix (PReg n q p p' × α) (PReg n q r r' × β) ℂ} (hV : IsSectorIntertwiner p p' r r' α β V)
    (h : GateMix c a) (X : SecM) :
    Rqc.polarIso V * winEv q p p' α a X * (Rqc.polarIso V)ᴴ =
      winEv q r r' β a (Rqc.polarIso V * X * (Rqc.polarIso V)ᴴ) := by
  induction h generalizing X with
  | zero => simp
  | one => simp
  | gate e => rw [winEv_winG, winEv_winG, polarIso_gateCE hV]
  | region S =>
    rw [winEv_winR, winEv_winR]
    exact Rqc.polarIso_groupTwirl _ ((parRepA p p' α).comp (regionRep S)) ((parRepA r r' β).comp (regionRep S))
      (fun g => hV (regionRep S g)) X
  | smul _ _ ih => rw [win_ev_smul, win_ev_smul, Matrix.mul_smul, Matrix.smul_mul, ih]
  | add _ _ h1 h2 => rw [winEv_add_apply, winEv_add_apply, Matrix.mul_add, Matrix.add_mul, h1, h2]
  | mul _ _ h1 h2 => rw [winEv_mul_apply, winEv_mul_apply, h1, h2]

end X2

end StrongKDesign

end
