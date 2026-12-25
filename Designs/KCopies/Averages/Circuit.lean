import RqcLean.Channel.CondExp
import RqcLean.Entropy.Basic
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Model.Compose

/-!
# The parallel channel of a circuit law as a composition of gate conditional expectations

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P1; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
§4.1. Fix a sector `(p, p')` and a reference `α`. The parallel test of `ParErrLe` (`Designs/Model/ErrorStatement.lean`)
sees an ensemble `μ` only through the averaged state `∫ (R(U) ⊗ 1) ρ (R(U) ⊗ 1)† dμ(U)`, `R(U) = U^{⊗p} ⊗ Ū^{⊗p'}`. This
file identifies that state for the law of a schedule and for Haar measure with conditional expectations (CEs,
`Rqc.IsCondExp`, `RqcLean/Channel/CondExp.lean`) on `Matrix (PReg n q p p' × α) _ ℂ`.

## Main definitions

* `parRepA p p' α : UG (Reg n q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ`: `U ↦ R(U) ⊗ 1_α`;
  `gateRep e : UG (Fin q × Fin q) →ₜ* UG (Reg n q)`: `u ↦ embedGate e u`.
* `haarCE p p' α`: the global twirl `X ↦ ∫ (R(U) ⊗ 1) X (R(U) ⊗ 1)† dU` over Haar measure on `U(q^n)`;
  `gateCE p p' α e`: the twirl over a Haar gate on the edge `e`. Both are CEs (`isCondExp_haarCE`,
  `isCondExp_gateCE`), as group twirls.
* `chanList p p' α l`: the composition of the gate CEs along the edge list `l`, in firing order (the head of `l`
  acts first).
* `circChan p p' α S ρ`: the averaged state of the law `ν_S` of the schedule `S`, an entrywise integral over the
  gate measure.

## Main results

* `circChan_eq_chanList`: `circChan S = chanList (List.ofFn S)`: the law of a schedule acts on the parallel
  register as the composition of its gate CEs, `S 0` first (Fubini, gate by gate).
* `lawAvg_parProb`, `haarLaw_parProb`: the outcome probabilities of a parallel test under `ν_S` and under Haar are
  `re tr(M_o · circChan S ρ)` and `re tr(M_o · haarCE ρ)`.
* `haarCE_gateCE`, `haarCE_chanList`, `haarCE_circChan`: the global twirl absorbs every gate twirl:
  `E ∘ E_e = E`, so `E(circChan S ρ) = E ρ`.
* `chanList_append`, `chanList_ofFn_cat`, `chanList_ofFn_rev`: compositions along concatenated and reversed
  schedules.
* `posDef_chanList`, `posSemidef_chanList`, `trace_chanList`, `mem_stateSet_chanList`: the gate channels map
  (positive definite) states to (positive definite) states.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The representations -/

section Reps

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem parRep_kron_one_mem {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ) :
    parRep p p' U ⊗ₖ (1 : Matrix α α ℂ) ∈ unitaryGroup (PReg n q p p' × α) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul]
  exact ext1_unitary (parRep_mem p p' hU)

omit [Fintype α] in
theorem parRep_kron_one_one :
    parRep p p' (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) = 1 := by
  rw [parRep_one, one_kronecker_one]

theorem parRep_kron_one_mul (U V : Matrix (Reg n q) (Reg n q) ℂ) :
    parRep p p' (U * V) ⊗ₖ (1 : Matrix α α ℂ) =
      (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * (parRep p p' V ⊗ₖ (1 : Matrix α α ℂ)) := by
  rw [parRep_mul, kron_one_mul]

/-- `U ↦ U^{⊗p} ⊗ Ū^{⊗p'} ⊗ 1_α` on the parallel register with reference `α`. -/
def parRepA : UG (Reg n q) →ₜ* unitaryGroup (PReg n q p p' × α) ℂ where
  toFun U := ⟨parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ),
    parRep_kron_one_mem p p' α U.2⟩
  map_one' := Subtype.ext (parRep_kron_one_one p p' α)
  map_mul' U V := Subtype.ext (parRep_kron_one_mul p p' α (U : Matrix (Reg n q) (Reg n q) ℂ) V)
  continuous_toFun := (continuous_kron_one (continuous_parRep p p' continuous_subtype_val)).subtype_mk _

@[simp] theorem coe_parRepA (U : UG (Reg n q)) :
    (parRepA p p' α U : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) := rfl

/-- The gate on the edge `e`, `u ↦ embedGate e u`, as a continuous homomorphism of unitary groups. -/
def gateRep (e : Edge n) : UG (Fin q × Fin q) →ₜ* UG (Reg n q) where
  toFun u := ⟨embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), Mixed.embedGate_mem_unitary u.2⟩
  map_one' := Subtype.ext Mixed.embedGate_one
  map_mul' u v := Subtype.ext (Mixed.embedGate_mul (e := e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) v).symm
  continuous_toFun := ((continuous_embedGate e).comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_gateRep (e : Edge n) (u : UG (Fin q × Fin q)) :
    (gateRep e u : Matrix (Reg n q) (Reg n q) ℂ) = embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
  rfl

theorem coe_parRepA_comp_gateRep (e : Edge n) (u : UG (Fin q × Fin q)) :
    ((parRepA (n := n) p p' α).comp (gateRep e) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

end Reps

/-! ## The conditional expectations -/

section CE

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The global Haar twirl `E X = ∫ (R(U) ⊗ 1) X (R(U) ⊗ 1)† dU` on `PReg n q p p' × α`. -/
def haarCE : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  Rqc.groupTwirl (haar (Reg n q)) (parRepA p p' α)

/-- The twirl `E_e X = ∫ (R(G_u) ⊗ 1) X (R(G_u) ⊗ 1)† du` over a Haar gate `u` on the edge `e`. -/
def gateCE (e : Edge n) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  Rqc.groupTwirl (haar (Fin q × Fin q)) ((parRepA p p' α).comp (gateRep e))

theorem isCondExp_haarCE : Rqc.IsCondExp (haarCE (n := n) (q := q) p p' α) :=
  Rqc.isCondExp_groupTwirl _ _

theorem isCondExp_gateCE (e : Edge n) : Rqc.IsCondExp (gateCE (q := q) p p' α e) :=
  Rqc.isCondExp_groupTwirl _ _

/-- The image of the global twirl commutes with every `R(U) ⊗ 1`, hence with every gate. -/
theorem gateCE_haarCE (e : Edge n) (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (haarCE p p' α Y) = haarCE p p' α Y := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  exact Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (parRepA p p' α) Y (gateRep e u)

/-- **The global twirl absorbs a gate twirl**: `E (E_e X) = E X`. -/
theorem haarCE_gateCE (e : Edge n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (gateCE p p' α e X) = haarCE p p' α X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_haarCE p p' α).trace_mul, (isCondExp_gateCE p p' α e).trace_mul, gateCE_haarCE,
    ← (isCondExp_haarCE p p' α).trace_mul]

/-! ## Compositions along edge lists -/

/-- The composition of the gate twirls along `l`, in firing order: `chanList (e :: l) = chanList l ∘ E_e`. -/
def chanList : List (Edge n) → (Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
  | [] => LinearMap.id
  | e :: l => chanList l ∘ₗ gateCE p p' α e

@[simp] theorem chanList_nil (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α [] X = X := rfl

@[simp] theorem chanList_cons (e : Edge n) (l : List (Edge n))
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α (e :: l) X = chanList p p' α l (gateCE p p' α e X) := rfl

theorem chanList_append (l l' : List (Edge n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α (l ++ l') X = chanList p p' α l' (chanList p p' α l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => exact ih _

/-- `E (chanList l X) = E X`. -/
theorem haarCE_chanList (l : List (Edge n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (chanList p p' α l X) = haarCE p p' α X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, ih, haarCE_gateCE]

theorem posDef_chanList (l : List (Edge n)) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosDef) : (chanList p p' α l X).PosDef := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih ((isCondExp_gateCE p p' α e).posDef hX)

theorem posSemidef_chanList (l : List (Edge n)) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X.PosSemidef) : (chanList p p' α l X).PosSemidef := by
  induction l generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih ((isCondExp_gateCE p p' α e).posSemidef _ hX)

theorem trace_chanList (l : List (Edge n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (chanList p p' α l X).trace = X.trace := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, ih, (isCondExp_gateCE p p' α e).trace]

theorem mem_stateSet_chanList (l : List (Edge n)) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : X ∈ Rqc.stateSet (PReg n q p p' × α)) : chanList p p' α l X ∈ Rqc.stateSet (PReg n q p p' × α) :=
  ⟨posSemidef_chanList p p' α l hX.1, by rw [trace_chanList]; exact hX.2⟩

/-- The schedule `cat S T` (`S` fires first) acts as the gates of `S`, then those of `T`. -/
theorem chanList_ofFn_cat {a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α (List.ofFn (cat S T)) X = chanList p p' α (List.ofFn T) (chanList p p' α (List.ofFn S) X) := by
  rw [show List.ofFn (cat S T) = List.ofFn S ++ List.ofFn T from List.ofFn_fin_append S T, chanList_append]

/-- The reversed schedule acts along the reversed edge list. -/
theorem chanList_ofFn_rev {L : ℕ} (S : Fin L → Edge n) :
    chanList (q := q) p p' α (List.ofFn (rev S)) = chanList p p' α (List.ofFn S).reverse := by
  show chanList p p' α (List.ofFn fun k => S (Fin.rev k)) = _
  rw [ofFn_comp_rev']

end CE

/-! ## The averaged state of a circuit law -/

section Circ

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The averaged state `∫ (R(U) ⊗ 1) ρ (R(U) ⊗ 1)† dν_S(U)` of the law of `S`, as an entrywise integral. -/
def circChan {L : ℕ} (S : Fin L → Edge n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  Matrix.of fun i j => ∫ g, ((parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
    (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) i j ∂gateMeasure q L

theorem continuous_circConj {L : ℕ} (S : Fin L → Edge n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Continuous fun g : Fin L → UG (Fin q × Fin q) => (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
      (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  have h := continuous_kron_one (α := α) (continuous_parRep p p' (continuous_circuit (q := q) S))
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

/-- **Peeling the first gate** (Fubini): `circChan S ρ = circChan (S ∘ succ) (E_{S 0} ρ)`. -/
theorem circChan_cons {L : ℕ} (S : Fin (L + 1) → Edge n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    circChan p p' α S ρ = circChan p p' α (fun k => S k.succ) (gateCE p p' α (S 0) ρ) := by
  ext i j
  simp only [circChan, Matrix.of_apply, gateMeasure]
  rw [Rqc.integral_pi_cons (haar (Fin q × Fin q)) L
    (integrable_gate_of_continuous ((continuous_circConj p p' α S ρ).matrix_elem i j))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  beta_reduce
  set A : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    parRep p p' (circuit (fun k => S k.succ) V) ⊗ₖ (1 : Matrix α α ℂ) with hA
  have hB : Continuous fun u : UG (Fin q × Fin q) =>
      ((parRepA (n := n) p p' α).comp (gateRep (S 0)) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) *
        ρ * ((parRepA (n := n) p p' α).comp (gateRep (S 0)) u : Matrix _ _ ℂ)ᴴ :=
    ((Rqc.continuous_rep _).matrix_mul continuous_const).matrix_mul (Rqc.continuous_rep _).matrix_conjTranspose
  have hgate : A * gateCE p p' α (S 0) ρ * Aᴴ = Rqc.mint (haar (Fin q × Fin q)) fun u : UG (Fin q × Fin q) =>
      A * (((parRepA (n := n) p p' α).comp (gateRep (S 0)) u : Matrix _ _ ℂ) * ρ *
        ((parRepA (n := n) p p' α).comp (gateRep (S 0)) u : Matrix _ _ ℂ)ᴴ) * Aᴴ := by
    rw [gateCE, Rqc.groupTwirl_apply, Rqc.mint_mul_left A hB, Rqc.mint_mul_right _ (continuous_const.matrix_mul hB)]
  rw [hgate]
  simp only [Rqc.mint, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  simp only [coe_parRepA_comp_gateRep, hA]
  rw [circuit_cons, parRep_mul, kron_one_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The law of a schedule is the composition of its gate CEs**, `S 0` first. -/
theorem circChan_eq_chanList : ∀ {L : ℕ} (S : Fin L → Edge n)
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    circChan p p' α S ρ = chanList p p' α (List.ofFn S) ρ
  | 0, S, ρ => by
    ext i j
    simp [circChan, circuit_zero, parRep_one]
  | L + 1, S, ρ => by
    rw [circChan_cons, circChan_eq_chanList, List.ofFn_succ, chanList_cons]

/-! ## Outcome probabilities -/

variable {α} {Ω : Type*} [Fintype Ω]

/-- The outcome probabilities of a parallel test under the law of `S`: `re tr(M_o · circChan S ρ)`. -/
theorem lawAvg_parProb {L : ℕ} (S : Fin L → Edge n) (t : ParTest n q p p' α Ω) (o : Ω) :
    lawAvg S (fun U => parProb t U o) = (t.M o * circChan p p' α S t.ρ).trace.re := by
  exact integral_re_trace_mul (gateMeasure q L) (t.M o) (fun g => (parRep p p' (circuit S g) ⊗ₖ
    (1 : Matrix α α ℂ)) * t.ρ * (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) fun i j =>
    integrable_gate_of_continuous ((continuous_circConj p p' α S t.ρ).matrix_elem i j)

/-- The outcome probabilities of a parallel test under Haar measure: `re tr(M_o · E ρ)`. -/
theorem haarLaw_parProb (t : ParTest n q p p' α Ω) (o : Ω) :
    haarLaw (fun U => parProb t U o) = (t.M o * haarCE p p' α t.ρ).trace.re := by
  have hc : Continuous fun U : UG (Reg n q) => (parRepA p p' α U : Matrix _ _ ℂ) * t.ρ *
      (parRepA p p' α U : Matrix _ _ ℂ)ᴴ :=
    ((Rqc.continuous_rep _).matrix_mul continuous_const).matrix_mul (Rqc.continuous_rep _).matrix_conjTranspose
  exact integral_re_trace_mul (haar (Reg n q)) (t.M o) (fun U : UG (Reg n q) =>
    (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * t.ρ *
      (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) fun i j =>
    integrable_haar_of_continuous (hc.matrix_elem i j)

/-- `E (circChan S ρ) = E ρ`. -/
theorem haarCE_circChan {L : ℕ} (S : Fin L → Edge n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (circChan p p' α S ρ) = haarCE p p' α ρ := by
  rw [circChan_eq_chanList, haarCE_chanList]

end Circ

end StrongKDesign
