import Designs.KCopies.Averages.EntropyToError
import Designs.Model.Compose
import Designs.Model.TwoCopies
import RqcLean.Channel.Index
import RqcLean.Channel.OverlapDistance

/-!
# The overlap error of parallel experiments

`AOvlLe μ k η`: for every input state of at most `k` parallel queries, the output state averaged over `μ` and the one
averaged over Haar have purifications with overlap at least `1 − η` (`OvlClose`). A trace-distance error `η` (`AFwdLe`)
gives overlap error `η`; the two-block lift needs only the overlap error.

## Main results

* `isAvgState_unique`: the averaged state is determined by the law and the input state;
* `isAvgState_lawAvg`, `isAvgState_haarCE`: for the law of a schedule and for Haar it is the output of the channels
  `chanList` and `haarCE`;
* `parOvlLe_of_parErrLe`: from the trace-distance error, without loss, for the law of a random unitary;
  `aOvlLe_of_aFwdLe_lawAvg`, `aOvlLe_of_aFwdLe_lawInvAvg`: the same for the law and the inverse law of a schedule;
* `parOvlLe_lawAvg_iff`, `parOvlLe_lawAvg_of_chan`: the overlap error as the closeness of the output states of the circuit
  channel;
* `aOvlLe_cat_left`, `aOvlLe_inv_cat_right`: more gates do not increase the overlap error.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `X` is the output state of the parallel queries `R_{p,p'}(U) ⊗ 1` on the input `ρ`, averaged over `μ`. -/
def IsAvgState (μ : Avg n q) (p p' : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (ρ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Prop :=
  X.PosSemidef ∧ ∀ M : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, M.PosSemidef →
    (M * X).trace.re = μ fun U =>
      (M * ((parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) * ρ * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re

/-- Every input state of the `(p, p')` sector has averaged outputs under `μ` and under Haar with overlap error `η`. -/
def ParOvlLe (μ : Avg n q) (p p' : ℕ) (η : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
    ρ.PosSemidef → ρ.trace = 1 →
      ∃ X Y, IsAvgState μ p p' ρ X ∧ IsAvgState (haarLaw (n := n) (q := q)) p p' ρ Y ∧ OvlClose X Y η

/-- The overlap error of all sectors with `p + p' ≤ k`. -/
def AOvlLe (μ : Avg n q) (k : ℕ) (η : ℝ) : Prop :=
  ∀ p p', p + p' ≤ k → ParOvlLe μ p p' η

/-! ## The averaged state -/

section State

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The averaged state is unique.** -/
theorem isAvgState_unique {μ : Avg n q} {ρ X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : IsAvgState μ p p' ρ X) (hY : IsAvgState μ p p' ρ Y) : X = Y := by
  have h1 : ∀ M : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, M.PosSemidef →
      (M * (X - Y)).trace.re = 0 := fun M hM => by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hX.2 M hM, hY.2 M hM, sub_self]
  have h2 : ((X - Y) * (X - Y)).trace.re = 0 := by
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, h1 X hX.1, h1 Y hY.1, sub_self]
  have hD : (X - Y)ᴴ = X - Y := by
    rw [conjTranspose_sub, hX.1.isHermitian.eq, hY.1.isHermitian.eq]
  have h3 : ((X - Y)ᴴ * (X - Y)).trace.re = 0 := by
    rw [hD]
    exact h2
  have h4 := (posSemidef_conjTranspose_mul_self (X - Y)).trace_nonneg
  have h5 : ((X - Y)ᴴ * (X - Y)).trace = 0 := Complex.ext (h3.trans Complex.zero_re.symm) (Complex.le_def.1 h4).2.symm
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h5)

/-- The averaged state for the law of a schedule is the output of the circuit channel. -/
theorem isAvgState_lawAvg {L : ℕ} (S : Fin L → Edge n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) :
    IsAvgState (lawAvg (q := q) S) p p' ρ (chanList p p' α (List.ofFn S) ρ) := by
  refine ⟨posSemidef_chanList p p' α _ hρ, fun M _ => ?_⟩
  rw [← circChan_eq_chanList]
  symm
  exact integral_re_trace_mul (gateMeasure q L) M (fun g => (parRep p p' (circuit S g) ⊗ₖ
    (1 : Matrix α α ℂ)) * ρ * (parRep p p' (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ) fun i j =>
    integrable_gate_of_continuous ((continuous_circConj p p' α S ρ).matrix_elem i j)

/-- The output state of the queries `R_{p,p'}(U) ⊗ 1` on the input `ρ`. -/
def outState (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (U : UG (Reg n q)) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
    (parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))ᴴ

theorem continuous_outState (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Continuous fun U : UG (Reg n q) => outState ρ U := by
  have h0 : Continuous fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ) := continuous_subtype_val
  have h := continuous_kron_one (α := α) (continuous_parRep p p' h0)
  unfold outState
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

theorem posSemidef_outState {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef)
    (U : UG (Reg n q)) : (outState ρ U).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

theorem trace_outState (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (U : UG (Reg n q)) :
    (outState ρ U).trace = ρ.trace := by
  unfold outState
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (parRep_kron_one_mem p p' α U.2), Matrix.one_mul]

/-- The averaged state for Haar measure is the global twirl of the input. -/
theorem isAvgState_haarCE {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) :
    IsAvgState (haarLaw (n := n) (q := q)) p p' ρ (haarCE p p' α ρ) := by
  refine ⟨(isCondExp_haarCE p p' α).posSemidef _ hρ, fun M _ => ?_⟩
  symm
  exact integral_re_trace_mul (haar (Reg n q)) M (fun U : UG (Reg n q) => outState ρ U) fun i j =>
    integrable_haar_of_continuous ((continuous_outState ρ).matrix_elem i j)

/-- The averaged state exists for the law of every random unitary, and has the trace of the input. -/
theorem exists_isAvgState {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (A : X → UG (Reg n q)) (hA : Measurable A) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosSemidef) :
    ∃ Z, IsAvgState (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m) p p' ρ Z ∧ Z.trace = ρ.trace := by
  have hprob : IsProbabilityMeasure (m.map A) := by
    constructor
    rw [Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc := continuous_outState ρ
  refine ⟨Rqc.mint (m.map A) fun U : UG (Reg n q) => outState ρ U,
    ⟨Rqc.posSemidef_mint hc fun U => posSemidef_outState hρ U, fun M _ => ?_⟩, ?_⟩
  · have hM0 : Continuous fun U : UG (Reg n q) => M * outState ρ U := continuous_const.matrix_mul hc
    have hM : Continuous fun U : UG (Reg n q) => (M * outState ρ U).trace.re :=
      Complex.continuous_re.comp hM0.matrix_trace
    have e1 : ∫ U, (M * outState ρ U).trace.re ∂(m.map A) =
        (M * Rqc.mint (m.map A) fun U : UG (Reg n q) => outState ρ U).trace.re :=
      integral_re_trace_mul (m.map A) M (fun U : UG (Reg n q) => outState ρ U) fun i j =>
        Rqc.integrable_of_continuous _ (hc.matrix_elem i j)
    have e2 : ∫ U, (M * outState ρ U).trace.re ∂(m.map A) = ∫ x, (M * outState ρ (A x)).trace.re ∂m :=
      integral_map hA.aemeasurable hM.aestronglyMeasurable
    exact e1.symm.trans e2
  · rw [Rqc.trace_mint hc]
    simp only [trace_outState, integral_const, probReal_univ, one_smul]

/-- The parallel error bounds the effect distance of the averaged states (the test `{M, 1 − M}`). -/
theorem effClose_of_isAvgState {μ : Avg n q} {η : ℝ} (h : ParErrLe μ p p' η)
    {ρ X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : IsAvgState μ p p' ρ X) (hY : IsAvgState (haarLaw (n := n) (q := q)) p p' ρ Y)
    (hXY : X.trace = Y.trace) : EffClose X Y η := by
  intro M hM hM1
  have key : ∀ N : Bool → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, (∀ o, (N o).PosSemidef) →
      ∑ o, N o = 1 → ∑ o, |(N o * X).trace.re - (N o * Y).trace.re| ≤ 2 * η := by
    intro N hN hs
    let t : ParTest n q p p' α Bool := ⟨ρ, hρ, htr, N, hN, hs⟩
    have h1 : (1 / 2 : ℝ) * ∑ o, |μ (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ η :=
      h α Bool t
    have h2 : ∑ o, |μ (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| =
        ∑ o, |(N o * X).trace.re - (N o * Y).trace.re| := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have e1 : (N o * X).trace.re = μ (fun U => parProb t U o) := hX.2 (N o) (hN o)
      have e2 : (N o * Y).trace.re = haarLaw (fun U => parProb t U o) := hY.2 (N o) (hN o)
      rw [e1, e2]
    rw [h2] at h1
    linarith only [h1]
  have h3 := abs_effect_le_of_povm hXY key hM hM1
  linarith only [h3]

end State

/-! ## From the trace-distance error -/

/-- **From the trace-distance error, without loss.** `μ` is the law of a random unitary matrix. -/
theorem parOvlLe_of_parErrLe {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (A : X → UG (Reg n q)) (hA : Measurable A) {p p' : ℕ} {η : ℝ}
    (h : ParErrLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m) p p' η) :
    ParOvlLe (fun f => ∫ x, f (A x : Matrix (Reg n q) (Reg n q) ℂ) ∂m) p p' η := by
  intro α _ _ ρ hρ htr
  obtain ⟨Z, hZ, hZt⟩ := exists_isAvgState (p := p) (p' := p') m A hA hρ
  have hY := isAvgState_haarCE hρ
  have ht : Z.trace = (haarCE p p' α ρ).trace := by rw [hZt, (isCondExp_haarCE p p' α).trace]
  exact ⟨Z, haarCE p p' α ρ, hZ, hY, OvlClose.of_effClose hZ.1 hY.1 (effClose_of_isAvgState h hρ htr hZ hY ht)⟩

/-- The trace-distance error bounds the overlap error, for the law of a schedule. -/
theorem aOvlLe_of_aFwdLe_lawAvg {a : ℕ} (S : Fin a → Edge n) {k : ℕ} {η : ℝ}
    (h : AFwdLe (lawAvg (q := q) S) k η) : AOvlLe (lawAvg (q := q) S) k η := by
  intro p p' hpp α _ _ ρ hρ htr
  have hX := isAvgState_lawAvg S hρ
  have hY := isAvgState_haarCE hρ
  have ht : (chanList p p' α (List.ofFn S) ρ).trace = (haarCE p p' α ρ).trace := by
    rw [trace_chanList, (isCondExp_haarCE p p' α).trace]
  exact ⟨chanList p p' α (List.ofFn S) ρ, haarCE p p' α ρ, hX, hY,
    OvlClose.of_effClose hX.1 hY.1 (effClose_of_isAvgState (h p p' hpp) hρ htr hX hY ht)⟩

/-- The trace-distance error bounds the overlap error, for the inverse law of a schedule. -/
theorem aOvlLe_of_aFwdLe_lawInvAvg {a : ℕ} (S : Fin a → Edge n) {k : ℕ} {η : ℝ}
    (h : AFwdLe (lawInvAvg (q := q) S) k η) : AOvlLe (lawInvAvg (q := q) S) k η := by
  rw [lawInvAvg_eq_lawAvg_rev] at h ⊢
  exact aOvlLe_of_aFwdLe_lawAvg (rev S) h

/-! ## Circuit channels -/

/-- The overlap error of the law of a schedule is the closeness of the output states of its channel and of the global
twirl, on all input states. -/
theorem parOvlLe_lawAvg_iff {L : ℕ} (S : Fin L → Edge n) {p p' : ℕ} {η : ℝ} :
    ParOvlLe (lawAvg (q := q) S) p p' η ↔
      ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
        ρ.PosSemidef → ρ.trace = 1 → OvlClose (chanList p p' α (List.ofFn S) ρ) (haarCE p p' α ρ) η := by
  constructor
  · intro h α _ _ ρ hρ htr
    obtain ⟨X, Y, hX, hY, hXY⟩ := h α ρ hρ htr
    have e1 : X = chanList p p' α (List.ofFn S) ρ := isAvgState_unique hX (isAvgState_lawAvg S hρ)
    have e2 : Y = haarCE p p' α ρ := isAvgState_unique hY (isAvgState_haarCE hρ)
    rw [e1, e2] at hXY
    exact hXY
  · intro h α _ _ ρ hρ htr
    exact ⟨chanList p p' α (List.ofFn S) ρ, haarCE p p' α ρ, isAvgState_lawAvg S hρ, isAvgState_haarCE hρ,
      h α ρ hρ htr⟩

/-- From the closeness of the output states of the circuit channel. -/
theorem parOvlLe_lawAvg_of_chan (l : List (Edge n)) {p p' : ℕ} {η : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      ρ ∈ Rqc.stateSet (PReg n q p p' × α) → OvlClose (chanList p p' α l ρ) (haarCE p p' α ρ) η) :
    ParOvlLe (lawAvg (q := q) l.get) p p' η := by
  refine (parOvlLe_lawAvg_iff l.get).2 fun α _ _ ρ hρ htr => ?_
  rw [List.ofFn_get]
  exact h α ρ ⟨hρ, by rw [htr, Complex.one_re]⟩

/-! ## More gates -/

/-- Gates before `S` do not increase the overlap error. -/
theorem aOvlLe_cat_left {a b : ℕ} (B : Fin b → Edge n) (S : Fin a → Edge n) {k : ℕ} {η : ℝ}
    (h : AOvlLe (lawAvg (q := q) S) k η) : AOvlLe (lawAvg (q := q) (cat B S)) k η := by
  intro p p' hpp
  have h1 := (parOvlLe_lawAvg_iff S).1 (h p p' hpp)
  refine (parOvlLe_lawAvg_iff (cat B S)).2 fun α _ _ ρ hρ htr => ?_
  have h2 := h1 α (chanList p p' α (List.ofFn B) ρ) (posSemidef_chanList p p' α _ hρ)
    (by rw [trace_chanList, htr])
  rw [haarCE_chanList] at h2
  rw [chanList_ofFn_cat]
  exact h2

/-- For the inverse law, gates after `S` do not increase the overlap error. -/
theorem aOvlLe_inv_cat_right {a b : ℕ} (S : Fin a → Edge n) (B : Fin b → Edge n) {k : ℕ} {η : ℝ}
    (h : AOvlLe (lawInvAvg (q := q) S) k η) : AOvlLe (lawInvAvg (q := q) (cat S B)) k η := by
  rw [lawInvAvg_eq_lawAvg_rev] at h ⊢
  intro p p' hpp
  have h1 := (parOvlLe_lawAvg_iff (rev S)).1 (h p p' hpp)
  refine (parOvlLe_lawAvg_iff (rev (cat S B))).2 fun α _ _ ρ hρ htr => ?_
  have h2 := h1 α (chanList p p' α (List.ofFn B).reverse ρ) (posSemidef_chanList p p' α _ hρ)
    (by rw [trace_chanList, htr])
  rw [chanList_ofFn_rev, haarCE_chanList] at h2
  have e : (List.ofFn (cat S B)).reverse = (List.ofFn B).reverse ++ (List.ofFn S).reverse := by
    rw [show List.ofFn (cat S B) = List.ofFn S ++ List.ofFn B from List.ofFn_fin_append S B, List.reverse_append]
  rw [chanList_ofFn_rev, e, chanList_append]
  exact h2

end StrongKDesign

end
