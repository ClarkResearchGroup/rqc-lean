import Designs.TwoCopies.Criteria.RandomEdgeReduction
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge

/-!
# Acceptance probabilities of same-type experiments

For two forward or two backward queries the average output state is a real-linear function of the Choi matrix of the
circuit ensemble. The bounds from the sign-chain kernel (`Designs/TwoCopies/Criteria/SameKernel.lean`) use this map.

## Main results

* `outMap`, `outMap_posSemidef`: the average output state as a positive real-linear function of the Choi matrix;
* `choiS`, `choiH`: the Choi matrices of the ensemble of a schedule and of the Haar ensemble;
* `Experiment.compl`, `integral_accept_compl_circuit`, `integral_accept_compl_haar`: the complementary outcome `1 − E`;
* `integral_accept_circuit_mem`, `integral_accept_haar_mem`: acceptance probabilities lie in `[0, 1]`;
* `cover_toGateList`: a schedule that touches every site gives a gate list that touches every site.

The same-type bound for gates on independently sampled edges through the averaged kernel (`annAdvantage_same_le`) is in
`Misc/Designs/StrongDesign/RandomEdge/Same.lean`.
-/

open Matrix MeasureTheory Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The output as a linear function of the Choi matrix -/

section OutMap

theorem Pm_add {K T : Type*} (fw : Bool) (κ : T → K) (J J' : Matrix K K ℂ) :
    Pm fw κ (J + J') = Pm fw κ J + Pm fw κ J' := by
  unfold Pm; cases fw <;> ext i j <;> simp

theorem Pm_real_smul {K T : Type*} (fw : Bool) (κ : T → K) (r : ℝ) (J : Matrix K K ℂ) :
    Pm fw κ (r • J) = ((r : ℝ) : ℂ) • Pm fw κ J := by
  unfold Pm; cases fw <;> ext i j <;> simp [Complex.real_smul, Complex.conj_ofReal]

variable {B K T : Type*} [Fintype B] [Fintype K] [Fintype T]

theorem Phi_add (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (P P' : Matrix T T ℂ) :
    Phi N ρ (P + P') = Phi N ρ P + Phi N ρ P' := by
  simp [Phi, add_smul, Finset.sum_add_distrib]

/-- `J ↦ Phi N ρ (Pm fw κ J)`, real-linear in `J`. -/
def outMap (N : T → Matrix B B ℂ) (ρ : Matrix B B ℂ) (fw : Bool) (κ : T → K) :
    Matrix K K ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun J := Phi N ρ (Pm fw κ J)
  map_add' J J' := by rw [Pm_add, Phi_add]
  map_smul' r J := by
    rw [Pm_real_smul, Phi_smul, RingHom.id_apply, Complex.coe_smul]

theorem outMap_posSemidef (N : T → Matrix B B ℂ) {ρ : Matrix B B ℂ} (hρ : ρ.PosSemidef) (fw : Bool) (κ : T → K)
    {J : Matrix K K ℂ} (hJ : J.PosSemidef) : (outMap N ρ fw κ J).PosSemidef :=
  Phi_posSemidef N hρ (Pm_posSemidef fw κ hJ)

end OutMap

/-! ## From the Choi matrices to the acceptance probabilities -/

/-- The Choi matrix of the circuit ensemble of `S`. -/
abbrev choiS {L : ℕ} (S : Fin L → Edge n) :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  choi2 (n := n) (q := q) fun F => ∫ g, F (circuit S g) ∂gateMeasure q L

/-- The Choi matrix of the Haar ensemble. -/
abbrev choiH :
    Matrix ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ((Reg n q × Reg n q) × (Reg n q × Reg n q)) ℂ :=
  choi2 (n := n) (q := q) fun F => ∫ U, F (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

section Accept

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem continuous_accept (Q₁ Q₂ : Query) (x : Experiment n q α) {G : Type*} [TopologicalSpace G]
    {Ψ : G → Matrix (Reg n q) (Reg n q) ℂ} (hΨ : Continuous Ψ) :
    Continuous fun g => accept Q₁ Q₂ x (Ψ g) := by
  unfold accept
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul
    (continuous_matrix fun i j => continuous_output_entry Q₁ Q₂ x hΨ i j)).matrix_trace)

/-- The experiment with the complementary outcome `1 − E`. -/
def Experiment.compl (x : Experiment n q α) : Experiment n q α where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  V := x.V
  V_unitary := x.V_unitary
  E := 1 - x.E
  E_psd := x.E_le_one
  E_le_one := by simpa using x.E_psd

theorem accept_compl (Q₁ Q₂ : Query) (x : Experiment n q α) {U : Matrix (Reg n q) (Reg n q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg n q) (Reg n q) ℂ)) :
    accept Q₁ Q₂ x.compl U = 1 - accept Q₁ Q₂ x U := by
  have ho : output Q₁ Q₂ x.compl U = output Q₁ Q₂ x U := rfl
  have ht := output_trace Q₁ Q₂ x hU
  unfold accept
  rw [ho]
  change ((1 - x.E) * output Q₁ Q₂ x U).trace.re = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht, Complex.sub_re, Complex.one_re]

theorem integral_accept_compl_circuit (Q₁ Q₂ : Query) (x : Experiment n q α) {L : ℕ} (S : Fin L → Edge n) :
    ∫ g, accept Q₁ Q₂ x.compl (circuit S g) ∂gateMeasure q L =
      1 - ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L := by
  simp_rw [accept_compl Q₁ Q₂ x (circuit_mem_unitary S _)]
  rw [integral_sub (integrable_const 1)
    (integrable_gate_of_continuous (continuous_accept Q₁ Q₂ x (continuous_circuit S)))]
  simp

theorem integral_accept_compl_haar (Q₁ Q₂ : Query) (x : Experiment n q α) :
    ∫ U : UG (Reg n q), accept Q₁ Q₂ x.compl (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) =
      1 - ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  simp_rw [accept_compl Q₁ Q₂ x (Subtype.prop _)]
  rw [integral_sub (integrable_const 1) (integrable_haar_of_continuous (continuous_accept Q₁ Q₂ x
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val))]
  simp

theorem integral_accept_circuit_mem (Q₁ Q₂ : Query) (x : Experiment n q α) {L : ℕ} (S : Fin L → Edge n) :
    0 ≤ ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L ∧
      ∫ g, accept Q₁ Q₂ x (circuit S g) ∂gateMeasure q L ≤ 1 := by
  have h1 := integral_accept_compl_circuit Q₁ Q₂ x S
  have h0 : ∀ y : Experiment n q α, 0 ≤ ∫ g, accept Q₁ Q₂ y (circuit S g) ∂gateMeasure q L :=
    fun y => integral_nonneg fun g => accept_nonneg Q₁ Q₂ y _
  have := h0 x.compl
  exact ⟨h0 x, by linarith⟩

theorem integral_accept_haar_mem (Q₁ Q₂ : Query) (x : Experiment n q α) :
    0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ∧
      ∫ U : UG (Reg n q), accept Q₁ Q₂ x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) ≤ 1 := by
  have h1 := integral_accept_compl_haar Q₁ Q₂ x
  have h0 : ∀ y : Experiment n q α,
      0 ≤ ∫ U : UG (Reg n q), accept Q₁ Q₂ y (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) :=
    fun y => integral_nonneg fun U => accept_nonneg Q₁ Q₂ y _
  have := h0 x.compl
  exact ⟨h0 x, by linarith⟩

end Accept

/-! ## Gate lists -/

/-- A schedule touching every site gives a gate list that touches every site. -/
theorem cover_toGateList {L : ℕ} {S : Fin L → Edge n} (h : EveryTouched S) (k : Fin n) :
    ∃ e ∈ toGateList S, k = e.fst ∨ k = e.snd := by
  obtain ⟨i, hi⟩ := h k
  refine ⟨toGate (S i), ?_, ?_⟩
  · simp only [toGateList, List.mem_reverse, List.mem_ofFn]
    exact ⟨i, rfl⟩
  · rcases hi with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

end StrongDesign
