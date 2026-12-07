import RqcLean.Channel.Dilation
import StrongDesign.MeasurableStatement
import StrongDesign.RandomSame
import StrongDesign.ProofStrong
import StrongDesign.Wall
import StrongDesign.BlockFree
import StrongDesign.TheoremVCor
import StrongDesign.TheoremVHypercube
import StrongDesign.ProofRandomStrong

/-!
# Strong 2-designs in measurable error: proofs

Proofs of the statements of `StrongDesign/MeasurableStatement.lean` (note `note/measurable_error.md`).

* `dilExp c B`: for a comb `c` and a set `B` of outcomes, the `Experiment` with ancilla `α ⊕ α × κ`, input
  `dilState ρ`, unitary `dilU K` and effect `dilEffect (∑_{o ∈ B} M_o)` (`RqcLean/Channel/Dilation.lean`);
  `accept_dilExp`: its acceptance probability is `∑_{o ∈ B} P(o)` for every matrix `U`.
* `half_sum_abs_le`: `(1/2) ∑ |dₒ| ≤ ε` once `|∑_{o ∈ B} dₒ| ≤ ε` for every `B` (take `B = {dₒ ≥ 0}` and its
  complement).
* `measErr_le_of_advantage`, `annMeasErr_le_of_annAdvantage`: the transfer; `measErr_toComb`: an `Experiment` as a
  comb with one Kraus operator and two outcomes has measurable error equal to its advantage.
* `measurableEquivalence`, `annMeasurableReduction` and the nine strong-design theorems in measurable error.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## The dilated experiment -/

section Dil

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]

/-- The experiment of a comb `c` that accepts on the outcomes `B`: ancilla `α ⊕ α × κ`, the unitary dilation of
the channel of `c` between the queries. -/
def dilExp (c : Comb n q α κ Ω) (B : Finset Ω) : Experiment n q (α ⊕ α × κ) where
  ρ := Rqc.dilState κ c.ρ
  ρ_psd := Rqc.posSemidef_dilState c.ρ_psd
  ρ_trace := by rw [Rqc.trace_dilState, c.ρ_trace]
  V := Rqc.dilU c.K
  V_unitary := Rqc.dilU_mem_unitary c.K_tp
  E := Rqc.dilEffect κ (∑ o ∈ B, c.M o)
  E_psd := Rqc.posSemidef_dilEffect (posSemidef_sum B fun o _ => c.M_psd o)
  E_le_one := by
    classical
    refine Rqc.posSemidef_one_sub_dilEffect ?_
    rw [← c.M_sum, ← Finset.sum_add_sum_compl B c.M, add_sub_cancel_left]
    exact posSemidef_sum _ fun o _ => c.M_psd o

theorem accept_dilExp (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (B : Finset Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    accept Q₁ Q₂ (dilExp c B) U = ∑ o ∈ B, combProb Q₁ Q₂ c U o := by
  simp only [accept, output, dilExp]
  rw [Rqc.trace_dilation]
  simp only [combProb, combOutput, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_comm

theorem combProb_eq_accept (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (o : Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    combProb Q₁ Q₂ c U o = accept Q₁ Q₂ (dilExp c {o}) U := by
  rw [accept_dilExp, Finset.sum_singleton]

theorem integrable_combProb_circuit (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (o : Ω) {L : ℕ} (S : Fin L → Edge n) :
    Integrable (fun g => combProb Q₁ Q₂ c (circuit S g) o) (gateMeasure q L) := by
  simp_rw [combProb_eq_accept Q₁ Q₂ c o]
  exact integrable_gate_of_continuous (continuous_accept Q₁ Q₂ _ (continuous_circuit S))

theorem integrable_combProb_haar (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (o : Ω) :
    Integrable (fun U : UG (Reg n q) => combProb Q₁ Q₂ c (U : Matrix (Reg n q) (Reg n q) ℂ) o)
      (haar (Reg n q)) := by
  simp_rw [combProb_eq_accept Q₁ Q₂ c o]
  exact integrable_haar_of_continuous (continuous_accept Q₁ Q₂ _
    (Ψ := fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)) continuous_subtype_val)

theorem sum_integral_combProb_circuit (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (B : Finset Ω) {L : ℕ}
    (S : Fin L → Edge n) :
    ∑ o ∈ B, ∫ g, combProb Q₁ Q₂ c (circuit S g) o ∂gateMeasure q L =
      ∫ g, accept Q₁ Q₂ (dilExp c B) (circuit S g) ∂gateMeasure q L := by
  rw [← integral_finsetSum B fun o _ => integrable_combProb_circuit Q₁ Q₂ c o S]
  simp_rw [accept_dilExp]

theorem sum_integral_combProb_haar (Q₁ Q₂ : Query) (c : Comb n q α κ Ω) (B : Finset Ω) :
    ∑ o ∈ B, ∫ U : UG (Reg n q), combProb Q₁ Q₂ c (U : Matrix (Reg n q) (Reg n q) ℂ) o ∂haar (Reg n q) =
      ∫ U : UG (Reg n q), accept Q₁ Q₂ (dilExp c B) (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q) := by
  rw [← integral_finsetSum B fun o _ => integrable_combProb_haar Q₁ Q₂ c o]
  simp_rw [accept_dilExp]

end Dil

/-! ## Total variation through subset sums -/

theorem half_sum_abs_le {Ω : Type*} [Fintype Ω] (d : Ω → ℝ) (ε : ℝ)
    (h : ∀ B : Finset Ω, |∑ o ∈ B, d o| ≤ ε) : (1 / 2) * ∑ o, |d o| ≤ ε := by
  classical
  set P := Finset.univ.filter fun o => 0 ≤ d o
  set N := Finset.univ.filter fun o => ¬ 0 ≤ d o
  have hs : ∑ o, |d o| = ∑ o ∈ P, d o - ∑ o ∈ N, d o := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun o => 0 ≤ d o), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun o ho => abs_of_nonneg (Finset.mem_filter.mp ho).2
    · exact Finset.sum_congr rfl fun o ho => abs_of_neg (not_le.mp (Finset.mem_filter.mp ho).2)
  have h1 := abs_le.mp (h P)
  have h2 := abs_le.mp (h N)
  rw [hs]
  linarith [h1.2, h2.1]

/-! ## The transfer -/

section Transfer

variable {L : ℕ} (S : Fin L → Edge n) (Q₁ Q₂ : Query) {ε : ℝ}

theorem measErr_le_of_advantage
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε)
    {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω) : measErr S Q₁ Q₂ c ≤ ε := by
  unfold measErr tv
  refine half_sum_abs_le _ ε fun B => ?_
  rw [Finset.sum_sub_distrib, sum_integral_combProb_circuit, sum_integral_combProb_haar]
  exact h _ (dilExp c B)

/-- An experiment as a comb: one Kraus operator `V`, outcomes `E` (`true`) and `1 − E` (`false`). -/
def Experiment.toComb {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) : Comb n q α Unit Bool where
  ρ := x.ρ
  ρ_psd := x.ρ_psd
  ρ_trace := x.ρ_trace
  K := fun _ => x.V
  K_tp := by
    simp [(Rqc.mem_unitary_iff_conjTranspose.mp x.V_unitary).1]
  M := fun b => if b then x.E else 1 - x.E
  M_psd := fun b => by cases b <;> simp [x.E_psd, x.E_le_one]
  M_sum := by simp

theorem combProb_toComb {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (b : Bool) :
    combProb Q₁ Q₂ x.toComb U b = if b then accept Q₁ Q₂ x U else accept Q₁ Q₂ x.compl U := by
  cases b <;> simp [combProb, combOutput, accept, output, Experiment.toComb, Experiment.compl]

theorem measErr_toComb {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    measErr S Q₁ Q₂ x.toComb = advantage S Q₁ Q₂ x := by
  unfold measErr tv advantage
  rw [Fintype.sum_bool]
  simp only [combProb_toComb, ite_true, Bool.false_eq_true, ite_false]
  rw [integral_accept_compl_circuit, integral_accept_compl_haar]
  rw [show ∀ a b : ℝ, (1 - a) - (1 - b) = -(a - b) by intros; ring, abs_neg]
  ring

end Transfer

theorem measurableEquivalence : MeasurableEquivalence := by
  intro n q L S Q₁ Q₂ ε
  constructor
  · intro h α κ Ω _ _ _ _ _ c
    exact measErr_le_of_advantage S Q₁ Q₂ h c
  · intro h α _ _ x
    rw [← measErr_toComb]
    exact h α Unit Bool x.toComb

theorem annMeasErr_le_of_annAdvantage [NeZero q] (w : Edge n → ℝ) (T : ℕ) (Q₁ Q₂ : Query) {ε : ℝ}
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε)
    {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω) : annMeasErr w T Q₁ Q₂ c ≤ ε := by
  unfold annMeasErr tv
  refine half_sum_abs_le _ ε fun B => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_comm, sum_integral_combProb_haar]
  simp_rw [← Finset.mul_sum, sum_integral_combProb_circuit]
  exact h _ (dilExp c B)

theorem annMeasurableReduction : AnnMeasurableReduction := by
  intro n q _ w T Q₁ Q₂ ε h α κ Ω _ _ _ _ _ c
  exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂ h c

/-- An advantage bound for every query pair is a measurable-error bound. -/
theorem measErrLe_of_advantage {L : ℕ} {S : Fin L → Edge n} {ε : ℝ}
    (h : ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      advantage S Q₁ Q₂ x ≤ ε) : MeasErrLe (q := q) S ε := by
  intro Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact measErr_le_of_advantage S Q₁ Q₂ (h Q₁ Q₂) c

/-! ## Strong designs in measurable error -/

theorem strongDesignTheoremMeas : StrongDesignTheoremMeas := by
  intro n q _ L R S f ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignTheorem n q L R S f ε h1 h2 h3 h4 h5 h6 h7)

theorem strongDesignUniversalMeas : StrongDesignUniversalMeas := by
  intro n q _ L R S ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignUniversal n q L R S ε h1 h2 h3 h4 h5 h6 h7)

theorem strongDesignGridMeas : StrongDesignGridMeas := by
  intro L q M R _ S ε h1 h2 h3 h4 h5 h6
  exact measErrLe_of_advantage (strongDesignGrid L q M R S ε h1 h2 h3 h4 h5 h6)

theorem strongDesignBoundedDegreeMeas : StrongDesignBoundedDegreeMeas := by
  intro n q _ G _ Δ lam ε L R S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact measErrLe_of_advantage
    (strongDesignBoundedDegree n q G Δ lam ε L R S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

theorem strongDesignWallMeas : StrongDesignWallMeas := by
  intro n q _ L R S W Bw ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignWall n q L R S W Bw ε h1 h2 h3 h4 h5 h6 h7)

theorem strongDesignBlockFreeMeas : StrongDesignBlockFreeMeas := by
  intro n q _ L S ε h1 h2 h3 h4 h5
  exact measErrLe_of_advantage (strongDesignBlockFree n q L S ε h1 h2 h3 h4 h5)

theorem strongDesignExpansionMeas : StrongDesignExpansionMeas := by
  intro n q _ L R S h ε h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact measErrLe_of_advantage (strongDesignExpansion n q L R S h ε h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem strongDesignHypercubeMeas : StrongDesignHypercubeMeas := by
  intro d q _ L R S ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignHypercube d q L R S ε h1 h2 h3 h4 h5 h6 h7)

theorem strongDesignRandomEdgeMeas : StrongDesignRandomEdgeMeas := by
  intro n q _ w chat ε h1 h2 h3 h4 h5 h6 h7 h8 T h9 h10 Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂
    (strongDesignRandomEdge n q w chat ε h1 h2 h3 h4 h5 h6 h7 h8 T h9 h10 Q₁ Q₂) c

theorem strongDesignRandomEdgeDegMeas : StrongDesignRandomEdgeDegMeas := by
  intro n q _ G _ w Δ lam wmin ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 T h13 h14 Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂
    (strongDesignRandomEdgeDeg n q G w Δ lam wmin ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 T h13 h14 Q₁ Q₂) c

end StrongDesign
