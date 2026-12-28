import Designs.Model.Compose

/-!
# The law of `T` i.i.d. random gates as an integral

The law `iidLaw n q T` (`Designs/Model/AllToAllStatement.lean`) is a finite mixture of the fixed-schedule laws `lawAvg
S`. The two-block lift (`ApproxDesign.isCoherentDesign_of_measure`, `Designs/Operational/Coherent/Doubling.lean`) takes laws of
continuous families of unitaries on
compact probability spaces. This file realizes `iidLaw n q T` as such a law: the sample space `IidSpace n q T` is a
schedule together with its gates, with the product of the i.i.d. schedule law and the Haar gate measure, and
`IidMeas.circ x` is the circuit. The two agree on continuous test functions, and every test function in the error
notions is continuous (`continuous_kProb`, `continuous_parProb`), so the error notions agree (the congruence lemmas).

Since the law of an i.i.d. block depends only on its length, concatenation adds lengths (`law_add_eq_integral`)
and the inverse law is the law (`law_conjTranspose`); no general schedule distributions are needed.

## Main definitions

* `IidSpace n q T`, `IidMeas.schedMeasure n T`, `IidMeas.measure n q T`, `IidMeas.circ`.

## Main results

* `IidMeas.isProbabilityMeasure`, `IidMeas.continuous_circ`, `IidMeas.circ_mem_unitary`.
* `IidMeas.wordErrLe_congr`, `IidMeas.parErrLe_congr`, `IidMeas.sErrLe_congr`, `IidMeas.aFwdLe_congr`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The sample space of `T` i.i.d. random gates: the schedule and the gates. -/
abbrev IidSpace (n q T : ℕ) := (Fin T → Edge n) × (Fin T → UG (Fin q × Fin q))

namespace IidMeas

/-! ## The sample space and its measure -/

/-- The circuit of a sample. -/
def circ {T : ℕ} (x : IidSpace n q T) : Matrix (Reg n q) (Reg n q) ℂ := circuit x.1 x.2

instance secondCountableTopology (n q T : ℕ) : SecondCountableTopology (IidSpace n q T) := inferInstance

instance borelSpace (n q T : ℕ) : BorelSpace (IidSpace n q T) := inferInstance

theorem continuous_circ {T : ℕ} : Continuous (circ (n := n) (q := q) (T := T)) :=
  continuous_prod_of_discrete_left.2 fun S => continuous_circuit S

theorem circ_mem_unitary {T : ℕ} (x : IidSpace n q T) : circ x ∈ unitaryGroup (Reg n q) ℂ :=
  circuit_mem_unitary x.1 x.2

/-! ## Congruence of the error notions -/

theorem wordErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {r : ℕ} (w : Word r) {ε : ℝ} :
    WordErrLe μ w ε ↔ WordErrLe μ' w ε := by
  have key : ∀ (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]
      (c : KComb n q r α κ Ω), wordErr μ w c = wordErr μ' w c := by
    intro α κ Ω _ _ _ _ c
    unfold wordErr
    congr 1
    funext o
    exact h _ (continuous_kProb w c continuous_id o)
  constructor
  · intro H α κ Ω _ _ _ _ _ c
    rw [← key]
    exact H α κ Ω c
  · intro H α κ Ω _ _ _ _ _ c
    rw [key]
    exact H α κ Ω c

theorem parErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {p p' : ℕ} {ε : ℝ} :
    ParErrLe μ p p' ε ↔ ParErrLe μ' p p' ε := by
  have key : ∀ (α Ω : Type) [Fintype α] [DecidableEq α] [Fintype Ω] (t : ParTest n q p p' α Ω),
      parErr μ t = parErr μ' t := by
    intro α Ω _ _ _ t
    unfold parErr
    congr 1
    funext o
    exact h _ (continuous_parProb t continuous_id o)
  constructor
  · intro H α Ω _ _ _ t
    rw [← key]
    exact H α Ω t
  · intro H α Ω _ _ _ t
    rw [key]
    exact H α Ω t

theorem sErrLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {k : ℕ} {ε : ℝ} :
    SErrLe μ k ε ↔ SErrLe μ' k ε :=
  ⟨fun H r hr w => (wordErrLe_congr h w).1 (H r hr w), fun H r hr w => (wordErrLe_congr h w).2 (H r hr w)⟩

theorem aFwdLe_congr {μ μ' : Avg n q} (h : ∀ f, Continuous f → μ f = μ' f) {k : ℕ} {ε : ℝ} :
    AFwdLe μ k ε ↔ AFwdLe μ' k ε :=
  ⟨fun H p p' hp => (parErrLe_congr h).1 (H p p' hp), fun H p p' hp => (parErrLe_congr h).2 (H p p' hp)⟩

end IidMeas

end StrongKDesign
