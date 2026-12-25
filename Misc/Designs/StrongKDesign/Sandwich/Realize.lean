import Misc.AdaptiveTests.TesterRealize
import Designs.Model.ChoiAdaptive
import Misc.Designs.StrongKDesign.Sandwich.ParallelTest
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# Every tester on a word is an adaptive experiment (`KComb`)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.1 after (3.4) and §3.3: the operational distance of
two strategies is a supremum over testers `0 ⪯ T ⪯ N_r` (`IsTester r T`), while the audit surface `WordErrLe`
(`Designs/Model/ErrorStatement.lean`) quantifies over adaptive experiments `KComb`. Here every tester on the physical
wires of a word `w` (`Fin r → Reg × Reg`, `(output, input)` per round) is realized by a `KComb` with memory
`RealMem (Reg n q) (r + 1)` (a type in `Type`), two Kraus operators per channel and two outcomes: for every matrix
`U`, the probability of the outcome `true` is `Tr(T J_w(U))` with `J_w(U) = wordLink w U` (Eisert (3.2)).
Consequently `WordErrLe μ w ε` bounds the acceptance bias of every tester (`abs_sub_le_of_wordErrLe`), which is the
form in which §3.3 uses the outer strong-design hypothesis.

## Main results

* `kOutput_eq_seqOutput`: the output state of a `KComb` is the `seqOutput` of `Misc/AdaptiveTests/TesterRealize.lean`;
* `exists_kComb_of_isTester`: the realization;
* `abs_sub_le_of_wordErrLe`: `|E_μ Tr(T J_w(U)) − E_Haar Tr(T J_w(U))| ≤ ε` for every tester `T`.
-/

open Matrix MeasureTheory Rqc
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

theorem kOutput_eq_seqOutput {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] {r : ℕ}
    (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    kOutput w c U = seqOutput c.ρ c.K (fun j => (w j).apply U) := rfl

variable [Nonempty (StrongDesign.Reg n q)]

/-- **Every tester is an adaptive experiment.** For a tester `0 ⪯ T ⪯ N_r` on the wires of `r` rounds and a word
`w`, there is an experiment `c` with memory `RealMem (Reg n q) (r + 1)` whose outcome `true` has probability
`Tr(T J_w(U))` for every matrix `U`. -/
theorem exists_kComb_of_isTester {r : ℕ} (w : Word r)
    {T : Matrix (Wires (StrongDesign.Reg n q) (StrongDesign.Reg n q) r)
      (Wires (StrongDesign.Reg n q) (StrongDesign.Reg n q) r) ℂ} (hT : IsTester r T) :
    ∃ c : KComb n q r (RealMem (StrongDesign.Reg n q) (r + 1)) Bool Bool,
      ∀ U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ,
        kProb w c U true = (T * wordLink w U).trace.re := by
  obtain ⟨ρ, K, F, hρ, hρ1, hK, hF, hF1, hT⟩ := hT.exists_seqRealization
  let c : KComb n q r (RealMem (StrongDesign.Reg n q) (r + 1)) Bool Bool :=
    { ρ := ρ
      ρ_psd := hρ
      ρ_trace := hρ1
      K := K
      K_tp := hK
      M := fun o => cond o F (1 - F)
      M_psd := fun o => by
        -- the identity matrices of `KComb` and of the realization use different `DecidableEq` instances
        cases o
        · simp only [Bool.cond_false]; convert hF1
        · exact hF
      M_sum := by
        rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        convert add_sub_cancel F 1 }
  refine ⟨c, fun U => ?_⟩
  show (F * seqOutput ρ K (fun j => (w j).apply U)).trace.re = _
  rw [hT]
  rfl

/-- **Testers are controlled by `WordErrLe`.** If every experiment on the word `w` has error at most `ε` for `μ`
(half trace norm), then every tester `T` has acceptance bias at most `ε`:
`|E_μ Tr(T J_w(U)) − E_Haar Tr(T J_w(U))| ≤ ε`. -/
theorem abs_sub_le_of_wordErrLe {μ : Avg n q} (hμ : IsUnitaryAvg μ) {r : ℕ} {w : Word r} {ε : ℝ}
    (hε : WordErrLe μ w ε)
    {T : Matrix (Wires (StrongDesign.Reg n q) (StrongDesign.Reg n q) r)
      (Wires (StrongDesign.Reg n q) (StrongDesign.Reg n q) r) ℂ}
    (hT : IsTester r T) :
    |μ (fun U => (T * wordLink w U).trace.re) - haarLaw (fun U => (T * wordLink w U).trace.re)| ≤ ε := by
  obtain ⟨c, hc⟩ := exists_kComb_of_isTester w hT
  have hfc : Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
      (T * wordLink w U).trace.re := by
    have h := continuous_kProb w c (Ψ := fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => U)
      continuous_id true
    simp only [hc] at h
    exact h
  have htrue : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ, kProb w c U true = (T * wordLink w U).trace.re :=
    fun U _ => hc U
  have hfalse : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ,
      kProb w c U false = 1 - (T * wordLink w U).trace.re := by
    intro U hU
    have h := sum_kProb w c hU
    rw [Fintype.sum_bool, hc] at h
    linarith
  have e1 := hμ.1 _ _ htrue
  have e2 := (hμ.1 _ _ hfalse).trans (hμ.2 _ hfc)
  have e3 := isUnitaryAvg_haarLaw.1 _ _ htrue
  have e4 := (isUnitaryAvg_haarLaw.1 _ _ hfalse).trans (isUnitaryAvg_haarLaw.2 _ hfc)
  have h := hε (RealMem (StrongDesign.Reg n q) (r + 1)) Bool Bool c
  unfold wordErr tv at h
  rw [Fintype.sum_bool] at h
  beta_reduce at h
  rw [e1, e2, e3, e4] at h
  have habs : ∀ a b : ℝ, |1 - a - (1 - b)| = |a - b| := fun a b => by
    rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  rw [habs] at h
  linarith

end StrongKDesign
