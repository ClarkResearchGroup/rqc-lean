import Misc.AdaptiveTests.TesterRepresent
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# Every adaptive experiment on a word is a family of testers

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), §3.1, eqs. (3.2)–(3.4): the outcome probabilities of an
adaptive experiment `c : KComb n q r α κ Ω` (`Designs/Model/ErrorStatement.lean`) on the word `w` are

  `kProb w c U o = re Tr(T_o · J_w(U))`,   `J_w(U) = wordLink w U` (Eisert (3.2)),

with testers `T_o = kTester c o` that depend on the experiment only, not on `U` or on the word. The identity holds
for every matrix `U`, not only unitaries. The sum `∑_{o ∈ s} T_o` over any set of outcomes is a tester, and the sum
over all outcomes is a co-strategy. This is the easy direction of the equivalence between the `KComb` form of
`WordErrLe` and its tester form; the converse is `exists_kComb_of_isTester` (`Sandwich/Realize.lean`).

The proof is the core result `trace_mul_seqOutput` (`Misc/AdaptiveTests/TesterRepresent.lean`), since the output state
`kOutput w c U` is the sequential output `seqOutput c.ρ c.K (fun j => (w j).apply U)` by definition.

## Main results

* `kProb_eq_trace_kTester : kProb w c U o = (kTester c o * wordLink w U).trace.re`;
* `isTester_sum_kTester`, `isTester_kTester`, `isCoStrategy_sum_kTester`;
* `exists_tester_kProb`: the three statements above with the testers existentially quantified.
-/

open Matrix Rqc
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q r : ℕ} {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- The tester of the outcome `o` of the experiment `c`: `combTester c.ρ c.K (c.M o)` on the wires
`Fin r → Reg × Reg` (`(output, input)` per query). -/
def kTester (c : KComb n q r α κ Ω) (o : Ω) : Matrix (Wires (Reg n q) (Reg n q) r) (Wires (Reg n q) (Reg n q) r) ℂ :=
  combTester c.ρ c.K (c.M o)

/-- `Tr(F · kOutput w c U) = Tr(combTester c.ρ c.K F · J_w(U))` for every operator `F` and every matrix `U`. -/
theorem trace_mul_kOutput (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ)
    (F : Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    (F * kOutput w c U).trace = (combTester c.ρ c.K F * wordLink w U).trace :=
  trace_mul_seqOutput c.ρ c.K F fun j => (w j).apply U

/-- **Outcome probabilities are tester values.** `kProb w c U o = re Tr(T_o · J_w(U))` for every matrix `U`. -/
theorem kProb_eq_trace_kTester (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb w c U o = (kTester c o * wordLink w U).trace.re := by
  rw [kProb, trace_mul_kOutput]
  rfl

/-- The sum of the testers over any set of outcomes is a tester. -/
theorem isTester_sum_kTester (c : KComb n q r α κ Ω) (s : Finset Ω) : IsTester r (∑ o ∈ s, kTester c o) := by
  classical
  unfold kTester
  rw [← combTester_sum]
  refine isTester_combTester c.ρ_psd c.ρ_trace c.K c.K_tp (posSemidef_sum s fun o _ => c.M_psd o) ?_
  have h : (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) - ∑ o ∈ s, c.M o = ∑ o ∈ sᶜ, c.M o := by
    rw [← c.M_sum, ← Finset.sum_add_sum_compl s, add_sub_cancel_left]
  rw [h]
  exact posSemidef_sum _ fun o _ => c.M_psd o

/-- The tester of each outcome is a tester. -/
theorem isTester_kTester (c : KComb n q r α κ Ω) (o : Ω) : IsTester r (kTester c o) := by
  simpa using isTester_sum_kTester c {o}

/-- The testers of all outcomes sum to a co-strategy. -/
theorem isCoStrategy_sum_kTester (c : KComb n q r α κ Ω) : IsCoStrategy r (∑ o, kTester c o) := by
  unfold kTester
  rw [← combTester_sum, c.M_sum]
  exact isCoStrategy_combTester_one c.ρ_psd c.ρ_trace c.K c.K_tp

/-- **Every adaptive experiment is a family of testers** (Eisert §3.1). For an experiment `c` there are operators
`T_o` on the wires of `r` queries, independent of `U` and of the word, such that every partial sum `∑_{o ∈ s} T_o` is a
tester, the total sum is a co-strategy, and `kProb w c U o = re Tr(T_o · J_w(U))` for every word `w`, every matrix
`U` and every outcome `o`. -/
theorem exists_tester_kProb (c : KComb n q r α κ Ω) :
    ∃ T : Ω → Matrix (Wires (Reg n q) (Reg n q) r) (Wires (Reg n q) (Reg n q) r) ℂ,
      (∀ s : Finset Ω, IsTester r (∑ o ∈ s, T o)) ∧ IsCoStrategy r (∑ o, T o) ∧
        ∀ (w : Word r) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω),
          kProb w c U o = (T o * wordLink w U).trace.re :=
  ⟨kTester c, isTester_sum_kTester c, isCoStrategy_sum_kTester c, fun w U o => kProb_eq_trace_kTester w c U o⟩

end StrongKDesign
