import StrongKDesign.Bridge2
import StrongKDesign.Hyp
import StrongKDesign.Sandwich.Assembly2

/-!
# Assembly of the sandwiching bound, part (ii), and `OneSidedSandwich` (Eisert notes, §3.3)

Part (ii) of `OneSidedSandwich` (`StrongKDesign/Hyp.lean`): the last letter of the word is `U†` or `Uᵀ`. It
reduces to part (i) for `U† = B† V† A†`. Letters are exchanged by `flipQ` (`U ↔ U†`, `Uᵀ ↔ Ū`), so that
`(flipQ Q)(U†) = Q(U)`. An experiment on the word `w` for `U` is then the same experiment on the word `flipW w` for
`U†`, and the Haar measure is invariant under `U ↦ U†`.

## Main results

* `flipQ`, `flipW`: the letter exchange, with `flipQ_apply : (flipQ Q).apply Uᴴ = Q.apply U`, `kProb_flipW` and
  `wordLink_flipW`.
* `haarLaw_conjTranspose`: `E_Haar f(U†) = E_Haar f(U)`.
* `wordErrLe_flip`: `WordErrLe μ w ε` gives `WordErrLe μ† (flipW w) ε` for the law `μ†` of `U†`.
* `integral_prod_perm3`: exchanging the outer and inner factors of an iterated integral over three compact spaces.
* `wordErrLe_sandwich_adj`: **part (ii) of `OneSidedSandwich`**, with the constant `η + 2δ + 4√(2δ)`.
* `oneSidedSandwich`: **`OneSidedSandwich n q k` for all `n`, `q`, `k`**, with no hypothesis.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The letter exchange -/

/-- The letter exchange `U ↔ U†`, `Uᵀ ↔ Ū`: `(flipQ Q)(U†) = Q(U)`. -/
def flipQ : Query → Query
  | .fwd => .adj
  | .trans => .conj
  | .adj => .fwd
  | .conj => .trans

theorem flipQ_apply {ι : Type*} (Q : Query) (U : Matrix ι ι ℂ) : (flipQ Q).apply Uᴴ = Q.apply U := by
  cases Q <;> ext i j <;> simp [flipQ, Query.apply]

/-- The word with every letter exchanged. -/
def flipW {r : ℕ} (w : Word r) : Word r := fun j => flipQ (w j)

theorem flipW_apply {r : ℕ} (w : Word r) (j : Fin r) : flipW w j = flipQ (w j) := rfl

theorem wordLink_flipW {ι : Type*} {r : ℕ} (w : Word r) (U : Matrix ι ι ℂ) :
    wordLink (flipW w) Uᴴ = wordLink w U := by
  simp only [wordLink, flipW_apply, flipQ_apply]

section Experiments

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem kOutput_flipW {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kOutput (flipW w) c Uᴴ = kOutput w c U := by
  simp only [kOutput, queryStep, flipW_apply, flipQ_apply]

theorem kProb_flipW {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb (flipW w) c Uᴴ o = kProb w c U o := by
  simp only [kProb, kOutput_flipW]

end Experiments

/-! ## Inversion -/

/-- The Haar law is invariant under `U ↦ U†`. -/
theorem haarLaw_conjTranspose (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    haarLaw (fun U => f Uᴴ) = haarLaw f := by
  unfold haarLaw
  exact integral_inv_eq_self (fun U : UG (Reg n q) => f (U : Matrix (Reg n q) (Reg n q) ℂ)) (haar (Reg n q))

/-- **Inversion of experiments.** If every experiment on `w` has error at most `ε` for `μ`, then every experiment on
`flipW w` has error at most `ε` for the law of `U†`, `U ∼ μ`. -/
theorem wordErrLe_flip {μ : Avg n q} {r : ℕ} {w : Word r} {ε : ℝ} (h : WordErrLe μ w ε) :
    WordErrLe (fun f => μ fun U => f Uᴴ) (flipW w) ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 : ∀ o, (fun U => kProb (flipW w) c Uᴴ o) = fun U => kProb w c U o :=
    fun o => funext fun U => kProb_flipW w c U o
  have h2 : ∀ o, haarLaw (n := n) (q := q) (fun U => kProb (flipW w) c U o) = haarLaw (fun U => kProb w c U o) :=
    fun o => (haarLaw_conjTranspose (fun U => kProb (flipW w) c U o)).symm.trans (congrArg haarLaw (h1 o))
  show tv (fun o => μ fun U => kProb (flipW w) c Uᴴ o) (fun o => haarLaw fun U => kProb (flipW w) c U o) ≤ ε
  simp only [h1, h2]
  exact h α κ Ω c

/-! ## Fubini for three factors -/

section Fubini

variable {Ω₁ Ω₂ Ω₃ : Type*}
  [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁] [SecondCountableTopology Ω₁]
  [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂] [SecondCountableTopology Ω₂]
  [TopologicalSpace Ω₃] [CompactSpace Ω₃] [MeasurableSpace Ω₃] [OpensMeasurableSpace Ω₃] [SecondCountableTopology Ω₃]

/-- **Exchanging the outer and the inner factor.** For a continuous function on a product of three compact
spaces with probability measures, `∫_{(x₁,x₂)} ∫_{x₃} F = ∫_{(x₃,x₂)} ∫_{x₁} F`. -/
theorem integral_prod_perm3 (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (μ₃ : Measure Ω₃) [IsProbabilityMeasure μ₃] (F : Ω₁ → Ω₂ → Ω₃ → ℝ)
    (hF : Continuous fun z : (Ω₁ × Ω₂) × Ω₃ => F z.1.1 z.1.2 z.2) :
    ∫ p, ∫ x, F p.1 p.2 x ∂μ₃ ∂(μ₁.prod μ₂) = ∫ p, ∫ x, F x p.2 p.1 ∂μ₁ ∂(μ₃.prod μ₂) := by
  let e : (Ω₁ × Ω₂) × Ω₃ ≃ᵐ (Ω₃ × Ω₂) × Ω₁ :=
    (MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Ω₁))
  have hmp : MeasurePreserving e ((μ₁.prod μ₂).prod μ₃) ((μ₃.prod μ₂).prod μ₁) :=
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id μ₁)).comp
      Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc μ₁ μ₂ μ₃)
  have hc : Continuous fun y : (Ω₃ × Ω₂) × Ω₁ => ((y.2, y.1.2), y.1.1) := by fun_prop
  have hG : Continuous fun y : (Ω₃ × Ω₂) × Ω₁ => F y.2 y.1.2 y.1.1 := hF.comp hc
  calc ∫ p, ∫ x, F p.1 p.2 x ∂μ₃ ∂(μ₁.prod μ₂)
      = ∫ z, F z.1.1 z.1.2 z.2 ∂((μ₁.prod μ₂).prod μ₃) :=
        (integral_prod _ (Rqc.integrable_of_continuous _ hF)).symm
    _ = ∫ z, (fun y : (Ω₃ × Ω₂) × Ω₁ => F y.2 y.1.2 y.1.1) (e z) ∂((μ₁.prod μ₂).prod μ₃) := rfl
    _ = ∫ y, F y.2 y.1.2 y.1.1 ∂((μ₃.prod μ₂).prod μ₁) := hmp.integral_comp' (fun y : (Ω₃ × Ω₂) × Ω₁ => F y.2 y.1.2 y.1.1)
    _ = ∫ p, ∫ x, F x p.2 p.1 ∂μ₁ ∂(μ₃.prod μ₂) := integral_prod _ (Rqc.integrable_of_continuous _ hG)

end Fubini

/-! ## Part (ii) of `OneSidedSandwich` -/

/-- **Part (ii) of `OneSidedSandwich`** (Eisert Theorem 2.1 for `U†`, TEX Proposition 6 (ii), half norm). For
`U = A V B` (`B` fired first) and a word `w` of `r + 1 ≤ k` letters whose last letter is `U†` or `Uᵀ`: if
`s_{k−1}(ν_B) ≤ δ` and `a→_k(ν_V†) ≤ η`, then every experiment on `w` has error at most `η + 2δ + 4√(2δ)`. No
assumption on `A` and none on `q`. The proof applies the three-segment tester bound to `U† = B† V† A†` and the word
`flipW w`. -/
theorem wordErrLe_sandwich_adj {k a v b : ℕ} (A : Fin a → Edge n) (V : Fin v → Edge n) (B : Fin b → Edge n)
    {δ η : ℝ} {r : ℕ} (w : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : w (Fin.last r) = .adj ∨ w (Fin.last r) = .trans)
    (hB : SErrLe (lawAvg (q := q) B) (k - 1) δ) (hV : AFwdLe (lawInvAvg (q := q) V) k η) :
    WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (StrongDesign.Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have hlast' : (flipW w (Fin.last r)).swaps = false := by
      rw [flipW_apply]
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd (flipW w) + numBwd (flipW w) ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hB' : WordErrLe (fun f => ∫ x, f (circuit B x)ᴴ ∂gateMeasure q b) (initWord (flipW w)) δ :=
      wordErrLe_flip (hB r (by omega) (initWord w))
    have hV' : ParErrLe (fun f => ∫ x, f (circuit V x)ᴴ ∂gateMeasure q v) (numFwd (flipW w))
        (numBwd (flipW w)) η := hV _ _ hsec
    refine wordErrLe_of_tester (gateMeasure q (b + v + a)) (continuous_circuit (cat (cat B V) A))
      (circuit_mem_unitary (cat (cat B V) A)) w fun T hT => ?_
    have eL : ∀ M : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ,
        wordLink w M = wordLink (flipW w) Mᴴ := fun M => (wordLink_flipW w M).symm
    simp only [eL]
    have hc : Continuous fun M : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
        (T * wordLink (flipW w) M).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) (flipW w)
          continuous_id)).matrix_trace)
    have eH : haarLaw (fun U => (T * wordLink (flipW w) Uᴴ).trace.re) =
        haarLaw (fun U => (T * wordLink (flipW w) U).trace.re) :=
      haarLaw_conjTranspose (fun U => (T * wordLink (flipW w) U).trace.re)
    rw [eH]
    have hcA := (continuous_circuit (q := q) A).matrix_conjTranspose
    have hcV := (continuous_circuit (q := q) V).matrix_conjTranspose
    have hcB := (continuous_circuit (q := q) B).matrix_conjTranspose
    have hF : Continuous fun z : ((Fin b → UG (Fin q × Fin q)) × (Fin v → UG (Fin q × Fin q))) ×
        (Fin a → UG (Fin q × Fin q)) =>
        (T * wordLink (flipW w) ((circuit B z.1.1)ᴴ * ((circuit V z.1.2)ᴴ * (circuit A z.2)ᴴ))).trace.re :=
      hc.comp ((hcB.comp (continuous_fst.comp continuous_fst)).matrix_mul
        ((hcV.comp (continuous_snd.comp continuous_fst)).matrix_mul (hcA.comp continuous_snd)))
    have e1 : ∫ x, (T * wordLink (flipW w) (circuit (cat (cat B V) A) x)ᴴ).trace.re ∂gateMeasure q (b + v + a) =
        ∫ p, ∫ x, (T * wordLink (flipW w) ((circuit B x)ᴴ * ((circuit V p.2)ᴴ * (circuit A p.1)ᴴ))).trace.re
          ∂gateMeasure q b ∂((gateMeasure q a).prod (gateMeasure q v)) := by
      have hF0 : Continuous fun M : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
          (T * wordLink (flipW w) Mᴴ).trace.re := hc.comp continuous_id.matrix_conjTranspose
      have e0 := lawAvg_cat3 (q := q) A V B hF0
      simp only [lawAvg, Matrix.conjTranspose_mul, Matrix.mul_assoc] at e0
      rw [e0]
      exact integral_prod_perm3 (gateMeasure q b) (gateMeasure q v) (gateMeasure q a)
        (fun xb xv xa => (T * wordLink (flipW w)
          ((circuit B xb)ᴴ * ((circuit V xv)ᴴ * (circuit A xa)ᴴ))).trace.re) hF
    rw [e1]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester (flipW w) hlast' hT
      (gateMeasure q a) hcA (fun x => Rqc.conjTranspose_mem_unitaryGroup (circuit_mem_unitary A x))
      (gateMeasure q v) hcV (fun x => Rqc.conjTranspose_mem_unitaryGroup (circuit_mem_unitary V x))
      (gateMeasure q b) hcB (fun x => Rqc.conjTranspose_mem_unitaryGroup (circuit_mem_unitary B x)) hB' hV')

/-! ## `OneSidedSandwich` -/

/-- **TEX Proposition 6 (one-sided sandwiching), both parts**, with the constant `η + 2δ + 4√(2δ)` of
`OneSidedSandwich`. It holds for all `n`, `q` and `k`. -/
theorem oneSidedSandwich (n q k : ℕ) : OneSidedSandwich n q k :=
  fun _ _ _ A V B _ _ _ w hk =>
    ⟨fun hlast hA hV => wordErrLe_sandwich_fwd A V B w hk hlast hA hV,
     fun hlast hB hV => wordErrLe_sandwich_adj A V B w hk hlast hB hV⟩

end StrongKDesign
