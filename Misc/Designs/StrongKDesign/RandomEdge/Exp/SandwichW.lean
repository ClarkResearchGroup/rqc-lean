import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants
import Designs.Model.RandomEdgeSchedule
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SchedW
import Misc.Designs.StrongKDesign.Sandwich.Assembly2
import Misc.Designs.StrongKDesign.Sandwich.OuterAvg
import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Misc.Designs.StrongKDesign.Sandwich.PositiveLink
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# The sandwich step for random gates drawn from `w`

The one-sided sandwiching bound (Eisert Theorem 2.1, TEX Proposition 6) for the law `iidLawW n q w T` of `T`
independent random gates whose edges are drawn from the probability vector `w`, and the one-step recursion
`IidLevelW` (`RandomEdge/Exp/SchedW.lean`) built from it. The tester bound `abs_sub_le_sandwich_tester` is applied to the continuous families `IidMeas.circ`
on the sample spaces `IidSpace` with the measures `IidMeasW.measure n q w T`. A block of `v + a` gates is a block
of `v` gates followed by an independent block of `a` gates (`IidMeasW.law_add_eq_integral`), so the empty third
segment of the recursion is the one-point space `Unit` with the constant unitary `1`. The word variable is `wd`
(the weight is `w`).

## Main results

* `IidMeasW.wordErrLe_fwd`: part (i), last letter `U` or `Ū`: `v` gates then `a` gates, given `s_{k−1}` of the
  last `a` gates and `a→_k` of the first `v` gates.
* `IidMeasW.wordErrLe_adj`: part (ii), last letter `U†` or `Uᵀ`: `b` gates then `v` gates, given `s_{k−1}` of the
  first `b` gates and `a→_k` of the last `v` gates (the inverse law is the law, `IidMeasW.law_conjTranspose`).
* `iidLevelW`: **`IidLevelW n q w`** for every probability vector `w`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

namespace IidMeasW

/-- Integrating over the one-point factor. -/
private theorem sww_integral_dirac_unit_prod {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (G : Unit × Ω → ℝ) : ∫ p, G p ∂((Measure.dirac ()).prod ν) = ∫ x, G ((), x) ∂ν := by
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]

/-- **Part (i) of the sandwich for blocks drawn from `w`.** For `v` gates followed by `a` gates and a word `wd` of
`r + 1 ≤ k` letters whose last letter is `U` or `Ū`: if `s_{k−1} ≤ δ` for `a` gates and `a→_k ≤ η` for `v` gates,
then every experiment on `wd` has error at most `η + 2δ + 4√(2δ)` for `v + a` gates. -/
theorem wordErrLe_fwd {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {k a v : ℕ} {δ η : ℝ}
    {r : ℕ} (wd : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : wd (Fin.last r) = .fwd ∨ wd (Fin.last r) = .conj)
    (hA : SErrLe (iidLawW n q w a) (k - 1) δ) (hV : AFwdLe (iidLawW n q w v) k η) :
    WordErrLe (iidLawW n q w (v + a)) wd (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have := isProbabilityMeasure (q := q) hw0 hw1 a
    have := isProbabilityMeasure (q := q) hw0 hw1 v
    have := isProbabilityMeasure (q := q) hw0 hw1 (v + a)
    have hlast' : (wd (Fin.last r)).swaps = false := by
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd wd + numBwd wd ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hA' : WordErrLe (fun f => ∫ x, f (IidMeas.circ x) ∂measure n q w a) (initWord wd) δ :=
      (IidMeas.wordErrLe_congr (fun f hf => law_eq_integral hw0 hw1 hf) _).1 (hA r (by omega) (initWord wd))
    have hV' : ParErrLe (fun f => ∫ x, f (IidMeas.circ x) ∂measure n q w v) (numFwd wd) (numBwd wd) η :=
      (IidMeas.parErrLe_congr (fun f hf => law_eq_integral hw0 hw1 hf)).1 (hV _ _ hsec)
    refine (IidMeas.wordErrLe_congr (fun f hf => law_eq_integral hw0 hw1 hf) wd).2 ?_
    refine wordErrLe_of_tester (measure n q w (v + a)) IidMeas.continuous_circ IidMeas.circ_mem_unitary wd
      fun T hT => ?_
    have hF : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink wd U).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (Reg n q) (Reg n q) ℂ) wd continuous_id)).matrix_trace)
    have e : ∫ x, (T * wordLink wd (IidMeas.circ x)).trace.re ∂measure n q w (v + a) =
        ∫ p, ∫ x, (T * wordLink wd (IidMeas.circ x * (IidMeas.circ p.2 *
          (fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) p.1))).trace.re
          ∂measure n q w a ∂((Measure.dirac ()).prod (measure n q w v)) := by
      rw [sww_integral_dirac_unit_prod]
      simp only [Matrix.mul_one]
      exact (law_eq_integral hw0 hw1 hF).symm.trans (law_add_eq_integral hw0 hw1 hF)
    rw [e]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester wd hlast' hT
      (Measure.dirac ()) (gB := fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) continuous_const
      (fun _ => one_mem _)
      (measure n q w v) IidMeas.continuous_circ IidMeas.circ_mem_unitary
      (measure n q w a) IidMeas.continuous_circ IidMeas.circ_mem_unitary hA' hV')

/-- **Part (ii) of the sandwich for blocks drawn from `w`.** For `b` gates followed by `v` gates and a word `wd` of
`r + 1 ≤ k` letters whose last letter is `U†` or `Uᵀ`: if `s_{k−1} ≤ δ` for `b` gates and `a→_k ≤ η` for `v`
gates, then every experiment on `wd` has error at most `η + 2δ + 4√(2δ)` for `b + v` gates. The proof applies the
tester bound to `U† = B† V†` and the word `flipW wd`; the inverse law of `v` gates is their law. -/
theorem wordErrLe_adj {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {k b v : ℕ} {δ η : ℝ}
    {r : ℕ} (wd : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : wd (Fin.last r) = .adj ∨ wd (Fin.last r) = .trans)
    (hB : SErrLe (iidLawW n q w b) (k - 1) δ) (hV : AFwdLe (iidLawW n q w v) k η) :
    WordErrLe (iidLawW n q w (b + v)) wd (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have := isProbabilityMeasure (q := q) hw0 hw1 b
    have := isProbabilityMeasure (q := q) hw0 hw1 v
    have := isProbabilityMeasure (q := q) hw0 hw1 (b + v)
    have hlast' : (flipW wd (Fin.last r)).swaps = false := by
      rw [flipW_apply]
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd (flipW wd) + numBwd (flipW wd) ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hB' : WordErrLe (fun f => ∫ x, f (IidMeas.circ x)ᴴ ∂measure n q w b) (initWord (flipW wd)) δ :=
      wordErrLe_flip ((IidMeas.wordErrLe_congr (fun f hf => law_eq_integral hw0 hw1 hf) _).1
        (hB r (by omega) (initWord wd)))
    have hV' : ParErrLe (fun f => ∫ x, f (IidMeas.circ x)ᴴ ∂measure n q w v) (numFwd (flipW wd))
        (numBwd (flipW wd)) η :=
      (IidMeas.parErrLe_congr (fun f hf => (law_conjTranspose w f).symm.trans
        (law_eq_integral hw0 hw1 (hf.comp continuous_id.matrix_conjTranspose)))).1 (hV _ _ hsec)
    refine (IidMeas.wordErrLe_congr (fun f hf => law_eq_integral hw0 hw1 hf) wd).2 ?_
    refine wordErrLe_of_tester (measure n q w (b + v)) IidMeas.continuous_circ IidMeas.circ_mem_unitary wd
      fun T hT => ?_
    have eL : ∀ M : Matrix (Reg n q) (Reg n q) ℂ, wordLink wd M = wordLink (flipW wd) Mᴴ :=
      fun M => (wordLink_flipW wd M).symm
    simp only [eL]
    have hc : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink (flipW wd) M).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (Reg n q) (Reg n q) ℂ) (flipW wd) continuous_id)).matrix_trace)
    have eH : haarLaw (fun U => (T * wordLink (flipW wd) Uᴴ).trace.re) =
        haarLaw (fun U => (T * wordLink (flipW wd) U).trace.re) :=
      haarLaw_conjTranspose (fun U => (T * wordLink (flipW wd) U).trace.re)
    rw [eH]
    have hcB : Continuous fun x : IidSpace n q b => (IidMeas.circ x)ᴴ :=
      IidMeas.continuous_circ.matrix_conjTranspose
    have hcV : Continuous fun x : IidSpace n q v => (IidMeas.circ x)ᴴ :=
      IidMeas.continuous_circ.matrix_conjTranspose
    have hF0 : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink (flipW wd) Mᴴ).trace.re :=
      hc.comp continuous_id.matrix_conjTranspose
    have hsw : Continuous fun z : IidSpace n q b × IidSpace n q v =>
        (T * wordLink (flipW wd) ((IidMeas.circ z.1)ᴴ * (IidMeas.circ z.2)ᴴ)).trace.re :=
      hc.comp ((hcB.comp continuous_fst).matrix_mul (hcV.comp continuous_snd))
    have e1 : ∫ x, (T * wordLink (flipW wd) (IidMeas.circ x)ᴴ).trace.re ∂measure n q w (b + v) =
        ∫ p, ∫ x, (T * wordLink (flipW wd) ((IidMeas.circ x)ᴴ * ((IidMeas.circ p.2)ᴴ *
          (fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) p.1))).trace.re
          ∂measure n q w b ∂((Measure.dirac ()).prod (measure n q w v)) := by
      rw [sww_integral_dirac_unit_prod]
      simp only [Matrix.mul_one]
      refine (law_eq_integral hw0 hw1 hF0).symm.trans ((law_add_eq_integral hw0 hw1 hF0).trans ?_)
      simp only [Matrix.conjTranspose_mul]
      exact integral_integral_swap (Rqc.integrable_of_continuous _ hsw)
    rw [e1]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester (flipW wd) hlast' hT
      (Measure.dirac ()) (gB := fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) continuous_const
      (fun _ => one_mem _)
      (measure n q w v) hcV (fun x => Rqc.conjTranspose_mem_unitaryGroup (IidMeas.circ_mem_unitary x))
      (measure n q w b) hcB (fun x => Rqc.conjTranspose_mem_unitaryGroup (IidMeas.circ_mem_unitary x)) hB' hV')

end IidMeasW

/-- **One level of the recursion for blocks drawn from `w`** (`IidLevelW`; `iidLevel` in
`Misc/Designs/Architectures/AllToAll/Annealed/MixSandwich.lean` is the case of uniform pairs). If `v₁ + a = b + v₂`, then
`s_k ≤ η + 2δ + 4√(2δ)` for `v₁ + a` gates, given `s_{k−1} ≤ δ` for `a` and for `b` gates and `a→_k ≤ η` for `v₁` and
for `v₂` gates: words whose last letter is `U` or `Ū` use part (i) with `v₁` gates then `a` gates, the others part (ii)
with `b` gates then `v₂` gates. -/
theorem iidLevelW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) : IidLevelW n q w := by
  intro k hk δ η a v₁ b v₂ hT hA hV₁ hB hV₂
  have hlen : ∀ (r : ℕ) (wd : Word (r + 1)), r + 1 ≤ k →
      WordErrLe (iidLawW n q w (v₁ + a)) wd (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
    intro r wd hr
    cases hwd : wd (Fin.last r)
    · exact IidMeasW.wordErrLe_fwd hw0 hw1 wd hr (Or.inl hwd) hA hV₁
    · rw [hT]; exact IidMeasW.wordErrLe_adj hw0 hw1 wd hr (Or.inr hwd) hB hV₂
    · rw [hT]; exact IidMeasW.wordErrLe_adj hw0 hw1 wd hr (Or.inl hwd) hB hV₂
    · exact IidMeasW.wordErrLe_fwd hw0 hw1 wd hr (Or.inr hwd) hA hV₁
  intro r hr wd
  cases r with
  | zero => exact wordErrLe_of_snoc (unitarySupp_iidLawW w _) .fwd (hlen 0 _ hk)
  | succ r => exact hlen r wd hr

end StrongKDesign
