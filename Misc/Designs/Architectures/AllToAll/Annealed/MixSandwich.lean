import Misc.Designs.StrongKDesign.RandomEdge.Annealed.SchedDist
import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Misc.Designs.StrongKDesign.Sandwich.Assembly2
import Misc.Designs.StrongKDesign.Sandwich.OuterAvg
import Misc.Designs.StrongKDesign.Sandwich.PositiveLink
import Misc.Designs.StrongKDesign.Sandwich.Link
import Misc.Designs.StrongKDesign.RandomEdge.Exp.SandwichW

/-!
# The sandwich step for i.i.d. random circuits

The one-sided sandwiching bound (Eisert Theorem 2.1, TEX Proposition 6) for the law `iidLaw n q T` of `T` i.i.d.
random gates, and the one-step recursion `IidLevel` (`Designs/Model/RandomEdgeUniform.lean`) built from it. The proofs
are those of
`wordErrLe_sandwich_fwd` (`Misc/Designs/StrongKDesign/Sandwich/Assembly2.lean`) and `wordErrLe_sandwich_adj`
(`Misc/Designs/StrongKDesign/Sandwich/Assembly3.lean`), with the tester bound `abs_sub_le_sandwich_tester` applied to
the continuous families `IidMeas.circ` on the sample spaces
`IidSpace` (`Designs/Model/RandomEdgeMeasure.lean`). An i.i.d. block of `v + a` gates is a block of `v` gates followed
by an independent block of `a` gates (`IidMeas.law_add_eq_integral`), so the empty third segment of the recursion is the
one-point space `Unit` with the constant unitary `1`, and no schedule casts arise.

## Main results

* `IidMeas.wordErrLe_fwd`: part (i), last letter `U` or `Ū`: `v` gates then `a` gates, given `s_{k−1}` of the
  last `a` gates and `a→_k` of the first `v` gates.
* `IidMeas.wordErrLe_adj`: part (ii), last letter `U†` or `Uᵀ`: `b` gates then `v` gates, given `s_{k−1}` of the
  first `b` gates and `a→_k` of the last `v` gates (the inverse law is the law, `IidMeas.law_conjTranspose`).
* `iidLevel`: **`IidLevel n q`**, one level of the recursion for i.i.d. blocks (as `sErrLe_level`,
  `Misc/Designs/StrongKDesign/Recursion.lean`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

namespace IidMeas

/-- Integrating over the one-point factor. -/
private theorem integral_dirac_unit_prod {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (G : Unit × Ω → ℝ) : ∫ p, G p ∂((Measure.dirac ()).prod ν) = ∫ x, G ((), x) ∂ν := by
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]

/-- **Part (i) of the sandwich for i.i.d. blocks.** For `v` i.i.d. gates followed by `a` i.i.d. gates and a word
`w` of `r + 1 ≤ k` letters whose last letter is `U` or `Ū`: if `s_{k−1} ≤ δ` for `a` gates and `a→_k ≤ η` for `v`
gates, then every experiment on `w` has error at most `η + 2δ + 4√(2δ)` for `v + a` gates. -/
theorem wordErrLe_fwd (hn : 2 ≤ n) {k a v : ℕ} {δ η : ℝ} {r : ℕ} (w : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : w (Fin.last r) = .fwd ∨ w (Fin.last r) = .conj)
    (hA : SErrLe (iidLaw n q a) (k - 1) δ) (hV : AFwdLe (iidLaw n q v) k η) :
    WordErrLe (iidLaw n q (v + a)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have := isProbabilityMeasure (q := q) hn a
    have := isProbabilityMeasure (q := q) hn v
    have := isProbabilityMeasure (q := q) hn (v + a)
    have hlast' : (w (Fin.last r)).swaps = false := by
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd w + numBwd w ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hA' : WordErrLe (fun f => ∫ x, f (circ x) ∂measure n q a) (initWord w) δ :=
      (wordErrLe_congr (fun f hf => law_eq_integral hn hf) _).1 (hA r (by omega) (initWord w))
    have hV' : ParErrLe (fun f => ∫ x, f (circ x) ∂measure n q v) (numFwd w) (numBwd w) η :=
      (parErrLe_congr (fun f hf => law_eq_integral hn hf)).1 (hV _ _ hsec)
    refine (wordErrLe_congr (fun f hf => law_eq_integral hn hf) w).2 ?_
    refine wordErrLe_of_tester (measure n q (v + a)) continuous_circ circ_mem_unitary w fun T hT => ?_
    have hF : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink w U).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (Reg n q) (Reg n q) ℂ) w continuous_id)).matrix_trace)
    have e : ∫ x, (T * wordLink w (circ x)).trace.re ∂measure n q (v + a) =
        ∫ p, ∫ x, (T * wordLink w (circ x * (circ p.2 * (fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ))
          p.1))).trace.re ∂measure n q a ∂((Measure.dirac ()).prod (measure n q v)) := by
      rw [integral_dirac_unit_prod]
      simp only [Matrix.mul_one]
      exact (law_eq_integral hn hF).symm.trans (law_add_eq_integral hn hF)
    rw [e]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester w hlast' hT
      (Measure.dirac ()) (gB := fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) continuous_const
      (fun _ => one_mem _)
      (measure n q v) continuous_circ circ_mem_unitary
      (measure n q a) continuous_circ circ_mem_unitary hA' hV')

/-- **Part (ii) of the sandwich for i.i.d. blocks.** For `b` i.i.d. gates followed by `v` i.i.d. gates and a word
`w` of `r + 1 ≤ k` letters whose last letter is `U†` or `Uᵀ`: if `s_{k−1} ≤ δ` for `b` gates and `a→_k ≤ η` for
`v` gates, then every experiment on `w` has error at most `η + 2δ + 4√(2δ)` for `b + v` gates. The proof applies
the tester bound to `U† = B† V†` and the word `flipW w`; the inverse law of `v` i.i.d. gates is their law. -/
theorem wordErrLe_adj (hn : 2 ≤ n) {k b v : ℕ} {δ η : ℝ} {r : ℕ} (w : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : w (Fin.last r) = .adj ∨ w (Fin.last r) = .trans)
    (hB : SErrLe (iidLaw n q b) (k - 1) δ) (hV : AFwdLe (iidLaw n q v) k η) :
    WordErrLe (iidLaw n q (b + v)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have := isProbabilityMeasure (q := q) hn b
    have := isProbabilityMeasure (q := q) hn v
    have := isProbabilityMeasure (q := q) hn (b + v)
    have hlast' : (flipW w (Fin.last r)).swaps = false := by
      rw [flipW_apply]
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd (flipW w) + numBwd (flipW w) ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hB' : WordErrLe (fun f => ∫ x, f (circ x)ᴴ ∂measure n q b) (initWord (flipW w)) δ :=
      wordErrLe_flip ((wordErrLe_congr (fun f hf => law_eq_integral hn hf) _).1 (hB r (by omega) (initWord w)))
    have hV' : ParErrLe (fun f => ∫ x, f (circ x)ᴴ ∂measure n q v) (numFwd (flipW w)) (numBwd (flipW w)) η :=
      (parErrLe_congr (fun f hf => (law_conjTranspose f).symm.trans
        (law_eq_integral hn (hf.comp continuous_id.matrix_conjTranspose)))).1 (hV _ _ hsec)
    refine (wordErrLe_congr (fun f hf => law_eq_integral hn hf) w).2 ?_
    refine wordErrLe_of_tester (measure n q (b + v)) continuous_circ circ_mem_unitary w fun T hT => ?_
    have eL : ∀ M : Matrix (Reg n q) (Reg n q) ℂ, wordLink w M = wordLink (flipW w) Mᴴ :=
      fun M => (wordLink_flipW w M).symm
    simp only [eL]
    have hc : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink (flipW w) M).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (Reg n q) (Reg n q) ℂ) (flipW w) continuous_id)).matrix_trace)
    have eH : haarLaw (fun U => (T * wordLink (flipW w) Uᴴ).trace.re) =
        haarLaw (fun U => (T * wordLink (flipW w) U).trace.re) :=
      haarLaw_conjTranspose (fun U => (T * wordLink (flipW w) U).trace.re)
    rw [eH]
    have hcB : Continuous fun x : IidSpace n q b => (circ x)ᴴ := continuous_circ.matrix_conjTranspose
    have hcV : Continuous fun x : IidSpace n q v => (circ x)ᴴ := continuous_circ.matrix_conjTranspose
    have hF0 : Continuous fun M : Matrix (Reg n q) (Reg n q) ℂ => (T * wordLink (flipW w) Mᴴ).trace.re :=
      hc.comp continuous_id.matrix_conjTranspose
    have hsw : Continuous fun z : IidSpace n q b × IidSpace n q v =>
        (T * wordLink (flipW w) ((circ z.1)ᴴ * (circ z.2)ᴴ)).trace.re :=
      hc.comp ((hcB.comp continuous_fst).matrix_mul (hcV.comp continuous_snd))
    have e1 : ∫ x, (T * wordLink (flipW w) (circ x)ᴴ).trace.re ∂measure n q (b + v) =
        ∫ p, ∫ x, (T * wordLink (flipW w) ((circ x)ᴴ * ((circ p.2)ᴴ *
          (fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) p.1))).trace.re
          ∂measure n q b ∂((Measure.dirac ()).prod (measure n q v)) := by
      rw [integral_dirac_unit_prod]
      simp only [Matrix.mul_one]
      refine (law_eq_integral hn hF0).symm.trans ((law_add_eq_integral hn hF0).trans ?_)
      simp only [Matrix.conjTranspose_mul]
      exact integral_integral_swap (Rqc.integrable_of_continuous _ hsw)
    rw [e1]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester (flipW w) hlast' hT
      (Measure.dirac ()) (gB := fun _ : Unit => (1 : Matrix (Reg n q) (Reg n q) ℂ)) continuous_const
      (fun _ => one_mem _)
      (measure n q v) hcV (fun x => Rqc.conjTranspose_mem_unitaryGroup (circ_mem_unitary x))
      (measure n q b) hcB (fun x => Rqc.conjTranspose_mem_unitaryGroup (circ_mem_unitary x)) hB' hV')

end IidMeas

/-- **One level of the recursion for i.i.d. blocks** (`IidLevel`, as `sErrLe_level`). If `v₁ + a = b + v₂`, then
`s_k ≤ η + 2δ + 4√(2δ)` for `v₁ + a` i.i.d. random gates, given `s_{k−1} ≤ δ` for `a` and for `b` gates and
`a→_k ≤ η` for `v₁` and for `v₂` gates: words whose last letter is `U` or `Ū` use part (i) with `v₁` gates then `a`
gates, the others part (ii) with `b` gates then `v₂` gates. -/
theorem iidLevel (n q : ℕ) : IidLevel n q := by
  intro hn k hk δ η a v₁ b v₂ hT hA hV₁ hB hV₂
  have hlen : ∀ (r : ℕ) (w : Word (r + 1)), r + 1 ≤ k →
      WordErrLe (iidLaw n q (v₁ + a)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
    intro r w hr
    cases hw : w (Fin.last r)
    · exact IidMeas.wordErrLe_fwd hn w hr (Or.inl hw) hA hV₁
    · rw [hT]; exact IidMeas.wordErrLe_adj hn w hr (Or.inr hw) hB hV₂
    · rw [hT]; exact IidMeas.wordErrLe_adj hn w hr (Or.inl hw) hB hV₂
    · exact IidMeas.wordErrLe_fwd hn w hr (Or.inr hw) hA hV₁
  intro r hr w
  cases r with
  | zero => exact wordErrLe_of_snoc (IidMeas.unitarySupp_law _) .fwd (hlen 0 _ hk)
  | succ r => exact hlen r w hr

end StrongKDesign
