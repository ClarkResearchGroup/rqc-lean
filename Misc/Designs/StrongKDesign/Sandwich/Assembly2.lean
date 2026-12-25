import Misc.AdaptiveTests.StrategyDuality
import Misc.Designs.StrongKDesign.Sandwich.Assembly
import Misc.Designs.StrongKDesign.Sandwich.Represent
import Misc.Designs.StrongKDesign.Sandwich.OuterAvg
import Misc.Designs.StrongKDesign.Sandwich.PositiveLink
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# Assembly of the sandwiching bound, part (i) (Eisert notes, §3.3)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), proof of Theorem 2.1 in §3.3, assembled from the tester
core `abs_sub_le_sandwich_core` (`Sandwich/Assembly.lean`). This file proves part (i) of `OneSidedSandwich`
(`Designs/Model/MiddleStatement.lean`): the last letter of the word is `U` or `Ū`.

## Main results

* `tv_le_of_sum_sub_le`: two probability vectors with `∑_{o ∈ s} (p_o − h_o) ≤ ε` for every set `s` of outcomes are
  `ε`-close in total variation (take `s = {o : p_o > h_o}`).
* Finite additivity of the laws over outcomes: `lawAvg_sum`, `lawInvAvg_sum`, `haarLaw_sum` (they are integrals of
  continuous functions), and `sum_integral_kProb`: the averaged probabilities of a set `s` of outcomes are the averaged
  acceptance of the tester `∑_{o ∈ s} T_o`.
* `wordErrLe_of_tester`: for the law of a continuous family of unitaries, a one-sided bound on the bias of every tester
  gives `WordErrLe` (from `tv`/`KComb` to testers).
* `exists_posEnvelope_avgLink`: Eisert Lemma 3.1 (`Rqc.exists_posEnvelope`) for the outer segment: from
  `WordErrLe` of its law on `w'` one gets `0 ≤ δ` and the positive envelope `S_A − S_H = X₊ − X₋` with
  `Tr(N X±) = δ` for every co-strategy `N`.
* `numFwd_add_numBwd`: `numFwd w + numBwd w = r` for a word of `r` letters (the sector identity).
* `abs_sub_le_sandwich_tester`: the tester bound for `U = A V B` (`B` fired first) with three independent continuous
  families of unitaries; the inner segment `B` is conditioned on and absorbed into the tester (`innerOp`).
* `lawAvg_cat3`: the law of `cat (cat B V) A` as an iterated integral (Fubini).
* `wordErrLe_sandwich_fwd`: **part (i) of `OneSidedSandwich`**, with the constant `η + 2δ + 4√(2δ)`.

## The case `q = 0`

No hypothesis on `q` is needed. If the register `Reg n q = Fin n → Fin q` is empty (`q = 0 < n`), there is no input
state of trace one, so every `WordErrLe` holds vacuously. Otherwise `Reg n q` is nonempty, which is all that the
strategy duality and the tester realization need (`[Nonempty (Reg n q)]` in `Sandwich/Realize.lean`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Total variation through subsets of outcomes -/

/-- If two probability vectors satisfy `∑_{b ∈ s} p_b − ∑_{b ∈ s} h_b ≤ ε` for every set `s`, then
`tv p h ≤ ε` (the set `{b : h_b < p_b}` attains the total variation). -/
theorem tv_le_of_sum_sub_le {β : Type*} [Fintype β] {p h : β → ℝ} (hp : ∑ b, p b = 1) (hh : ∑ b, h b = 1)
    {ε : ℝ} (H : ∀ s : Finset β, ∑ b ∈ s, p b - ∑ b ∈ s, h b ≤ ε) : tv p h ≤ ε := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => h b < p b) fun b => p b - h b
  have habs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => h b < p b) fun b => |p b - h b|
  have h1 : ∑ b ∈ Finset.univ.filter (fun b => h b < p b), |p b - h b| =
      ∑ b ∈ Finset.univ.filter (fun b => h b < p b), (p b - h b) :=
    Finset.sum_congr rfl fun b hb => abs_of_pos (sub_pos.2 (Finset.mem_filter.1 hb).2)
  have h2 : ∑ b ∈ Finset.univ.filter (fun b => ¬h b < p b), |p b - h b| =
      -∑ b ∈ Finset.univ.filter (fun b => ¬h b < p b), (p b - h b) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => abs_of_nonpos (sub_nonpos.2 (not_lt.1 (Finset.mem_filter.1 hb).2))
  have h0 : ∑ b, (p b - h b) = 0 := by rw [Finset.sum_sub_distrib, hp, hh, sub_self]
  have hs := H (Finset.univ.filter fun b => h b < p b)
  rw [← Finset.sum_sub_distrib] at hs
  unfold tv
  linarith

/-! ## Finite additivity of the laws -/

/-- The law of a schedule is additive over finitely many continuous test functions. -/
theorem lawAvg_sum {L : ℕ} (S : Fin L → Edge n) {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    lawAvg (q := q) S (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, lawAvg (q := q) S (f i) := by
  unfold lawAvg
  exact integral_finsetSum s fun i hi => integrable_gate_of_continuous ((hf i hi).comp (continuous_circuit S))

/-- The inverse law of a schedule is additive over finitely many continuous test functions. -/
theorem lawInvAvg_sum {L : ℕ} (S : Fin L → Edge n) {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    lawInvAvg (q := q) S (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, lawInvAvg (q := q) S (f i) := by
  unfold lawInvAvg
  exact integral_finsetSum s fun i hi =>
    integrable_gate_of_continuous ((hf i hi).comp (continuous_circuit S).matrix_conjTranspose)

/-- The Haar law is additive over finitely many continuous test functions. -/
theorem haarLaw_sum {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    haarLaw (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, haarLaw (f i) := by
  unfold haarLaw
  exact integral_finsetSum s fun i hi => integrable_haar_of_continuous ((hf i hi).comp continuous_subtype_val)

/-! ## From experiments to testers -/

section Testers

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν] {Y : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
  {α κ : Type} {Ω' : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω']

/-- The averaged outcome probabilities of a continuous family of unitaries sum to one. -/
theorem sum_integral_kProb_eq_one (hY : Continuous Y) (hYU : ∀ x, Y x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω') : ∑ o, ∫ x, kProb w c (Y x) o ∂ν = 1 := by
  rw [← integral_finsetSum _ fun o _ => Rqc.integrable_of_continuous ν (continuous_kProb w c hY o)]
  have h : (fun x => ∑ o, kProb w c (Y x) o) = fun _ => (1 : ℝ) := funext fun x => sum_kProb w c (hYU x)
  rw [h]
  simp

/-- **Finite additivity over outcomes.** The averaged probabilities of the outcomes in `s` are the averaged acceptance
of the tester `∑_{o ∈ s} T_o`. -/
theorem sum_integral_kProb (hY : Continuous Y) {r : ℕ} (w : Word r) (c : KComb n q r α κ Ω') (s : Finset Ω') :
    ∑ o ∈ s, ∫ x, kProb w c (Y x) o ∂ν = ∫ x, ((∑ o ∈ s, kTester c o) * wordLink w (Y x)).trace.re ∂ν := by
  rw [← integral_finsetSum s fun o _ => Rqc.integrable_of_continuous ν (continuous_kProb w c hY o)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [kProb_eq_trace_kTester, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- **From testers to experiments.** If every tester `T` of `r` rounds has bias at most `ε` (one-sided) for the law of
a continuous family `Y` of unitaries, then every experiment on the word `w` has error at most `ε`. -/
theorem wordErr_le_of_tester (hY : Continuous Y) (hYU : ∀ x, Y x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    {r : ℕ} (w : Word r) {ε : ℝ}
    (hT : ∀ T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
        (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ, Rqc.IsTester r T →
      ∫ x, (T * wordLink w (Y x)).trace.re ∂ν - haarLaw (fun U => (T * wordLink w U).trace.re) ≤ ε)
    (c : KComb n q r α κ Ω') : wordErr (fun f => ∫ x, f (Y x) ∂ν) w c ≤ ε := by
  show tv (fun o => ∫ x, kProb w c (Y x) o ∂ν)
    (fun o => ∫ U : UG (StrongDesign.Reg n q), kProb w c (U : Matrix (StrongDesign.Reg n q)
      (StrongDesign.Reg n q) ℂ) o ∂haar (StrongDesign.Reg n q)) ≤ ε
  refine tv_le_of_sum_sub_le (sum_integral_kProb_eq_one ν hY hYU w c)
    (sum_integral_kProb_eq_one (haar (StrongDesign.Reg n q)) continuous_subtype_val (fun U => U.2) w c)
    fun s => ?_
  rw [sum_integral_kProb ν hY w c s,
    sum_integral_kProb (haar (StrongDesign.Reg n q)) continuous_subtype_val w c s]
  exact hT _ (isTester_sum_kTester c s)

/-- `WordErrLe` from the tester bound (`wordErr_le_of_tester` for every experiment). -/
theorem wordErrLe_of_tester (hY : Continuous Y) (hYU : ∀ x, Y x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    {r : ℕ} (w : Word r) {ε : ℝ}
    (hT : ∀ T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
        (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ, Rqc.IsTester r T →
      ∫ x, (T * wordLink w (Y x)).trace.re ∂ν - haarLaw (fun U => (T * wordLink w U).trace.re) ≤ ε) :
    WordErrLe (fun f => ∫ x, f (Y x) ∂ν) w ε :=
  fun _ _ _ _ _ _ _ _ c => wordErr_le_of_tester ν hY hYU w hT c

end Testers

/-! ## The positive envelope of the outer segment (Lemma 3.1) -/

section Envelope

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- **Eisert Lemma 3.1 for the outer segment.** If every experiment on the word `w'` has error at most `δ` for the law
of a continuous family `g` of unitaries, then `0 ≤ δ` and `S_A − S_H = X₊ − X₋` with `X± ⪰ 0` and `Tr(N X±) = δ` for
every co-strategy `N`, where `S_A = E_x J_{w'}(g x)` and `S_H = E_Haar J_{w'}(U)`. -/
theorem exists_posEnvelope_avgLink [Nonempty (StrongDesign.Reg n q)] {r : ℕ} (w' : Word r)
    {g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hg : Continuous g)
    (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) {δ : ℝ}
    (hS : WordErrLe (fun f => ∫ x, f (g x) ∂ν) w' δ) :
    0 ≤ δ ∧ ∃ Xp Xm : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
        (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ,
      Xp.PosSemidef ∧ Xm.PosSemidef ∧
      avgLink ν w' g - avgLink (haar (StrongDesign.Reg n q)) w'
        (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) =
        Xp - Xm ∧
      ∀ N, Rqc.IsCoStrategy r N → (N * Xp).trace = (δ : ℂ) ∧ (N * Xm).trace = (δ : ℂ) := by
  obtain ⟨Xp, Xm, hXp, hXm, hX, hN⟩ := Rqc.exists_posEnvelope (α := StrongDesign.Reg n q)
    (β := StrongDesign.Reg n q) (isStrategy_avgLink (ν := ν) hg hgU w')
    (isStrategy_avgLink (ν := haar (StrongDesign.Reg n q))
      (g := fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))
      continuous_subtype_val (fun U => U.2) w')
    (fun T hT => re_trace_mul_avgLink_sub_le w' hg hgU hS hT)
  refine ⟨?_, Xp, Xm, hXp, hXm, hX, hN⟩
  have hc := congrArg Complex.re
    (hN _ (Rqc.isCoStrategy_smul_one (α := StrongDesign.Reg n q) (β := StrongDesign.Reg n q) r)).1
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.ofReal_re] at hc
  rw [← hc]
  have ht : 0 ≤ (Xp.trace).re := by simpa using (Complex.le_def.1 hXp.trace_nonneg).1
  exact mul_nonneg (inv_nonneg.2 (by positivity)) ht

end Envelope

/-! ## The sector identity -/

/-- **Sector identity:** the forward and the backward letters of a word of `r` letters number `r` in all. -/
theorem numFwd_add_numBwd {r : ℕ} (w : Word r) : numFwd w + numBwd w = r := by
  have h := Fintype.card_congr (slotSplit w)
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-! ## The tester bound for three segments -/

section Sandwich

variable [Nonempty (StrongDesign.Reg n q)]
  {ΩA ΩV ΩB : Type*}
  [TopologicalSpace ΩA] [CompactSpace ΩA] [MeasurableSpace ΩA] [OpensMeasurableSpace ΩA]
  [SecondCountableTopology ΩA]
  [TopologicalSpace ΩV] [CompactSpace ΩV] [MeasurableSpace ΩV] [OpensMeasurableSpace ΩV]
  [SecondCountableTopology ΩV]
  [TopologicalSpace ΩB] [CompactSpace ΩB] [MeasurableSpace ΩB] [OpensMeasurableSpace ΩB]
  [SecondCountableTopology ΩB]

/-- **The sandwiching bound for one tester** (Eisert §3.3, part (i)), for `U = A V B` with `B` fired first and three
independent continuous families of unitaries `gA`, `Y`, `gB` on compact probability spaces. Let `w` be a word of
`r + 1` letters whose last letter is `U` or `Ū`, `T` a tester, `WordErrLe` of the law of `A` on the first `r` letters
at most `δ`, and the parallel error of the law of `V` in the sector `(numFwd w, numBwd w)` at most `η`. Then
`|E_{B,V,A} Tr(T J_w(A V B)) − E_Haar Tr(T J_w(U))| ≤ η + 2δ + 4√(2δ)`. The proof conditions on `B`: for fixed `B`
the tester `T_B = innerOp(B)† T innerOp(B)` sees `J_w(A V)`, and `abs_sub_le_sandwich_core` applies. -/
theorem abs_sub_le_sandwich_tester {r : ℕ} (w : Word (r + 1)) (hlast : (w (Fin.last r)).swaps = false)
    {T : Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hT : Rqc.IsTester (r + 1) T)
    (νB : Measure ΩB) [IsProbabilityMeasure νB] {gB : ΩB → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hgB : Continuous gB) (hgBU : ∀ x, gB x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    (νV : Measure ΩV) [IsProbabilityMeasure νV] {Y : ΩV → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hY : Continuous Y) (hYU : ∀ x, Y x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    (νA : Measure ΩA) [IsProbabilityMeasure νA] {gA : ΩA → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hgA : Continuous gA) (hgAU : ∀ x, gA x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) {δ η : ℝ}
    (hA : WordErrLe (fun f => ∫ x, f (gA x) ∂νA) (initWord w) δ)
    (hV : ParErrLe (fun f => ∫ x, f (Y x) ∂νV) (numFwd w) (numBwd w) η) :
    |∫ p, ∫ x, (T * wordLink w (gA x * (Y p.2 * gB p.1))).trace.re ∂νA ∂(νB.prod νV) -
      haarLaw (fun U => (T * wordLink w U).trace.re)| ≤ η + 2 * δ + 4 * √(2 * δ) := by
  obtain ⟨hδ, Xp, Xm, hXp, hXm, hX, hN⟩ := exists_posEnvelope_avgLink νA (initWord w) hgA hgAU hA
  have hc : ∀ M : Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ,
      Continuous fun V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => (M * wordLink w V).trace.re :=
    fun M => Complex.continuous_re.comp ((continuous_const.matrix_mul
      (continuous_wordLink (Ω := Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) w
        continuous_id)).matrix_trace)
  -- Haar invariance on both sides
  have hL : ∀ (f : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ)
      (M : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ), M ∈ unitaryGroup (StrongDesign.Reg n q) ℂ →
      haarLaw (fun U => f (M * U)) = haarLaw f := fun f M hM => by
    simpa using haarLaw_mul f ⟨M, hM⟩ 1
  have hR : ∀ (f : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ)
      (M : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ), M ∈ unitaryGroup (StrongDesign.Reg n q) ℂ →
      haarLaw (fun U => f (U * M)) = haarLaw f := fun f M hM => by
    simpa using haarLaw_mul f 1 ⟨M, hM⟩
  -- conditioning on the inner segment
  have key : ∀ xb, |∫ xv, ∫ x, (T * wordLink w (gA x * (Y xv * gB xb))).trace.re ∂νA ∂νV -
      haarLaw (fun U => (T * wordLink w U).trace.re)| ≤ η + 2 * δ + 4 * √(2 * δ) := by
    intro xb
    obtain ⟨TB, hTB⟩ : ∃ TB, TB = (innerOp w (gB xb))ᴴ * T * innerOp w (gB xb) := ⟨_, rfl⟩
    have hTBt : Rqc.IsTester (r + 1) TB := hTB ▸ isTester_conj_innerOp w hT (hgBU xb)
    have e1 : ∀ M, (T * wordLink w (M * gB xb)).trace.re = (TB * wordLink w M).trace.re := fun M => by
      rw [hTB, wordLink_mul_right, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : ∀ V, (avgConj νA w gA TB * wordLink w V).trace.re =
        ∫ x, (TB * wordLink w (gA x * V)).trace.re ∂νA := fun V => by
      have hcV : Continuous fun x => (TB * wordLink w (gA x * V)).trace :=
        (continuous_const.matrix_mul (continuous_wordLink w (hgA.matrix_mul continuous_const))).matrix_trace
      have e := Complex.reCLM.integral_comp_comm (Rqc.integrable_of_continuous νA hcV)
      simp only [Complex.reCLM_apply] at e
      rw [trace_avgConj_mul_wordLink w hgA, ← e]
    have hin : ∀ xv, ∫ x, (T * wordLink w (gA x * (Y xv * gB xb))).trace.re ∂νA =
        (avgConj νA w gA TB * wordLink w (Y xv)).trace.re := fun xv => by
      rw [e2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [show gA x * (Y xv * gB xb) = gA x * Y xv * gB xb from (Matrix.mul_assoc _ _ _).symm, e1]
    have e3 : haarLaw (fun V => (avgConj νA w gA TB * wordLink w V).trace.re) =
        haarLaw (fun U => (T * wordLink w U).trace.re) := by
      have hint : Integrable (Function.uncurry fun (U : UG (StrongDesign.Reg n q)) (x : ΩA) =>
          (TB * wordLink w (gA x * (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))).trace.re)
          ((haar (StrongDesign.Reg n q)).prod νA) :=
        Rqc.integrable_of_continuous _ ((hc TB).comp
          ((hgA.comp continuous_snd).matrix_mul (continuous_subtype_val.comp continuous_fst)))
      calc haarLaw (fun V => (avgConj νA w gA TB * wordLink w V).trace.re)
          = ∫ U : UG (StrongDesign.Reg n q), ∫ x, (TB * wordLink w
              (gA x * (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))).trace.re ∂νA
              ∂haar (StrongDesign.Reg n q) := by
            unfold haarLaw
            simp only [e2]
        _ = ∫ x, ∫ U : UG (StrongDesign.Reg n q), (TB * wordLink w
              (gA x * (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ))).trace.re
              ∂haar (StrongDesign.Reg n q) ∂νA := integral_integral_swap hint
        _ = ∫ _x : ΩA, haarLaw (fun U => (TB * wordLink w U).trace.re) ∂νA := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            exact hL (fun U => (TB * wordLink w U).trace.re) _ (hgAU x)
        _ = haarLaw (fun U => (TB * wordLink w U).trace.re) := by simp
        _ = haarLaw (fun U => (T * wordLink w U).trace.re) := by
            rw [← hR (fun U => (T * wordLink w U).trace.re) _ (hgBU xb)]
            simp only [e1]
    have hcore := abs_sub_le_sandwich_core w hlast hTBt νA hgA hgAU hδ hXp hXm hX
      (fun N' hN' => (hN N' hN').1) νV hY hYU hV
    rw [e3] at hcore
    have hEq : ∫ xv, ∫ x, (T * wordLink w (gA x * (Y xv * gB xb))).trace.re ∂νA ∂νV =
        ∫ xv, (avgConj νA w gA TB * wordLink w (Y xv)).trace.re ∂νV :=
      integral_congr_ae (Filter.Eventually.of_forall hin)
    rw [hEq]
    exact hcore
  -- Fubini and averaging over the inner segment
  have hΦ : Continuous fun z : (ΩB × ΩV) × ΩA => (T * wordLink w (gA z.2 * (Y z.1.2 * gB z.1.1))).trace.re :=
    (hc T).comp ((hgA.comp continuous_snd).matrix_mul ((hY.comp (continuous_snd.comp continuous_fst)).matrix_mul
      (hgB.comp (continuous_fst.comp continuous_fst))))
  have hΨ : Integrable (fun p : ΩB × ΩV => ∫ x, (T * wordLink w (gA x * (Y p.2 * gB p.1))).trace.re ∂νA)
      (νB.prod νV) :=
    (Rqc.integrable_of_continuous ((νB.prod νV).prod νA) hΦ).integral_prod_left
  rw [integral_prod _ hΨ]
  have h := Rqc.abs_integral_sub_le (ν := νB) hΨ.integral_prod_left
    (integrable_const (haarLaw fun U => (T * wordLink w U).trace.re)) key
  simpa using h

end Sandwich

/-! ## Part (i) of `OneSidedSandwich` -/

/-- **Fubini for three segments.** The law of `cat (cat B V) A` (`B` fired first) is the iterated average over the
gates of `B` and `V` (outside) and of `A` (inside). -/
theorem lawAvg_cat3 {a v b : ℕ} (A : Fin a → Edge n) (V : Fin v → Edge n) (B : Fin b → Edge n)
    {f : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ} (hf : Continuous f) :
    lawAvg (q := q) (cat (cat B V) A) f =
      ∫ p, ∫ x, f (circuit A x * (circuit V p.2 * circuit B p.1)) ∂gateMeasure q a
        ∂(gateMeasure q b).prod (gateMeasure q v) := by
  have hint : Integrable (fun p : (Fin (b + v) → UG (Fin q × Fin q)) × (Fin a → UG (Fin q × Fin q)) =>
      f (circuit A p.2 * circuit (cat B V) p.1)) ((gateMeasure q (b + v)).prod (gateMeasure q a)) :=
    Rqc.integrable_of_continuous _ (hf.comp (((continuous_circuit (q := q) A).comp continuous_snd).matrix_mul
      ((continuous_circuit (q := q) (cat B V)).comp continuous_fst)))
  rw [lawAvg_cat (cat B V) A f, integral_prod _ hint]
  exact lawAvg_cat B V (fun M => ∫ x, f (circuit A x * M) ∂gateMeasure q a)

/-- **Part (i) of `OneSidedSandwich`** (Eisert Theorem 2.1, TEX Proposition 6 (i), half norm). For `U = A V B` (`B`
fired first) and a word `w` of `r + 1 ≤ k` letters whose last letter is `U` or `Ū`: if `s_{k−1}(ν_A) ≤ δ` and
`a→_k(ν_V) ≤ η`, then every experiment on `w` has error at most `η + 2δ + 4√(2δ)`. No assumption on `B`, and none on
`q` (see the module docstring). -/
theorem wordErrLe_sandwich_fwd {k a v b : ℕ} (A : Fin a → Edge n) (V : Fin v → Edge n) (B : Fin b → Edge n)
    {δ η : ℝ} {r : ℕ} (w : Word (r + 1)) (hk : r + 1 ≤ k)
    (hlast : w (Fin.last r) = .fwd ∨ w (Fin.last r) = .conj)
    (hA : SErrLe (lawAvg (q := q) A) (k - 1) δ) (hV : AFwdLe (lawAvg (q := q) V) k η) :
    WordErrLe (lawAvg (q := q) (cat (cat B V) A)) w (η + 2 * δ + 4 * Real.sqrt (2 * δ)) := by
  rcases isEmpty_or_nonempty (StrongDesign.Reg n q) with hR | hR
  · intro α κ Ω _ _ _ _ _ c
    exfalso
    have h := c.ρ_trace
    simp [Matrix.trace] at h
  · have hlast' : (w (Fin.last r)).swaps = false := by
      rcases hlast with h | h <;> rw [h] <;> rfl
    have hsec : numFwd w + numBwd w ≤ k := by rw [numFwd_add_numBwd]; exact hk
    have hA' : WordErrLe (lawAvg (q := q) A) (initWord w) δ := hA r (by omega) (initWord w)
    refine wordErrLe_of_tester (gateMeasure q (b + v + a)) (continuous_circuit (cat (cat B V) A))
      (circuit_mem_unitary (cat (cat B V) A)) w fun T hT => ?_
    have hF : Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
        (T * wordLink w U).trace.re :=
      Complex.continuous_re.comp ((continuous_const.matrix_mul
        (continuous_wordLink (Ω := Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) w
          continuous_id)).matrix_trace)
    have e : ∫ x, (T * wordLink w (circuit (cat (cat B V) A) x)).trace.re ∂gateMeasure q (b + v + a) = _ :=
      lawAvg_cat3 A V B hF
    rw [e]
    exact (le_abs_self _).trans (abs_sub_le_sandwich_tester w hlast' hT
      (gateMeasure q b) (continuous_circuit B) (circuit_mem_unitary B)
      (gateMeasure q v) (continuous_circuit V) (circuit_mem_unitary V)
      (gateMeasure q a) (continuous_circuit A) (circuit_mem_unitary A) hA' (hV _ _ hsec))

end StrongKDesign
