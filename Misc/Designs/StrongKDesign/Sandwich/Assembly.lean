import Misc.AdaptiveTests.TesterPerturb
import Misc.Designs.StrongKDesign.Sandwich.OuterAvg
import Misc.Designs.StrongKDesign.Sandwich.Realize
import Misc.Designs.StrongKDesign.Sandwich.ParallelTest
import Misc.Designs.StrongKDesign.Sandwich.Link
import Misc.Designs.StrongKDesign.Sandwich.PositiveLink

/-!
# Assembly of the sandwiching bound: the tester core (Eisert notes, §3.3)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), proof of Theorem 2.1 in §3.3, eqs. (3.21)–(3.27), at the
level of a single tester. This file contains the parts of the assembly that do not need the strategy duality
(Lemma 3.1, `Rqc.exists_posEnvelope`) or the representation of an experiment by testers: the positive envelope is a
hypothesis of the core bound.

## The core bound

`abs_sub_le_sandwich_core`: let `w` be a word of `r + 1` letters whose last letter does not swap the wires (`U` or
`Ū`), `T` an `(r + 1)`-round tester, `g` the outer segment (a continuous family of unitaries on a compact probability
space `ν`), and `T_av = E_x (outerOp w (g x))† T (outerOp w (g x))` the averaged tester (3.21). Suppose that the
strategies `S_A = E_x J_{w'}(g x)` and `S_H = E_Haar J_{w'}(U)` of the first `r` letters `w'` satisfy
`S_A − S_H = X₊ − X₋` with `X± ⪰ 0` and `Tr(N' X₊) = δ` for every `r`-round co-strategy `N'` (the positive envelope of
Lemma 3.1, half-norm convention), and that the middle ensemble `Y` (a continuous family of unitaries on a compact
probability space `ν'`) has parallel error at most `η` in the sector `(numFwd w, numBwd w)`. Then

  `|E_Y Tr(T_av J_w(V)) − E_Haar Tr(T_av J_w(V))| ≤ η + 2δ + 4√(2δ)`.

The proof is (3.25)–(3.27): `T_av ⪯ L_N(S_A) = H + E₊ − E₋ ⪯ H + E₊` with `E± = L_N(X±)` and `H = L_N(S_H)`
(`Sandwich/OuterAvg.lean`); Lemma 3.2 (`Rqc.exists_uniform_perturb_of_le`) gives `0 ⪯ T₀ ⪯ H` with
`|Tr((T_av − T₀) J_w(V))| ≤ δ + 2√δ` for every unitary `V` (using `Tr(H J_w(V)) = 1` and, by Lemma 3.4,
`Tr(E₊ J_w(V)) = δ`); Lemma 3.3 on the physical wires (`abs_sub_le_of_parErrLe_wires`) bounds the bias of `T₀` by
`η`. The exact constant is `η + 2δ + 4√δ`; the statement uses the weaker `4√(2δ)` of `OneSidedSandwich`.

## Further pieces

* `isUnitaryAvg_integral`: the law of a continuous family of unitaries is an `IsUnitaryAvg`;
* `innerOp`, `wordLink_mul_right`: the first segment `B` (fired first) is absorbed into the tester:
  `J_w(V B) = innerOp w B · J_w(V) · (innerOp w B)†`, and `isTester_conj_innerOp`: the conjugated tester is a tester;
* `re_trace_mul_avgLink_sub_le`: `WordErrLe` of the outer law on `w'` bounds `re Tr(T (S_A − S_H))` for every tester
  `T` (the hypothesis of `Rqc.exists_posEnvelope`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Averages over continuous families of unitaries -/

section Law

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}

/-- The law `f ↦ E_x f(g x)` of a continuous family of unitaries is an `IsUnitaryAvg`. -/
theorem isUnitaryAvg_integral (hg : Continuous g) (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    IsUnitaryAvg (fun f => ∫ x, f (g x) ∂ν) := by
  refine ⟨fun f f' h => integral_congr_ae (Filter.Eventually.of_forall fun x => h _ (hgU x)), fun f hf => ?_⟩
  beta_reduce
  have hint : Integrable (fun x => f (g x)) ν := Rqc.integrable_of_continuous ν (hf.comp hg)
  rw [integral_sub (integrable_const _) hint, integral_const]
  simp

/-- **Hypothesis of Lemma 3.1 from the outer strong-design bound.** If every experiment on the word `w'` has error at
most `δ` for the law of `g`, then `re Tr(T (S_A − S_H)) ≤ δ` for every tester `T`, where `S_A = E_x J_{w'}(g x)` and
`S_H = E_Haar J_{w'}(U)`. -/
theorem re_trace_mul_avgLink_sub_le [Nonempty (StrongDesign.Reg n q)] {r : ℕ} (w' : Word r) (hg : Continuous g)
    (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) {δ : ℝ}
    (hS : WordErrLe (fun f => ∫ x, f (g x) ∂ν) w' δ)
    {T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hT : Rqc.IsTester r T) :
    (T * (avgLink ν w' g - avgLink (haar (StrongDesign.Reg n q)) w'
      (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)))).trace.re
      ≤ δ := by
  have h := abs_sub_le_of_wordErrLe (isUnitaryAvg_integral hg hgU) hS hT
  have hc : Continuous fun V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
      (T * wordLink w' V).trace :=
    (continuous_const.matrix_mul (continuous_wordLink (Ω := Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)
      w' continuous_id)).matrix_trace
  have e1 := Complex.reCLM.integral_comp_comm (Rqc.integrable_of_continuous ν (hc.comp hg))
  have e2 := Complex.reCLM.integral_comp_comm
    (integrable_haar_of_continuous (ι := StrongDesign.Reg n q) (hc.comp continuous_subtype_val))
  simp only [Complex.reCLM_apply, Function.comp_apply] at e1 e2
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_avgLink w' hg,
    trace_mul_avgLink w' continuous_subtype_val, ← e1, ← e2]
  exact (le_abs_self _).trans h

end Law

/-! ## Absorbing the first segment -/

section Inner

variable {r : ℕ}

/-- `1 ⊗ R_w(B)ᵀ` on the physical wires: `base(B)ᵀ` on the input of the slots `U, Ū` and on the output of the slots
`Uᵀ, U†`. -/
def innerOp (w : Word r) (B : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ :=
  Rqc.localOp (fun j => if (w j).swaps then ((w j).base B)ᵀ else 1)
    (fun j => if (w j).swaps then 1 else ((w j).base B)ᵀ)

theorem innerOp_eq (w : Word r) (B : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    innerOp w B = reindex (canonWires w).symm (canonWires w).symm
      ((1 : Matrix (PReg n q (numFwd w) (numBwd w)) (PReg n q (numFwd w) (numBwd w)) ℂ) ⊗ₖ
        (parRep (numFwd w) (numBwd w) B)ᵀ) := by
  have hP : (parRep (numFwd w) (numBwd w) B)ᵀ =
      reindex (sortWires w) (sortWires w) (Rqc.kronPi fun j => ((w j).base B)ᵀ) := by
    rw [← reindex_sortWires_kronPi, transpose_reindex, Rqc.kronPi_transpose]
  have h1 : (1 : Matrix (PReg n q (numFwd w) (numBwd w)) (PReg n q (numFwd w) (numBwd w)) ℂ) =
      reindex (sortWires w) (sortWires w)
        (Rqc.kronPi fun _ : Fin r => (1 : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) := by
    rw [Rqc.kronPi_one, reindex_apply, submatrix_one_equiv]
  have he : ((sortWires w).prodCongr (sortWires w)).trans (canonWires (n := n) (q := q) w).symm =
      (Rqc.wireSwap fun j => (w j).swaps).symm :=
    Equiv.ext fun ⟨x1, x2⟩ => by simp [canonWires]
  rw [hP, h1, kroneckerMap_reindex, ← Rqc.reindex_reindex, he, Rqc.reindex_wireSwap_symm_kronPi_kronecker]
  rfl

/-- **The first segment is absorbed into the tester:** `J_w(V B) = innerOp w B · J_w(V) · (innerOp w B)†`. -/
theorem wordLink_mul_right (w : Word r) (V B : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    wordLink w (V * B) = innerOp w B * wordLink w V * (innerOp w B)ᴴ := by
  have h := Rqc.vecProj_mul_mul
    (1 : Matrix (PReg n q (numFwd w) (numBwd w)) (PReg n q (numFwd w) (numBwd w)) ℂ)
    (parRep (numFwd w) (numBwd w) V) (parRep (numFwd w) (numBwd w) B)
  rw [Matrix.one_mul, ← parRep_mul] at h
  rw [wordLink_eq, wordLink_eq, innerOp_eq, h, conjTranspose_reindex, Rqc.reindex_mul_reindex,
    Rqc.reindex_mul_reindex]

/-- Conjugating a tester by `innerOp w B` (`B` unitary) gives a tester. -/
theorem isTester_conj_innerOp (w : Word r)
    {T : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hT : Rqc.IsTester r T)
    {B : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hB : B ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    Rqc.IsTester r ((innerOp w B)ᴴ * T * innerOp w B) := by
  obtain ⟨N, hN, hT0, hNT⟩ := hT
  have hb : ∀ Q : Query, (Q.base B)ᵀ ∈ unitaryGroup (StrongDesign.Reg n q) ℂ := fun Q =>
    transpose_mem_unitaryGroup (by unfold Query.base; split_ifs; exacts [hB, map_star_mem_unitaryGroup hB])
  refine ⟨_, hN.conj_localOp (fun j => if (w j).swaps then ((w j).base B)ᵀ else 1)
    (fun j => if (w j).swaps then 1 else ((w j).base B)ᵀ) (fun j => ?_) (fun j => ?_),
    hT0.conjTranspose_mul_mul_same _, ?_⟩
  · split_ifs
    · exact Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (hb _)
    · rw [conjTranspose_one, Matrix.mul_one]
  · split_ifs
    · rw [conjTranspose_one, Matrix.mul_one]
    · exact Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (hb _)
  · have h := hNT.conjTranspose_mul_mul_same (innerOp w B)
    rwa [Matrix.mul_sub, Matrix.sub_mul] at h

end Inner

/-! ## The core bound -/

/-- **Eisert notes, (3.25)–(3.27): the tester core of the sandwiching bound** (half norm). See the module
docstring. -/
theorem abs_sub_le_sandwich_core {r : ℕ} (w : Word (r + 1)) (hlast : (w (Fin.last r)).swaps = false)
    {T : Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hT : Rqc.IsTester (r + 1) T)
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {g : Ω → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hg : Continuous g) (hgU : ∀ x, g x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {Xp Xm : Matrix (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin r → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ} (hXp : Xp.PosSemidef) (hXm : Xm.PosSemidef)
    (hX : avgLink ν (initWord w) g - avgLink (haar (StrongDesign.Reg n q)) (initWord w)
      (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) = Xp - Xm)
    (hXpN : ∀ N', Rqc.IsCoStrategy r N' → (N' * Xp).trace = (δ : ℂ))
    {Ω' : Type*} [TopologicalSpace Ω'] [CompactSpace Ω'] [MeasurableSpace Ω'] [OpensMeasurableSpace Ω']
    (ν' : Measure Ω') [IsProbabilityMeasure ν'] {Y : Ω' → Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ}
    (hY : Continuous Y) (hYU : ∀ x, Y x ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) {η : ℝ}
    (hη : ParErrLe (fun f => ∫ x, f (Y x) ∂ν') (numFwd w) (numBwd w) η) :
    |∫ x, (avgConj ν w g T * wordLink w (Y x)).trace.re ∂ν' -
        haarLaw (fun V => (avgConj ν w g T * wordLink w V).trace.re)| ≤ η + 2 * δ + 4 * √(2 * δ) := by
  obtain ⟨N, hN, hT0, hTN⟩ := hT
  obtain ⟨Ξ, hΞ, rfl, N', hN', hpt⟩ := hN
  have hΞN : Rqc.IsCoStrategy r (Rqc.ptraceRight Ξ) := hpt ▸ hN'
  have hNc : Rqc.IsCoStrategy (r + 1) (Rqc.idLastOut Ξ) := ⟨Ξ, hΞ, rfl, N', hN', hpt⟩
  have hH := posSemidef_haarNorm w hlast hΞ
  have hEp := posSemidef_posLink w hΞ hXp
  have hEm := posSemidef_posLink w hΞ hXm
  have hTav := posSemidef_avgConj (ν := ν) w hg hT0
  have hNav := posSemidef_posLink_avgLink_sub_avgConj (ν := ν) w hlast hg hgU hTN
  have hSA : avgLink ν (initWord w) g = avgLink (haar (StrongDesign.Reg n q)) (initWord w)
      (fun U : UG (StrongDesign.Reg n q) => (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) +
      Xp - Xm := by
    rw [add_sub_assoc, ← hX]; abel
  -- (3.25): `T_av ⪯ L_N(S_A) = H + E₊ − E₋`
  have hHE : (haarNorm w Ξ + posLink w Ξ Xp - avgConj ν w g T).PosSemidef := by
    have e : haarNorm w Ξ + posLink w Ξ Xp - avgConj ν w g T =
        (posLink w Ξ (avgLink ν (initWord w) g) - avgConj ν w g T) + posLink w Ξ Xm := by
      rw [hSA, posLink_sub, posLink_add, haarNorm]; abel
    rw [e]
    exact hNav.add hEm
  -- Lemma 3.2
  obtain ⟨T₀, hT₀, hHT₀, hpert⟩ := Rqc.exists_uniform_perturb_of_le hH hEp hTav hHE
  have hptw : ∀ V ∈ unitaryGroup (StrongDesign.Reg n q) ℂ,
      |(avgConj ν w g T * wordLink w V).trace.re - (T₀ * wordLink w V).trace.re| ≤ δ + √(2 * (2 * δ)) := by
    intro V hV
    have hJ : (wordLink w V).PosSemidef := Rqc.posSemidef_linkOp _
    have h1 : (haarNorm w Ξ * wordLink w V).trace.re ≤ 1 := by
      rw [trace_haarNorm_mul_wordLink w hlast hNc hV, Complex.one_re]
    obtain ⟨N'', hN'', htr⟩ := exists_coStrategy_trace_posLink w hΞN hV
    have h2 : (posLink w Ξ Xp * wordLink w V).trace.re ≤ 2 * δ / 2 := by
      rw [htr, trace_mul_comm, hXpN N'' hN'', Complex.ofReal_re]
      linarith
    have h := hpert (2 * δ) _ hJ h1 h2
    rw [Matrix.sub_mul, trace_sub] at h
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h.trans_eq ?_)
    ring
  -- the two averages
  have hcont : ∀ M : Matrix (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q)
      (Fin (r + 1) → StrongDesign.Reg n q × StrongDesign.Reg n q) ℂ,
      Continuous fun V : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => (M * wordLink w V).trace.re :=
    fun M => Complex.continuous_re.comp ((continuous_const.matrix_mul
      (continuous_wordLink (Ω := Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) w continuous_id)).matrix_trace)
  have hA1 := Rqc.abs_integral_sub_le (ν := ν') (Rqc.integrable_of_continuous ν' ((hcont (avgConj ν w g T)).comp hY))
    (Rqc.integrable_of_continuous ν' ((hcont T₀).comp hY)) (fun x => hptw _ (hYU x))
  have hA2 := Rqc.abs_integral_sub_le (ν := haar (StrongDesign.Reg n q))
    (integrable_haar_of_continuous ((hcont (avgConj ν w g T)).comp continuous_subtype_val))
    (integrable_haar_of_continuous ((hcont T₀).comp continuous_subtype_val)) (fun U => hptw _ U.2)
  -- Lemma 3.3
  have hA3 := abs_sub_le_of_parErrLe_wires (isUnitaryAvg_integral hY hYU) w hη hH
    (fun U hU => commute_haarNorm_outerOp w hlast hU)
    (trace_haarNorm_mul_wordLink w hlast hNc (one_mem _)) hT₀ hHT₀
  simp only [Function.comp_apply] at hA1 hA2 hA3
  unfold haarLaw at hA3 ⊢
  have hsq : √(2 * (2 * δ)) ≤ 2 * √(2 * δ) := by
    rw [show (2 : ℝ) * (2 * δ) = 2 ^ 2 * (2 * δ) / 2 by ring]
    calc √(2 ^ 2 * (2 * δ) / 2) ≤ √(2 ^ 2 * (2 * δ)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * √(2 * δ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [abs_le] at hA1 hA2 hA3 ⊢
  constructor <;> linarith [hA1.1, hA1.2, hA2.1, hA2.2, hA3.1, hA3.2]

end StrongKDesign
