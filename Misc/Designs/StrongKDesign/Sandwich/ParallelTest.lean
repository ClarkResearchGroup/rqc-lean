import Misc.AdaptiveTests.EffectFactor
import Designs.Model.Compose
import Misc.Designs.StrongKDesign.Sandwich.Link

/-!
# An invariant normalization gives a parallel test (Eisert notes, Lemma 3.3)

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`), Lemma 3.3, stated in the parallel-test language of
`Designs/Model/ErrorStatement.lean`. Write `R = R_{p,p'}` (`parRep p p'`, on `PReg n q p p'`) and
`J_μ = E_μ |R(U)⟩⟩⟨⟨R(U)|` (`vecProj`, `Misc/AdaptiveTests/Link.lean`). Let `H ⪰ 0` commute with every
`R(U) ⊗ 1` (`U` unitary) and satisfy `⟨⟨I|H|I⟩⟩ = 1`. Then every effect `0 ⪯ T₀ ⪯ H` obeys

  `|E_μ Tr(T₀ |R(U)⟩⟩⟨⟨R(U)|) − E_Haar Tr(T₀ |R(U)⟩⟩⟨⟨R(U)|)| ≤ ε`

whenever `ParErrLe μ p p' ε` (`½ ‖Φ^{p,p'}_μ − Φ^{p,p'}_Haar‖_◇ ≤ ε`, half norm). This is (3.10) of the notes: there
the right side is `½ ‖Φ_μ − Φ_H‖_◇`, which is the half-norm error `ε` of the repository.

## Proof

`exists_sqrt_factor_effect` (`Misc/AdaptiveTests/EffectFactor.lean`) writes `T₀ = G F G` with `G = √H` and an effect
`0 ⪯ F ⪯ 1`; `G` commutes with `R(U) ⊗ 1`. With `ρ₀ = G |I⟩⟩⟨⟨I| G` (trace `⟨⟨I|H|I⟩⟩ = 1`) and
`|R(U)⟩⟩ = (R(U) ⊗ 1) |I⟩⟩`, the pairing `Tr(T₀ |R(U)⟩⟩⟨⟨R(U)|)` is the probability of the outcome `F` of the
parallel test with input `ρ₀` (reference `PReg n q p p'`) and POVM `{F, 1 − F}` (eqs. (3.11)–(3.13)). The total
variation distance of a two-outcome distribution is the difference of the probabilities of one outcome.

## Ensembles

An `Avg` is an arbitrary functional, so the lemma assumes `IsUnitaryAvg μ`: `μ` only sees the values of a test
function on unitaries, and `μ (1 − f) = 1 − μ f` for continuous `f`. It holds for `haarLaw`, `lawAvg S` and
`lawInvAvg S` (`isUnitaryAvg_haarLaw`, `isUnitaryAvg_lawAvg`, `isUnitaryAvg_lawInvAvg`).

## Main results

* `abs_sub_le_of_parErrLe`: Lemma 3.3;
* `IsUnitaryAvg` and its instances for the three ensembles of `Defs.lean`;
* `vecProj_parRep`: `|R(U)⟩⟩⟨⟨R(U)| = (R(U) ⊗ 1) |I⟩⟩⟨⟨I| (R(U) ⊗ 1)†`;
* `continuous_vecProj_parRep`.
-/

open Matrix MeasureTheory Rqc
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Ensemble functionals that are expectations over unitaries -/

/-- `μ` only sees the values of a test function on unitaries, and `μ (1 − f) = 1 − μ f` for continuous `f`. -/
def IsUnitaryAvg (μ : Avg n q) : Prop :=
  (∀ f g : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ, (∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ, f U = g U) → μ f = μ g) ∧
    ∀ f : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ → ℝ, Continuous f → μ (fun U => 1 - f U) = 1 - μ f

theorem isUnitaryAvg_haarLaw : IsUnitaryAvg (haarLaw (n := n) (q := q)) := by
  refine ⟨fun f g h => ?_, fun f hf => ?_⟩
  · unfold haarLaw
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => h _ U.2)
  · have hint : Integrable (fun U : UG (StrongDesign.Reg n q) => f (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ)) (haar (StrongDesign.Reg n q)) :=
      integrable_haar_of_continuous (hf.comp continuous_subtype_val)
    unfold haarLaw
    rw [integral_sub (integrable_const _) hint, integral_const]
    simp

theorem isUnitaryAvg_lawAvg {L : ℕ} (S : Fin L → Edge n) : IsUnitaryAvg (lawAvg (q := q) S) := by
  refine ⟨fun f g h => ?_, fun f hf => ?_⟩
  · unfold lawAvg
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => h _ (circuit_mem_unitary S x))
  · have hint : Integrable (fun x => f (circuit S x)) (gateMeasure q L) :=
      Rqc.integrable_of_continuous _ (hf.comp (continuous_circuit S))
    unfold lawAvg
    rw [integral_sub (integrable_const _) hint, integral_const]
    simp

theorem isUnitaryAvg_lawInvAvg {L : ℕ} (S : Fin L → Edge n) : IsUnitaryAvg (lawInvAvg (q := q) S) := by
  refine ⟨fun f g h => ?_, fun f hf => ?_⟩
  · unfold lawInvAvg
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => h _ (star (circU (q := q) S x)).2)
  · have hint : Integrable (fun x => f (circuit S x)ᴴ) (gateMeasure q L) :=
      Rqc.integrable_of_continuous _ (hf.comp (continuous_subtype_val.comp (continuous_star_circU S)))
    unfold lawInvAvg
    rw [integral_sub (integrable_const _) hint, integral_const]
    simp

/-! ## The Choi vectors of the parallel representation -/

/-- `|R(U)⟩⟩⟨⟨R(U)| = (R(U) ⊗ 1) |I⟩⟩⟨⟨I| (R(U) ⊗ 1)†`. -/
theorem vecProj_parRep (p p' : ℕ) (U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ) :
    vecProj (parRep p p' U) = (parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)) *
      vecProj (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) *
      (parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ))ᴴ := by
  have := vecProj_mul_mul (parRep p p' U) (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)
    (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)
  rwa [Matrix.mul_one, Matrix.mul_one, transpose_one] at this

theorem continuous_vecProj_parRep (p p' : ℕ) :
    Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => vecProj (parRep p p' U) := by
  have h0 := continuous_parRep (n := n) (q := q) p p' (Ψ := fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => U)
    continuous_id
  refine continuous_matrix fun x y => ?_
  simp only [vecProj_apply]
  exact (h0.matrix_elem _ _).mul (h0.matrix_elem _ _).star

/-- For a two-outcome parallel test and a unitary `U`, the two outcome probabilities add up to one. -/
theorem parProb_false_add_true {α : Type*} [Fintype α] [DecidableEq α] {p p' : ℕ} (t : ParTest n q p p' α Bool)
    {U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ} (hU : U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ) :
    parProb t U false + parProb t U true = 1 := by
  unfold parProb
  rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
  have hs : t.M false + t.M true = 1 := by rw [← t.M_sum, Fintype.sum_bool, add_comm]
  have hYY : (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep p p' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
    ext1_unitary (parRep_mem p p' hU)
  rw [hs, Matrix.one_mul, trace_mul_comm, ← Matrix.mul_assoc, hYY, Matrix.one_mul, t.ρ_trace, Complex.one_re]

/-! ## Lemma 3.3 -/

/-- **Eisert notes, Lemma 3.3** (half norm). Let `H ⪰ 0` commute with every `R_{p,p'}(U) ⊗ 1` (`U` unitary) with
`⟨⟨I|H|I⟩⟩ = 1`, and let `0 ⪯ T₀ ⪯ H`. If every parallel test of the `(p, p')` sector has error at most `ε` for
`μ`, then `|E_μ Tr(T₀ J(U)) − E_Haar Tr(T₀ J(U))| ≤ ε` with `J(U) = |R_{p,p'}(U)⟩⟩⟨⟨R_{p,p'}(U)|`. -/
theorem abs_sub_le_of_parErrLe {μ : Avg n q} (hμ : IsUnitaryAvg μ) {p p' : ℕ} {ε : ℝ}
    (hε : ParErrLe μ p p' ε)
    {H T₀ : Matrix (PReg n q p p' × PReg n q p p') (PReg n q p p' × PReg n q p p') ℂ} (hH : H.PosSemidef)
    (hinv : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ,
      Commute H (parRep p p' U ⊗ₖ (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)))
    (hnorm : (H * vecProj (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ)).trace = 1)
    (hT : T₀.PosSemidef) (hTH : (H - T₀).PosSemidef) :
    |μ (fun U => (T₀ * vecProj (parRep p p' U)).trace.re) -
        haarLaw (fun U => (T₀ * vecProj (parRep p p' U)).trace.re)| ≤ ε := by
  obtain ⟨G, F, hG, hGG, hF, hF1, hGFG, hcomm⟩ := exists_sqrt_factor_effect hH hT hTH
  have hρ : (G * vecProj (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) * Gᴴ).trace = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hG, hGG, hnorm]
  -- the parallel test: input `ρ₀ = G |I⟩⟩⟨⟨I| G`, POVM `{F, 1 − F}`
  let t : ParTest n q p p' (PReg n q p p') Bool :=
    { ρ := G * vecProj (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) * Gᴴ
      ρ_psd := (posSemidef_vecProj _).mul_mul_conjTranspose_same G
      ρ_trace := hρ
      M := fun o => cond o F (1 - F)
      M_psd := fun o => by cases o; exacts [hF1, hF]
      M_sum := by
        have h : F + (1 - F) = 1 := by abel
        rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        convert h }
  have hfc : Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ =>
      (T₀ * vecProj (parRep p p' U)).trace.re :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul (continuous_vecProj_parRep p p')).matrix_trace)
  have htrue : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ,
      parProb t U true = (T₀ * vecProj (parRep p p' U)).trace.re := by
    intro U hU
    simp only [parProb, t, Bool.cond_true]
    rw [vecProj_parRep, ← hGFG, trace_mul_conj_eq_of_factor hG (hcomm _ (hinv U hU))]
  have hfalse : ∀ U ∈ unitaryGroup (StrongDesign.Reg n q) ℂ,
      parProb t U false = 1 - (T₀ * vecProj (parRep p p' U)).trace.re := by
    intro U hU
    rw [← htrue U hU, ← parProb_false_add_true t hU, add_sub_cancel_right]
  have e1 := hμ.1 _ _ htrue
  have e2 := (hμ.1 _ _ hfalse).trans (hμ.2 _ hfc)
  have e3 := isUnitaryAvg_haarLaw.1 _ _ htrue
  have e4 := (isUnitaryAvg_haarLaw.1 _ _ hfalse).trans (isUnitaryAvg_haarLaw.2 _ hfc)
  have h := hε (PReg n q p p') Bool t
  unfold parErr tv at h
  rw [Fintype.sum_bool] at h
  beta_reduce at h
  rw [e1, e2, e3, e4] at h
  have habs : ∀ a b : ℝ, |1 - a - (1 - b)| = |a - b| := fun a b => by
    rw [show 1 - a - (1 - b) = -(a - b) by ring, abs_neg]
  rw [habs] at h
  linarith

end StrongKDesign
