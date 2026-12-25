import RqcLean.Haar.Mixed.Twirl11
import Designs.Strong.Additive.HigherMoments.Criteria.LargeRegions
import Designs.KCopies.Pairs.Sectors
import Designs.KCopies.Pairs.PairBridge

/-!
# Eisert's Lemma 5.2: pairing weights after a two-design prefix

Notes `Notes/strong_designs_lattice_rewrite.pdf`, Lemma 5.2, eqs. (5.5)–(5.6). Sector `(p, p') = (r + 1, r' + 1)`,
register `PReg n q p p' × α` (reference `α`), `D = q^n`. For a region `B` of `h = q^{|B|}` dimensions and a forward
copy `i`, a conjugate copy `j`, the local pair projector is `Ω_{ij,B} = Ω_B ⊗ 1` (`latPair B i j α`): the projector
onto the maximally entangled state of the `B` parts of copies `i` and `j`, with the identity on everything else.

**Lemma 5.2 (`latPair_weight_le`).** If the prefix `S` has `(1,1)` parallel error at most `η`
(`ParErrLe (lawAvg S) 1 1 η`, the first half of `MErrLe S η`), then for every state `ρ`
`re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, where `Ω_{ij} = V_{ij} V_{ij}† ⊗ 1` is the global pair
projector of the copies `i, j` (Eisert's `Ω_{ij,Λ}`). For a state supported on the global `Q` the last term vanishes
(`latPair_weight_le_of_Q`), which is Eisert's (5.5) for one pair; the repo norm is half the trace norm, so Eisert's
`η₂/2` is `η` here.

Proof, as in the notes. Under the relabelling `pairSplit` that splits off the copies `i, j`, the representation is
`(U ⊗ Ū) ⊗ R_{r,r'}(U) ⊗ 1` and `Ω_{ij,B} = (Ω_B ⊗ 1) ⊗ 1`; since `R_{r,r'}(U)` is unitary it drops out of the weight
(`trace_kron_conj_eq`). The weight is therefore the outcome probability of a parallel test of the `(1,1)` sector with
reference `PReg n q r r' × α` (`pairTest`), so it differs from its Haar value by at most `η`. The Haar value is
`(c² − 1)/(D² − 1) · 1 + (D² − c²)/(D² − 1) · re tr(Ω_{ij} ρ) ≤ h⁻² + re tr(Ω_{ij} ρ)`, `c = D/h`
(`Rqc.integral_re_trace_splitEprOp_le`, the commutant of `U ⊗ Ū` through the partial transpose).

Summing over the `p p'` pairs and using Eisert's Lemma 5.1 (`P_B ≤ α_h⁻¹ Σ_{ij} Ω_{ij,B}`) gives (5.5):
`re tr(P_B Φ_S ρ) ≤ (p p'/α_h)(h⁻² + η)` for `Q`-supported states (`proj_weight_le_of_Q`). The Lemma 5.1 comparison
is taken as a hypothesis `PairDominated` of a precise form, because the local projectors used downstream
(`1 − regionPairKerProj e`, `Designs/KCopies/Pairs/PairProjection.lean`) live on the register of a region bridge;
`pairDominated_of_compat` derives it from Lemma 5.1 (`pairKerCompl_le_pairSum_div`) for a bridge that carries
`pairOp h i j ⊗ 1` to `h • latPair B i j α` (`BridgePairCompat`); both are in `Designs/KCopies/Pairs/PairBridge.lean`.

## Later gates and the constants

* Appending gates does not increase the `(1,1)` error (`mErrLe_cat_right`), so the bound holds for the state after
  the prefix `W` followed by any further gates.
* Prop 5.4 (`Drel_sweepSeq_le_qsector`, `Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean`) needs
  `96 k n log q · w ≤ midTmin k θ` for the weight bound `w`. With its blocks (`|B_i| ≥ 2ℓ`, `α_h ≥ 1/2`, `p p' ≤ k²/4`)
  the weight is at most `w₂ = (k²/2)(q^{-4ℓ} + η)`. We take the two-design accuracy
  **`eta2 L D q k θ = midTmin k θ / (96 k³ n log q)`** and prove `96 k n log q · w₂ ≤ midTmin k θ` for
  `η ≤ eta2` (`weight_const_le_midTmin`); see `Designs/Strong/Additive/HigherMoments/Criteria/PairConstants.lean`.

## Main results

* `pair11`, `pairTest`, `parProb_pairTest_true`: the `(1,1)` test of one pair;
* **`latPair_weight_le`** (Lemma 5.2 for one pair, any state), `globalPair_weight_eq_zero`,
  **`latPair_weight_le_of_Q`** (global-`Q` input);
* **`proj_weight_le`**, **`proj_weight_le_of_Q`** (eq. (5.5));
* **`pairWeightLe_of_parErrLe`**: the hypothesis `PairWeightLe` of `Designs/KCopies/Pairs/LocalPairs.lean`
  (Lemma 5.2 in hypothesis form) from the `(1,1)` error of the prefix, with
  `τ = α_h⁻¹ (r + 1)(r' + 1)(h⁻² + η)`, `h = q^{|B|}`.

The operators `latPair`, `globalPair`, `regionEpr` and the relabelling `pairSplit` are in
`Designs/KCopies/Pairs/PairOperators.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## The `(1,1)` test of one pair -/

section Test

variable {n q : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

variable (β) in
/-- The relabelling `PReg n q 1 1 × β ≃ (Reg n q × Reg n q) × β`. -/
def pair11 : PReg n q 1 1 × β ≃ (Reg n q × Reg n q) × β where
  toFun x := ((x.1.1 0, x.1.2 0), x.2)
  invFun y := ((fun _ => y.1.1, fun _ => y.1.2), y.2)
  left_inv x := by
    obtain ⟨⟨u, w⟩, b⟩ := x
    simp only [Prod.mk.injEq, and_true]
    constructor <;> funext k <;> rw [Subsingleton.elim k 0]
  right_inv _ := rfl

omit [Fintype β] in
theorem parRep11_kron_one_submatrix (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (parRep 1 1 U ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β).symm (pair11 β).symm =
      (U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [parRep, pair11]

/-- The parallel test of the `(1,1)` sector with reference `β`: input state `σ` (relabelled by `pair11`), POVM
`{M ⊗ 1, (1 − M) ⊗ 1}`. -/
def pairTest (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (σ : Matrix ((Reg n q × Reg n q) × β) ((Reg n q × Reg n q) × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet ((Reg n q × Reg n q) × β)) : ParTest n q 1 1 β Bool where
  ρ := σ.submatrix (pair11 β) (pair11 β)
  ρ_psd := hσ.1.submatrix _
  ρ_trace := by rw [Rqc.trace_submatrix_equiv, trace_eq_one_of_mem_stateSet hσ]
  M b := if b then (M ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β)
    else ((1 - M) ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β)
  M_psd b := by
    cases b
    · exact (hM1.kronecker PosSemidef.one).submatrix _
    · exact (hM.kronecker PosSemidef.one).submatrix _
  M_sum := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    change ((M ⊗ₖ (1 : Matrix β β ℂ)) + ((1 - M) ⊗ₖ (1 : Matrix β β ℂ))).submatrix (pair11 β) (pair11 β) = 1
    rw [← add_kronecker, add_sub_cancel, one_kronecker_one, submatrix_one_equiv]

theorem parProb_pairTest_true (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ) (hM : M.PosSemidef)
    (hM1 : (1 - M).PosSemidef) (σ : Matrix ((Reg n q × Reg n q) × β) ((Reg n q × Reg n q) × β) ℂ)
    (hσ : σ ∈ Rqc.stateSet ((Reg n q × Reg n q) × β)) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    parProb (pairTest M hM hM1 σ hσ) U true =
      ((M ⊗ₖ (1 : Matrix β β ℂ)) * (((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        ((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace.re := by
  have hR : parRep 1 1 U ⊗ₖ (1 : Matrix β β ℂ) =
      ((U ⊗ₖ U.map star) ⊗ₖ (1 : Matrix β β ℂ)).submatrix (pair11 β) (pair11 β) := by
    rw [← parRep11_kron_one_submatrix, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  simp only [parProb, pairTest, ite_true]
  rw [hR, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    Rqc.trace_submatrix_equiv]

end Test

/-! ## Lemma 5.2 for one pair -/

section Weight

variable {n q r r' : ℕ}

/-- **Eisert's Lemma 5.2 for one pair, any input state.** Let `q ≥ 2`, `n ≥ 1`, `B` a region of `h = q^{|B|}`
dimensions, `i` a forward and `j` a conjugate copy of the sector `(r + 1, r' + 1)`, and `S` a schedule whose law has
`(1,1)` parallel error at most `η` (half norm). For every state `ρ` (any finite reference `α`),
`re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, `Φ_S = chanList (List.ofFn S)`. -/
theorem latPair_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {a : ℕ} (S : Fin a → Edge n) {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re := by
  have hq1 : 1 ≤ q := by omega
  set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
  set ρ' := ρ.submatrix ps.symm ps.symm with hρ'def
  have hρ' : ρ' ∈ Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    ⟨hρ.1.submatrix _, by rw [hρ'def, Rqc.trace_submatrix_equiv]; exact hρ.2⟩
  set M := regionEpr (q := q) B with hMdef
  have hM := Rqc.posSemidef_of_proj (conjTranspose_regionEpr (q := q) B) (regionEpr_mul_self hq1 B)
  have hM1 := posSemidef_one_sub_of_proj (conjTranspose_regionEpr (q := q) B) (regionEpr_mul_self hq1 B)
  set t := pairTest M hM hM1 ρ' hρ' with htdef
  -- the weight at a fixed unitary is the outcome probability of the `(1,1)` test
  have hpt : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, U ∈ unitaryGroup (Reg n q) ℂ →
      (latPair α B i j * ((parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re = parProb t U true := by
    intro U hU
    rw [htdef, parProb_pairTest_true]
    congr 1
    have hR : parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
        ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix ps ps := by
      rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hρs : ρ = ρ'.submatrix ps ps := by
      rw [hρ'def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hRu : (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hU)
    rw [latPair, hR, hρs, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
    exact trace_kron_conj_eq M (U ⊗ₖ U.map star) hRu ρ'
  -- the circuit side
  have hcirc : (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
      lawAvg S (fun U => parProb t U true) := by
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q a) (latPair α B i j)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  -- the test bound
  have htest : lawAvg S (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
    let _ : DecidableEq (PReg n q 1 1 × (PReg n q r r' × α)) :=
      @instDecidableEqProd _ _ inferInstance inferInstance
    have h := hS _ Bool t
    unfold parErr tv at h
    rw [Fintype.sum_bool] at h
    have hsum : ∀ X, X.trace.re = 1 → (t.M true * X).trace.re + (t.M false * X).trace.re = 1 := fun X hX => by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
      have hs := t.M_sum
      rw [Fintype.sum_bool] at hs
      rw [hs, Matrix.one_mul, hX]
    have hl := hsum (circChan 1 1 _ S t.ρ) (by
      rw [circChan_eq_chanList, trace_chanList, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← lawAvg_parProb, ← lawAvg_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |lawAvg S (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |lawAvg S (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (lawAvg S (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
    linarith
  -- the Haar side
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ q := hq
      _ ≤ q ^ n := Nat.le_self_pow (by omega) q
  have hhaar : haarLaw (fun U => parProb t U true) ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + (globalPair α i j * ρ).trace.re := by
    have hpt' : ∀ U : StrongDesign.UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true =
        (((((Fintype.card ({s // s ∈ B} → Fin q) : ℂ)⁻¹ • Rqc.splitEprOp (pairRegionSplit (q := q) B))) ⊗ₖ
          (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
          ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' *
          (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ))ᴴ)).trace.re := fun U => by
      rw [htdef, parProb_pairTest_true]
      rfl
    unfold haarLaw
    simp_rw [hpt']
    refine (Rqc.integral_re_trace_splitEprOp_le (ι := Reg n q) hd (pairRegionSplit (q := q) B) hρ'.1).trans
      (le_of_eq ?_)
    have hglob : (globalPair α i j * ρ).trace =
        ((((Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q)) ⊗ₖ
          (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace := by
      rw [← Rqc.trace_submatrix_equiv _ ps.symm, ← submatrix_mul_equiv _ _ _ ps.symm, globalPair, ← hps,
        submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [hglob, card_region, hρ'.2]
    push_cast
    ring
  rw [hcirc]
  linarith

end Weight

/-! ## Global `Q`-supported inputs -/

section GlobalQ

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- A state supported on the global `Q = 1 − pairProj` (Eisert (5.2)) has no weight on any global pair projector
`Ω_{ij}`. -/
theorem globalPair_weight_eq_zero
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosSemidef)
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (globalPair α i j * ρ).trace.re = 0 := by
  set P := pairProj (n := n) (q := q) r r' α with hPdef
  have hPρ : P * ρ = 0 := by
    have : ρ - P * ρ = ρ := by rw [Matrix.sub_mul, Matrix.one_mul] at hQ; exact hQ
    have h2 : P * ρ = ρ - (ρ - P * ρ) := by abel
    rw [h2, this, sub_self]
  have hρP : ρ * P = 0 := by
    have h := congrArg Matrix.conjTranspose hPρ
    rw [conjTranspose_mul, hρ.isHermitian.eq, conjTranspose_pairProj, conjTranspose_zero] at h
    exact h
  have hAA : (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) =
      (∑ i, ∑ j, (eprIns (n := n) (q := q) i j * (eprIns (n := n) (q := q) i j)ᴴ :
        Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
    eprIso_mul_conjTranspose r r' α
  have hPA : P * (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) =
      (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) := by
    rw [← Matrix.mul_assoc, hPdef, pairProj, Rqc.rangeProj_mul_self]
  -- `tr(A A† ρ) = 0`
  have htot : ((eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) * ρ).trace = 0 := by
    rw [← hPA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hρP, Matrix.mul_zero, trace_zero]
  rw [hAA, sum_kronecker_right] at htot
  simp_rw [sum_kronecker_right, Matrix.sum_mul, trace_sum] at htot
  have hnn : ∀ i' : Fin (r + 1), ∀ j' : Fin (r' + 1), 0 ≤ (globalPair α i' j' * ρ).trace.re := fun i' j' => by
    rw [globalPair_eq]
    exact re_trace_mul_nonneg ((posSemidef_self_mul_conjTranspose _).kronecker PosSemidef.one) hρ
  have hsum : ∑ i' : Fin (r + 1), ∑ j' : Fin (r' + 1), (globalPair α i' j' * ρ).trace.re = 0 := by
    simp_rw [globalPair_eq]
    have := congrArg Complex.re htot
    simpa [Complex.re_sum] using this
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j').1 hsum i
    (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hnn i j').1 hi j (Finset.mem_univ _)

/-- **Eisert's Lemma 5.2 for one pair, `Q`-supported input:** `re tr(Ω_{ij,B} Φ_S ρ) ≤ h⁻² + η`. -/
theorem latPair_weight_le_of_Q (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) {a : ℕ} (S : Fin a → Edge n) {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      1 / ((q : ℝ) ^ B.card) ^ 2 + η := by
  have h := latPair_weight_le hq hn B i j S hS hρ
  rwa [globalPair_weight_eq_zero hρ.1 hQ, add_zero] at h

end GlobalQ

/-! ## Summing over the pairs: eq. (5.5) -/

section Sum

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **Eisert's (5.5), any input state.** If `P ≤ c Σ_{ij} Ω_{ij,B}` and the prefix `S` has `(1,1)` error at most
`η`, then `re tr(P Φ_S ρ) ≤ c ((r + 1)(r' + 1)(h⁻² + η) + Σ_{ij} re tr(Ω_{ij} ρ))`, `h = q^{|B|}`. -/
theorem proj_weight_le (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n) {η c : ℝ}
    (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hc : 0 ≤ c)
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (P * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ).trace.re) := by
  set Y := chanList (r + 1) (r' + 1) α (List.ofFn S) ρ
  have hY : Y.PosSemidef := posSemidef_chanList _ _ α _ hρ.1
  have h1 := re_trace_mul_nonneg hP hY
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  simp_rw [Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (latPair α B i j * Y).trace.re ≤
      ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
        (1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => latPair_weight_le hq hn B i j S hS hρ
  have h3 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
      (1 / ((q : ℝ) ^ B.card) ^ 2 + η + (globalPair α i j * ρ).trace.re) =
      ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) +
        ∑ i, ∑ j, (globalPair α i j * ρ).trace.re := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3.le) hc
  linarith

/-- **Eisert's (5.5)**: for a `Q`-supported state, `re tr(P Φ_S ρ) ≤ c (r + 1)(r' + 1)(h⁻² + η)`. -/
theorem proj_weight_le_of_Q (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n)
    {η c : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η) (hc : 0 ≤ c)
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (P * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  have h := proj_weight_le hq hn B S hS hc hP hρ
  simp only [globalPair_weight_eq_zero hρ.1 hQ, Finset.sum_const_zero, add_zero] at h
  exact h

end Sum

/-! ## The bound as the hypothesis `PairWeightLe` -/

section WeightLe

variable {n q r r' : ℕ}

/-- **Eisert's Lemma 5.2 in the hypothesis form `PairWeightLe` of `Designs/KCopies/Pairs/LocalPairs.lean`.** If the
schedule `S` has `(1,1)` error at most `η` and `α_h > 0` (`h = q^{|B|}`), then
`PairWeightLe n q r r' B (List.ofFn S) (α_h⁻¹ (r + 1)(r' + 1)(h⁻² + η))`. -/
theorem pairWeightLe_of_parErrLe (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) {a : ℕ} (S : Fin a → Edge n)
    {η : ℝ} (hS : ParErrLe (lawAvg (q := q) S) 1 1 η)
    (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLe n q r r' B (List.ofFn S) ((pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
      (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  intro α _ _ ρ hρ hQ
  exact proj_weight_le_of_Q hq hn B S hS (inv_nonneg.2 hα.le)
    (pairDominated_localPairProj (α := α) (by omega) B hα) hρ hQ

end WeightLe

end StrongKDesign

end
