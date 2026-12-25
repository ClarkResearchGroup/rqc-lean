import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Base

/-!
# The annealed middle theorem: reduction to `AFwdLe`, Lemma 5.2 for the i.i.d. law, coherence

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Annealed/Chan.lean`: `Φ = Σ_e w_e E_e` is the averaged one-gate
channel and
`annChan p p' α T = Φ^T` the averaged channel of `T` i.i.d. uniformly random gates. Everything here is the i.i.d.
version of a per-schedule statement of `Misc/Designs/StrongKDesign/Brickwork/Middle/Reduction.lean`,
`Middle/Lemma52.lean`, `Middle/Lemma52Bridge.lean`,
`Middle/LocalProj.lean`, `Designs/Strong/Additive/HigherMoments/Criteria/MixedSectors.lean` and
`Designs/Strong/Additive/HigherMoments/Criteria/Coherence.lean`, with `chanList (List.ofFn S)` replaced by `Φ^T` and the
law `lawAvg S` by `iidLaw n q T`.

* **Reduction.** Pinsker plus density for `Φ^T` (`Φ^T` maps positive definite states to positive definite states,
  `E Φ^T = E`) and `iidLaw_parProb` turn the entropy bounds `EntropyLeI` into `AFwdLe (iidLaw n q T) k θ`.
* **Appending gates.** Each `E_e` is self-adjoint in the trace pairing, hence so is `Φ^b`; a `(1,1)` test against
  `Φ^{a+b}` is the test with POVM `Φ^b M` against `Φ^a`, and `Φ^b` fixes `E ρ`. So the `(1,1)` error does not grow.
* **Lemma 5.2.** The weight `re tr(Ω_{ij,B} Φ^T ρ)` is, schedule by schedule, the outcome probability of a `(1,1)`
  test (an identity, summed with the weights of the i.i.d. law); the test bound is applied once, to the LAW
  `iidLaw n q T` (no per-schedule hypothesis is averaged). The Haar side is that of `latPair_weight_le`.
* **Coherence.** Lemma 6.2 (`weight_le_of_supp`, `Drel_pinch_le_binEntropy_of_block`) for `Φ^T`.

## Main results

* `aFwdLe_iidLaw_of_entropyLeI`: `AFwdLe (iidLaw n q T) k θ` from `EntropyLeI n q p p' T θ` for `p + p' ≤ k`;
* `parErrLe11_iidLaw_add`: `ParErrLe (iidLaw n q a) 1 1 η → ParErrLe (iidLaw n q (a + b)) 1 1 η`;
* `w_latPair_weight_le`: Lemma 5.2 for one pair and any region, from `ParErrLe (iidLaw n q T) 1 1 η`;
* `pairWeightLeI_arb`: Lemma 5.2 for a region of at least `2 arbEll` sites after `a + s` i.i.d. gates;
* `cohLeRI_arb`: the coherence bound `CohLeRI … (midTmin k θ)` for a region of `2 arbEll` sites.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

variable {n q k : ℕ}

/-! ## Reduction to `AFwdLe` -/

section Reduction

/-- Pinsker plus density for `Φ^T` (copy of `tv_chanList_le_of_Drel`). -/
private theorem w_tv_annChan_le (hn : 2 ≤ n) (T : ℕ) {p p' : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ω] (M : Ω → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (hM : ∀ o, (M o).PosSemidef)
    (hsum : ∑ o, M o = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ σ ∈ Rqc.stateSet (PReg n q p p' × α), σ.PosDef →
      Rqc.Drel (annChan p p' α T σ) (haarCE p p' α (annChan p p' α T σ)) ≤ 2 * θ ^ 2)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ ∈ Rqc.stateSet (PReg n q p p' × α)) :
    (1 / 2 : ℝ) * ∑ o, |(M o * annChan p p' α T ρ).trace.re - (M o * haarCE p p' α ρ).trace.re| ≤ θ := by
  have hΦc := (annChan (n := n) (q := q) p p' α T).continuous_of_finiteDimensional
  have hEc := (haarCE (n := n) (q := q) p p' α).continuous_of_finiteDimensional
  have hc : Continuous fun σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ =>
      (1 / 2 : ℝ) * ∑ o, |(M o * annChan p p' α T σ).trace.re - (M o * haarCE p p' α σ).trace.re| :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      ((Complex.continuous_re.comp (continuous_const.matrix_mul hΦc).matrix_trace).sub
        (Complex.continuous_re.comp (continuous_const.matrix_mul hEc).matrix_trace)).abs)
  refine Rqc.le_of_le_on_posDef (g := fun _ => θ) hρ hc.continuousWithinAt continuousWithinAt_const ?_
  intro σ hσ hσpd
  have hΦ := mem_stateSet_annChan p p' α hn T hσ
  have hE : (haarCE p p' α (annChan p p' α T σ)).PosDef :=
    (isCondExp_haarCE p p' α).posDef (posDef_annChan p p' α hn T hσpd)
  have hE1 : (haarCE p p' α (annChan p p' α T σ)).trace.re = 1 := by
    rw [(isCondExp_haarCE p p' α).trace]; exact hΦ.2
  have key := Rqc.tv_povm_le_of_Drel_le M hM hsum hΦ hE hE1 hθ (h σ hσ hσpd)
  rw [haarCE_annChan p p' α hn] at key
  exact key

/-- **Reduction for the i.i.d. law** (Pinsker plus density): the entropy bounds `EntropyLeI` in every sector
`p + p' ≤ k` give `a→_k(iidLaw n q T) ≤ θ`. -/
theorem aFwdLe_iidLaw_of_entropyLeI (hn : 2 ≤ n) {T : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ p p', p + p' ≤ k → EntropyLeI n q p p' T θ) : AFwdLe (iidLaw n q T) k θ := by
  intro p p' hpp α Ω _ _ _ t
  have hρ : t.ρ ∈ Rqc.stateSet (PReg n q p p' × α) := ⟨t.ρ_psd, by rw [t.ρ_trace, Complex.one_re]⟩
  have hmain := w_tv_annChan_le hn T t.M t.M_psd t.M_sum hθ (fun σ hσ hσpd => h p p' hpp α σ hσ hσpd) hρ
  show (1 / 2 : ℝ) * ∑ o, |iidLaw n q T (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ θ
  simp only [iidLaw_parProb, haarLaw_parProb]
  exact hmain

end Reduction

/-! ## Appending gates does not increase the `(1,1)` error -/

section Append

variable {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

private theorem w_avgGateCE_apply (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    avgGateCE p p' α X = ∑ e : Edge n, ((unifW n e : ℝ) : ℂ) • gateCE p p' α e X := by
  simp [avgGateCE, LinearMap.sum_apply]

/-- `Φ` is self-adjoint in the trace pairing. -/
private theorem w_trace_avgGateCE_mul (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (avgGateCE p p' α X * Y).trace = (X * avgGateCE p p' α Y).trace := by
  rw [w_avgGateCE_apply, w_avgGateCE_apply, Matrix.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, (isCondExp_gateCE p p' α e).trace_mul]

/-- `Φ^T` is self-adjoint in the trace pairing. -/
private theorem w_trace_annChan_mul (T : ℕ) (X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (annChan p p' α T X * Y).trace = (X * annChan p p' α T Y).trace := by
  induction T generalizing X Y with
  | zero => rw [annChan_zero, annChan_zero]
  | succ T ih => rw [annChan_succ, w_trace_avgGateCE_mul, ih, annChan_succ']

/-- `Φ^T` is unital. -/
private theorem w_annChan_one (hn : 2 ≤ n) (T : ℕ) : annChan (n := n) (q := q) p p' α T 1 = 1 := by
  induction T with
  | zero => rw [annChan_zero]
  | succ T ih => rw [annChan_succ, ih, avgGateCE_one p p' α hn]

end Append

/-- **Appending i.i.d. gates does not increase the `(1,1)` error.** -/
theorem parErrLe11_iidLaw_add (hn : 2 ≤ n) {a b : ℕ} {η : ℝ} (h : ParErrLe (iidLaw n q a) 1 1 η) :
    ParErrLe (iidLaw n q (a + b)) 1 1 η := by
  intro α Ω _ _ _ t
  let t' : ParTest n q 1 1 α Ω :=
    { ρ := t.ρ
      ρ_psd := t.ρ_psd
      ρ_trace := t.ρ_trace
      M := fun o => annChan 1 1 α b (t.M o)
      M_psd := fun o => posSemidef_annChan 1 1 α b (t.M_psd o)
      M_sum := by rw [← map_sum, t.M_sum, w_annChan_one hn] }
  have e1 : ∀ o, iidLaw n q (a + b) (fun U => parProb t U o) = iidLaw n q a (fun U => parProb t' U o) := by
    intro o
    rw [iidLaw_parProb, iidLaw_parProb, annChan_add]
    show _ = (annChan 1 1 α b (t.M o) * annChan 1 1 α a t.ρ).trace.re
    rw [w_trace_annChan_mul]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = haarLaw (fun U => parProb t' U o) := by
    intro o
    rw [haarLaw_parProb, haarLaw_parProb]
    show _ = (annChan 1 1 α b (t.M o) * haarCE 1 1 α t.ρ).trace.re
    rw [w_trace_annChan_mul, annChan_haarCE 1 1 α hn]
  have h' := h α Ω t'
  unfold parErr at h' ⊢
  simp only [e1, e2]
  exact h'

/-! ## Lemma 5.2 for the i.i.d. law -/

section Weight

variable {r r' : ℕ}

/-- **Eisert's Lemma 5.2 for one pair, i.i.d. law.** If `iidLaw n q T` has `(1,1)` parallel error at most `η`,
then for every state `ρ`, `re tr(Ω_{ij,B} Φ^T ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, `h = q^{|B|}`. -/
theorem w_latPair_weight_le (hq : 2 ≤ q) (hn : 2 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLaw n q T) 1 1 η)
    {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (latPair α B i j * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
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
  -- the circuit side, schedule by schedule (an identity)
  have hcirc : ∀ S : Fin T → Edge n,
      (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
        lawAvg S (fun U => parProb t U true) := by
    intro S
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q T) (latPair α B i j)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  -- summed over the schedules with the weights of the i.i.d. law
  have hann : (latPair α B i j * annChan (r + 1) (r' + 1) α T ρ).trace.re =
      iidLaw n q T (fun U => parProb t U true) := by
    rw [annChan_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    unfold iidLaw
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hcirc]
  -- the test bound, applied to the law
  have htest : iidLaw n q T (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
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
    have hl := hsum (annChan 1 1 _ T t.ρ) (by
      rw [trace_annChan 1 1 _ hn, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← iidLaw_parProb, ← iidLaw_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |iidLaw n q T (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |iidLaw n q T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (iidLaw n q T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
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
  rw [hann]
  linarith

/-- **Eisert's (5.5) for the i.i.d. law**: for a `Q`-supported state and `P ≤ c Σ_{ij} Ω_{ij,B}`,
`re tr(P Φ^T ρ) ≤ c (r + 1)(r' + 1)(h⁻² + η)`. -/
private theorem w_proj_weight_le_of_Q (hq : 2 ≤ q) (hn : 2 ≤ n) (B : Finset (Fin n)) {T : ℕ} {η c : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) (hc : 0 ≤ c) {α : Type} [Fintype α] [DecidableEq α]
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (P * annChan (r + 1) (r' + 1) α T ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  set Y := annChan (r + 1) (r' + 1) α T ρ
  have hY : Y.PosSemidef := posSemidef_annChan _ _ α T hρ.1
  have h1 := Rqc.re_trace_mul_nonneg hP hY
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  simp_rw [Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (latPair α B i j * Y).trace.re ≤
      ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := w_latPair_weight_le hq hn B i j hS hρ
    rwa [globalPair_weight_eq_zero hρ.1 hQ, add_zero] at h
  have h3 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (1 / ((q : ℝ) ^ B.card) ^ 2 + η) =
      ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3.le) hc
  linarith

/-- Lemma 5.2 in the form `PairWeightLeI` (copy of `pairWeightLe_of_parErrLe`). -/
private theorem w_pairWeightLeI_of_parErrLe (hq : 2 ≤ q) (hn : 2 ≤ n) (B : Finset (Fin n)) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLaw n q T) 1 1 η) (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLeI n q r r' B T ((pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
      (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  intro α _ _ ρ hρ hQ
  exact w_proj_weight_le_of_Q hq hn B hS (inv_nonneg.2 hα.le)
    (pairDominated_localPairProj (α := α) (by omega) B hα) hρ hQ

end Weight

section Arb

variable {θ : ℝ}

/-- **Lemma 5.2 for a large region, i.i.d. law.** If `iidLaw n q a` has `(1,1)` error at most `η ≥ 0`,
`(r + 1) + (r' + 1) ≤ k` and `B` has at least `2ℓ` sites (`ℓ = arbEll n q k θ`), then after `a + s` i.i.d. gates the
pairing weight of `Q`-supported states on `B` is at most `(k²/2)(q^{-4ℓ} + η)`. -/
theorem pairWeightLeI_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) {r r' : ℕ}
    (hpk : r + 1 + (r' + 1) ≤ k) {a : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hW : ParErrLe (iidLaw n q a) 1 1 η) (s : ℕ)
    {B : Finset (Fin n)} (hB : 2 * arbEll n q k θ ≤ B.card) :
    PairWeightLeI n q r r' B (a + s) ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + η)) := by
  set ℓ := arbEll n q k θ with hℓdef
  have h2k : 2 * (k : ℝ) ^ 2 ≤ (q : ℝ) ^ ℓ := two_mul_sq_le_pow_arbEll hq hk hn2 hθ hθ2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ B.card := pow_le_pow_right₀ hq1 (by omega)
  have hhb : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := by
    have hk2 : (2 * ((r + 1) + (r' + 1)) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      have : ((r + 1 + (r' + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      push_cast at this
      linarith
    exact_mod_cast hk2.trans (h2k.trans hpow)
  have hαh := pairAlpha_ge_half hhb
  have hα0 : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1) := by linarith
  have hinv : (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hα0 (by norm_num)]; linarith
  have hS : ParErrLe (iidLaw n q (a + s)) 1 1 η := parErrLe11_iidLaw_add hn2 hW
  refine (w_pairWeightLeI_of_parErrLe (r := r) (r' := r') hq hn2 B hS hα0).mono ?_
  have hpowB : ((q : ℝ) ^ ℓ) ^ 4 ≤ ((q : ℝ) ^ B.card) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq1 (by omega)
  have hinvB : 1 / ((q : ℝ) ^ B.card) ^ 2 ≤ 1 / ((q : ℝ) ^ ℓ) ^ 4 :=
    one_div_le_one_div_of_le (by positivity) hpowB
  have hpairs := two_mul_pairs_le (k := k) hpk
  have hnn : 0 ≤ 1 / ((q : ℝ) ^ ℓ) ^ 4 + η := by positivity
  have hnn' : 0 ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by positivity
  calc (pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
        (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))
      ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) :=
        mul_le_mul_of_nonneg_right hinv hnn'
    _ ≤ 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η)) := by
        have : (0 : ℝ) ≤ ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hinvB η) this]
    _ = 2 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η) := by ring
    _ ≤ (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ ℓ) ^ 4 + η) := mul_le_mul_of_nonneg_right hpairs hnn

/-- **Lemma 6.2 for `Φ^T`** (copy of `cohLeR_of_pairWeightLe`): a pairing weight `τ ≤ 1/2` with `2√τ ≤ t` gives
`CohLeRI … t`. -/
private theorem w_cohLeRI_of_pairWeightLeI (hq : 0 < q) (hn : 2 ≤ n) {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ}
    {t τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (ht : 2 * Real.sqrt τ ≤ t) (hw : PairWeightLeI n q r r' B T τ) :
    CohLeRI n q r r' B T t := by
  intro α _ _ ρ hρ hpd
  have hwt : (regionCE (r + 1) (r' + 1) α B (annChan (r + 1) (r' + 1) α T ρ) *
      (localPairProj B (r + 1) (r' + 1) α - pairProj r r' α)).trace.re ≤ τ :=
    Rqc.weight_le_of_supp (isCondExp_regionCE _ _ α B) (conjTranspose_pairProj α) (pairProj_mul_self α)
      (pairProj_mul_localPairProj B α hq) (localPairProj_mul_pairProj B α hq) (regionCE_pairProj α B)
      (regionCE_localPairProj B (r + 1) (r' + 1) α)
      (fun Y => rangeProj_mul_annChan (isSectorIntertwiner_eprIso r r' α) T Y)
      (fun Y => annChan_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) T Y) hτ0
      (fun ρ₀ h₀ hQ => hw α ρ₀ h₀ hQ) hρ
  have h := Drel_pinch_le_binEntropy_of_block (isCondExp_regionCE (r + 1) (r' + 1) α B)
    (conjTranspose_pairProj α) (pairProj_mul_self α) (conjTranspose_localPairProj _ _ _ α)
    (localPairProj_mul_self _ _ _ α) (pairProj_mul_localPairProj _ α hq)
    (posDef_annChan _ _ α hn T hpd) (by rw [trace_annChan _ _ α hn]; exact hρ.2)
    (regionCE_mul_localPairProj _ _ _ α _) hwt hτ
  exact h.trans ((Rqc.binEntropy_le_two_sqrt hτ0 (by linarith)).trans ht)

/-- **Coherence for any region of `2 arbEll` sites, i.i.d. law** (Eisert Lemma 6.2 with Lemma 5.2): if
`iidLaw n q a` has `(1,1)` error at most `etaArb n q k θ`, then after `a + s` i.i.d. gates, for the mixed sector
`(r + 1, r' + 1)` with `r + r' + 2 ≤ k`, `CohLeRI n q r r' B (a + s) (midTmin k θ)`. -/
theorem cohLeRI_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {B : Finset (Fin n)} (hB : B.card = 2 * arbEll n q k θ) {a : ℕ}
    (hW : ParErrLe (iidLaw n q a) 1 1 (etaArb n q k θ)) (s : ℕ) {r r' : ℕ} (hrk : r + r' + 2 ≤ k) :
    CohLeRI n q r r' B (a + s) (midTmin k θ) := by
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  have hw := pairWeightLeI_arb (r := r) (r' := r') hq hk hn2 hθ hθ2 (by omega)
    (etaArb_pos hq hk hn2 hθ).le hW s hB.ge
  have hc : (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + etaArb n q k θ) ≤ midTmin k θ ^ 2 / 4 := by
    rw [arbEll_eq, etaArb_eq]
    exact coh_const_le hq hk hn2 le_rfl hθ hθ2
  refine w_cohLeRI_of_pairWeightLeI (by omega) hn2 (by positivity) (by nlinarith) (le_of_eq ?_) (hw.mono hc)
  rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

end Arb

end StrongKDesign
