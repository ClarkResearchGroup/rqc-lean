import Misc.Designs.StrongKDesign.RandomEdge.Exp.Base
import Misc.Designs.StrongKDesign.Witness.PairWeight

/-!
# Lemma 5.2 for random gates drawn from `w`

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`: `w : Edge n → ℝ` a probability vector,
`Φ = Σ_e w_e E_e`,
`Φ^T = annChanW p p' α w T`. This file holds the `w`-copies of `parErrLe11_iidLaw_add`, `w_latPair_weight_le`
(`Annealed/Weight.lean`) and `latPair_annChan_cap` (`Witness/PairWeight.lean`).

* **Appending gates.** `Φ^b` is unital and self-adjoint in the trace pairing and fixes `E ρ`; a `(1,1)` test
  against `Φ^{a+b}` is the test with POVM `Φ^b M` against `Φ^a`. So the `(1,1)` error does not grow.
* **Lemma 5.2.** The weight `re tr(Ω_{ij,B} Φ^T ρ)` is, schedule by schedule, the outcome probability of a `(1,1)`
  test; summed with the weights `schedWeight w S` it is the outcome probability under the law `iidLawW n q w T`,
  to which the test bound is applied once. The Haar side is that of `latPair_weight_le`.

## Main results

* `parErrLe11_iidLawW_add`: `ParErrLe (iidLawW n q w a) 1 1 η → ParErrLe (iidLawW n q w (a + b)) 1 1 η`;
* `latPair_weight_le_W`: `re tr(Ω_{ij,B} Φ^T ρ) ≤ q^{-2|B|} + η + re tr(Ω_{ij} ρ)` for every state `ρ`, from
  `ParErrLe (iidLawW n q w T) 1 1 η`;
* `latPair_annChanW_cap`: for `ρ` supported on `Q = 1 − pairProj`, `re tr(Ω_{ij,B} Φ^T ρ) ≤ q^{-2|B|} + η`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

variable {n q : ℕ}

/-- **Appending gates drawn from `w` does not increase the `(1,1)` error.** -/
theorem parErrLe11_iidLawW_add {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {a b : ℕ} {η : ℝ}
    (h : ParErrLe (iidLawW n q w a) 1 1 η) : ParErrLe (iidLawW n q w (a + b)) 1 1 η := by
  intro α Ω _ _ _ t
  let t' : ParTest n q 1 1 α Ω :=
    { ρ := t.ρ
      ρ_psd := t.ρ_psd
      ρ_trace := t.ρ_trace
      M := fun o => annChanW 1 1 α w b (t.M o)
      M_psd := fun o => posSemidef_annChanW 1 1 α w hw0 b (t.M_psd o)
      M_sum := by rw [← map_sum, t.M_sum, annChanW_one 1 1 α w hw1] }
  have e1 : ∀ o, iidLawW n q w (a + b) (fun U => parProb t U o) =
      iidLawW n q w a (fun U => parProb t' U o) := by
    intro o
    rw [iidLawW_parProb, iidLawW_parProb, annChanW_add]
    show _ = (annChanW 1 1 α w b (t.M o) * annChanW 1 1 α w a t.ρ).trace.re
    rw [trace_annChanW_mul]
  have e2 : ∀ o, haarLaw (fun U => parProb t U o) = haarLaw (fun U => parProb t' U o) := by
    intro o
    rw [haarLaw_parProb, haarLaw_parProb]
    show _ = (annChanW 1 1 α w b (t.M o) * haarCE 1 1 α t.ρ).trace.re
    rw [trace_annChanW_mul, annChanW_haarCE 1 1 α w hw1]
  have h' := h α Ω t'
  unfold parErr at h' ⊢
  simp only [e1, e2]
  exact h'

section Lattice

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **Eisert's Lemma 5.2 for one pair, gates drawn from `w`.** If `iidLawW n q w T` has `(1,1)` parallel error at
most `η`, then for every state `ρ`, `re tr(Ω_{ij,B} Φ^T ρ) ≤ h⁻² + η + re tr(Ω_{ij} ρ)`, `h = q^{|B|}`. -/
theorem latPair_weight_le_W (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1)
    (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLawW n q w T) 1 1 η) {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (latPair α B i j * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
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
  -- summed over the schedules with the weights `schedWeight w S`
  have hann : (latPair α B i j * annChanW (r + 1) (r' + 1) α w T ρ).trace.re =
      iidLawW n q w T (fun U => parProb t U true) := by
    rw [annChanW_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    unfold iidLawW
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hcirc]
  -- the test bound, applied to the law
  have htest : iidLawW n q w T (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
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
    have hl := hsum (annChanW 1 1 _ w T t.ρ) (by
      rw [trace_annChanW 1 1 _ w hw1, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← iidLawW_parProb, ← iidLawW_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |iidLawW n q w T (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
    linarith
  -- the Haar side (`n ≠ 0`: there are no edges on `Fin 0`, so `∑ w = 1` is impossible)
  have hn : n ≠ 0 := by
    obtain ⟨e, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w)
      (by rw [hw1]; exact one_ne_zero)
    rintro rfl
    exact e.1.1.elim0
  have hd : 2 ≤ Fintype.card (Reg n q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 ≤ q := hq
      _ ≤ q ^ n := Nat.le_self_pow hn q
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

/-- The pair weights of `Φ^T ρ`, for an input `ρ` supported on the global `Q = 1 − pairProj`, are capped:
`tr(Ω^x_B Φ^T ρ) ≤ q^{-2|B|} + η` (Lemma 5.2 with the global pair weight `0`). -/
theorem latPair_annChanW_cap (hq : 2 ≤ q) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1)
    {T : ℕ} {η : ℝ} (hS : ParErrLe (iidLawW n q w T) 1 1 η) {ρ : LatW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) :
    (latPair α B i j * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤ 1 / ((q : ℝ) ^ B.card) ^ 2 + η := by
  have h2 := latPair_weight_le_W hq hw1 B i j hS hρ
  rwa [globalPair_weight_eq_zero hρ.1 hQ i j, add_zero] at h2

end Lattice

end StrongKDesign
