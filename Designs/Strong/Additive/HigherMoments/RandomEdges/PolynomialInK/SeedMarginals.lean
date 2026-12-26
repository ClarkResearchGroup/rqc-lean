import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.PatternLaw
import Designs.Strong.Additive.HigherMoments.Sweeps.SeedFilter

/-!
# Pair marginals after a seed of random gates

`T` independent gates with edges drawn from a weight `w`, applied to a traceless state (the sector projection `harmProj`
fixes it), give every pair of a forward and a conjugate copy a marginal close to that of a random state: every effect
`M` on the pair has probability at most `tr(M τ) + η`, `η` the `(1,1)` parallel error of the `T` gates. These are the
versions for the averaged channel `annChanW` of `pairMarg_of_seed` and `margH_seed`, which treat a fixed circuit.

Proof: the probability of `M` on the copies `i`, `j` is the probability of one outcome of a parallel test of the sector
`(1, 1)` whose reference holds all other copies (`re_trace_pairLift_annChanW`). The seed changes it by at most `η`
(`iidLawW_parProb_true_le`), and its Haar value is `tr(M τ)` because a traceless state has no weight on the maximally
entangled state of the two copies (`haarLaw_parProb_pairTest`, `trace_eprOp_kron_pairSplit_eq_zero`).

## Main results

* `pairMarg_annChanW`: a normalized state of the sector `(r + 1, r' + 1)`;
* **`margH_annChanW`**: any positive semidefinite matrix of any sector, with the error weighted by its trace.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SweepColour

variable {n q : ℕ}

/-- **An outcome of a two-outcome `(1,1)` test after a random seed**: its probability exceeds the Haar value by at most
the `(1,1)` parallel error `η` of the seed. -/
theorem iidLawW_parProb_true_le {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hW : ParErrLe (iidLawW n q w T) 1 1 η) {β : Type} [Fintype β] [DecidableEq β] (t : ParTest n q 1 1 β Bool) :
    iidLawW n q w T (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
  have h := hW β Bool t
  unfold parErr tv at h
  rw [Fintype.sum_bool] at h
  have hsum : ∀ X : Matrix (PReg n q 1 1 × β) (PReg n q 1 1 × β) ℂ, X.trace.re = 1 →
      (t.M true * X).trace.re + (t.M false * X).trace.re = 1 := fun X hX => by
    rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
    have hs := t.M_sum
    rw [Fintype.sum_bool] at hs
    rw [hs, Matrix.one_mul, hX]
  have hl := hsum (annChanW 1 1 β w T t.ρ) (by
    rw [trace_annChanW 1 1 β w hw1, t.ρ_trace, Complex.one_re])
  have hh := hsum (haarCE 1 1 β t.ρ) (by
    rw [(isCondExp_haarCE 1 1 β).trace, t.ρ_trace, Complex.one_re])
  rw [← iidLawW_parProb, ← iidLawW_parProb] at hl
  rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
  have e : |iidLawW n q w T (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
      |iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
    rw [← abs_neg]; congr 1; linarith
  rw [e] at h
  have := le_abs_self (iidLawW n q w T (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
  linarith

/-- **An effect on two copies as a `(1,1)` test**: the probability of `M` on the forward copy `i` and the conjugate copy
`j` after `T` random gates is the probability of the first outcome of `pairTest M`, applied to the state `ρ'` in which
these two copies are split off from the rest. -/
theorem re_trace_pairLift_annChanW {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (T : ℕ)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    {ρ' : Matrix ((Reg n q × Reg n q) × (PReg n q r r' × α)) ((Reg n q × Reg n q) × (PReg n q r r' × α)) ℂ}
    (i : Fin (r + 1)) (j : Fin (r' + 1))
    (he : ρ' = ρ.submatrix (pairSplit (n := n) (q := q) α i j).symm (pairSplit (n := n) (q := q) α i j).symm)
    (hρ' : ρ' ∈ Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)))
    {M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    (pairLift α i j M * annChanW (r + 1) (r' + 1) α w T ρ).trace.re =
      iidLawW n q w T (fun U => parProb (pairTest M hM hM1 ρ' hρ') U true) := by
  -- the weight at a fixed unitary
  have hpt : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, U ∈ unitaryGroup (Reg n q) ℂ →
      (pairLift α i j M * ((parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re =
        parProb (pairTest M hM hM1 ρ' hρ') U true := by
    intro U hU
    rw [parProb_pairTest_true]
    congr 1
    have hR : parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
        ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix
          (pairSplit (n := n) (q := q) α i j) (pairSplit (n := n) (q := q) α i j) := by
      rw [← parRep_kron_one_submatrix_pairSplit α U i j, submatrix_submatrix, Equiv.symm_comp_self,
        submatrix_id_id]
    have hρs : ρ = ρ'.submatrix (pairSplit (n := n) (q := q) α i j) (pairSplit (n := n) (q := q) α i j) := by
      rw [he, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hRu : (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hU)
    rw [pairLift, hR, hρs, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
    exact trace_kron_conj_eq M (U ⊗ₖ U.map star) hRu ρ'
  -- the circuit side, schedule by schedule
  have hcirc : ∀ S : Fin T → Edge n,
      (pairLift α i j M * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
        lawAvg S (fun U => parProb (pairTest M hM hM1 ρ' hρ') U true) := by
    intro S
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q T) (pairLift α i j M)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  rw [annChanW_eq_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
  unfold iidLawW
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hcirc]

/-- A traceless state has no weight on the maximally entangled state of the copies `i` and `j`, written after these two
copies are split off from the rest. -/
theorem trace_eprOp_kron_pairSplit_eq_zero (hq : 2 ≤ q) (hn : 1 ≤ n) {r r' : ℕ} {α : Type} [Fintype α]
    [DecidableEq α] {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
      ρ.submatrix (pairSplit (n := n) (q := q) α i j).symm (pairSplit (n := n) (q := q) α i j).symm).trace = 0 := by
  have hq1 : 1 ≤ q := by omega
  have hd := two_le_card_reg hq hn
  set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
  set D : ℂ := (Fintype.card (Reg n q) : ℂ) with hD
  have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast (by omega : Fintype.card (Reg n q) ≠ 0)
  set Ω := globalPair (n := n) (q := q) α i j with hΩ
  have hΩΩ : Ω * Ω = Ω := by
    rw [hΩ, ← latPair_univ, latPair_mul_self α hq1]
  have hΩh : Ωᴴ = Ω := by
    rw [hΩ, globalPair_eq, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one]
  have h0 : (Ω * ρ).trace = 0 := by
    have hpsd := hρ.1.mul_mul_conjTranspose_same Ω
    rw [hΩh] at hpsd
    have e : (Ω * ρ * Ω).trace = (Ω * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΩΩ]
    have him := (Complex.nonneg_iff.1 hpsd.trace_nonneg).2
    rw [e] at him
    exact Complex.ext (by simpa using globalPair_weight_eq_zero hρ.1 hQ i j) (by simpa using him.symm)
  have e : (Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
      ρ.submatrix ps.symm ps.symm = D • ((Ω * ρ).submatrix ps.symm ps.symm) := by
    rw [← submatrix_mul_equiv Ω ρ ps.symm ps.symm ps.symm, hΩ, globalPair, ← hps,
      submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, smul_kronecker, Matrix.smul_mul, smul_smul,
      ← hD, mul_inv_cancel₀ hD0, one_smul]
  rw [e, trace_smul, Rqc.trace_submatrix_equiv, h0, smul_zero]

/-- **The Haar value of an effect on two copies**: for a state without weight on their maximally entangled state, the
first outcome of `pairTest M` has probability `tr(M τ)` under a Haar-random unitary. -/
theorem haarLaw_parProb_pairTest (hq : 2 ≤ q) (hn : 1 ≤ n) {β : Type} [Fintype β] [DecidableEq β]
    {M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    {σ : Matrix ((Reg n q × Reg n q) × β) ((Reg n q × Reg n q) × β) ℂ}
    (hσ : σ ∈ Rqc.stateSet ((Reg n q × Reg n q) × β))
    (h0 : ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace = 0) :
    haarLaw (fun U => parProb (pairTest M hM hM1 σ hσ) U true) = (M * tauPair n q).trace.re := by
  have hd := two_le_card_reg hq hn
  have hpt : ∀ U : StrongDesign.UG (Reg n q),
      parProb (pairTest M hM hM1 σ hσ) (U : Matrix (Reg n q) (Reg n q) ℂ) true =
      ((M ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
          (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
          (1 : Matrix β β ℂ))ᴴ)).trace.re := fun U => by
    rw [parProb_pairTest_true]
  have hcont : Continuous fun U : Rqc.UGι (Reg n q) =>
      ((M ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
          (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
          (1 : Matrix β β ℂ))ᴴ)).trace := by
    have hk : Continuous fun U : Rqc.UGι (Reg n q) =>
        ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
          (1 : Matrix β β ℂ) := by
      refine continuous_matrix fun p p' => ?_
      simp only [kroneckerMap_apply, map_apply]
      exact ((continuous_subtype_val.matrix_elem _ _).mul
        ((continuous_subtype_val.matrix_elem _ _).star)).mul continuous_const
    exact (continuous_const.matrix_mul ((hk.matrix_mul continuous_const).matrix_mul
      hk.matrix_conjTranspose)).matrix_trace
  have hre := integral_re (𝕜 := ℂ) (μ := Rqc.haarι (Reg n q)) (Rqc.integrable_of_cont hcont)
  simp only [RCLike.re_to_complex] at hre
  unfold haarLaw
  simp_rw [hpt]
  refine hre.trans (congrArg Complex.re ?_)
  refine (Rqc.integral_trace_mixed11_kron hd M σ).trans ?_
  have htr : σ.trace = 1 := trace_eq_one_of_mem_stateSet hσ
  rw [h0, htr, tauPair, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, trace_smul,
    trace_sub, trace_smul]
  simp only [smul_eq_mul]
  ring

/-- **Pair marginals after a random seed**, for a normalized traceless state. -/
theorem pairMarg_annChanW (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hW : ParErrLe (iidLawW n q w T) 1 1 η) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    PairMarg (annChanW (r + 1) (r' + 1) α w T ρ) η := by
  intro i j M hM hM1
  have hρ' : ρ.submatrix (pairSplit (n := n) (q := q) α i j).symm (pairSplit (n := n) (q := q) α i j).symm ∈
      Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    ⟨hρ.1.submatrix _, by rw [Rqc.trace_submatrix_equiv]; exact hρ.2⟩
  have hseed := iidLawW_parProb_true_le hw1 hW (pairTest M hM hM1 _ hρ')
  rw [haarLaw_parProb_pairTest hq hn hM hM1 hρ' (trace_eprOp_kron_pairSplit_eq_zero hq hn hρ hQ i j)] at hseed
  exact (re_trace_pairLift_annChanW (α := α) (ρ := ρ) w T i j rfl hρ' hM hM1).le.trans hseed

/-- **Pair marginals after a random seed**, in every sector, the error weighted by the trace. -/
theorem margH_annChanW (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (hw1 : ∑ e, w e = 1) {T : ℕ} {η : ℝ}
    (hW : ParErrLe (iidLawW n q w T) 1 1 η) (p r : ℕ) (β : Type) [Fintype β] [DecidableEq β]
    (Y : Matrix (PReg n q p r × β) (PReg n q p r × β) ℂ) (hY : Y.PosSemidef)
    (hh : harmProj n q p r β * Y = Y) :
    MargH n q η p r β (annChanW p r β w T Y) := by
  match p, r, Y, hY, hh with
  | 0, _, _, _, _ => exact trivial
  | _ + 1, 0, _, _, _ => exact trivial
  | a' + 1, b' + 1, Y, hY, hh =>
    intro i j M hM hM1
    have ht0 : 0 ≤ Y.trace.re := (Complex.le_def.mp hY.trace_nonneg).1
    rw [trace_annChanW (a' + 1) (b' + 1) β w hw1]
    rcases ht0.eq_or_lt with h0 | hpos
    · have him : Y.trace.im = 0 := ((Complex.le_def.mp hY.trace_nonneg).2).symm
      have hY0 : Y = 0 := hY.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
      subst hY0
      simp
    · set t := Y.trace.re with ht
      set ρ := (t⁻¹ : ℝ) • Y with hρdef
      have hρ : ρ ∈ Rqc.stateSet (PReg n q (a' + 1) (b' + 1) × β) := by
        refine ⟨hY.smul (inv_nonneg.2 hpos.le), ?_⟩
        rw [hρdef, trace_smul, Complex.smul_re, smul_eq_mul, ← ht, inv_mul_cancel₀ hpos.ne']
      have hYρ : Y = t • ρ := by rw [hρdef, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hρh : (1 - pairProj (n := n) (q := q) a' b' β) * ρ = ρ := by
        have h : (1 - pairProj (n := n) (q := q) a' b' β) * Y = Y := hh
        rw [hρdef, Matrix.mul_smul, h]
      have h := pairMarg_annChanW hq hn hw1 hW hρ hρh i j M hM hM1
      conv_lhs => rw [hYρ]
      rw [LinearMap.map_smul_of_tower, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, mul_comm _ t]
      exact mul_le_mul_of_nonneg_left h hpos.le

end StrongKDesign

end
