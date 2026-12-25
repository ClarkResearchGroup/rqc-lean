import Designs.Strong.Additive.HigherMoments.Matchings.LawSpace
import Designs.KCopies.Step4PairsAreRare.AfterLaterGates

/-!
# Independent random matchings: the Bell cap after a random seed

The analogue of `bellK_cap_of_seed` (`Designs/KCopies/Step4PairsAreRare/AfterLaterGates.lean`) for a seed that is
random: only the averaged law of the seed has a small `(1,1)` error, the individual schedules need not.

## Main results

* `latPair_weight_le_matching`: Eisert's Lemma 5.2 for one pair, averaged over a matching seed followed by the gates
  `l`.
* `bellK_cap_of_matching_seed`: if `matchLaw n q a` has `(1,1)` error `q^{−2L}`, the Bell weights averaged over the
  seed, after any later gates `l`, are capped on sets of at most `L` sites.
* `bellK_cap_of_matching_seed_add`: the same with `b` later random matching layers.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

theorem matchAvg_comm (a b : ℕ) (F : List (Edge n) → List (Edge n) → ℝ) :
    (matchAvg n a fun W => matchAvg n b fun l => F W l) = matchAvg n b fun l => matchAvg n a fun W => F W l := by
  unfold matchAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem integrable_matchAvg {β : Type*} [MeasurableSpace β] (ν : Measure β) (T : ℕ) (F : List (Edge n) → β → ℝ)
    (h : ∀ σ : Fin T → Equiv.Perm (Fin n), Integrable (F (matchSched σ)) ν) :
    Integrable (fun x => matchAvg n T fun l => F l x) ν ∧
      ∫ x, (matchAvg n T fun l => F l x) ∂ν = matchAvg n T fun l => ∫ x, F l x ∂ν := by
  unfold matchAvg
  refine ⟨integrable_finsetSum _ fun σ _ => (h σ).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun σ _ => (h σ).const_mul _]
  exact Finset.sum_congr rfl fun σ _ => integral_const_mul _ _

/-- Fixed later gates `l` (with their own Haar gates) do not increase a parallel error of the averaged law. -/
theorem parErrLe_matching_append {a : ℕ} (l : List (Edge n)) {p p' : ℕ} {ε : ℝ}
    (h : ParErrLe (matchLaw n q a) p p' ε) :
    ParErrLe (fun f => matchAvg n a fun W => lawAvg (q := q) (W ++ l).get f) p p' ε := by
  have h1 : ParErrLe (baseAvg (matchMeasure n q a) fun x => (matchA x).1) p p' ε :=
    (parErrLe_congr fun f hf => matchLaw_eq_integral f hf).1 h
  have hA : Continuous fun x : MatchSpace n q a => (matchA x).1 := continuous_subtype_val.comp continuous_matchA
  have h2 := parErrLe_sand (gateMeasure q l.length) (matchMeasure n q a) (Y := fun x => (matchA x).1)
    (Zf := circU l.get) (Xf := fun _ => 1) hA (continuous_circU _) continuous_const h1
  refine (parErrLe_congr fun f hf => ?_).2 h2
  have hc : Continuous fun p : (Fin l.length → UG (Fin q × Fin q)) × MatchSpace n q a =>
      f (circuit l.get p.1 * (matchA p.2).1) :=
    hf.comp (((continuous_circuit _).comp continuous_fst).matrix_mul (hA.comp continuous_snd))
  have hR : sandAvg (gateMeasure q l.length) (matchMeasure n q a) (fun x => (matchA x).1) (circU l.get)
      (fun _ => 1) f =
      ∫ h, matchLaw n q a (fun U => f (circuit l.get h * U)) ∂gateMeasure q l.length := by
    unfold sandAvg
    have e : ∀ p : (Fin l.length → UG (Fin q × Fin q)) × MatchSpace n q a,
        f ((circU l.get p.1).1 * (matchA p.2).1 * ((1 : UG (Reg n q))).1) =
          f (circuit l.get p.1 * (matchA p.2).1) := fun p => by
      simp [circU]
    simp_rw [e]
    rw [integral_prod _ (Rqc.integrable_of_continuous _ hc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    exact (matchLaw_eq_integral (fun U => f (circuit l.get h * U))
      (hf.comp (continuous_const.matrix_mul continuous_id))).symm
  rw [hR]
  have hc' : ∀ W : List (Edge n), Continuous fun p : (Fin W.length → UG (Fin q × Fin q)) ×
      (Fin l.length → UG (Fin q × Fin q)) => f (circuit l.get p.2 * circuit W.get p.1) := fun W =>
    continuous_circuit_mul_circuit _ _ hf
  have hint : ∀ σ : Fin a → Equiv.Perm (Fin n), Integrable
      (fun h => lawAvg (q := q) (matchSched σ).get fun U => f (circuit l.get h * U)) (gateMeasure q l.length) :=
    fun σ => (Rqc.integrable_of_continuous _ (hc' (matchSched σ))).integral_prod_right
  unfold matchLaw
  rw [(integrable_matchAvg (gateMeasure q l.length) a
    (fun W h => lawAvg (q := q) W.get fun U => f (circuit l.get h * U)) hint).2]
  refine matchAvg_congr fun σ => ?_
  rw [lawAvg_get_append, integral_prod_symm _ (Rqc.integrable_of_continuous _ (hc' _))]
  rfl

section Weight

variable {r r' : ℕ}

/-- **Eisert's Lemma 5.2 for one pair, averaged over a matching seed.** -/
theorem latPair_weight_le_matching (hq : 2 ≤ q) (hn : 1 ≤ n) (B : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) (a : ℕ) (l : List (Edge n)) {η : ℝ}
    (hS : ParErrLe (fun f => matchAvg n a fun W => lawAvg (q := q) (W ++ l).get f) 1 1 η)
    {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (matchAvg n a fun W => (latPair α B i j * chanList (r + 1) (r' + 1) α (W ++ l) ρ).trace.re) ≤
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
  have hcirc : ∀ {b : ℕ} (S : Fin b → Edge n),
      (latPair α B i j * chanList (r + 1) (r' + 1) α (List.ofFn S) ρ).trace.re =
        lawAvg S (fun U => parProb t U true) := by
    intro b S
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q b) (latPair α B i j)
      (fun g => (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit S g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α S ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary S g))
  -- the test bound
  set μ : Avg n q := fun f => matchAvg n a fun W => lawAvg (q := q) (W ++ l).get f with hμ
  have htest : μ (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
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
    have hl : μ (fun U => parProb t U true) + μ (fun U => parProb t U false) = 1 := by
      simp only [hμ]
      rw [← matchAvg_add]
      refine (matchAvg_congr (G := fun _ => 1) fun σ => ?_).trans (matchAvg_const 1)
      have := hsum (circChan 1 1 _ (matchSched σ ++ l).get t.ρ) (by
        rw [circChan_eq_chanList, trace_chanList, t.ρ_trace, Complex.one_re])
      rwa [← lawAvg_parProb, ← lawAvg_parProb] at this
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |μ (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |μ (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (μ (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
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
  have hfin : (matchAvg n a fun W => (latPair α B i j * chanList (r + 1) (r' + 1) α (W ++ l) ρ).trace.re) =
      μ (fun U => parProb t U true) := by
    refine matchAvg_congr fun σ => ?_
    have := hcirc (matchSched σ ++ l).get
    rwa [List.ofFn_get] at this
  rw [hfin]
  linarith

end Weight

/-! ## The cap -/

/-- **The Bell cap after a random matching seed.** If the averaged law of `a` matching layers has `(1,1)` error
`q^{−2L}`, then after any later gates `l` the Bell weights of a mixture of a `Q`-supported state and the maximally
mixed state, averaged over the seed, are capped on sets of at most `L` sites. -/
theorem bellK_cap_of_matching_seed (hq : 2 ≤ q) (hn : 1 ≤ n) {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {L a : ℕ} (hW : ParErrLe (matchLaw n q a) 1 1 (1 / (q : ℝ) ^ (2 * L))) (l : List (Edge n))
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (matchAvg n a fun W =>
      (bellK α S * chanList (r + 1) (r' + 1) α (W ++ l) (Rqc.mixId δ ρ₀)).trace.re) ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hu : bellU q S = 1 / (q : ℝ) ^ (2 * S.card) := by
    unfold bellU
    rw [one_div, ← pow_mul, mul_comm]
  have huL : 1 / (q : ℝ) ^ (2 * L) ≤ bellU q S := by
    rw [hu]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hqR (by omega))
  set X := chanList (n := n) (q := q) (r + 1) (r' + 1) α
  set c : ℝ := (Fintype.card (Fin a → Equiv.Perm (Fin n)) : ℝ)⁻¹ with hc
  set σbar := ∑ σ : Fin a → Equiv.Perm (Fin n), c • X (matchSched σ ++ l) (Rqc.mixId δ ρ₀) with hσbar
  have htr : ∀ Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      (Y * σbar).trace.re = matchAvg n a fun W => (Y * X (W ++ l) (Rqc.mixId δ ρ₀)).trace.re := by
    intro Y
    rw [hσbar, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  rw [← htr]
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  rw [htr]
  have h1 := latPair_weight_le_matching hq hn S i j a l (parErrLe_matching_append l hW) hρ₀
  rw [globalPair_weight_eq_zero hρ₀.1 hQ, add_zero] at h1
  have h1' : 1 / ((q : ℝ) ^ S.card) ^ 2 = bellU q S := by rw [hu, ← pow_mul, mul_comm]
  rw [h1'] at h1
  set σ₁ := Rqc.mixId 1 ρ₀ with hσ₁def
  have hσ₁ : σ₁ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have hmix : Rqc.mixId δ ρ₀ = (1 - δ) • ρ₀ + δ • σ₁ := by
    rw [hσ₁def, Rqc.mixId, Rqc.mixId, sub_self, zero_smul, zero_add, smul_smul, mul_one_div]
  have h2 : (matchAvg n a fun W => (latPair α S i j * X (W ++ l) σ₁).trace.re) ≤ 1 :=
    (matchAvg_mono (G := fun _ => 1) fun σ =>
      re_trace_latPair_le_one hq1 (mem_stateSet_chanList (r + 1) (r' + 1) α _ hσ₁) S i j).trans_eq
      (matchAvg_const 1)
  have e : (matchAvg n a fun W => (latPair α S i j * X (W ++ l) (Rqc.mixId δ ρ₀)).trace.re) =
      (1 - δ) * (matchAvg n a fun W => (latPair α S i j * X (W ++ l) ρ₀).trace.re) +
        δ * matchAvg n a fun W => (latPair α S i j * X (W ++ l) σ₁).trace.re := by
    rw [← matchAvg_const_mul, ← matchAvg_const_mul, ← matchAvg_add]
    refine matchAvg_congr fun σ => ?_
    rw [hmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul]
  have hu0 := win_bellU_pos hq1 S
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - δ)
  have h4 := mul_le_mul_of_nonneg_left h2 hδ0.le
  have h5 : (1 - δ) * (bellU q S + 1 / (q : ℝ) ^ (2 * L)) ≤ bellU q S + 1 / (q : ℝ) ^ (2 * L) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

/-- The Bell cap after a random matching seed of `a` layers and `b` further random matching layers. -/
theorem bellK_cap_of_matching_seed_add (hq : 2 ≤ q) (hn : 1 ≤ n) {r r' : ℕ} {α : Type} [Fintype α]
    [DecidableEq α] {L a : ℕ} (hW : ParErrLe (matchLaw n q a) 1 1 (1 / (q : ℝ) ^ (2 * L))) (b : ℕ)
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (S : Finset (Fin n)) (hS : S.card ≤ L) :
    (matchAvg n (a + b) fun W =>
      (bellK α S * chanList (r + 1) (r' + 1) α W (Rqc.mixId δ ρ₀)).trace.re) ≤ 3 * bellU q S := by
  rw [matchAvg_append, matchAvg_comm]
  exact (matchAvg_mono (G := fun _ => 3 * bellU q S) fun σ =>
    bellK_cap_of_matching_seed hq hn hW (matchSched σ) hρ₀ hQ hδ0 hδ1 hδ S hS).trans_eq (matchAvg_const _)

end StrongKDesign

end
