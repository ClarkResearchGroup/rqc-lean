import Misc.Designs.StrongKDesign.RandomEdge.Exp.WeightW

/-!
# Lemma 5.2 for regions and the coherence bound, random gates drawn from `w`

Notation of `Misc/Designs/StrongKDesign/RandomEdge/Exp/Base.lean`: `w : Edge n → ℝ` a probability vector,
`Φ = Σ_e w_e E_e`,
`Φ^T = annChanW p p' α w T`. This file holds the `w`-copies of `pairWeightLeI_arb` and `cohLeRI_arb`
(`Annealed/Weight.lean`), with copies of their private helpers. It is used only for the every-`n` version
(Theorem RE′) of the random-edge expander theorem.

* **Lemma 5.2 for a region.** The local pairing projection is dominated by `c Σ_{ij} Ω_{ij,B}`
  (`pairDominated_localPairProj`), and each `re tr(Ω_{ij,B} Φ^T ρ)` of a `Q`-supported state is at most
  `q^{-2|B|} + η` (`latPair_weight_le_W`).
* **Coherence.** Lemma 6.2 (`weight_le_of_supp`, `Drel_pinch_le_binEntropy_of_block`) for `Φ^T`: `Φ^T` commutes
  with `pairProj` (`rangeProj_mul_annChanW`, `annChanW_mul_rangeProj`), maps positive definite states to positive
  definite states and preserves the trace.

## Main results

* `PairWeightLeW`, `CohLeRW`: `PairWeightLeI`, `CohLeRI` for `T` gates drawn from `w`;
* `pairWeightLeW_arb`: Lemma 5.2 for a region of at least `2 arbEll` sites after `a + s` gates drawn from `w`;
* `cohLeRW_arb`: the coherence bound `CohLeRW … (midTmin k θ)` for a region of `2 arbEll` sites.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

variable {n q k : ℕ}

/-- `PairWeightLeI` for `T` i.i.d. gates on edges drawn from `w`. -/
def PairWeightLeW (n q : ℕ) (w : Edge n → ℝ) (r r' : ℕ) (B : Finset (Fin n)) (T : ℕ) (τ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α)) *
        annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤ τ

/-- `CohLeRI` for `T` i.i.d. gates on edges drawn from `w`. -/
def CohLeRW (n q : ℕ) (w : Edge n → ℝ) (r r' : ℕ) (B : Finset (Fin n)) (T : ℕ) (t : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → ρ.PosDef →
      Rqc.Drel (regionCE (r + 1) (r' + 1) α B (annChanW (r + 1) (r' + 1) α w T ρ))
        (Rqc.pinch (pairProj r r' α) (regionCE (r + 1) (r' + 1) α B (annChanW (r + 1) (r' + 1) α w T ρ))) ≤ t

theorem PairWeightLeW.mono {w : Edge n → ℝ} {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ} {τ τ' : ℝ}
    (h : PairWeightLeW n q w r r' B T τ) (ht : τ ≤ τ') : PairWeightLeW n q w r r' B T τ' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans ht

theorem CohLeRW.mono {w : Edge n → ℝ} {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ} {t t' : ℝ}
    (h : CohLeRW n q w r r' B T t) (ht : t ≤ t') : CohLeRW n q w r r' B T t' :=
  fun α _ _ ρ hρ hpd => (h α ρ hρ hpd).trans ht

section Weight

variable {r r' : ℕ}

/-- **Eisert's (5.5) for gates drawn from `w`**: for a `Q`-supported state and `P ≤ c Σ_{ij} Ω_{ij,B}`,
`re tr(P Φ^T ρ) ≤ c (r + 1)(r' + 1)(h⁻² + η)` (copy of `w_proj_weight_le_of_Q`). -/
private theorem aw_proj_weight_le_of_Q (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (B : Finset (Fin n)) {T : ℕ} {η c : ℝ}
    (hS : ParErrLe (iidLawW n q w T) 1 1 η) (hc : 0 ≤ c) {α : Type} [Fintype α] [DecidableEq α]
    {P : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hP : PairDominated (r := r) (r' := r') α B c P)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    (P * annChanW (r + 1) (r' + 1) α w T ρ).trace.re ≤
      c * (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η)) := by
  set Y := annChanW (r + 1) (r' + 1) α w T ρ
  have hY : Y.PosSemidef := posSemidef_annChanW _ _ α w hw0 T hρ.1
  have h1 := Rqc.re_trace_mul_nonneg hP hY
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  simp_rw [Matrix.sum_mul, trace_sum, Complex.re_sum] at h1
  have h2 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (latPair α B i j * Y).trace.re ≤
      ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact latPair_annChanW_cap hq hw1 hS hρ hQ B i j
  have h3 : ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1), (1 / ((q : ℝ) ^ B.card) ^ 2 + η) =
      ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3.le) hc
  linarith

/-- Lemma 5.2 in the form `PairWeightLeW` (copy of `w_pairWeightLeI_of_parErrLe`). -/
private theorem aw_pairWeightLeW_of_parErrLe (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) (B : Finset (Fin n)) {T : ℕ} {η : ℝ}
    (hS : ParErrLe (iidLawW n q w T) 1 1 η) (hα : 0 < pairAlpha (q ^ B.card) (r + 1) (r' + 1)) :
    PairWeightLeW n q w r r' B T ((pairAlpha (q ^ B.card) (r + 1) (r' + 1))⁻¹ *
      (((r : ℝ) + 1) * ((r' : ℝ) + 1) * (1 / ((q : ℝ) ^ B.card) ^ 2 + η))) := by
  intro α _ _ ρ hρ hQ
  exact aw_proj_weight_le_of_Q hq hw0 hw1 B hS (inv_nonneg.2 hα.le)
    (pairDominated_localPairProj (α := α) (by omega) B hα) hρ hQ

end Weight

section Arb

variable {θ : ℝ}

/-- **Lemma 5.2 for a large region, gates drawn from `w`.** If `iidLawW n q w a` has `(1,1)` error at most
`η ≥ 0`, `(r + 1) + (r' + 1) ≤ k` and `B` has at least `2ℓ` sites (`ℓ = arbEll n q k θ`), then after `a + s` gates
the pairing weight of `Q`-supported states on `B` is at most `(k²/2)(q^{-4ℓ} + η)`. -/
theorem pairWeightLeW_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {r r' : ℕ} (hpk : r + 1 + (r' + 1) ≤ k)
    {a : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hW : ParErrLe (iidLawW n q w a) 1 1 η) (s : ℕ) {B : Finset (Fin n)}
    (hB : 2 * arbEll n q k θ ≤ B.card) :
    PairWeightLeW n q w r r' B (a + s) ((k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + η)) := by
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
  have hS : ParErrLe (iidLawW n q w (a + s)) 1 1 η := parErrLe11_iidLawW_add hw0 hw1 hW
  refine (aw_pairWeightLeW_of_parErrLe (r := r) (r' := r') hq hw0 hw1 B hS hα0).mono ?_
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

/-- **Lemma 6.2 for `Φ^T`, gates drawn from `w`** (copy of `w_cohLeRI_of_pairWeightLeI`): a pairing weight
`τ ≤ 1/2` with `2√τ ≤ t` gives `CohLeRW … t`. -/
private theorem aw_cohLeRW_of_pairWeightLeW (hq : 0 < q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw1 : ∑ e, w e = 1) {r r' : ℕ} {B : Finset (Fin n)} {T : ℕ}
    {t τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (ht : 2 * Real.sqrt τ ≤ t) (hw : PairWeightLeW n q w r r' B T τ) :
    CohLeRW n q w r r' B T t := by
  intro α _ _ ρ hρ hpd
  have hwt : (regionCE (r + 1) (r' + 1) α B (annChanW (r + 1) (r' + 1) α w T ρ) *
      (localPairProj B (r + 1) (r' + 1) α - pairProj r r' α)).trace.re ≤ τ :=
    Rqc.weight_le_of_supp (isCondExp_regionCE _ _ α B) (conjTranspose_pairProj α) (pairProj_mul_self α)
      (pairProj_mul_localPairProj B α hq) (localPairProj_mul_pairProj B α hq) (regionCE_pairProj α B)
      (regionCE_localPairProj B (r + 1) (r' + 1) α)
      (fun Y => rangeProj_mul_annChanW (isSectorIntertwiner_eprIso r r' α) w T Y)
      (fun Y => annChanW_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) w T Y) hτ0
      (fun ρ₀ h₀ hQ => hw α ρ₀ h₀ hQ) hρ
  have h := Drel_pinch_le_binEntropy_of_block (isCondExp_regionCE (r + 1) (r' + 1) α B)
    (conjTranspose_pairProj α) (pairProj_mul_self α) (conjTranspose_localPairProj _ _ _ α)
    (localPairProj_mul_self _ _ _ α) (pairProj_mul_localPairProj _ α hq)
    (posDef_annChanW _ _ α w hw0 hw1 T hpd) (by rw [trace_annChanW _ _ α w hw1]; exact hρ.2)
    (regionCE_mul_localPairProj _ _ _ α _) hwt hτ
  exact h.trans ((Rqc.binEntropy_le_two_sqrt hτ0 (by linarith)).trans ht)

/-- **Coherence for any region of `2 arbEll` sites, gates drawn from `w`** (Eisert Lemma 6.2 with Lemma 5.2): if
`iidLawW n q w a` has `(1,1)` error at most `etaArb n q k θ`, then after `a + s` gates, for the mixed sector
`(r + 1, r' + 1)` with `r + r' + 2 ≤ k`, `CohLeRW n q w r r' B (a + s) (midTmin k θ)`. -/
theorem cohLeRW_arb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {B : Finset (Fin n)}
    (hB : B.card = 2 * arbEll n q k θ) {a : ℕ} (hW : ParErrLe (iidLawW n q w a) 1 1 (etaArb n q k θ)) (s : ℕ)
    {r r' : ℕ} (hrk : r + r' + 2 ≤ k) : CohLeRW n q w r r' B (a + s) (midTmin k θ) := by
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  have hw := pairWeightLeW_arb (r := r) (r' := r') hq hk hn2 hθ hθ2 hw0 hw1 (by omega)
    (etaArb_pos hq hk hn2 hθ).le hW s hB.ge
  have hc : (k : ℝ) ^ 2 / 2 * (1 / ((q : ℝ) ^ arbEll n q k θ) ^ 4 + etaArb n q k θ) ≤ midTmin k θ ^ 2 / 4 := by
    rw [arbEll_eq, etaArb_eq]
    exact coh_const_le hq hk hn2 le_rfl hθ hθ2
  refine aw_cohLeRW_of_pairWeightLeW (by omega) hw0 hw1 (by positivity) (by nlinarith) (le_of_eq ?_)
    (hw.mono hc)
  rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

end Arb

end StrongKDesign
