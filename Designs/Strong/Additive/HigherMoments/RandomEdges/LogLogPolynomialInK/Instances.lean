import Designs.Constants.PairDefect
import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.InstanceMixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.InstanceOrdinary
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.GateStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.ParameterDefs
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.BlockCost

/-!
# The random-edge circuit satisfies the input of the recursion

For a positive definite state `ρ` of trace one and the record `llDC q k D₀`, the relative entropy
of the circuit output to the Haar average is the sequence `y` of a `TreeData`.

## Main results

* `Drel_regionCE_le_index`: the relative entropy to the Haar average on a set of sites, for every
  set.
* `exists_treeData_mixed`: sectors with both kinds of copies, for a state with pair weights at most
  `D₀ α^|A|`.
* `exists_treeData_oneKind`: sectors with one kind of copy; no condition on the state.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ScaleChain SweepColour

variable {n q k : ℕ}

/-- **Index bound for the Haar average on a set of sites.** The set need not be connected. -/
theorem Drel_regionCE_le_index (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (hq : 1 ≤ q)
    (A : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α A ρ) ≤ 2 * ((p + p' : ℕ) : ℝ) * A.card * Real.log q := by
  have hE := isCondExp_regionCE (n := n) (q := q) p p' α A
  have hF := isCondExp_latIndepCE (n := n) (q := q) p p' α A
  have h := Drel_latIndepCE_eq_add A ρ
  have h0 := Rqc.Drel_nonneg (hE.posDef hρ).posSemidef (hF.posDef hρ)
    (by rw [hE.trace]; exact htr) (by rw [hF.trace]; exact htr)
  have h1 := Drel_latIndepCE_le_index hq A hρ htr
  linarith only [h, h0, h1]

/-! ## The parameters -/

section Parameters

private theorem llInst_ls {x b : ℝ} (hb : 0 < b) :
    2 - 2 * x / (x ^ 2 + 1) * (b + 1 / b) =
      2 * (x - b) * (x * b - 1) / ((x ^ 2 + 1) * b) := by
  field_simp
  ring

/-- `q/2 ≤ β < q`. -/
private theorem llInst_beta (hq : 2 ≤ q) (hk : 2 ≤ k) :
    (q : ℝ) / 2 ≤ llBeta q k ∧ llBeta q k < q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h0 : 0 < colourAlpha q k := colourAlpha_pos (by omega) (by omega)
  have h1 : colourAlpha q k < 1 := by
    have h2 : ((q : ℝ) ^ 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith only [hq2]) (by norm_num))
    have h3 : 0 < (1 - ((q : ℝ) ^ 2)⁻¹) / (k : ℝ) := div_pos (by linarith only [h2]) hk0
    unfold colourAlpha
    linarith only [h3]
  have h4 : (q : ℝ) * colourAlpha q k < q * 1 :=
    mul_lt_mul_of_pos_left h1 (by linarith only [hq2])
  have h5 : 0 < (q : ℝ) * colourAlpha q k := mul_pos (by linarith only [hq2]) h0
  unfold llBeta llB0
  constructor <;> linarith only [h4, h5]

private theorem llInst_delta (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < llDelta q k ∧ llDelta q k ≤ 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := llInst_beta hq hk
  have hβ1 : 1 ≤ llBeta q k := by linarith only [hq2, h1]
  have hβ0 : 0 < llBeta q k := by linarith only [hβ1]
  have hqβ := mul_le_mul hq2 hβ1 zero_le_one (by linarith only [hq2] : (0 : ℝ) ≤ q)
  have hL2 : 0 < 2 - llLs q k := by
    unfold llLs
    rw [llInst_ls hβ0]
    refine div_pos (mul_pos (by linarith only [h2]) (by linarith only [hqβ])) ?_
    exact mul_pos (by positivity) hβ0
  have hL0 : 2 / 3 ≤ llLs q k := by
    have h3 : (4 : ℝ) / 5 ≤ 2 * q / ((q : ℝ) ^ 2 + 1) * (q / 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hq2, sq_nonneg ((q : ℝ) - 2)]
    have h4 : 0 ≤ 1 / llBeta q k := one_div_nonneg.2 hβ0.le
    have h5 : (0 : ℝ) ≤ 2 * q / ((q : ℝ) ^ 2 + 1) := by positivity
    have h6 := mul_le_mul_of_nonneg_left
      (by linarith only [h1, h4] : (q : ℝ) / 2 ≤ llBeta q k + 1 / llBeta q k) h5
    unfold llLs
    exact (by norm_num : (2 : ℝ) / 3 ≤ 4 / 5).trans (h3.trans h6)
  have hd : 0 < 2 * llLs q k := by linarith only [hL0]
  unfold llDelta
  refine ⟨div_pos hL2 hd, ?_⟩
  rw [div_le_one hd]
  linarith only [hL0]

/-- `1 ≤ R` and `48/(1 + R) ≤ δ`. -/
private theorem llInst_R (hq : 2 ≤ q) (hk : 2 ≤ k) :
    1 ≤ llR q k ∧ 48 / (1 + llR q k) ≤ llDelta q k := by
  obtain ⟨h0, h1⟩ := llInst_delta hq hk
  have h2 : 48 ≤ 48 / llDelta q k := by
    rw [le_div_iff₀ h0]
    linarith only [h1]
  have h3 : 1 + llR q k = 48 / llDelta q k := by
    unfold llR
    ring
  have h4 : llDelta q k * (48 / llDelta q k) = 48 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h0.ne'
  constructor
  · linarith only [h2, h3]
  · rw [h3, div_le_iff₀ (by linarith only [h2]), h4]

/-- `t > 0` and `(1 + t)² ≤ 1 + δ/4`. -/
private theorem llInst_T (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 < llT q k ∧ (1 + llT q k) ^ 2 ≤ 1 + llDelta q k / 4 := by
  obtain ⟨h0, h1⟩ := llInst_delta hq hk
  have h2 := mul_le_mul_of_nonneg_left h1 h0.le
  unfold llT
  constructor
  · linarith only [h0]
  · nlinarith only [h2, h0]

/-- `1 ≤ N` and `4 (1 + δ) ≤ δ N`. -/
private theorem llInst_N (hq : 2 ≤ q) (hk : 2 ≤ k) :
    1 ≤ llN q k ∧ 4 * (1 + llDelta q k) ≤ llDelta q k * llN q k := by
  have h0 := (llInst_delta hq hk).1
  have h4 : llDelta q k * llN q k = 4 * (1 + llDelta q k) := by
    unfold llN
    rw [mul_comm]
    exact div_mul_cancel₀ _ h0.ne'
  refine ⟨?_, h4.ge⟩
  unfold llN
  rw [le_div_iff₀ h0]
  linarith only [h0]

/-- `B0 ≥ 0` and `δ B0 = 16 k log q`. -/
private theorem llInst_ent (hq : 2 ≤ q) (hk : 2 ≤ k) :
    0 ≤ llEnt q k ∧ llDelta q k * llEnt q k = 16 * k * Real.log q := by
  have h0 := (llInst_delta hq hk).1
  have hL := log_nonneg_of_two_le hq
  constructor
  · unfold llEnt
    exact div_nonneg (mul_nonneg (by positivity) hL) h0.le
  · unfold llEnt
    rw [mul_comm]
    exact div_mul_cancel₀ _ h0.ne'

private theorem llInst_beta_nonneg (hq : 2 ≤ q) (hk : 2 ≤ k) (a : ℕ) :
    0 ≤ stepBeta (llEnt q k) (llN q k) a :=
  stepBeta_nonneg (llInst_ent hq hk).1 (zero_le_one.trans (llInst_N hq hk).1) a

private theorem llInst_CS_le (hq : 2 ≤ q) (hk : 2 ≤ k) {r r' : ℕ}
    (hrk : (r + 1) + (r' + 1) ≤ k) :
    mixCS q r r' (llR q k) (llEnt q k) (llN q k) (llT q k) ≤ llCS q k := by
  have hR := (llInst_R hq hk).1
  have h1 := mul_le_mul_of_nonneg_right (bellK0_le_k hrk) (log_nonneg_of_two_le hq)
  have h2 : 6 + 8 * bellK0 r r' * Real.log q ≤ 6 + 8 * k * Real.log q := by
    linarith only [h1]
  unfold mixCS llCS
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by linarith only [hR])) le_rfl

private theorem llInst_CH_le (hq : 2 ≤ q) (hk : 2 ≤ k) {r r' : ℕ}
    (hrk : (r + 1) + (r' + 1) ≤ k) :
    mixCH q r r' (llR q k) (llEnt q k) (llN q k) ≤ llCH q k := by
  have hR := (llInst_R hq hk).1
  have h1 := mul_le_mul_of_nonneg_right (bellK0_le_k hrk) (log_nonneg_of_two_le hq)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hR] : 0 ≤ llR q k)
  unfold mixCH llCH
  linarith only [h1, h2]

private theorem llInst_CH_nonneg (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 ≤ llCH q k := by
  have hL := log_nonneg_of_two_le hq
  have hR : 0 ≤ llR q k := zero_le_one.trans (llInst_R hq hk).1
  have hN : 0 ≤ llN q k := zero_le_one.trans (llInst_N hq hk).1
  have hB := (llInst_ent hq hk).1
  have h1 : 0 ≤ (2 * (k : ℝ) + 2) * Real.log q := mul_nonneg (by positivity) hL
  have h2 : 0 ≤ 2 * llR q k * k * Real.log q :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) (Nat.cast_nonneg k)) hL
  have h3 := mul_nonneg hB hN
  unfold llCH
  linarith only [h1, h2, h3]

private theorem llInst_gap (hq : 2 ≤ q) (k : ℕ) : 0 < llGap q ∧ PathGapGe q k (llGap q) :=
  ⟨pathGapGe_value_pos hq, pathGapGe_value hq k⟩

private theorem llInst_CD (hq : 2 ≤ q) (k : ℕ) :
    0 ≤ llCD q k ∧ lcF q k (llGap q) ≤ llCD q k ∧ singleTreeC q k (llGap q) ≤ llCD q k := by
  have hq1 : 1 ≤ q := by omega
  have hΔ := (llInst_gap hq k).1
  have h1 := lcF_nonneg hq1 k hΔ
  have h2 := (singleTreeC_pos (k := k) hq1 hΔ).le
  have h3 : llCD q k = lcF q k (llGap q) + singleTreeC q k (llGap q) + 1 := rfl
  rw [h3]
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h1, h2]

private theorem llInst_pfW_le (q k : ℕ) : pfW q k ≤ llM q k := by
  unfold llM
  exact le_max_left _ _

private theorem llInst_one_le_M (q k : ℕ) : 1 ≤ llM q k := by
  have h1 := five_le_pfW q k
  have h2 := llInst_pfW_le q k
  omega

private theorem llInst_two_mul_le_pow (hq : 2 ≤ q) (hk : 2 ≤ k) {s : ℕ} (hs : s ≤ k) :
    2 * s ≤ q ^ (2 * llM q k) := by
  have h1 : 2 * k ≤ 896 * k ^ 2 := by nlinarith only [hk]
  have h2 := le_pow_pfW hq k
  have h3 : q ^ pfW q k ≤ q ^ (2 * llM q k) :=
    Nat.pow_le_pow_right (by omega) (by have := llInst_pfW_le q k; omega)
  exact (Nat.mul_le_mul_left 2 hs).trans (h1.trans (h2.trans h3))

/-- The index bound for `s ≤ k` copies, in the form of the record. -/
private theorem llInst_index_le (hq : 1 ≤ q) {s : ℕ} (hs : s ≤ k) (m : ℕ) :
    2 * (s : ℝ) * m * Real.log q ≤ 2 * k * Real.log q * m := by
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hs' : (s : ℝ) ≤ k := by exact_mod_cast hs
  have h := mul_le_mul_of_nonneg_right hs' (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hL)
  linarith only [h]

/-- The interval blocks have at least two positions. -/
private theorem llInst_iv {M s : ℕ} (hM : 1 ≤ M) (hn : 2 * M ≤ n) (hs : s < ivN n M) :
    ivLo M s + 2 ≤ ivHi n M s ∧ ivHi n M s ≤ n := by
  have h1 := two_mul_le_ivHi_sub_ivLo hM hn hs
  exact ⟨by omega, ivHi_le hM hn hs⟩

end Parameters

/-! ## Inequalities for one state, both kinds of copies -/

section MixedState

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" =>
  Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- (E1): the pair defect after one gate. -/
private theorem llInst_H_step (hq : 2 ≤ q) (hk : 2 ≤ k) (hrk : (r + 1) + (r' + 1) ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {A : Finset (Fin n)}
    (hA : A.Nonempty) {ρ : LatM} (hρ : ρ.PosDef) :
    bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A
        (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      SetChain.Qe G (stepLam q (llDelta q k)) (G.edgeFinset.card : ℝ)
          (fun B => bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) B ρ) A +
        llCS q k * (((A.card : ℝ) + 1) * (1 / (q : ℝ)) ^ A.card) / (G.edgeFinset.card : ℝ) *
          ∑ p ∈ SetChain.bd G A,
            Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) := by
  have hA1 : 1 ≤ A.card := Finset.card_pos.2 hA
  have hδ := (llInst_delta hq hk).1
  obtain ⟨hR1, hδR⟩ := llInst_R hq hk
  obtain ⟨ht, htδ⟩ := llInst_T hq hk
  obtain ⟨hN1, hN4⟩ := llInst_N hq hk
  obtain ⟨hB, hB16⟩ := llInst_ent hq hk
  have hR : 0 ≤ llR q k := zero_le_one.trans hR1
  have hK0 : 16 * bellK0 r r' * Real.log q ≤ llDelta q k * llEnt q k := by
    have h1 := mul_le_mul_of_nonneg_right (bellK0_le_k hrk) (log_nonneg_of_two_le hq)
    rw [hB16]
    linarith only [h1]
  obtain ⟨hcM, hcP⟩ := stepBeta_cond_add (r := r) (r' := r') hq hδ hN1 hN4 htδ hK0 hA1
  have h := bellHq_avgGateCEw_le_of_inv (β := stepBeta (llEnt q k) (llN q k)) (A := A) hq hR1 ht
    hδR (llInst_beta_nonneg hq hk A.card) hcM hcP G hE hρ
  have hκ := (stepKappa_le_mul (r := r) (r' := r') hq hR ht hB hN1 A.card).trans
    (mul_le_mul_of_nonneg_right (llInst_CS_le hq hk hrk)
      (by positivity : 0 ≤ ((A.card : ℝ) + 1) * (1 / (q : ℝ)) ^ A.card))
  have hD : 0 ≤ ∑ p ∈ SetChain.bd G A,
      Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) :=
    Finset.sum_nonneg fun p _ => Drel_latIndepCE_nonneg _ hρ
  have hEc : (reE G : ℝ) = G.edgeFinset.card := by exact_mod_cast reE_eq_card_edgeFinset G
  have h2 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hκ (Nat.cast_nonneg (reE G) : (0 : ℝ) ≤ reE G)) hD
  rw [← hEc]
  exact h.trans (add_le_add le_rfl h2)

/-- (E7): the pair defect is bounded by the pair weight. -/
private theorem llInst_H_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hrk : (r + 1) + (r' + 1) ≤ k)
    (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A ρ ≤
      llCH q k * ((A.card : ℝ) + 1) * (bellPq α A ρ + (1 / (q : ℝ)) ^ A.card) := by
  have hR : 0 ≤ llR q k := zero_le_one.trans (llInst_R hq hk).1
  have h := bellHq_le_weight hq hR (llInst_ent hq hk).1 (llInst_N hq hk).1 A hρ htr
  have h1 : 0 ≤ bellPq α A ρ + (1 / (q : ℝ)) ^ A.card :=
    add_nonneg (bellPq_nonneg (by omega) A hρ) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (llInst_CH_le hq hk hrk) (by positivity)) h1)

/-- (E6): the pair weight after one gate. -/
private theorem llInst_P_step (hq : 2 ≤ q) (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hE : 0 < reE G) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellPq α A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      SetChain.Qe G (stepLam q (llDelta q k)) (G.edgeFinset.card : ℝ)
        (fun B => bellPq α B ρ) A := by
  have hδ := (llInst_delta hq hk).1
  have hEc : (reE G : ℝ) = G.edgeFinset.card := by exact_mod_cast reE_eq_card_edgeFinset G
  have hl : stepLam q 0 ≤ stepLam q (llDelta q k) := by
    unfold stepLam
    exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) (by positivity)
  rw [← hEc, bellPq_avgGateCEw hq G hE]
  exact Qe_mono_lam G hl (Nat.cast_nonneg _) (fun B => bellPq_nonneg (by omega) B hρ) A

/-- **The block inequality**, with a coefficient linear in `k`. -/
private theorem llInst_block (hq : 2 ≤ q) (hk : 2 ≤ k) (hrk : (r + 1) + (r' + 1) ≤ k)
    {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (hconn : ConnOn Γ A) (hne : Γ.Nonempty)
    (hmin : 2 * llM q k ≤ A.card) (hmax : A.card ≤ 9 * llM q k + 1) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤
      max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) *
          ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z +
        rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) *
          bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A σ := by
  have hq1 : 1 ≤ q := by omega
  have hR1 := (llInst_R hq hk).1
  have hR : 0 ≤ llR q k := zero_le_one.trans hR1
  obtain ⟨hΔ, hgap⟩ := llInst_gap hq k
  have h1 := Drel_latIndepCE_le_regionCE_add_lem7C hq1 hR1 hmin hmax
    (llInst_two_mul_le_pow hq hk hrk) hσ htr
  have h2 := Drel_regionCE_le_edgeDE hq1 hΔ hgap (by omega : 1 ≤ (r + 1) + (r' + 1)) hrk hconn hne
    hmax hσ htr
  have h3 := sum_bellH_le_bellHq (ι := Unit) (fun _ => 1) (fun _ => A) (fun _ => zero_le_one)
    (fun _ => hmin) (llInst_beta_nonneg hq hk) hq1 hR hσ
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h3
  have h5 : 0 ≤ ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  have h6 := mul_le_mul_of_nonneg_right
    (le_max_right 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ))) h5
  have h7 := lem7C_le_rsC7k hq hrk (llM q k)
  have h8 := mul_le_mul h7 h3 (bellH_nonneg hq1 hR A hσ) ((lem7C_nonneg hq1 r r' _).trans h7)
  have e : rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) *
        bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A σ =
      rsC7k q k (llM q k) * (1 / (q : ℝ) ^ (2 * llM q k) *
        bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A σ) := by ring
  rw [e]
  exact h1.trans (add_le_add (h2.trans h6) h8)

/-- (E2): comparison on a connected set of edges. -/
private theorem llInst_local (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k)
    {Γ : Finset (Sym2 (Fin n))} {U S : Finset (Fin n)} (hU : ConnOn Γ U) (hΓ : Γ.Nonempty)
    (hS : S ⊆ U) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α S σ) ≤
      llCD q k * ∑ z ∈ Γ, edgeDF (r + 1) (r' + 1) α σ z := by
  obtain ⟨hΔ, hgap⟩ := llInst_gap hq k
  have h1 := Drel_latIndepCE_le_connOn (r + 1) (r' + 1) α hq hΔ hgap (by omega) (by omega) hrk hU
    hΓ hS hσ htr
  have h2 : 0 ≤ ∑ z ∈ Γ, edgeDF (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDF_nonneg _ _ α hσ htr z
  exact h1.trans (mul_le_mul_of_nonneg_right (llInst_CD hq k).2.1 h2)

/-- (E5): comparison along a connected list of edges that reaches all sites. -/
private theorem llInst_tree (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (hn : 2 ≤ n)
    {L : List (Edge n)} (hL : IsWindow L) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      llCD q k * (L.map fun e => edgeDF (r + 1) (r' + 1) α σ (edgeSym e)).sum := by
  have h1 := Drel_haarCE_le_latIndepCE_univ (r + 1) (r' + 1) α hσ htr
  have hU := connOn_of_isWindow hn hL
  have hΓ : (L.map edgeSym).toFinset.Nonempty := by
    obtain ⟨z, hz, _⟩ := (hU.2.1 ⟨0, by omega⟩).1 (Finset.mem_univ _)
    exact ⟨z, hz⟩
  have h2 := llInst_local hq hrk hU hΓ subset_rfl hσ htr
  have h3 := sum_toFinset_le_sum_map (edgeDF_nonneg (r + 1) (r' + 1) α hσ htr) (L.map edgeSym)
  rw [List.map_map] at h3
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (llInst_CD hq k).1))

/-- The global entropy against the blocks of a virtual path. -/
private theorem llInst_y_blocks (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k)
    (hMn : 2 * llM q k ≤ n) {L : List (Edge n)} (VP : VPath L) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤ 2 * ∑ s ∈ Finset.range (ivN n (llM q k)),
      Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α
        (ivVerts VP (ivLo (llM q k) s) (ivHi n (llM q k) s)) σ) := by
  have h := Drel_haarCE_le_two_mul_blocks (k := k) (r + 1) (r' + 1) α hq hrk VP.v
    (llInst_pfW_le q k) hMn hσ htr
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) zero_le_two)
  have hs' := llInst_iv (llInst_one_le_M q k) hMn (Finset.mem_range.1 hs)
  exact Drel_latIndepCE_mono (r + 1) (r' + 1) α (by omega)
    (pathSitesV_subset_ivVerts VP hs'.1 hs'.2) hσ htr

/-- The index bounds, with `k` in place of the number of copies. -/
private theorem llInst_D_index (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (A : Finset (Fin n))
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤ 2 * k * Real.log q * A.card :=
  (Drel_latIndepCE_le_index (by omega) A hσ htr).trans (llInst_index_le (by omega) hrk A.card)

private theorem llInst_jj_le (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (z : Sym2 (Fin n))
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    edgeDF (r + 1) (r' + 1) α σ z ≤ 4 * k * Real.log q := by
  have h := edgeDF_le_index hq z hσ htr
  have h1 := mul_le_mul_of_nonneg_right (bellK0_le_k hrk) (log_nonneg_of_two_le hq)
  linarith only [h, h1]

/-- (E8): the initial pair weights. -/
private theorem llInst_P_zero {D₀ : ℝ} {A : Finset (Fin n)} {σ : LatM}
    (hw : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * σ).trace.re ≤ D₀ * colourAlpha q k ^ A.card) :
    bellPq α A σ ≤ D₀ * llB0 q k ^ A.card := by
  have h1 := re_trace_bellK_le_of_latPair hw
  have h2 : (q : ℝ) ^ A.card * (D₀ * colourAlpha q k ^ A.card) = D₀ * llB0 q k ^ A.card := by
    unfold llB0
    rw [mul_pow]
    ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end MixedState

/-! ## Inequalities for one state, one kind of copy -/

section OneKindState

variable {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}

/-- The index bound for the global entropy. -/
private theorem llInst_y_le (hq : 1 ≤ q) (hpk : p + p' ≤ k) (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤ 2 * k * Real.log q * n := by
  have h := Drel_haarCE_le_index_n p p' α hq hσ htr
  have h1 := llInst_index_le hq hpk n
  have e : ((n * (p + p') : ℕ) : ℝ) = (n : ℝ) * ((p + p' : ℕ) : ℝ) := Nat.cast_mul _ _
  rw [e] at h
  linarith only [h, h1]

/-- The block inequality for the Haar average on a block. -/
private theorem llInst_region_block (hq : 2 ≤ q) (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k)
    {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (hconn : ConnOn Γ A) (hne : Γ.Nonempty)
    (hmax : A.card ≤ 9 * llM q k + 1) (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (regionCE p p' α A σ) ≤
      max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) *
        ∑ z ∈ Γ, edgeDE p p' α σ z := by
  obtain ⟨hΔ, hgap⟩ := llInst_gap hq k
  have h2 := Drel_regionCE_le_edgeDE (by omega : 1 ≤ q) hΔ hgap h1 hpk hconn hne hmax hσ htr
  have h5 : 0 ≤ ∑ z ∈ Γ, edgeDE p p' α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) h5)

/-- The comparison along a connected list of edges. -/
private theorem llInst_region_tree (hq : 2 ≤ q) (h0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) {L : List (Edge n)} (hL : IsWindow L) (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤
      llCD q k * (L.map fun e => edgeDE p p' α σ (edgeSym e)).sum := by
  obtain ⟨hΔ, hgap⟩ := llInst_gap hq k
  have h := Drel_haarCE_le_tree_edgeDE hq hΔ hgap h0 hpk hn hL hσ htr
  have h3 := sum_toFinset_le_sum_map (edgeDE_nonneg p p' α hσ htr) (L.map edgeSym)
  rw [List.map_map] at h3
  have hs : 0 ≤ (L.map fun e => edgeDE p p' α σ (edgeSym e)).sum :=
    (Finset.sum_nonneg fun z _ => edgeDE_nonneg p p' α hσ htr z).trans h3
  exact h.trans (mul_le_mul_of_nonneg_right (llInst_CD hq k).2.2 hs)

/-- The global entropy against the blocks of a virtual path. -/
private theorem llInst_region_y_blocks (hq : 2 ≤ q) (h0 : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (hMn : 2 * llM q k ≤ n) {L : List (Edge n)} (VP : VPath L) (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE p p' α σ) ≤ 2 * ∑ s ∈ Finset.range (ivN n (llM q k)),
      Rqc.Drel σ (regionCE p p' α
        (ivVerts VP (ivLo (llM q k) s) (ivHi n (llM q k) s)) σ) := by
  have h := Drel_regionCE_univ_le_two_mul_blocks (k := k) p p' α hq h0 hpk VP.v
    (llInst_pfW_le q k) hMn hσ htr
  rw [← haarCE_eq_regionCE_univ] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) zero_le_two)
  have hs' := llInst_iv (llInst_one_le_M q k) hMn (Finset.mem_range.1 hs)
  exact Drel_regionCE_mono_sharp (by omega) (pathSitesV_subset_ivVerts VP hs'.1 hs'.2) hσ htr

end OneKindState

/-! ## The instances -/

section Instances

/-- `TreeData` for a sequence of states in which each state is the average of the previous one
over one random gate, both kinds of copies. -/
private theorem llInst_mixed_seq (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} {r r' : ℕ}
    (hrk : (r + 1) + (r' + 1) ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ n) (hMn : 9 * llM q k + 1 ≤ n) (α : Type) [Fintype α]
    [DecidableEq α]
    (σ : ℕ → Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
    (X : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
    (hσ : ∀ s, (σ s).PosDef) (hσt : ∀ s, (σ s).trace.re = 1)
    (hσs : ∀ s, σ (s + 1) = avgGateCEw (r + 1) (r' + 1) α (reW G) (σ s))
    (hσh : ∀ s, haarCE (r + 1) (r' + 1) α (σ s) = X)
    (hw : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * σ 0).trace.re ≤ D₀ * colourAlpha q k ^ A.card) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s = Rqc.Drel (σ s) X := by
  have hq1 : 1 ≤ q := by omega
  have hM1 := llInst_one_le_M q k
  have hM2 : 2 * llM q k ≤ n := by omega
  have hE : 0 < reE G := reE_pos hn hconn
  have hR : 0 ≤ llR q k := zero_le_one.trans (llInst_R hq hk).1
  have hβ := llInst_beta_nonneg hq hk
  obtain ⟨B, hBmin⟩ := exists_edgeBlocks hconn hn hM1 hM2
  have hy0 : ∀ s, 0 ≤ Rqc.Drel (σ s) X := fun s => by
    rw [← hσh s]
    exact (isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α).Drel_nonneg_of_posDef (hσ s)
  have hystep : ∀ s, Rqc.Drel (σ (s + 1)) X ≤ Rqc.Drel (σ s) X -
      1 / G.edgeFinset.card * ∑ z ∈ G.edgeFinset, edgeDE (r + 1) (r' + 1) α (σ s) z := fun s => by
    have h := Drel_haarCE_step_edgeDE hE (hσ s) (hσt s)
    rwa [← hσs, hσh, hσh] at h
  have hyle : ∀ s, Rqc.Drel (σ s) X ≤ 2 * k * Real.log q * n := fun s => by
    have h := llInst_y_le hq1 hrk (hσ s) (hσt s)
    rwa [hσh] at h
  have hytree : ∀ s (L : List (Edge n)), IsWindow L → Rqc.Drel (σ s) X ≤
      llCD q k * (L.map fun e => edgeDF (r + 1) (r' + 1) α (σ s) (edgeSym e)).sum :=
    fun s L hL => by
      have h := llInst_tree hq hrk hn hL (hσ s) (hσt s)
      rwa [hσh] at h
  have hyblocks : ∀ s (L : List (Edge n)) (VP : VPath L), Rqc.Drel (σ s) X ≤
      2 * ∑ i ∈ Finset.range (ivN n (llM q k)), Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α
        (ivVerts VP (ivLo (llM q k) i) (ivHi n (llM q k) i)) (σ s)) := fun s L VP => by
    have h := llInst_y_blocks hq hrk hM2 VP (hσ s) (hσt s)
    rwa [hσh] at h
  have hblock : ∀ s, ∀ g ∈ G.edgeFinset, edgeDF (r + 1) (r' + 1) α (σ s) g ≤
      max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) *
          ∑ z ∈ B.Γ g, edgeDE (r + 1) (r' + 1) α (σ s) z +
        rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) *
          bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) (B.A g) (σ s) := fun s g hg => by
    have hsub : g.toFinset ⊆ B.A g := fun x hx =>
      ((B.conn g hg).2.1 x).2 ⟨g, B.self g hg, Sym2.mem_toFinset.1 hx⟩
    exact (Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 hsub (hσ s) (hσt s)).trans
      (llInst_block hq hk hrk (B.conn g hg) ⟨g, B.self g hg⟩ (hBmin g hg) (B.card_le g hg) (hσ s)
        (hσt s))
  exact ⟨{
    B := B
    H := fun s A => bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A (σ s)
    D := fun s A => Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α A (σ s))
    P := fun s A => bellPq α A (σ s)
    jj := fun s z => edgeDF (r + 1) (r' + 1) α (σ s) z
    dd := fun s z => edgeDE (r + 1) (r' + 1) α (σ s) z
    y := fun s => Rqc.Drel (σ s) X
    H_nonneg := fun s _ => bellHq_nonneg hq1 hR (hβ _) (hσ s)
    D_nonneg := fun s A => Drel_latIndepCE_nonneg A (hσ s)
    jj_nonneg := fun s z => edgeDF_nonneg _ _ α (hσ s) (hσt s) z
    dd_nonneg := fun s z => edgeDE_nonneg _ _ α (hσ s) (hσt s) z
    y_nonneg := hy0
    H_empty := fun s => bellHq_empty hq1 hR _ (hσ s)
    H_step := fun s A hA =>
      (congrArg (bellHq α (llR q k) (stepBeta (llEnt q k) (llN q k)) A) (hσs s)).trans_le
        (llInst_H_step hq hk hrk G hE hA (hσ s))
    D_local := fun s _ _ _ _ hU hΓ hS => llInst_local hq hrk hU hΓ hS (hσ s) (hσt s)
    D_index := fun s A => llInst_D_index hq hrk A (hσ s) (hσt s)
    jj_le := fun s z _ => llInst_jj_le hq hrk z (hσ s) (hσt s)
    block := hblock
    y_step := hystep
    y_le := hyle
    y_tree := fun s L hL _ _ => hytree s L hL
    P_step := fun s A _ => (congrArg (bellPq α A) (hσs s)).trans_le
      (llInst_P_step hq hk G hE A (hσ s))
    P_empty := fun s => bellPq_empty_le hq1 (hσ s) (hσt s)
    H_le := fun s A _ => llInst_H_le hq hk hrk A (hσ s) (hσt s)
    P_zero := fun A => llInst_P_zero (hw A)
    DB := fun s A => Rqc.Drel (σ s) (latIndepCE (r + 1) (r' + 1) α A (σ s))
    DB_nonneg := fun s A => Drel_latIndepCE_nonneg A (hσ s)
    DB_index := fun s A => llInst_D_index hq hrk A (hσ s) (hσt s)
    DB_block := fun s _ _ _ hA hΓ hmin hmax =>
      llInst_block hq hk hrk hA hΓ hmin hmax (hσ s) (hσt s)
    y_blocks := fun s L _ _ _ VP => hyblocks s L VP }, fun _ => rfl⟩

/-- **Both kinds of copies.** -/
theorem exists_treeData_mixed (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) {r r' : ℕ}
    (hrk : (r + 1) + (r' + 1) ≤ k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ n) (hMn : 9 * llM q k + 1 ≤ n) (α : Type) [Fintype α]
    [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1)
    (hw : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * ρ).trace.re ≤ D₀ * colourAlpha q k ^ A.card) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s =
      Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW G) s ρ) (haarCE (r + 1) (r' + 1) α ρ) := by
  have _ := hD
  have hw0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have h1 : ∀ s, (annChanW (r + 1) (r' + 1) α (reW G) s ρ).PosDef :=
    fun s => posDef_annChanW _ _ α _ hw0 hw1 s hρ
  have h2 : ∀ s, (annChanW (r + 1) (r' + 1) α (reW G) s ρ).trace.re = 1 := fun s => by
    rw [trace_annChanW _ _ α _ hw1]
    exact htr
  have h3 : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * annChanW (r + 1) (r' + 1) α (reW G) 0 ρ).trace.re ≤
        D₀ * colourAlpha q k ^ A.card := fun A i j => by
    rw [annChanW_zero]
    exact hw A i j
  exact llInst_mixed_seq hq hk hrk G hconn hn hMn α
    (fun s => annChanW (r + 1) (r' + 1) α (reW G) s ρ) (haarCE (r + 1) (r' + 1) α ρ) h1 h2
    (fun s => annChanW_succ _ _ α _ s ρ) (fun s => haarCE_annChanW _ _ α _ hw1 s ρ) h3

/-- `TreeData` for a sequence of states in which each state is the average of the previous one
over one random gate, one kind of copy. -/
private theorem llInst_oneKind_seq (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) {p p' : ℕ}
    (h0 : p = 0 ∨ p' = 0) (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ n) (hMn : 9 * llM q k + 1 ≤ n)
    (α : Type) [Fintype α] [DecidableEq α]
    (σ : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hσ : ∀ s, (σ s).PosDef) (hσt : ∀ s, (σ s).trace.re = 1)
    (hσs : ∀ s, σ (s + 1) = avgGateCEw p p' α (reW G) (σ s))
    (hσh : ∀ s, haarCE p p' α (σ s) = X) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s = Rqc.Drel (σ s) X := by
  have hq1 : 1 ≤ q := by omega
  have hlq := log_nonneg_of_two_le hq
  have hM2 : 2 * llM q k ≤ n := by omega
  have hE : 0 < reE G := reE_pos hn hconn
  have hCD := (llInst_CD hq k).1
  have hCH := llInst_CH_nonneg hq hk
  obtain ⟨B, -⟩ := exists_edgeBlocks hconn hn (llInst_one_le_M q k) hM2
  have hnn : ∀ s z, 0 ≤ edgeDE p p' α (σ s) z :=
    fun s z => edgeDE_nonneg p p' α (hσ s) (hσt s) z
  have hy0 : ∀ s, 0 ≤ Rqc.Drel (σ s) X := fun s => by
    rw [← hσh s]
    exact (isCondExp_haarCE (n := n) (q := q) p p' α).Drel_nonneg_of_posDef (hσ s)
  have hystep : ∀ s, Rqc.Drel (σ (s + 1)) X ≤ Rqc.Drel (σ s) X -
      1 / G.edgeFinset.card * ∑ z ∈ G.edgeFinset, edgeDE p p' α (σ s) z := fun s => by
    have h := Drel_haarCE_step_edgeDE hE (hσ s) (hσt s)
    rwa [← hσs, hσh, hσh] at h
  have hyle : ∀ s, Rqc.Drel (σ s) X ≤ 2 * k * Real.log q * n := fun s => by
    have h := llInst_y_le hq1 hpk (hσ s) (hσt s)
    rwa [hσh] at h
  have hytree : ∀ s (L : List (Edge n)), IsWindow L → Rqc.Drel (σ s) X ≤
      llCD q k * (L.map fun e => edgeDE p p' α (σ s) (edgeSym e)).sum := fun s L hL => by
    have h := llInst_region_tree hq h0 hpk hn hL (hσ s) (hσt s)
    rwa [hσh] at h
  have hyblocks : ∀ s (L : List (Edge n)) (VP : VPath L), Rqc.Drel (σ s) X ≤
      2 * ∑ i ∈ Finset.range (ivN n (llM q k)), Rqc.Drel (σ s) (regionCE p p' α
        (ivVerts VP (ivLo (llM q k) i) (ivHi n (llM q k) i)) (σ s)) := fun s L VP => by
    have h := llInst_region_y_blocks hq h0 hpk hM2 VP (hσ s) (hσt s)
    rwa [hσh] at h
  -- an edge lies in its own block, and `1 ≤ a'`
  have hblock : ∀ s, ∀ g ∈ G.edgeFinset, edgeDE p p' α (σ s) g ≤
      max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) *
          ∑ z ∈ B.Γ g, edgeDE p p' α (σ s) z +
        rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) * 0 := fun s g hg => by
    have h := Finset.single_le_sum (f := edgeDE p p' α (σ s)) (fun z _ => hnn s z) (B.self g hg)
    rw [mul_zero, add_zero]
    exact h.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun z _ => hnn s z) (le_max_left _ _))
  have hDBblock : ∀ s (Γ : Finset (Sym2 (Fin n))) (A : Finset (Fin n)), ConnOn Γ A → Γ.Nonempty →
      A.card ≤ 9 * llM q k + 1 → Rqc.Drel (σ s) (regionCE p p' α A (σ s)) ≤
        max 1 (locC q (llGap q) / 2 * k * ((9 * llM q k + 1 : ℕ) : ℝ)) *
            ∑ z ∈ Γ, edgeDE p p' α (σ s) z +
          rsC7k q k (llM q k) / (q : ℝ) ^ (2 * llM q k) * 0 := fun s Γ A hA hΓ hmax => by
    rw [mul_zero, add_zero]
    exact llInst_region_block hq h1 hpk hA hΓ hmax (hσ s) (hσt s)
  have hHle : ∀ A : Finset (Fin n),
      0 ≤ llCH q k * ((A.card : ℝ) + 1) * (0 + (1 / (q : ℝ)) ^ A.card) := fun A =>
    mul_nonneg (mul_nonneg hCH (by positivity)) (by positivity)
  have hPzero : ∀ A : Finset (Fin n), 0 ≤ D₀ * llB0 q k ^ A.card := fun A => by
    have hα : 0 < colourAlpha q k := colourAlpha_pos hq1 (by omega)
    have hb : 0 ≤ llB0 q k := mul_nonneg (Nat.cast_nonneg q) hα.le
    exact mul_nonneg (by linarith only [hD]) (pow_nonneg hb _)
  have hcI : 0 ≤ 2 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq
  exact ⟨{
    B := B
    H := fun _ _ => 0
    D := fun _ _ => 0
    P := fun _ _ => 0
    jj := fun s z => edgeDE p p' α (σ s) z
    dd := fun s z => edgeDE p p' α (σ s) z
    y := fun s => Rqc.Drel (σ s) X
    H_nonneg := fun _ _ => le_rfl
    D_nonneg := fun _ _ => le_rfl
    jj_nonneg := hnn
    dd_nonneg := hnn
    y_nonneg := hy0
    H_empty := fun _ => rfl
    H_step := fun _ _ _ => by simp [SetChain.Qe]
    D_local := fun s _ _ _ _ _ _ _ => mul_nonneg hCD (Finset.sum_nonneg fun z _ => hnn s z)
    D_index := fun _ A => mul_nonneg hcI (Nat.cast_nonneg A.card)
    jj_le := fun s z _ => edgeDE_le_index hq1 hpk (hσ s) (hσt s) z
    block := hblock
    y_step := hystep
    y_le := hyle
    y_tree := fun s L hL _ _ => hytree s L hL
    P_step := fun _ _ _ => by simp [SetChain.Qe]
    P_empty := fun _ => zero_le_one
    H_le := fun _ A _ => hHle A
    P_zero := hPzero
    DB := fun s A => Rqc.Drel (σ s) (regionCE p p' α A (σ s))
    DB_nonneg := fun s A =>
      (isCondExp_regionCE (n := n) (q := q) p p' α A).Drel_nonneg_of_posDef (hσ s)
    DB_index := fun s A => (Drel_regionCE_le_index p p' α hq1 A (hσ s) (hσt s)).trans
      (llInst_index_le hq1 hpk A.card)
    DB_block := fun s Γ A _ hA hΓ _ hmax => hDBblock s Γ A hA hΓ hmax
    y_blocks := fun s L _ _ _ VP => hyblocks s L VP }, fun _ => rfl⟩

/-- **One kind of copy.** -/
theorem exists_treeData_oneKind (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) {p p' : ℕ}
    (h0 : p = 0 ∨ p' = 0) (h1 : 1 ≤ p + p') (hpk : p + p' ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ n) (hMn : 9 * llM q k + 1 ≤ n) (α : Type)
    [Fintype α] [DecidableEq α] (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∃ Y : TreeData (llDC q k D₀) (llM q k) G, ∀ s, Y.y s =
      Rqc.Drel (annChanW p p' α (reW G) s ρ) (haarCE p p' α ρ) := by
  have hw1 : ∑ e, reW G e = 1 := sum_reW (reE_pos hn hconn)
  have h2 : ∀ s, (annChanW p p' α (reW G) s ρ).PosDef :=
    fun s => posDef_annChanW p p' α _ (reW_nonneg G) hw1 s hρ
  have h3 : ∀ s, (annChanW p p' α (reW G) s ρ).trace.re = 1 := fun s => by
    rw [trace_annChanW p p' α _ hw1]
    exact htr
  exact llInst_oneKind_seq hq hk hD h0 h1 hpk G hconn hn hMn α
    (fun s => annChanW p p' α (reW G) s ρ) (haarCE p p' α ρ) h2 h3
    (fun s => annChanW_succ p p' α _ s ρ) (fun s => haarCE_annChanW p p' α _ hw1 s ρ)

end Instances

end StrongKDesign

end
