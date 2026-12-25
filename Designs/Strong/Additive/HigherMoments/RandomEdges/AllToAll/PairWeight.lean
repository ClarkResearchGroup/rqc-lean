import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.Submultiplicative
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.PatternLaw
import Designs.KCopies.Pairs.PairWeightOperator

/-!
# Random edges: the Bell cap after a random seed

The analogue of `bellK_cap_of_seed` (`Designs/KCopies/Step4PairsAreRare/AfterLaterGates.lean`) for the averaged channel
of i.i.d. gates on edges drawn from any weight `w`: only the averaged law of the seed has a small `(1,1)` error.

## Main results

* **`bellK_cap_annChanW`**: if `a` gates have `(1,1)` error `q^{−2L}`, then after `a + b` gates the Bell weights of a
  mixture of a `Q`-supported state and the maximally mixed state are at most `3 q^{−2|S|}` on sets `S` of at most `L`
  sites.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **The Bell cap after a seed of random edges and any number of further random edges.** -/
theorem bellK_cap_annChanW (hq : 2 ≤ q) (hn : 1 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {L a : ℕ} (hS : ParErrLe (iidLawW n q w a) 1 1 (1 / (q : ℝ) ^ (2 * L))) (b : ℕ)
    {ρ₀ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (2 * (q : ℝ) ^ (2 * L))) (S : Finset (Fin n)) (hSL : S.card ≤ L) :
    (bellK α S * annChanW (r + 1) (r' + 1) α w (a + b) (Rqc.mixId δ ρ₀)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hu0 := win_bellU_pos hq1 S
  have hu : bellU q S = 1 / (q : ℝ) ^ (2 * S.card) := by
    unfold bellU
    rw [one_div, ← pow_mul, mul_comm]
  have huL : 1 / (q : ℝ) ^ (2 * L) ≤ bellU q S := by
    rw [hu]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hδu : δ ≤ bellU q S / 2 := by
    refine hδ.trans ?_
    have e : 1 / (2 * (q : ℝ) ^ (2 * L)) = 1 / (q : ℝ) ^ (2 * L) / 2 := by
      field_simp
    rw [e]
    linarith
  set Φ := annChanW (n := n) (q := q) (r + 1) (r' + 1) α w (a + b)
  refine re_trace_bellK_le_of_latPair fun i j => ?_
  -- the `Q`-supported part
  have hM := Rqc.posSemidef_of_proj (conjTranspose_regionEpr (q := q) S) (regionEpr_mul_self hq1 S)
  have hM1 := posSemidef_one_sub_of_proj (conjTranspose_regionEpr (q := q) S) (regionEpr_mul_self hq1 S)
  have h1 := re_trace_pairEffect_annChanW_le hq hw1 (parErrLe_iidLawW_add hw0 hw1 b hS) hρ₀ hQ hM hM1 i j
  rw [pairEffect_regionEpr] at h1
  have htr : (regionEpr (q := q) S).trace.re = (q : ℝ) ^ (2 * n) * bellU q S := by
    have e : (regionEpr (q := q) S).trace = (((q : ℝ) ^ (2 * n) * (((q : ℝ) ^ 2)⁻¹) ^ S.card : ℝ) : ℂ) := by
      rw [trace_regionEpr hq1]
      push_cast
      rfl
    rw [e, Complex.ofReal_re, bellU, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 S.card]
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) ^ (2 * n) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hqR 2
      _ ≤ (q : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (regionEpr (q := q) S).trace.re / ((q : ℝ) ^ (2 * n) - 1) ≤ 4 / 3 * bellU q S := by
    rw [htr, div_le_iff₀ (by linarith)]
    have h3 : (q : ℝ) ^ (2 * n) ≤ 4 / 3 * ((q : ℝ) ^ (2 * n) - 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hu0.le
    linarith
  have h1' : (latPair α S i j * Φ ρ₀).trace.re ≤ 7 / 3 * bellU q S := by linarith
  -- the maximally mixed part
  set σ₁ := Rqc.mixId 1 ρ₀ with hσ₁def
  have hσ₁ : σ₁ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := Rqc.mixId_mem_stateSet hρ₀ one_pos le_rfl
  have hmix : Rqc.mixId δ ρ₀ = (1 - δ) • ρ₀ + δ • σ₁ := by
    rw [hσ₁def, Rqc.mixId, Rqc.mixId, sub_self, zero_smul, zero_add, smul_smul, mul_one_div]
  have h5 : (latPair α S i j * Φ σ₁).trace.re ≤ 1 :=
    re_trace_latPair_le_one hq1 (mem_stateSet_annChanW (r + 1) (r' + 1) α w hw0 hw1 (a + b) hσ₁) S i j
  have e : (latPair α S i j * Φ (Rqc.mixId δ ρ₀)).trace.re =
      (1 - δ) * (latPair α S i j * Φ ρ₀).trace.re + δ * (latPair α S i j * Φ σ₁).trace.re := by
    rw [hmix, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul]
  rw [e]
  have h6 := mul_le_mul_of_nonneg_left h1' (by linarith : (0 : ℝ) ≤ 1 - δ)
  have h7 := mul_le_mul_of_nonneg_left h5 hδ0.le
  have h8 : 0 ≤ δ * bellU q S := mul_nonneg hδ0.le hu0.le
  linarith

end StrongKDesign

end
