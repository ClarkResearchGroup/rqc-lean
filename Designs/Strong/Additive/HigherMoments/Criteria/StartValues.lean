import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Pairs.GlobalPairsCentral
import Designs.Strong.Additive.HigherMoments.Criteria.PairConstants

/-!
# Tools for Eisert's Prop 5.4 with `Q`-supported inputs

Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) Prop 5.4 and Lemma 5.2. Notation: `P = pairProj r r' α`,
`Q = 1 − P`, `Φ = chanList l`, `E = haarCE`.

## The density step

Prop 5.4 along a sequence of windows (`Drel_sweepSeq_le_qsector`, `MixedSectors.lean`) is proved
for positive definite inputs under a weight bound `re tr((1 − Q_{B_i}) ρ) ≤ w` with `96 k n log q · w ≤ midTmin k θ`.
A `QSecLe` input `ρ₀` is supported on `Q`, hence not positive definite. `qsecLe_arbG` (same file) applies the
proposition to `ρ_δ = (1 − δ) ρ₀ + δ 1/N` (`Rqc.mixId`), which is positive definite. The weight is linear in the
input, so the weight of `ρ_δ` is at most `(1 − δ) w₀ + δ ≤ w₀ + δ`, where `w₀ = (k²/2)(q^{-4ℓ} + etaMid)` is the bound
of Lemma 5.2 for `ρ₀` and `δ` bounds the weight of the identity part. Since `2 etaMid ≤ eta2`, `w₀ + δ` still
satisfies `96 k n log q (w₀ + δ) ≤ midTmin` for `δ ≤ k² etaMid / 2` (`weight_const_le_midTmin`). Finally
`D(Φρ‖EΦρ) = S(EΦρ) − S(Φρ)` is continuous on states (`continuousWithinAt_Drel_chanList`,
`Designs/KCopies/Averages/EntropyToError.lean`), so the bound passes to the limit `δ → 0⁺`. This file proves the two
facts about the weights that the step uses.

## Main results

* `two_mul_etaMid_le_eta2`: `2 etaMid ≤ eta2`;
* `re_trace_one_sub_regionPairKerProj_mul_le`: `re tr((1 − Q_B) Y) ≤ re tr Y` for `Y ⪰ 0`.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## Constants -/

section Const

variable {L D q k : ℕ} {θ : ℝ}

/-- `2 etaMid ≤ eta2`: the prefix accuracy `etaMid` leaves a factor 2 of room in Lemma 5.2 for Prop 5.4 (used for
the density step). -/
theorem two_mul_etaMid_le_eta2 (hq : 2 ≤ q) (hk : 1 ≤ k) (hL : 2 ≤ L) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    2 * etaMid L D q k θ ≤ eta2 L D q k θ := by
  have hK : 0 < (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact mul_pos (mul_pos (pow_pos hk0 3) (pow_pos hL0 D)) (log_q_pos hq)
  set K := (k : ℝ) ^ 3 * (L : ℝ) ^ D * Real.log q
  have hj : (4 : ℝ) ^ midJ k ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self k 2)
  have hθsq : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have e1 : 2 * etaMid L D q k θ = 2 * θ ^ 4 / (64 * 4 ^ k * K) := by
    unfold etaMid; rw [mul_div_assoc]; congr 2; simp only [K]; ring
  have e2 : eta2 L D q k θ = 2 * θ ^ 2 / (4 ^ midJ k * (96 * K)) := by
    unfold eta2 midTmin midT; rw [div_div]; congr 1; simp only [K]; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have hθ2' : 0 ≤ θ ^ 2 := by positivity
  have a1 : θ ^ 4 * (4 ^ midJ k * (96 * K)) ≤ θ ^ 2 * (1 / 4) * (4 ^ k * (96 * K)) := by
    have : θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
    rw [this]
    have := mul_le_mul hθsq (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hθ2']
  nlinarith [mul_nonneg hθ2' (mul_pos h4k hK).le]

end Const

/-! ## The pairing weight of a positive semidefinite matrix -/

section Weight

variable {n q p p' h : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `re tr((1 − Q_B) Y) ≤ re tr Y` for every positive semidefinite `Y` (`Q_B` is an orthogonal projection). -/
theorem re_trace_one_sub_regionPairKerProj_mul_le (e : PReg n q p p' × α ≃ MReg h p p' β)
    {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hY : Y.PosSemidef) :
    ((1 - regionPairKerProj e) * Y).trace.re ≤ Y.trace.re := by
  have hQh : (regionPairKerProj e)ᴴ = regionPairKerProj e := by
    rw [regionPairKerProj, conjTranspose_submatrix, conjTranspose_pairKerProjA]
  have hQQ : regionPairKerProj e * regionPairKerProj e = regionPairKerProj e := by
    rw [regionPairKerProj, Rqc.submatrix_mul_submatrix_equiv, pairKerProjA_mul_self]
  have hQpsd : (regionPairKerProj e).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (regionPairKerProj e)
    rwa [hQh, hQQ] at this
  have h0 := Rqc.re_trace_mul_nonneg hQpsd hY
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
  linarith

end Weight

end StrongKDesign

end
