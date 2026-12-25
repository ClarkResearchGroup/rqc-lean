import RqcLean.Matrix.Functions.PowersStormer
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SectorReduction
import Designs.Constants.BasicStatement

/-!
# The sector step in trace norm, and the induction over all sectors

`G` is a connected `c`-edge-connected graph, `Φ = winAvg (reW G)` one Haar gate on a uniformly random edge, `E` the
global twirl. Errors are measured on states and effects (`MapErr`). A sector `(r + 1, r' + 1)` splits into the block of
the paired sector (projector `P = pairProj r r' α`) and the block of `1 − P`. If `Φ^T₁` is close to `E` on both blocks,
then a few more gates remove the coherence between them.

## Main results

* `exists_twirl_fiber_state`: for a conditional expectation `E` that absorbs the pinching by a projection `P`, a state
  `σ ≻ 0` and `ε` with `|tr M (pinch P σ) − tr M (E σ)| ≤ ε` for all effects `M`, there is a state `σ' ≻ 0` with
  `E σ' = E σ`, `σ' ≤ 2 E σ` and `|tr M σ − tr M σ'| ≤ 4 √ε` for all effects `M`.
* `mapErr_sector_step`: error `ε₁` in the sector `(r, r')` and `ε₂` on inputs without global pairs after `T₁` gates give
  error `4 √(max ε₁ ε₂) + 2 √((1 − mlGap)^s)` in the sector `(r + 1, r' + 1)` after `T₁ + s` gates.
* `mapErr_all_sectors`: error `δ ≤ 1` in the ordinary sectors and on inputs without global pairs after `T₀` gates, and
  `(1 − mlGap)^s ≤ δ`, give error `36 δ^(1/2^(k/2))` in every sector `p + p' ≤ k` after `T ≥ T₀ + (k/2) s` gates.
* `aFwdLe_of_blocks`: the same for `AFwdLe (iidLawW n q (reW G) T) k`.
* `mapErr_of_secLeW`: an entropy bound `SecLeW` gives `MapErr` (Pinsker).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## A state in the fibre of the twirl -/

section Fiber

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-- `M² ≤ c M` for `0 ≤ M ≤ c`. -/
theorem posSemidef_smul_sub_mul_self {M : Mat} (hM : M.PosSemidef) {c : ℝ}
    (hM1 : (c • (1 : Mat) - M).PosSemidef) : (c • M - M * M).PosSemidef := by
  have h := hM1.mul_mul_conjTranspose_same (Rqc.msqrt M)
  have hs := Rqc.msqrt_mul_msqrt_of_posSemidef hM
  have hc : Rqc.msqrt M * M = M * Rqc.msqrt M := (Rqc.commute_msqrt (Commute.refl M)).symm
  have e : Rqc.msqrt M * (c • (1 : Mat) - M) * Rqc.msqrt M = c • M - M * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hs, hc, Matrix.mul_assoc, hs]
  rwa [Rqc.msqrt_conjTranspose, e] at h

/-- Right multiplication by an effect does not increase the Hilbert–Schmidt norm. -/
theorem hsN_mul_effect_le (X : Mat) {M : Mat} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    hsN (X * M) ≤ hsN X := by
  have h1 : (1 - M * M).PosSemidef := by
    have h := (posSemidef_smul_sub_mul_self hM (c := 1) (by rwa [one_smul])).add hM1
    rwa [one_smul, sub_add_sub_comm, add_comm M 1, add_sub_add_right_eq_sub] at h
  have h2 := Rqc.re_trace_mul_nonneg h1 (posSemidef_conjTranspose_mul_self X)
  have e : ((X * M)ᴴ * (X * M)).trace = (M * M * (Xᴴ * X)).trace := by
    rw [conjTranspose_mul, hM.1.eq, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h2
  rw [hsN, hsN, e]
  linarith

/-- `|tr M C K D| ≤ √2 ‖D‖₂` for an effect `M`, Hermitian `C`, `0 ≤ K ≤ 2` and `tr C K C = 1`. -/
theorem abs_re_trace_effect_mul_le {M C K D : Mat} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (hC : Cᴴ = C)
    (hK : K.PosSemidef) (hK2 : ((2 : ℝ) • (1 : Mat) - K).PosSemidef) (htr : (C * K * C).trace.re = 1) :
    |(M * (C * K * D)).trace.re| ≤ √2 * hsNorm D := by
  have e : M * (C * K * D) = (K * C * M)ᴴ * D := by
    rw [conjTranspose_mul, conjTranspose_mul, hM.1.eq, hC, hK.1.eq]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (abs_re_trace_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg D))
  refine Real.sqrt_le_sqrt ((hsN_mul_effect_le _ hM hM1).trans ?_)
  have h := (posSemidef_smul_sub_mul_self hK hK2).mul_mul_conjTranspose_same C
  have h0 := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have e2 : C * ((2 : ℝ) • K - K * K) * Cᴴ = (2 : ℝ) • (C * K * C) - (K * C)ᴴ * (K * C) := by
    rw [conjTranspose_mul, hC, hK.1.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [e2, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, htr, smul_eq_mul] at h0
  rw [hsN]
  linarith

/-- **A state in the fibre of the twirl.** Let `E` be a conditional expectation and `P` a projection with `E P = P` that
commutes with the range of `E`. If the pinching `pinch P σ` of a state `σ ≻ 0` is `ε`-close to `E σ` on effects, then
`σ` is `4 √ε`-close on effects to a state `σ' ≻ 0` with `E σ' = E σ` and `σ' ≤ 2 E σ`. -/
theorem exists_twirl_fiber_state {E : Mat →ₗ[ℂ] Mat} (hE : Rqc.IsCondExp E) {P : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hEP : E P = P) (hcent : ∀ Y, P * E Y = E Y * P) {σ : Mat} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) {ε : ℝ}
    (hε : ∀ M : Mat, M.PosSemidef → (1 - M).PosSemidef →
      |(M * Rqc.pinch P σ).trace.re - (M * E σ).trace.re| ≤ ε) :
    ∃ σ' : Mat, σ'.PosDef ∧ E σ' = E σ ∧ ((2 : ℝ) • E σ - σ').PosSemidef ∧
      ∀ M : Mat, M.PosSemidef → (1 - M).PosSemidef → |(M * σ).trace.re - (M * σ').trace.re| ≤ 4 * √ε := by
  have hD := Rqc.posDef_pinch hσ hPh
  have hT := hE.posDef hσ
  set D := Rqc.pinch P σ with hDdef
  set τ := E σ with hτdef
  set A := Rqc.msqrt D with hAdef
  set B := Rqc.msqrt τ with hBdef
  have hAA : A * A = D := Rqc.msqrt_mul_msqrt_of_posSemidef hD.posSemidef
  have hBB : B * B = τ := Rqc.msqrt_mul_msqrt_of_posSemidef hT.posSemidef
  have hAh : Aᴴ = A := Rqc.msqrt_conjTranspose D
  have hBh : Bᴴ = B := Rqc.msqrt_conjTranspose τ
  have hAu : IsUnit A := isUnit_of_mul_isUnit_left (hAA ▸ hD.isUnit)
  have hBu : IsUnit B := isUnit_of_mul_isUnit_left (hBB ▸ hT.isUnit)
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAih : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hAh]
  have hAiu : IsUnit A⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hAu
  -- `P` commutes with `D`, `A`, `A⁻¹`
  have hPD : Commute P D := by
    have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have e1 : P * D = P * σ * P := by
      calc P * D = P * P * σ * P + P * (1 - P) * σ * (1 - P) := by
            rw [hDdef, Rqc.pinch_apply, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP, hPQ, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    have e2 : D * P = P * σ * P := by
      calc D * P = P * σ * (P * P) + (1 - P) * σ * ((1 - P) * P) := by
            rw [hDdef, Rqc.pinch_apply, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP, hQP, Matrix.mul_zero, add_zero]
    exact e1.trans e2.symm
  have hPA : P * A = A * P := Rqc.commute_msqrt hPD
  have hPAi : P * A⁻¹ = A⁻¹ * P := by
    calc P * A⁻¹ = A⁻¹ * A * P * A⁻¹ := by rw [h1, Matrix.one_mul]
      _ = A⁻¹ * (P * A) * A⁻¹ := by rw [hPA, Matrix.mul_assoc A⁻¹ A P]
      _ = A⁻¹ * P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  -- `K = A⁻¹ σ A⁻¹`
  set K := A⁻¹ * σ * A⁻¹ with hKdef
  have hKpd : K.PosDef := by
    have h := hσ.conjTranspose_mul_mul_same (B := A⁻¹) (Matrix.mulVec_injective_of_isUnit hAiu)
    rwa [hAih] at h
  have hAKA : A * K * A = σ := by
    calc A * K * A = A * A⁻¹ * σ * (A⁻¹ * A) := by simp only [hKdef, Matrix.mul_assoc]
      _ = σ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hADA : A⁻¹ * D * A⁻¹ = 1 := by
    rw [← hAA, ← Matrix.mul_assoc, h1, Matrix.one_mul, h2]
  have hK2 : ((2 : ℝ) • (1 : Mat) - K).PosSemidef := by
    have h := (Rqc.posSemidef_pinch_sub hσ.posSemidef hPh (u := 1 / 2) (by norm_num) (by norm_num)
      ).conjTranspose_mul_mul_same A⁻¹
    have e : (((1 : ℝ) / 2)⁻¹ : ℝ) • (P * σ * P) + ((1 - (1 : ℝ) / 2)⁻¹ : ℝ) • ((1 - P) * σ * (1 - P)) - σ =
        (2 : ℝ) • D - σ := by
      rw [hDdef, Rqc.pinch_apply, smul_add]
      norm_num
    rw [e, hAih, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hADA] at h
    exact h
  have hEK : E K = 1 := by
    have hpin : Rqc.pinch P K = 1 := by
      have hQ : (1 - P) * A⁻¹ = A⁻¹ * (1 - P) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPAi]
      have side : ∀ R : Mat, R * A⁻¹ = A⁻¹ * R → R * K * R = A⁻¹ * (R * σ * R) * A⁻¹ := fun R hR => by
        calc R * K * R = (R * A⁻¹) * σ * (A⁻¹ * R) := by simp only [hKdef, Matrix.mul_assoc]
          _ = _ := by rw [← hR]; nth_rewrite 1 [hR]; simp only [Matrix.mul_assoc]
      rw [Rqc.pinch_apply, side P hPAi, side (1 - P) hQ, ← Matrix.add_mul, ← Matrix.mul_add, ← Rqc.pinch_apply,
        ← hDdef, hADA]
    rw [← Rqc.map_pinch_of_central hE hPP hEP hcent, hpin, hE.map_one]
  have hEB : E B = B := hE.cfc_mem_fixed (hE.idem σ) Real.sqrt
  have hEσ' : E (B * K * B) = τ := by
    rw [hE.map_mul_mul_of_fixed hEB hEB, hEK, Matrix.mul_one, hBB]
  have htrσ' : (B * K * B).trace.re = 1 := by
    rw [← hE.trace, hEσ', hτdef, hE.trace, htr]
  refine ⟨B * K * B, ?_, hEσ', ?_, fun M hM hM1 => ?_⟩
  · have h := hKpd.conjTranspose_mul_mul_same (B := B) (Matrix.mulVec_injective_of_isUnit hBu)
    rwa [hBh] at h
  · have h := hK2.conjTranspose_mul_mul_same B
    rwa [hBh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB] at h
  -- the distance
  have hAB : hsNorm (A - B) ≤ √(2 * ε) := by
    refine Real.sqrt_le_sqrt ?_
    have hh : (A - B)ᴴ = A - B := by rw [conjTranspose_sub, hAh, hBh]
    rw [hsN, hh]
    refine Rqc.trace_sq_sub_le_of_effect (Rqc.msqrt_posSemidef hD.posSemidef) (Rqc.msqrt_posSemidef hT.posSemidef)
      fun N hN hN1 => ?_
    rw [hAA, hBB, Matrix.mul_sub, trace_sub, Complex.sub_re]
    exact hε N hN hN1
  have hε0 : 0 ≤ ε := by
    have h := hε 0 PosSemidef.zero (by rw [sub_zero]; exact PosSemidef.one)
    simpa using h
  have hABh : (A - B)ᴴ = A - B := by rw [conjTranspose_sub, hAh, hBh]
  have t1 := abs_re_trace_effect_mul_le (D := A - B) hM hM1 hAh hKpd.posSemidef hK2 (by rw [hAKA]; exact htr)
  have t2 := abs_re_trace_effect_mul_le (D := A - B) hM hM1 hBh hKpd.posSemidef hK2 htrσ'
  have e1 : (M * ((A - B) * K * A)).trace.re = (M * (A * K * (A - B))).trace.re := by
    have h : (M * ((A - B) * K * A))ᴴ = A * K * (A - B) * M := by
      simp only [conjTranspose_mul, hM.1.eq, hAh, hABh, hKpd.1.eq, Matrix.mul_assoc]
    rw [trace_mul_comm M (A * K * (A - B)), ← h, trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have e2 : (M * σ).trace.re - (M * (B * K * B)).trace.re =
      (M * (A * K * (A - B))).trace.re + (M * (B * K * (A - B))).trace.re := by
    have h : σ - B * K * B = (A - B) * K * A + B * K * (A - B) := by
      rw [← hAKA]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [← e1, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub, h, Matrix.mul_add, trace_add, Complex.add_re]
  have h22 : √2 * √(2 * ε) = 2 * √ε := by
    rw [Real.sqrt_mul (by norm_num), ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have h3 := mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg 2)
  rw [h22] at h3
  rw [e2]
  exact (abs_add_le _ _).trans (by linarith)

end Fiber

/-! ## The sector step -/

variable {n q k : ℕ} {Δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

theorem isProbW_reW (hn : 2 ≤ n) (hconn : G.Connected) : IsProbW (reW G) :=
  ⟨reW_nonneg G, sum_reW (reE_pos hn hconn)⟩

/-- **The sector step.** After `T₁` gates let the error be at most `ε₁` in the sector `(r, r')` and at most `ε₂` in the
sector `(r + 1, r' + 1)` on inputs without global pairs. Then after `s` further gates the error in the sector
`(r + 1, r' + 1)` is at most `4 √(max ε₁ ε₂) + 2 √((1 − mlGap)^s)`. -/
theorem mapErr_sector_step (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {r r' : ℕ} (hk : (r + 1) + (r' + 1) ≤ k) {α : Type} [Fintype α] [DecidableEq α]
    {T₁ : ℕ} {ε₁ ε₂ : ℝ}
    (hlow : MapErr (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) (winAvg (reW G) ^ T₁))
      (winEv q r r' ((Fin (r + 1) × Fin (r' + 1)) × α) winE) ε₁)
    (hQblk : ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        M.PosSemidef → (1 - M).PosSemidef →
        |(M * annChanW (r + 1) (r' + 1) α (reW G) T₁ ρ).trace.re - (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ ε₂)
    (s : ℕ) :
    MapErr (winEv q (r + 1) (r' + 1) α (winAvg (reW G) ^ (T₁ + s))) (winEv q (r + 1) (r' + 1) α winE)
      (4 * √(max ε₁ ε₂) + 2 * √((1 - mlGap Δ (reE G) c) ^ s)) := by
  refine win_mapErr_of_posDef fun ρ hρ hpd M hM hM1 => ?_
  have hw := isProbW_reW hn hconn
  have mT : GateMix 1 (winAvg (reW G) ^ T₁) := hw.gateMix.pow_one T₁
  have mS : GateMix 1 (winAvg (reW G) ^ s) := hw.gateMix.pow_one s
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hEP := haarCE_of_inRepCommutant hPc
  have hcent := pairCentral n q r r' α
  have hEZ := haarCE_pinch hPP hPc hcent ρ
  have hQh : (1 - pairProj (n := n) (q := q) r r' α)ᴴ = 1 - pairProj r r' α := by
    rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - pairProj (n := n) (q := q) r r' α) * (1 - pairProj r r' α) = 1 - pairProj r r' α := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  -- the two blocks after `T₁` gates
  have hblk : ∀ N : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      N.PosSemidef → (1 - N).PosSemidef →
      |(N * Rqc.pinch (pairProj r r' α) (winEv q (r + 1) (r' + 1) α (winAvg (reW G) ^ T₁) ρ)).trace.re -
        (N * haarCE (r + 1) (r' + 1) α (winEv q (r + 1) (r' + 1) α (winAvg (reW G) ^ T₁) ρ)).trace.re| ≤
          max ε₁ ε₂ := by
    intro N hN hN1
    have hXp := hρ.1.conjTranspose_mul_mul_same (pairProj (n := n) (q := q) r r' α)
    rw [hPh] at hXp
    have hYp := hρ.1.conjTranspose_mul_mul_same (1 - pairProj (n := n) (q := q) r r' α)
    rw [hQh] at hYp
    have b1 := win_pblock (α := α) mT (hlow.mono (le_max_left ε₁ ε₂)) hXp
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]) (by rw [Matrix.mul_assoc _ _ (pairProj r r' α), hPP]) hN hN1
    have hQ' : ∀ Y : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ, Y.PosSemidef →
        (1 - pairProj (n := n) (q := q) r r' α) * Y = Y →
        |(N * winEv q (r + 1) (r' + 1) α (winAvg (reW G) ^ T₁) Y).trace.re -
          (N * haarCE (r + 1) (r' + 1) α Y).trace.re| ≤ Y.trace.re * max ε₁ ε₂ := by
      intro Y hY hsupp
      obtain ⟨hre, him⟩ := Complex.le_def.mp hY.trace_nonneg
      have hre' : 0 ≤ Y.trace.re := by simpa using hre
      rcases hre'.eq_or_lt with h0 | hpos
      · have hY0 : Y = 0 := hY.trace_eq_zero_iff.mp (Complex.ext (by simp [← h0]) (by simpa using him.symm))
        simp [hY0]
      · have hst : ((Y.trace.re⁻¹ : ℝ) : ℂ) • Y ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) :=
          ⟨hY.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)), by
            rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']⟩
        have h3 := (hQblk _ hst (by rw [Matrix.mul_smul, hsupp]) N hN hN1).trans (le_max_right ε₁ ε₂)
        rw [← winEv_winAvg_pow] at h3
        simp only [LinearMap.map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h3
        rwa [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h3
    have b2 := hQ' _ hYp (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ])
    have hwsum : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re +
        ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re = 1 := by
      rw [← Complex.add_re, ← trace_add, ← Rqc.pinch_apply, win_trace_pinch hPP]
      exact hρ.2
    rw [win_haarCE_ev_one mT, mT.pinch hPc, ← hEZ, Rqc.pinch_apply]
    simp only [map_add, Matrix.mul_add, trace_add, Complex.add_re]
    have hsum : (pairProj (n := n) (q := q) r r' α * ρ * pairProj r r' α).trace.re * max ε₁ ε₂ +
        ((1 - pairProj (n := n) (q := q) r r' α) * ρ * (1 - pairProj r r' α)).trace.re * max ε₁ ε₂ = max ε₁ ε₂ := by
      rw [← add_mul, hwsum, one_mul]
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith only [b1.1, b1.2, b2.1, b2.2, hsum]
  have hσ := mT.mem_stateSet hρ
  have hσd := mT.posDef one_pos hpd
  obtain ⟨σ', hpd', hEσ', hle, hcl⟩ := exists_twirl_fiber_state hE hPh hPP hEP hcent hσd hσ.2 hblk
  rw [win_haarCE_ev_one mT] at hEσ' hle
  have hτ : (haarCE (r + 1) (r' + 1) α ρ).PosDef := hE.posDef hpd
  have hτtr : (haarCE (r + 1) (r' + 1) α ρ).trace.re = 1 := by rw [hE.trace]; exact hρ.2
  have htr' : σ'.trace.re = 1 := by rw [← hE.trace, hEσ', hτtr]
  -- relaxation of `σ'`
  have hDr := Drel_annChanW_le_of_index hq hΔ hgap (by omega) hk hn hconn hc α hτ hEσ' hpd' htr' one_le_two hle s
  have hg : 0 ≤ (1 - mlGap Δ (reE G) c) ^ s :=
    pow_nonneg (sub_nonneg.2 (mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn hconn hc)) s
  have hpin := Rqc.abs_re_trace_mul_sub_le_sqrt_Drel (mS.mem_stateSet ⟨hpd'.posSemidef, htr'⟩) hτ hτtr hM hM1
  rw [← winEv_winAvg_pow] at hDr
  have h2 : √(Rqc.Drel (winEv q (r + 1) (r' + 1) α (winAvg (reW G) ^ s) σ') (haarCE (r + 1) (r' + 1) α ρ) / 2) ≤
      2 * √((1 - mlGap Δ (reE G) c) ^ s) := by
    have h4 : (2 : ℝ) * √((1 - mlGap Δ (reE G) c) ^ s) = √(4 * (1 - mlGap Δ (reE G) c) ^ s) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    refine Real.sqrt_le_sqrt ?_
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith only [hDr, mul_le_mul_of_nonneg_left hl hg, hg]
  obtain ⟨M', hM', hM1', hd⟩ := win_effect_dual (q := q) (p := r + 1) (p' := r' + 1) (α := α) mS hM hM1
  have h3 := hcl M' hM' hM1'
  rw [← hd, ← hd, ← winEv_mul_apply, ← pow_add, add_comm s T₁] at h3
  rw [winEv_winE]
  have h5 := hpin.trans h2
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith only [h3.1, h3.2, h5.1, h5.2]

/-! ## More gates, and entropy bounds -/

/-- A mixture of mass one applied afterwards does not increase the distance to the global twirl. -/
theorem MapErr.mix_left {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {a l : WinAlg n} (hl : GateMix 1 l) {δ : ℝ}
    (h : MapErr (winEv q p p' α a) (winEv q p p' α winE) δ) (hE : winEv q p p' α (l * winE) = winEv q p p' α winE) :
    MapErr (winEv q p p' α (l * a)) (winEv q p p' α winE) δ := by
  intro ρ hρ M hM hM1
  obtain ⟨M', hM', hM1', hd⟩ := win_effect_dual (q := q) (p := p) (p' := p') (α := α) hl hM hM1
  have h1 := h ρ hρ M' hM' hM1'
  rwa [← hd, ← hd, ← winEv_mul_apply, ← winEv_mul_apply, hE] at h1

/-- The error against the global twirl does not increase with the number of gates. -/
theorem mapErr_winAvg_pow_mono {w : Edge n → ℝ} (hw : IsProbW w) {p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {T T' : ℕ} (hT : T ≤ T') {δ : ℝ} (h : MapErr (winEv q p p' α (winAvg w ^ T)) (winEv q p p' α winE) δ) :
    MapErr (winEv q p p' α (winAvg w ^ T')) (winEv q p p' α winE) δ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [add_comm, pow_add]
  refine MapErr.mix_left (hw.gateMix.pow_one t) h (LinearMap.ext fun X => ?_)
  rw [winEv_mul_apply, winEv_winE, winEv_winAvg_pow, annChanW_haarCE p p' α w hw.2]

/-- **Pinsker**: an entropy bound in a sector bounds the error on states and effects. -/
theorem mapErr_of_secLeW {w : Edge n → ℝ} (hw : IsProbW w) {p p' T : ℕ} {t : ℝ} (h : SecLeW n q w p p' T t)
    (α : Type) [Fintype α] [DecidableEq α] :
    MapErr (winEv q p p' α (winAvg w ^ T)) (winEv q p p' α winE) (√(t / 2)) := by
  refine win_mapErr_of_posDef fun ρ hρ hpd M hM hM1 => ?_
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have mT : GateMix 1 (winAvg w ^ T) := hw.gateMix.pow_one T
  have h1 := h α ρ hρ hpd
  rw [← winEv_winAvg_pow, win_haarCE_ev_one mT] at h1
  rw [winEv_winE]
  exact (Rqc.abs_re_trace_mul_sub_le_sqrt_Drel (mT.mem_stateSet hρ) (hE.posDef hpd) (by rw [hE.trace]; exact hρ.2)
    hM hM1).trans (Real.sqrt_le_sqrt (by linarith))

/-! ## The induction over the sectors -/

/-- The recursion of the errors: `4 √(36 δ^a) + 2 √δ ≤ 36 δ^(a/2)` for `0 ≤ δ ≤ 1`, `0 < a ≤ 1`. -/
theorem ml_err_rec {δ a : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    4 * √(36 * δ ^ a) + 2 * √δ ≤ 36 * δ ^ (a / 2) := by
  have e1 : √(36 * δ ^ a) = 6 * δ ^ (a / 2) := by
    rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_mul h0, mul_one_div]
  have e2 : √δ ≤ δ ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by linarith) (by linarith)
  have h3 : 0 ≤ δ ^ (a / 2) := Real.rpow_nonneg h0 _
  rw [e1]
  linarith

/-- **All sectors.** After `T₀` gates let the error be at most `δ ≤ 1` in the ordinary sectors (`p = 0` or `p' = 0`)
and, in the mixed sectors, on inputs without global pairs. If `(1 − mlGap)^s ≤ δ`, then after `T ≥ T₀ + (k/2) s` gates
the error is at most `36 δ^(1/2^(k/2))` in every sector `p + p' ≤ k`, with every reference. -/
theorem mapErr_all_sectors (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {T₀ s T : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hord : ∀ p p' : ℕ, p = 0 ∨ p' = 0 → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      MapErr (winEv q p p' α (winAvg (reW G) ^ T₀)) (winEv q p p' α winE) δ)
    (hQblk : ∀ r r' : ℕ, (r + 1) + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        M.PosSemidef → (1 - M).PosSemidef →
        |(M * annChanW (r + 1) (r' + 1) α (reW G) T₀ ρ).trace.re - (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ δ)
    (hs : (1 - mlGap Δ (reE G) c) ^ s ≤ δ) (hT : T₀ + midJ k * s ≤ T) :
    WinErr q k (winAvg (reW G) ^ T) winE (36 * δ ^ ((1 / 2 : ℝ) ^ midJ k)) := by
  have hw := isProbW_reW hn hconn
  have hδa : ∀ j : ℕ, δ ≤ 36 * δ ^ ((1 / 2 : ℝ) ^ j) := fun j => by
    have h1 : δ ^ (1 : ℝ) ≤ δ ^ ((1 / 2 : ℝ) ^ j) :=
      Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Real.rpow_one] at h1
    linarith
  -- the inputs without global pairs at later times
  have hQ' : ∀ t r r' : ℕ, (r + 1) + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        M.PosSemidef → (1 - M).PosSemidef →
        |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₀ + t) ρ).trace.re -
          (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ δ := by
    intro t r r' hrk α _ _ ρ hρ hP M hM hM1
    obtain ⟨M', hM', hM1', hd⟩ := win_effect_dual (q := q) (p := r + 1) (p' := r' + 1) (α := α)
      (hw.gateMix.pow_one t) hM hM1
    have h1 := hQblk r r' hrk α ρ hρ hP M' hM' hM1'
    rwa [← hd, ← hd, winEv_winAvg_pow, annChanW_haarCE (r + 1) (r' + 1) α (reW G) hw.2, ← winEv_winAvg_pow,
      ← winEv_winAvg_pow, ← winEv_mul_apply, ← pow_add, add_comm t T₀, winEv_winAvg_pow] at h1
  have key : ∀ j p p' : ℕ, min p p' ≤ j → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      MapErr (winEv q p p' α (winAvg (reW G) ^ (T₀ + j * s))) (winEv q p p' α winE)
        (36 * δ ^ ((1 / 2 : ℝ) ^ j)) := by
    intro j
    induction j with
    | zero =>
      intro p p' hm hp α _ _
      exact (mapErr_winAvg_pow_mono hw (Nat.le_add_right _ _) (hord p p' (by omega) hp α)).mono (hδa 0)
    | succ j ih =>
      intro p p' hm hp α _ _
      rcases p with _ | r
      · exact (mapErr_winAvg_pow_mono hw (Nat.le_add_right _ _) (hord 0 p' (Or.inl rfl) hp α)).mono (hδa _)
      rcases p' with _ | r'
      · exact (mapErr_winAvg_pow_mono hw (Nat.le_add_right _ _) (hord (r + 1) 0 (Or.inr rfl) hp α)).mono (hδa _)
      have h1 := mapErr_sector_step hq hΔ hgap hn hconn hc hp (α := α) (ih r r' (by omega) (by omega) _)
        (hQ' (j * s) r r' hp α) s
      rw [max_eq_left (hδa j), show T₀ + j * s + s = T₀ + (j + 1) * s by ring] at h1
      refine h1.mono (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) zero_le_two)) ?_)
      refine (ml_err_rec hδ0 hδ1 (a := (1 / 2 : ℝ) ^ j) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (le_of_eq ?_)
      rw [pow_succ, mul_one_div]
  intro p p' hp α _ _
  exact mapErr_winAvg_pow_mono hw hT (key (midJ k) p p' (by unfold midJ; omega) hp α)

/-- `mapErr_all_sectors` as a bound on the forward `k`-error of `T` i.i.d. uniformly random edges. -/
theorem aFwdLe_of_blocks (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc : G.IsEdgeConnected c) {T₀ s T : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hord : ∀ p p' : ℕ, p = 0 ∨ p' = 0 → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      MapErr (winEv q p p' α (winAvg (reW G) ^ T₀)) (winEv q p p' α winE) δ)
    (hQblk : ∀ r r' : ℕ, (r + 1) + (r' + 1) ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
        M.PosSemidef → (1 - M).PosSemidef →
        |(M * annChanW (r + 1) (r' + 1) α (reW G) T₀ ρ).trace.re - (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ δ)
    (hs : (1 - mlGap Δ (reE G) c) ^ s ≤ δ) (hT : T₀ + midJ k * s ≤ T) :
    AFwdLe (iidLawW n q (reW G) T) k (36 * δ ^ ((1 / 2 : ℝ) ^ midJ k)) :=
  aFwdLe_of_winErr (isProbW_reW hn hconn) (mapErr_all_sectors hq hΔ hgap hn hconn hc hδ0 hδ1 hord hQblk hs hT)

end StrongKDesign

end
