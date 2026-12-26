import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneGate
import RqcLean.Entropy.JensenShannon.SkewHellinger

/-!
# The pair defect after one random gate, with a parameter of polynomial size

`bellHq_avgGateCEw_le` (`Step7SetProcess/OneGate.lean`) needs `2^(m+1) ≤ 1 + R` with `12/m ≤ δ`, so
`R` is exponential in `1/δ`. With the Hellinger term of `one_add_mul_qjs_skew_le` the condition
becomes `48/(1 + R) ≤ δ`, and the coefficients of the conditions on `β` grow by `12`.

## Main results

* `bellU_mul_whell_bellZ_le`, `qjs_bellOm_le`: the Jensen–Shannon divergence of the optimizer is
  bounded by the pair defect with the factor `4/(1 + R)`, plus the Hellinger term.
* `bellHq_avgGateCEw_le_of_inv`: one random gate.
* `stepBeta_cond_add`: the conditions on `β(a) = B0 (a + N)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section Step

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" =>
  Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ
local notation "𝔽" => latIndepCE (q := q) (r + 1) (r' + 1) α

/-! ## The optimizer -/

/-- The Hellinger distance of `Z` and `F ρ`, times `u`, is at most `tr(K (√ρ − √(F ρ))²)`. -/
theorem bellU_mul_whell_bellZ_le (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellU q A * whell 1 (bellZ α A ρ) (latIndepCE (r + 1) (r' + 1) α A ρ) ≤
      whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_pos hq A
  have hX : (𝔽 A ρ).PosSemidef := (hF.posDef hρ).posSemidef
  have hXF : 𝔽 A (𝔽 A ρ) = 𝔽 A ρ := hF.idem ρ
  have hZ : (bellZ α A ρ).PosSemidef := (posDef_bellZ hq A hρ).posSemidef
  have hsX : (msqrt (𝔽 A ρ)).PosSemidef := msqrt_posSemidef hX
  have hsXF : 𝔽 A (msqrt (𝔽 A ρ)) = msqrt (𝔽 A ρ) := hF.cfc_mem_fixed hXF Real.sqrt
  have hZ1 := whell_eq (W := (1 : LatM)) hZ hX (Commute.one_left _)
  simp only [Matrix.one_mul] at hZ1
  have hEF : 𝔽 A (bellPsi α A (msqrt ρ)) = bellPsi α A (msqrt ρ) := latIndepCE_bellPsi A _
  -- the operator Jensen inequality for the square root
  have hJ := posSemidef_msqrt_map_sub (bellPsi α A) (fun _ hY => posSemidef_bellPsi hq A hY)
    hρ.posSemidef (bellPsi_mul_fixed hq hEF _) (bellPsi_fixed_mul hq hEF _)
    ((bellPsi_fixed_mul hq hEF _).trans (by rw [bellPsi_of_fixed hq hEF]))
  have hJ' := Rqc.re_trace_mul_nonneg hJ hsX
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, ← bellZ_eq_bellPsi A ρ] at hJ'
  have eE : bellU q A * (bellPsi α A (msqrt ρ) * msqrt (𝔽 A ρ)).trace.re =
      (bellK α A * msqrt ρ * msqrt (𝔽 A ρ)).trace.re := by
    have h := hF.trace_mul ((msqrt (bellK α A) : LatM) * msqrt ρ * msqrt (bellK α A))
      (msqrt (𝔽 A ρ))
    rw [hsXF] at h
    have hc : Commute (msqrt (bellK α A) : LatM) (msqrt (𝔽 A ρ)) := commute_msqrt_bellK hq hsXF
    have h2 : ((msqrt (bellK α A) : LatM) * msqrt ρ * msqrt (bellK α A) *
        msqrt (𝔽 A ρ)).trace = (bellK α A * msqrt ρ * msqrt (𝔽 A ρ)).trace := by
      rw [Matrix.mul_assoc _ (msqrt (bellK α A)), hc.eq, ← Matrix.mul_assoc,
        trace_mul_comm (msqrt (bellK α A) * msqrt ρ * msqrt (𝔽 A ρ)) (msqrt (bellK α A)),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, msqrt_bellK_mul_self hq A]
    rw [bellPsi_apply, Matrix.smul_mul, trace_smul, h, h2, Complex.smul_re, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  have eZ : bellU q A * (bellZ α A ρ).trace.re = (bellK α A * ρ).trace.re := by
    rw [bellZ_eq_bellPsi, re_trace_bellK_mul hq]
  have eX : bellU q A * (𝔽 A ρ).trace.re = (bellK α A * 𝔽 A ρ).trace.re := by
    rw [trace_bellK_mul_fixed hq hXF, Complex.re_ofReal_mul]
  have hK := whell_eq (W := bellK α A) hρ.posSemidef hX (commute_bellK_of_latIndepCE α hq hsXF)
  rw [hK, hZ1, ← eZ, ← eX, ← eE]
  nlinarith [mul_nonneg hu.le hJ']

/-- The Jensen–Shannon divergence of `F ρ` and the optimizer `ω`. -/
theorem qjs_bellOm_le (hq : 1 ≤ q) {R : ℝ} (hR : 1 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) :
    (1 + R) * bellU q A * qjs (latIndepCE (r + 1) (r' + 1) α A ρ) (bellOm α R A ρ) ≤
      4 / (1 + R) * bellH α R A ρ + whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_nonneg (q := q) A
  have h : (1 + R) * qjs (𝔽 A ρ) (bellOm α R A ρ) ≤
      whell 1 (bellZ α A ρ) (𝔽 A ρ) + 4 / (1 + R) * drelU (bellZ α A ρ) (bellOm α R A ρ) :=
    Rqc.one_add_mul_qjs_skew_le (hF.posDef hρ) (posDef_bellZ hq A hρ) hR
  have h1 := mul_le_mul_of_nonneg_left h hu
  have h2 := bellU_mul_whell_bellZ_le hq A hρ
  have h20 := bellU_mul_drelU_le_bellH hq hR0 A hρ
  have hD := drelU_nonneg (hF.posDef hρ) (posDef_bellOm hq hR0 A hρ)
  have hRD : 0 ≤ bellU q A * (R * drelU (𝔽 A ρ) (bellOm α R A ρ)) :=
    mul_nonneg hu (mul_nonneg hR0 hD)
  have h3 : bellU q A * drelU (bellZ α A ρ) (bellOm α R A ρ) ≤ bellH α R A ρ := by
    rw [mul_add (bellU q A)] at h20
    linarith only [h20, hRD]
  have hc : 0 ≤ 4 / (1 + R) := div_nonneg (by norm_num) (by linarith only [hR])
  have h4 := mul_le_mul_of_nonneg_left h3 hc
  calc (1 + R) * bellU q A * qjs (𝔽 A ρ) (bellOm α R A ρ)
      = bellU q A * ((1 + R) * qjs (𝔽 A ρ) (bellOm α R A ρ)) := by ring
    _ ≤ bellU q A * (whell 1 (bellZ α A ρ) (𝔽 A ρ) +
        4 / (1 + R) * drelU (bellZ α A ρ) (bellOm α R A ρ)) := h1
    _ = 4 / (1 + R) * (bellU q A * drelU (bellZ α A ρ) (bellOm α R A ρ)) +
        bellU q A * whell 1 (bellZ α A ρ) (𝔽 A ρ) := by ring
    _ ≤ 4 / (1 + R) * bellH α R A ρ + whell (bellK α A) ρ (𝔽 A ρ) := add_le_add h4 h2

/-! ## One gate that crosses the boundary -/

/-- **The per-set bound**: for `B ⊆ L` and `ω = ω_B(ρ)`,
`(1 + R) u_B D̃(ω‖F_L ρ) ≤ (48/(1 + R)) h_B + (2Λ + 12) g_B + (1 + R) u_B (6 + 2Λ) D(ρ‖F_L ρ)`. -/
private theorem gateStep_drelU_bellOm_le (hq : 1 ≤ q) {R : ℝ} (hR : 1 ≤ R)
    {B L : Finset (Fin n)} (hBL : B ⊆ L) {ρ : LatM} (hρ : ρ.PosDef) :
    (1 + R) * bellU q B * drelU (bellOm α R B ρ) (𝔽 L ρ) ≤
      48 / (1 + R) * bellH α R B ρ + 2 * (crossLam q r r' L + 6) * bellG α B ρ +
        (1 + R) * bellU q B * (6 + 2 * crossLam q r r' L) * Drel ρ (𝔽 L ρ) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hXB : (𝔽 B ρ).PosDef := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B).posDef hρ
  have hXL : (𝔽 L ρ).PosDef := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L).posDef hρ
  have hω : (bellOm α R B ρ).PosDef := posDef_bellOm hq hR0 B hρ
  have hR1 : (0 : ℝ) ≤ 1 + R := by linarith only [hR]
  have hP : 0 ≤ (1 + R) * bellU q B := mul_nonneg hR1 (bellU_pos hq B).le
  have hcB1 := one_le_crossIdx hq r r' B
  have hcBL := crossIdx_mono hq r r' hBL
  have hcL1 : 1 ≤ crossIdx q r r' L := le_trans hcB1 hcBL
  have hΛ : 0 ≤ crossLam q r r' L := crossLam_nonneg hq r r' L
  -- domination `ω ⪯ c_L² F_L ρ`
  have hdomB : (crossIdx q r r' B • 𝔽 B ρ - bellOm α R B ρ).PosSemidef :=
    posSemidef_smul_sub_bellOm hq hR0 B hρ.posSemidef
  have hdomL : (crossIdx q r r' L • 𝔽 L (𝔽 B ρ) - 𝔽 B ρ).PosSemidef :=
    posSemidef_smul_latIndepCE_sub' L hXB.posSemidef
  rw [latIndepCE_comp_of_subset (r + 1) (r' + 1) α hq hBL ρ] at hdomL
  have hdom : ((crossIdx q r r' L ^ 2) • 𝔽 L ρ - bellOm α R B ρ).PosSemidef := by
    have e : (crossIdx q r r' L ^ 2) • 𝔽 L ρ - bellOm α R B ρ =
        (crossIdx q r r' L * (crossIdx q r r' L - crossIdx q r r' B)) • 𝔽 L ρ +
          crossIdx q r r' B • (crossIdx q r r' L • 𝔽 L ρ - 𝔽 B ρ) +
          (crossIdx q r r' B • 𝔽 B ρ - bellOm α R B ρ) := by
      module
    have h0 : 0 ≤ crossIdx q r r' L * (crossIdx q r r' L - crossIdx q r r' B) :=
      mul_nonneg (by linarith only [hcL1]) (by linarith only [hcBL])
    have h1 : 0 ≤ crossIdx q r r' B := by linarith only [hcB1]
    rw [e]
    exact ((hXL.posSemidef.smul h0).add (hdomL.smul h1)).add hdomB
  have hC1 : 1 ≤ crossIdx q r r' L ^ 2 := one_le_pow₀ hcL1
  have hL4 := drelU_le_six_qjs_add_log_mul_hell_of_one_le hω hXL hC1 hdom
  rw [log_crossIdx_sq] at hL4
  -- triangle inequalities through `F_B ρ`
  have hJ := qjs_le_two_mul_add hω hXB hXL
  have hH := whell_triangle PosSemidef.one (bellOm α R B ρ) (𝔽 B ρ) (𝔽 L ρ)
    (one_pos : (0 : ℝ) < 1)
  -- data processing
  have hE : drelU (𝔽 B ρ) (𝔽 L ρ) ≤ Drel ρ (𝔽 L ρ) := drelU_latIndepCE_le hq hBL hρ
  have hJ2 : 2 * qjs (𝔽 B ρ) (𝔽 L ρ) ≤ drelU (𝔽 B ρ) (𝔽 L ρ) := by
    have h := two_mul_qjs_le_drelU_add_of_posDef hXB hXL hXL
    rw [drelU_self_eq_zero, add_zero] at h
    exact h
  have hH2 : whell 1 (𝔽 B ρ) (𝔽 L ρ) ≤ drelU (𝔽 B ρ) (𝔽 L ρ) := whell_one_le_drelU hXB hXL
  -- the bounds of the optimizer
  have hL5 : (1 + R) * bellU q B * qjs (bellOm α R B ρ) (𝔽 B ρ) ≤
      4 / (1 + R) * bellH α R B ρ + bellG α B ρ := by
    rw [qjs_comm]
    exact qjs_bellOm_le hq hR B hρ
  have h21 : (1 + R) * bellU q B * whell 1 (bellOm α R B ρ) (𝔽 B ρ) ≤ bellG α B ρ :=
    whell_bellOm_le hq hR0 B hρ
  -- products
  have p1 := mul_le_mul_of_nonneg_left hL4 hP
  have p2 := mul_le_mul_of_nonneg_left hJ hP
  have p3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hΛ) hP
  have p4 := mul_le_mul_of_nonneg_left hJ2 hP
  have p5 := mul_le_mul_of_nonneg_left hE hP
  have p6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH2 hΛ) hP
  have p7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hΛ) hP
  have p8 := mul_le_mul_of_nonneg_left h21 hΛ
  have e9 : 48 / (1 + R) * bellH α R B ρ = 12 * (4 / (1 + R) * bellH α R B ρ) := by ring
  rw [e9]
  linarith only [p1, p2, p3, p4, p5, p6, p7, p8, hL5]

/-- The crossing estimate for `h`, for `e = (x, y)` with `x ∈ A`, `y ∉ A`. -/
private theorem gateStep_bellH_cross_le (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) (e : Edge n)
    {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + 48 / (1 + R)) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellH α R (A.erase e.1.1) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellH α R (insert e.1.2 A) ρ) +
      2 * (crossLam q r r' (insert e.1.2 A) + 6) *
        (((q : ℝ) ^ 2 + 1)⁻¹ * bellG α (A.erase e.1.1) ρ +
          (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellG α (insert e.1.2 A) ρ) +
      (1 + R) * (6 + 2 * crossLam q r r' (insert e.1.2 A)) * bellU q A *
        Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hFP := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (insert e.1.2 A)
  have hsubM : A.erase e.1.1 ⊆ insert e.1.2 A :=
    (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  have hsubP : insert e.1.2 A ⊆ insert e.1.2 A := Finset.Subset.refl _
  have hadmP : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α (insert e.1.2 A) := ⟨hFP.posDef hρ, hFP.idem ρ⟩
  have hadmM : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α (A.erase e.1.1) := bellAdm_mono hq1 hsubM hadmP
  have hT := bellH_gateCE_cross_le hq hR0 e hx hy hρ hadmP
  have hVM : bellV α R (A.erase e.1.1) ρ (𝔽 (insert e.1.2 A) ρ) = bellH α R (A.erase e.1.1) ρ +
      (1 + R) * bellU q (A.erase e.1.1) *
        drelU (bellOm α R (A.erase e.1.1) ρ) (𝔽 (insert e.1.2 A) ρ) := by
    rw [bellV_eq_add_drelU hq1 hR0 (A.erase e.1.1) ρ hadmM,
      bellH_eq_bellV_bellOm hq1 hR0 (A.erase e.1.1) hρ]
  have hVP : bellV α R (insert e.1.2 A) ρ (𝔽 (insert e.1.2 A) ρ) = bellH α R (insert e.1.2 A) ρ +
      (1 + R) * bellU q (insert e.1.2 A) *
        drelU (bellOm α R (insert e.1.2 A) ρ) (𝔽 (insert e.1.2 A) ρ) := by
    rw [bellV_eq_add_drelU hq1 hR0 (insert e.1.2 A) ρ hadmP,
      bellH_eq_bellV_bellOm hq1 hR0 (insert e.1.2 A) hρ]
  have hBM := gateStep_drelU_bellOm_le hq1 hR hsubM hρ
  have hBP := gateStep_drelU_bellOm_le hq1 hR hsubP hρ
  have hU := bellU_cross_real hq1 hx hy
  have hcM : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hcP : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  exact cross_arith_h hcM hcP hT hVM hVP hBM hBP hU

/-- The crossing estimate for `h + β g`, for `e = (x, y)` with `x ∈ A`, `y ∉ A`. -/
private theorem gateStep_bellHG_cross_le (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) (e : Edge n)
    {A : Finset (Fin n)} (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ : LatM} (hρ : ρ.PosDef)
    {t : ℝ} (ht : 0 < t) {β βM βP δ : ℝ} (hβ : 0 ≤ β) (hδ : 48 / (1 + R) ≤ δ)
    (hβM : 2 * (crossLam q r r' (insert e.1.2 A) + 6) + (1 + t) ^ 2 * β ≤ (1 + δ) * βM)
    (hβP : 2 * (crossLam q r r' (insert e.1.2 A) + 6) + (1 + t) ^ 2 * β ≤ (1 + δ) * βP) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) + β * bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + δ) * (((q : ℝ) ^ 2 + 1)⁻¹ *
          (bellH α R (A.erase e.1.1) ρ + βM * bellG α (A.erase e.1.1) ρ) +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) *
          (bellH α R (insert e.1.2 A) ρ + βP * bellG α (insert e.1.2 A) ρ)) +
      ((1 + R) * (6 + 2 * crossLam q r r' (insert e.1.2 A)) + β * (1 + 1 / t) * (2 + t)) *
        bellU q A * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hH := gateStep_bellH_cross_le hq hR e hx hy hρ
  have hG := bellG_gateCE_cross_estimate hq e hx hy hρ ht
  have hcM : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hcP : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  exact cross_arith_comb hH hG hβ hδ hβM hβP hcM hcP (bellH_nonneg hq1 hR0 (A.erase e.1.1) hρ)
    (bellH_nonneg hq1 hR0 (insert e.1.2 A) hρ) (bellG_nonneg hq1 (A.erase e.1.1) ρ)
    (bellG_nonneg hq1 (insert e.1.2 A) ρ)

/-- `gateStep_bellHG_cross_le` for the other orientation, `e.1.2 ∈ A` and `e.1.1 ∉ A`. -/
private theorem gateStep_bellHG_cross_le' (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) (e : Edge n)
    {A : Finset (Fin n)} (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ : LatM} (hρ : ρ.PosDef)
    {t : ℝ} (ht : 0 < t) {β βM βP δ : ℝ} (hβ : 0 ≤ β) (hδ : 48 / (1 + R) ≤ δ)
    (hβM : 2 * (crossLam q r r' (insert e.1.1 A) + 6) + (1 + t) ^ 2 * β ≤ (1 + δ) * βM)
    (hβP : 2 * (crossLam q r r' (insert e.1.1 A) + 6) + (1 + t) ^ 2 * β ≤ (1 + δ) * βP) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) + β * bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + δ) * (((q : ℝ) ^ 2 + 1)⁻¹ *
          (bellH α R (A.erase e.1.2) ρ + βM * bellG α (A.erase e.1.2) ρ) +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) *
          (bellH α R (insert e.1.1 A) ρ + βP * bellG α (insert e.1.1 A) ρ)) +
      ((1 + R) * (6 + 2 * crossLam q r r' (insert e.1.1 A)) + β * (1 + 1 / t) * (2 + t)) *
        bellU q A * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.1 A) ρ) := by
  rw [← gateCE_revEdge]
  exact gateStep_bellHG_cross_le hq hR (revEdge e) hy hx hρ ht hβ hδ hβM hβP

/-! ## One random gate -/

/-- The bound for a gate on any edge, as in `bellHG_gateCE_le_edge`. -/
private theorem gateStep_bellHG_le_edge (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 < t)
    {δ : ℝ} (hδ : 48 / (1 + R) ≤ δ) {β : ℕ → ℝ} {A : Finset (Fin n)} (hβ : 0 ≤ β A.card)
    (hβM : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1))
    (hβP : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ρ : LatM} (hρ : ρ.PosDef) (e : Edge n) :
    reW G e * bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      1 / (2 * (reE G : ℝ)) * ((if G.Adj e.1.1 e.1.2 then bellHG α R (β A.card) A ρ else 0) +
        (if e.1.1 ∈ A ∧ e.1.2 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          crossB α R δ t β A ρ e.1 - bellHG α R (β A.card) A ρ else 0) +
        (if e.1.2 ∈ A ∧ e.1.1 ∉ A ∧ G.Adj e.1.1 e.1.2 then
          crossB α R δ t β A ρ (e.1.2, e.1.1) - bellHG α R (β A.card) A ρ else 0)) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hw : (0 : ℝ) ≤ 1 / (2 * (reE G : ℝ)) := by positivity
  by_cases hadj : G.Adj e.1.1 e.1.2
  swap
  · have h0 : reW G e = 0 := by simp only [reW, ite_eq_right hadj]
    rw [h0, zero_mul, ite_eq_right hadj, ite_eq_right (fun h => hadj h.2.2),
      ite_eq_right (fun h => hadj h.2.2)]
    simp
  have h0 : reW G e = 1 / (2 * (reE G : ℝ)) := by simp only [reW, ite_eq_left hadj]
  rw [h0, ite_eq_left hadj]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hnc : ((e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) →
      bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellHG α R (β A.card) A ρ :=
    fun h => by
      unfold bellHG
      have h1 := bellH_gateCE_le hq hR0 e h hρ
      have h3 := mul_le_mul_of_nonneg_left (bellG_gateCE_le hq e h hρ) hβ
      linarith only [h1, h3]
  by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A
  · rw [ite_eq_right (fun h => h.2.1 h2), ite_eq_right (fun h => h.2.1 h1)]
    have := hnc (Or.inl ⟨h1, h2⟩)
    linarith only [this]
  · rw [ite_eq_left ⟨h1, h2, hadj⟩, ite_eq_right (fun h => h2 h.1)]
    have hM : 2 * (crossLam q r r' (insert e.1.2 A) + 6) + (1 + t) ^ 2 * β A.card ≤
        (1 + δ) * β (A.card - 1) := by
      rw [crossLam_insert h2]
      linarith only [hβM]
    have hP : 2 * (crossLam q r r' (insert e.1.2 A) + 6) + (1 + t) ^ 2 * β A.card ≤
        (1 + δ) * β (A.card + 1) := by
      rw [crossLam_insert h2]
      linarith only [hβP]
    have hc := gateStep_bellHG_cross_le hq hR e h1 h2 hρ ht hβ hδ hM hP
    rw [crossLam_insert h2] at hc
    have h3 : bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        crossB α R δ t β A ρ e.1 := hc
    linarith only [h3]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_left ⟨h2, h1, hadj⟩]
    have hM : 2 * (crossLam q r r' (insert e.1.1 A) + 6) + (1 + t) ^ 2 * β A.card ≤
        (1 + δ) * β (A.card - 1) := by
      rw [crossLam_insert h1]
      linarith only [hβM]
    have hP : 2 * (crossLam q r r' (insert e.1.1 A) + 6) + (1 + t) ^ 2 * β A.card ≤
        (1 + δ) * β (A.card + 1) := by
      rw [crossLam_insert h1]
      linarith only [hβP]
    have hc := gateStep_bellHG_cross_le' hq hR e h2 h1 hρ ht hβ hδ hM hP
    rw [crossLam_insert h1] at hc
    have h3 : bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) ≤
        crossB α R δ t β A ρ (e.1.2, e.1.1) := hc
    linarith only [h3]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]
    have := hnc (Or.inr ⟨h1, h2⟩)
    linarith only [this]

/-- **The scaled pair defect after one random gate**, for `48/(1 + R) ≤ δ`. -/
theorem bellHq_avgGateCEw_le_of_inv (hq : 2 ≤ q) {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 < t) {δ : ℝ}
    (hδ : 48 / (1 + R) ≤ δ) {β : ℕ → ℝ} {A : Finset (Fin n)} (hβ : 0 ≤ β A.card)
    (hβM : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card - 1))
    (hβP : 2 * stepLog q r r' A.card + 12 + (1 + t) ^ 2 * β A.card ≤ (1 + δ) * β (A.card + 1))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 0 < reE G) {ρ : LatM} (hρ : ρ.PosDef) :
    bellHq α R β A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHq α R β A ρ
        + stepLam q δ / (2 * (reE G : ℝ)) *
          ∑ p ∈ SetChain.bd G A, (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ)
        + stepKappa q r r' R t β A.card / (reE G : ℝ) *
          ∑ p ∈ SetChain.bd G A, Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hEpos : (0 : ℝ) < reE G := by exact_mod_cast hE
  have h1 : bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      ∑ e, reW G e * bellHG α R (β A.card) A (gateCE (r + 1) (r' + 1) α e ρ) := by
    rw [avgGateCEw_eq_sum_smul]
    exact bellHG_sum_smul_le hq1 hR0 A hβ Finset.univ (reW G) _ (fun e _ => reW_nonneg G e)
      (sum_reW hE)
      (fun e _ => (isCondExp_gateCE (r + 1) (r' + 1) α e).posDef hρ)
  have h2 := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (Edge n))) =>
    gateStep_bellHG_le_edge hq hR ht hδ hβ hβM hβP G hρ e
  rw [sum_edge_bound, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have e1 : 1 / (2 * (reE G : ℝ)) * (2 * (reE G : ℝ) * bellHG α R (β A.card) A ρ +
      2 * (∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p -
        ((SetChain.bd G A).card : ℝ) * bellHG α R (β A.card) A ρ)) =
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p := by
    field_simp
    ring
  have h3 : bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) ≤
      (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p := by
    linarith only [h1, h2, e1]
  have hsum : ∑ p ∈ SetChain.bd G A, (q : ℝ) ^ A.card * crossB α R δ t β A ρ p =
      ∑ p ∈ SetChain.bd G A, (stepLam q δ / 2 *
          (bellHq α R β (A.erase p.1) ρ + bellHq α R β (insert p.2 A) ρ) +
        stepKappa q r r' R t β A.card * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert p.2 A) ρ)) :=
    Finset.sum_congr rfl fun p hp => by
      have hp' := SetChain.mem_bd.1 hp
      exact crossB_scale hq1 hp'.1 hp'.2.1
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ A.card := by positivity
  calc bellHq α R β A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ)
      = (q : ℝ) ^ A.card * bellHG α R (β A.card) A (avgGateCEw (r + 1) (r' + 1) α (reW G) ρ) := rfl
    _ ≤ (q : ℝ) ^ A.card *
        ((1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHG α R (β A.card) A ρ +
        1 / (reE G : ℝ) * ∑ p ∈ SetChain.bd G A, crossB α R δ t β A ρ p) :=
        mul_le_mul_of_nonneg_left h3 hQ
    _ = (1 - ((SetChain.bd G A).card : ℝ) / (reE G : ℝ)) * bellHq α R β A ρ +
        1 / (reE G : ℝ) *
          ∑ p ∈ SetChain.bd G A, (q : ℝ) ^ A.card * crossB α R δ t β A ρ p := by
        rw [← Finset.mul_sum, bellHq]
        ring
    _ = _ := by
        rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

end Step

/-- **The conditions on the coefficients** `β(a) = B0 (a + N)`, with the additional `12`. The
hypotheses are those of `stepBeta_cond`. -/
theorem stepBeta_cond_add {q r r' : ℕ} (hq : 2 ≤ q) {δ t B0 N : ℝ} (hδ : 0 < δ) (hN1 : 1 ≤ N)
    (hN : 4 * (1 + δ) ≤ δ * N) (ht : (1 + t) ^ 2 ≤ 1 + δ / 4)
    (hB0 : 16 * bellK0 r r' * Real.log q ≤ δ * B0) {a : ℕ} (ha : 1 ≤ a) :
    2 * stepLog q r r' a + 12 + (1 + t) ^ 2 * stepBeta B0 N a ≤ (1 + δ) * stepBeta B0 N (a - 1) ∧
      2 * stepLog q r r' a + 12 + (1 + t) ^ 2 * stepBeta B0 N a ≤
        (1 + δ) * stepBeta B0 N (a + 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 / 2 ≤ Real.log q := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2
    linarith only [h1, h2]
  have hK : 2 ≤ bellK0 r r' := by
    have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h2 : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
    unfold bellK0
    linarith only [h1, h2]
  have hKL : 1 ≤ bellK0 r r' * Real.log q := by
    have h1 := mul_le_mul hK hL (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [hK])
    linarith only [h1]
  have hN4 : 4 ≤ N := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_left (not_le.1 h) hδ
    linarith only [h1, hN]
  have hB0pos := stepB0_nonneg hq hδ hB0
  have hx : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hxN : 0 ≤ (a : ℝ) + N := by linarith only [hx, hN1]
  have hβ0 : 0 ≤ B0 * ((a : ℝ) + N) := mul_nonneg hB0pos hxN
  rw [stepLog_eq]
  unfold stepBeta
  rw [hcast]
  push_cast
  have hA : 16 * bellK0 r r' * Real.log q * (((a : ℝ) + N) / 2) ≤
      δ * B0 * (((a : ℝ) + N) / 2) :=
    mul_le_mul_of_nonneg_right hB0 (by linarith only [hxN])
  -- the constant `12` is paid by `N - 1 ≥ 3`
  have hB : bellK0 r r' * Real.log q * ((a : ℝ) + 1) + 3 / 2 ≤
      bellK0 r r' * Real.log q * ((a : ℝ) + N) := by
    have h1 : bellK0 r r' * Real.log q * 3 ≤ bellK0 r r' * Real.log q * (N - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hN4]) (by linarith only [hKL])
    linarith only [h1, hKL]
  have hC : (1 + t) ^ 2 * (B0 * ((a : ℝ) + N)) ≤ (1 + δ / 4) * (B0 * ((a : ℝ) + N)) :=
    mul_le_mul_of_nonneg_right ht hβ0
  have hδx : 0 ≤ δ * (a : ℝ) := mul_nonneg hδ.le (by linarith only [hx])
  have hD0 : δ / 2 * ((a : ℝ) + N) ≤
      (1 + δ) * ((a : ℝ) - 1 + N) - (1 + δ / 4) * ((a : ℝ) + N) := by
    linarith only [hN, hδx, hδ]
  have hD : B0 * (δ / 2 * ((a : ℝ) + N)) ≤
      B0 * ((1 + δ) * ((a : ℝ) - 1 + N) - (1 + δ / 4) * ((a : ℝ) + N)) :=
    mul_le_mul_of_nonneg_left hD0 hB0pos
  have h1 : 2 * (4 * bellK0 r r' * ((a : ℝ) + 1) * Real.log q) + 12 +
      (1 + t) ^ 2 * (B0 * ((a : ℝ) + N)) ≤ (1 + δ) * (B0 * ((a : ℝ) - 1 + N)) := by
    linarith only [hA, hB, hC, hD]
  refine ⟨h1, ?_⟩
  have hE : (1 + δ) * (B0 * ((a : ℝ) - 1 + N)) ≤ (1 + δ) * (B0 * ((a : ℝ) + 1 + N)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hB0pos) (by linarith only [hδ])
  exact h1.trans hE

end StrongKDesign

end
