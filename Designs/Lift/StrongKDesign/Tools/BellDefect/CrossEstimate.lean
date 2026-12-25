import StrongKDesign.Tools.BellDefect.HellDefect
import StrongKDesign.Tools.BellDefect.Optimizer
import RqcLean.Entropy.JensenShannon.Hellinger
import RqcLean.Entropy.JensenShannon.Corner

/-!
# The uniform crossing estimate (Lemma 6 of the sweep note)

Sector `(r + 1, r' + 1)`, `F_B = latIndepCE B`, an edge `e = (x, y)` with `x ∈ A`, `y ∉ A`,
`AM = A ∖ {x}`, `AP = A ∪ {y}`, `cM = (q² + 1)⁻¹`, `cP = q²/(q² + 1)`, `ρ ≻ 0`, `XP = F_{AP} ρ`,
`d = D(ρ‖XP)` and `Λ = 2 log c` with the index constant `c = (q^{|AP|})^{2((r+1)+(r'+1))}` (`crossLam`).
`h_B = bellH α R B`, `g_B = bellG α B`, `u_B = bellU q B`.

## Main results

* **`bellH_gateCE_cross_estimate`** (h): for `1 ≤ m` and `2^{m+1} ≤ 1 + R`,
  `h_A(E_e ρ) ≤ (1 + 12/m) (cM hM + cP hP) + 2Λ (cM gM + cP gP) + (1 + R)(6 + 2Λ) u_A d`;
* **`bellG_gateCE_cross_estimate`** (g): for `t > 0`,
  `g_A(E_e ρ) ≤ (1 + t)² (cM gM + cP gP) + (1 + 1/t)(2 + t) u_A d`;
* **`bellHG_gateCE_cross_estimate`** (combined): for `β ≥ 0`, `12/m ≤ δ` and
  `(1 + δ) β_± ≥ 2Λ + (1 + t)² β`,
  `h_A(E_e ρ) + β g_A(E_e ρ) ≤ (1 + δ) Σ_± c_± (h_± + β_± g_±) + ((1 + R)(6 + 2Λ) + β (1 + 1/t)(2 + t)) u_A d`;
* the same three for the other orientation of the edge (`e.1.2 ∈ A`, `e.1.1 ∉ A`):
  `bellH_gateCE_cross_estimate'`, `bellG_gateCE_cross_estimate'`, `bellHG_gateCE_cross_estimate'`.

The proof of (h) uses the competitor `τ = XP` in the transfer `bellH_gateCE_cross_le`, the identity (19)
(`bellV_eq_add_drelU`), domination `ω_± ⪯ c² XP`, the bound `D̃ ≤ 6 JS + log(c²) H²`
(`drelU_le_six_qjs_add_log_mul_hell_of_one_le`), the squared triangle inequalities for `JS` and `H²` through
`X_± = F_± ρ`, data processing (`drelU_latIndepCE_le`) and the optimizer bounds (L5) and (21).
The proof of (g) uses the squared triangle inequality `whell_triangle` and the transfer
`whell_bellK_gateCE_cross_le`. On the way: `crossLam`, `bellU_cross_real`, `whell_swap`, the per-set bounds
`drelU_bellOm_cross_le`, `whell_bellK_cross_le`, and the pure arithmetic lemmas `cross_arith_h`,
`cross_arith_g`, `cross_arith_comb`.
-/

noncomputable section

open Matrix
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## Constants and arithmetic -/

section Arith

variable {n : ℕ}

/-- The index constant `c_B = (q^{|B|})^{2((r+1)+(r'+1))}` of `F_B` in the sector `(r + 1, r' + 1)`. -/
def crossIdx (q r r' : ℕ) (B : Finset (Fin n)) : ℝ :=
  ((q : ℝ) ^ B.card) ^ (2 * ((r + 1) + (r' + 1)))

/-- `Λ_B = 2 log c_B = log c_B²`, the logarithmic constant of the crossing estimate. -/
def crossLam (q r r' : ℕ) (B : Finset (Fin n)) : ℝ :=
  2 * Real.log (crossIdx q r r' B)

theorem crossLam_eq (q r r' : ℕ) (B : Finset (Fin n)) :
    crossLam q r r' B = 2 * Real.log (((q : ℝ) ^ B.card) ^ (2 * ((r + 1) + (r' + 1)))) := rfl

theorem one_le_crossIdx {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) (B : Finset (Fin n)) : 1 ≤ crossIdx q r r' B := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold crossIdx
  exact one_le_pow₀ (one_le_pow₀ hq1)

theorem crossIdx_mono {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) {B L : Finset (Fin n)} (h : B ⊆ L) :
    crossIdx q r r' B ≤ crossIdx q r r' L := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : B.card ≤ L.card := Finset.card_le_card h
  have h1 : (q : ℝ) ^ B.card ≤ (q : ℝ) ^ L.card := pow_le_pow_right₀ hq1 hc
  have h0 : (0 : ℝ) ≤ (q : ℝ) ^ B.card := by positivity
  unfold crossIdx
  exact pow_le_pow_left₀ h0 h1 _

theorem crossLam_nonneg {q : ℕ} (hq : 1 ≤ q) (r r' : ℕ) (B : Finset (Fin n)) : 0 ≤ crossLam q r r' B := by
  have h := Real.log_nonneg (one_le_crossIdx hq r r' B)
  unfold crossLam
  linarith

theorem log_crossIdx_sq (q r r' : ℕ) (B : Finset (Fin n)) :
    Real.log (crossIdx q r r' B ^ 2) = crossLam q r r' B := by
  have h2 : Real.log (crossIdx q r r' B ^ 2) = 2 * Real.log (crossIdx q r r' B) := by
    rw [Real.log_pow]
    norm_num
  rw [h2]
  rfl

/-- The real form of `bellU_cross`: `cM u_{A∖{x}} + cP u_{A∪{y}} = u_A`. -/
theorem bellU_cross_real {q : ℕ} (hq : 1 ≤ q) {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) :
    ((q : ℝ) ^ 2 + 1)⁻¹ * bellU q (A.erase x) + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellU q (insert y A) =
      bellU q A := by
  have h := bellU_cross hq hx hy
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- Arithmetic of (h). -/
theorem cross_arith_h {H V₁ V₂ h₁ h₂ X₁ X₂ g₁ g₂ a Λ K M u₁ u₂ u d c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hT : H ≤ c₁ * V₁ + c₂ * V₂) (hV₁ : V₁ = h₁ + X₁) (hV₂ : V₂ = h₂ + X₂)
    (hX₁ : X₁ ≤ a * h₁ + 2 * Λ * g₁ + K * u₁ * M * d) (hX₂ : X₂ ≤ a * h₂ + 2 * Λ * g₂ + K * u₂ * M * d)
    (hU : c₁ * u₁ + c₂ * u₂ = u) :
    H ≤ (1 + a) * (c₁ * h₁ + c₂ * h₂) + 2 * Λ * (c₁ * g₁ + c₂ * g₂) + K * M * u * d := by
  rw [hV₁, hV₂] at hT
  have p1 := mul_le_mul_of_nonneg_left hX₁ hc₁
  have p2 := mul_le_mul_of_nonneg_left hX₂ hc₂
  have e : K * M * u * d = c₁ * (K * u₁ * M * d) + c₂ * (K * u₂ * M * d) := by
    rw [← hU]
    ring
  have e2 : c₁ * (h₁ + X₁) + c₂ * (h₂ + X₂) = c₁ * h₁ + c₂ * h₂ + (c₁ * X₁ + c₂ * X₂) := by ring
  have e3 : c₁ * (a * h₁ + 2 * Λ * g₁ + K * u₁ * M * d) + c₂ * (a * h₂ + 2 * Λ * g₂ + K * u₂ * M * d) =
      a * (c₁ * h₁ + c₂ * h₂) + 2 * Λ * (c₁ * g₁ + c₂ * g₂) +
        (c₁ * (K * u₁ * M * d) + c₂ * (K * u₂ * M * d)) := by ring
  have e4 : (1 + a) * (c₁ * h₁ + c₂ * h₂) = c₁ * h₁ + c₂ * h₂ + a * (c₁ * h₁ + c₂ * h₂) := by ring
  linarith

/-- Arithmetic of (g). -/
theorem cross_arith_g {G Wt Y W₁ W₂ g₁ g₂ t s u₁ u₂ u d c₁ c₂ : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hG : G ≤ (1 + t) * Wt + s * Y) (hY : Y ≤ u * d)
    (hWt : Wt ≤ c₁ * W₁ + c₂ * W₂) (hW₁ : W₁ ≤ (1 + t) * g₁ + s * (u₁ * d))
    (hW₂ : W₂ ≤ (1 + t) * g₂ + s * (u₂ * d)) (hU : c₁ * u₁ + c₂ * u₂ = u) :
    G ≤ (1 + t) ^ 2 * (c₁ * g₁ + c₂ * g₂) + s * (2 + t) * u * d := by
  have c1 := mul_le_mul_of_nonneg_left hW₁ hc₁
  have c2 := mul_le_mul_of_nonneg_left hW₂ hc₂
  have d1 : Wt ≤ c₁ * ((1 + t) * g₁ + s * (u₁ * d)) + c₂ * ((1 + t) * g₂ + s * (u₂ * d)) := by linarith
  have ht1 : 0 ≤ 1 + t := by linarith
  have d2 := mul_le_mul_of_nonneg_left d1 ht1
  have d3 := mul_le_mul_of_nonneg_left hY hs
  have e : (1 + t) * (c₁ * ((1 + t) * g₁ + s * (u₁ * d)) + c₂ * ((1 + t) * g₂ + s * (u₂ * d))) + s * (u * d) =
      (1 + t) ^ 2 * (c₁ * g₁ + c₂ * g₂) + s * (2 + t) * u * d := by
    rw [← hU]
    ring
  have d4 : (1 + t) * Wt + s * Y ≤
      (1 + t) * (c₁ * ((1 + t) * g₁ + s * (u₁ * d)) + c₂ * ((1 + t) * g₂ + s * (u₂ * d))) + s * (u * d) := by
    linarith
  linarith

/-- Arithmetic of the combined estimate. -/
theorem cross_arith_comb {HE GE a δ c₁ c₂ h₁ h₂ g₁ g₂ Λ K1 u d T β β₁ β₂ s w : ℝ}
    (hH : HE ≤ (1 + a) * (c₁ * h₁ + c₂ * h₂) + 2 * Λ * (c₁ * g₁ + c₂ * g₂) + K1 * u * d)
    (hG : GE ≤ T * (c₁ * g₁ + c₂ * g₂) + s * w * u * d)
    (hβ : 0 ≤ β) (ha : a ≤ δ) (hβ₁ : 2 * Λ + T * β ≤ (1 + δ) * β₁) (hβ₂ : 2 * Λ + T * β ≤ (1 + δ) * β₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    HE + β * GE ≤ (1 + δ) * (c₁ * (h₁ + β₁ * g₁) + c₂ * (h₂ + β₂ * g₂)) + (K1 + β * s * w) * u * d := by
  have p0 := mul_le_mul_of_nonneg_left hG hβ
  have p1 := mul_nonneg (sub_nonneg.2 ha) (mul_nonneg hc₁ hh₁)
  have p2 := mul_nonneg (sub_nonneg.2 ha) (mul_nonneg hc₂ hh₂)
  have p3 := mul_le_mul_of_nonneg_left hβ₁ (mul_nonneg hc₁ hg₁)
  have p4 := mul_le_mul_of_nonneg_left hβ₂ (mul_nonneg hc₂ hg₂)
  have e1 : β * (T * (c₁ * g₁ + c₂ * g₂) + s * w * u * d) =
      T * β * (c₁ * g₁) + T * β * (c₂ * g₂) + β * s * w * u * d := by ring
  have e2 : (1 + δ) * (c₁ * (h₁ + β₁ * g₁) + c₂ * (h₂ + β₂ * g₂)) + (K1 + β * s * w) * u * d =
      (1 + δ) * (c₁ * h₁) + (1 + δ) * (c₂ * h₂) + c₁ * g₁ * ((1 + δ) * β₁) + c₂ * g₂ * ((1 + δ) * β₂) +
        K1 * u * d + β * s * w * u * d := by ring
  have e3 : (1 + a) * (c₁ * h₁ + c₂ * h₂) + 2 * Λ * (c₁ * g₁ + c₂ * g₂) =
      (1 + a) * (c₁ * h₁) + (1 + a) * (c₂ * h₂) + c₁ * g₁ * (2 * Λ) + c₂ * g₂ * (2 * Λ) := by ring
  have e4 : c₁ * g₁ * (2 * Λ + T * β) = c₁ * g₁ * (2 * Λ) + T * β * (c₁ * g₁) := by ring
  have e5 : c₂ * g₂ * (2 * Λ + T * β) = c₂ * g₂ * (2 * Λ) + T * β * (c₂ * g₂) := by ring
  have e6 : (δ - a) * (c₁ * h₁) = (1 + δ) * (c₁ * h₁) - (1 + a) * (c₁ * h₁) := by ring
  have e7 : (δ - a) * (c₂ * h₂) = (1 + δ) * (c₂ * h₂) - (1 + a) * (c₂ * h₂) := by ring
  rw [e2]
  linarith

/-- `U_W(x, y) = U_W(y, x)`. -/
theorem whell_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (W x y : Matrix ι ι ℂ) :
    whell W x y = whell W y x := by
  unfold whell
  rw [← neg_sub (msqrt x) (msqrt y), neg_sq]

end Arith

/-! ## The crossing estimate -/

section CrossEstimate

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ
local notation "𝔽" => latIndepCE (q := q) (r + 1) (r' + 1) α

/-- **Data processing**: for `B ⊆ L` and `ρ ≻ 0`, `D̃(F_B ρ‖F_L ρ) ≤ D(ρ‖F_L ρ)`. -/
theorem drelU_latIndepCE_le (hq : 1 ≤ q) {B L : Finset (Fin n)} (hBL : B ⊆ L) {ρ : LatM} (hρ : ρ.PosDef) :
    drelU (𝔽 B ρ) (𝔽 L ρ) ≤ Drel ρ (𝔽 L ρ) := by
  have hFB := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B
  have hFL := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L
  have hfix : 𝔽 B (𝔽 L ρ) = 𝔽 L ρ := latIndepCE_latIndepCE_of_subset (r + 1) (r' + 1) α hq hBL ρ
  have h := hFB.Drel_le hρ (hFL.posDef hρ)
  rw [hfix] at h
  have htr : (𝔽 B ρ).trace.re = (𝔽 L ρ).trace.re := by
    rw [hFB.trace, hFL.trace]
  unfold drelU
  linarith

/-- **The per-set bound of (h)**: for `B ⊆ L`, `1 ≤ m`, `2^{m+1} ≤ 1 + R`, with `ω = ω_B(ρ)`, `Λ = Λ_L`:
`(1 + R) u_B D̃(ω‖F_L ρ) ≤ (12/m) h_B(ρ) + 2Λ g_B(ρ) + (1 + R) u_B (6 + 2Λ) D(ρ‖F_L ρ)`. -/
theorem drelU_bellOm_cross_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {B L : Finset (Fin n)} (hBL : B ⊆ L)
    {ρ : LatM} (hρ : ρ.PosDef) {m : ℕ} (hm1 : 1 ≤ m) (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) :
    (1 + R) * bellU q B * drelU (bellOm α R B ρ) (𝔽 L ρ) ≤
      12 / (m : ℝ) * bellH α R B ρ + 2 * crossLam q r r' L * bellG α B ρ +
        (1 + R) * bellU q B * (6 + 2 * crossLam q r r' L) * Drel ρ (𝔽 L ρ) := by
  have hFB := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B
  have hFL := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L
  have hXB : (𝔽 B ρ).PosDef := hFB.posDef hρ
  have hXL : (𝔽 L ρ).PosDef := hFL.posDef hρ
  have hω : (bellOm α R B ρ).PosDef := posDef_bellOm hq hR B hρ
  have hu : 0 < bellU q B := bellU_pos hq B
  have hR1 : (0 : ℝ) < 1 + R := by linarith
  have hP : 0 ≤ (1 + R) * bellU q B := mul_nonneg hR1.le hu.le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  -- index constants
  have hcB1 := one_le_crossIdx hq r r' B
  have hcBL := crossIdx_mono hq r r' hBL
  have hcL1 : 1 ≤ crossIdx q r r' L := le_trans hcB1 hcBL
  have hΛ : 0 ≤ crossLam q r r' L := crossLam_nonneg hq r r' L
  -- domination `ω ⪯ c_L² F_L ρ`
  have hdomB : (crossIdx q r r' B • 𝔽 B ρ - bellOm α R B ρ).PosSemidef :=
    posSemidef_smul_sub_bellOm hq hR B hρ.posSemidef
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
      mul_nonneg (by linarith) (by linarith)
    have h1 : 0 ≤ crossIdx q r r' B := by linarith
    rw [e]
    exact ((hXL.posSemidef.smul h0).add (hdomL.smul h1)).add hdomB
  have hC1 : 1 ≤ crossIdx q r r' L ^ 2 := one_le_pow₀ hcL1
  -- Lemma 4
  have hL4 := drelU_le_six_qjs_add_log_mul_hell_of_one_le hω hXL hC1 hdom
  rw [log_crossIdx_sq] at hL4
  -- triangle inequalities through `F_B ρ`
  have hJ := qjs_le_two_mul_add hω hXB hXL
  have hH := whell_triangle PosSemidef.one (bellOm α R B ρ) (𝔽 B ρ) (𝔽 L ρ) (one_pos : (0 : ℝ) < 1)
  -- data processing
  have hE : drelU (𝔽 B ρ) (𝔽 L ρ) ≤ Drel ρ (𝔽 L ρ) := drelU_latIndepCE_le hq hBL hρ
  have hJ2 : 2 * qjs (𝔽 B ρ) (𝔽 L ρ) ≤ drelU (𝔽 B ρ) (𝔽 L ρ) := by
    have h := two_mul_qjs_le_drelU_add_of_posDef hXB hXL hXL
    rw [drelU_self_eq_zero, add_zero] at h
    exact h
  have hH2 : whell 1 (𝔽 B ρ) (𝔽 L ρ) ≤ drelU (𝔽 B ρ) (𝔽 L ρ) := whell_one_le_drelU hXB hXL
  -- the optimizer bounds (L5) and (21)
  have hL5 := qjs_bellOm_le_bellH hq hR B hρ hmR
  rw [qjs_comm] at hL5
  have h21 : (1 + R) * bellU q B * whell 1 (bellOm α R B ρ) (𝔽 B ρ) ≤ bellG α B ρ :=
    whell_bellOm_le hq hR B hρ
  -- products
  have p1 := mul_le_mul_of_nonneg_left hL4 hP
  have p2 := mul_le_mul_of_nonneg_left hJ hP
  have p3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hΛ) hP
  have p4 := mul_le_mul_of_nonneg_left hJ2 hP
  have p5 := mul_le_mul_of_nonneg_left hE hP
  have p6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH2 hΛ) hP
  have p7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hΛ) hP
  have p8 := mul_le_mul_of_nonneg_left h21 hΛ
  have hm12 : (0 : ℝ) ≤ 12 / (m : ℝ) := by positivity
  have p9 := mul_le_mul_of_nonneg_left hL5 hm12
  have e9 : 12 / (m : ℝ) * ((1 + R) * bellU q B * m * qjs (bellOm α R B ρ) (𝔽 B ρ)) =
      12 * ((1 + R) * bellU q B * qjs (bellOm α R B ρ) (𝔽 B ρ)) := by
    rw [div_mul_eq_mul_div, div_eq_iff hm0.ne']
    ring
  rw [e9] at p9
  linarith

/-- **The per-set bound of (g)**: for `B ⊆ L` and `t > 0`,
`U_{K_B}(ρ, F_L ρ) ≤ (1 + t) g_B(ρ) + (1 + 1/t) u_B D(ρ‖F_L ρ)`. -/
theorem whell_bellK_cross_le (hq : 1 ≤ q) {B L : Finset (Fin n)} (hBL : B ⊆ L) {ρ : LatM} (hρ : ρ.PosDef)
    {t : ℝ} (ht : 0 < t) :
    whell (bellK α B) ρ (𝔽 L ρ) ≤
      (1 + t) * bellG α B ρ + (1 + 1 / t) * (bellU q B * Drel ρ (𝔽 L ρ)) := by
  have hFB := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B
  have hFL := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α L
  have h1 : whell (bellK α B) ρ (𝔽 L ρ) ≤ (1 + t) * whell (bellK α B) ρ (𝔽 B ρ) +
      (1 + 1 / t) * whell (bellK α B) (𝔽 B ρ) (𝔽 L ρ) :=
    whell_triangle (posSemidef_bellK (r := r) (r' := r') (α := α) hq B) _ _ _ ht
  have hfix : 𝔽 B (𝔽 L ρ) = 𝔽 L ρ := latIndepCE_latIndepCE_of_subset (r + 1) (r' + 1) α hq hBL ρ
  have h2 : whell (bellK α B) (𝔽 B ρ) (𝔽 L ρ) ≤ bellU q B * Drel ρ (𝔽 L ρ) := by
    rw [whell_bellK_of_fixed hq (hFB.idem ρ) hfix]
    exact mul_le_mul_of_nonneg_left
      ((whell_one_le_drelU (hFB.posDef hρ) (hFL.posDef hρ)).trans (drelU_latIndepCE_le hq hBL hρ))
      (bellU_nonneg B)
  have h3 : 0 ≤ 1 + 1 / t := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have h5 : bellG α B ρ = whell (bellK α B) ρ (𝔽 B ρ) := rfl
  rw [h5]
  linarith

/-- **(h) The crossing estimate for `h`**: for `e = (x, y)`, `x ∈ A`, `y ∉ A`, `1 ≤ m`, `2^{m+1} ≤ 1 + R`:
`h_A(E_e ρ) ≤ (1 + 12/m)(cM hM + cP hP) + 2Λ (cM gM + cP gP) + (1 + R)(6 + 2Λ) u_A D(ρ‖F_{AP} ρ)`. -/
theorem bellH_gateCE_cross_estimate (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + 12 / (m : ℝ)) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellH α R (A.erase e.1.1) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellH α R (insert e.1.2 A) ρ) +
      2 * crossLam q r r' (insert e.1.2 A) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellG α (A.erase e.1.1) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellG α (insert e.1.2 A) ρ) +
      (1 + R) * (6 + 2 * crossLam q r r' (insert e.1.2 A)) * bellU q A *
        Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hFP := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (insert e.1.2 A)
  have hsubM : A.erase e.1.1 ⊆ insert e.1.2 A := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  have hsubP : insert e.1.2 A ⊆ insert e.1.2 A := Finset.Subset.refl _
  have hadmP : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α (insert e.1.2 A) := ⟨hFP.posDef hρ, hFP.idem ρ⟩
  have hadmM : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α (A.erase e.1.1) := bellAdm_mono hq1 hsubM hadmP
  have hT := bellH_gateCE_cross_le hq hR e hx hy hρ hadmP
  have hVM : bellV α R (A.erase e.1.1) ρ (𝔽 (insert e.1.2 A) ρ) = bellH α R (A.erase e.1.1) ρ +
      (1 + R) * bellU q (A.erase e.1.1) * drelU (bellOm α R (A.erase e.1.1) ρ) (𝔽 (insert e.1.2 A) ρ) := by
    rw [bellV_eq_add_drelU hq1 hR (A.erase e.1.1) ρ hadmM, bellH_eq_bellV_bellOm hq1 hR (A.erase e.1.1) hρ]
  have hVP : bellV α R (insert e.1.2 A) ρ (𝔽 (insert e.1.2 A) ρ) = bellH α R (insert e.1.2 A) ρ +
      (1 + R) * bellU q (insert e.1.2 A) * drelU (bellOm α R (insert e.1.2 A) ρ) (𝔽 (insert e.1.2 A) ρ) := by
    rw [bellV_eq_add_drelU hq1 hR (insert e.1.2 A) ρ hadmP, bellH_eq_bellV_bellOm hq1 hR (insert e.1.2 A) hρ]
  have hBM := drelU_bellOm_cross_le hq1 hR hsubM hρ hm1 hmR
  have hBP := drelU_bellOm_cross_le hq1 hR hsubP hρ hm1 hmR
  have hU := bellU_cross_real hq1 hx hy
  have hcM : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hcP : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  exact cross_arith_h hcM hcP hT hVM hVP hBM hBP hU

/-- **(g) The crossing estimate for `g`**: for `e = (x, y)`, `x ∈ A`, `y ∉ A`, `t > 0`:
`g_A(E_e ρ) ≤ (1 + t)² (cM gM + cP gP) + (1 + 1/t)(2 + t) u_A D(ρ‖F_{AP} ρ)`. -/
theorem bellG_gateCE_cross_estimate (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {t : ℝ} (ht : 0 < t) :
    bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + t) ^ 2 * (((q : ℝ) ^ 2 + 1)⁻¹ * bellG α (A.erase e.1.1) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellG α (insert e.1.2 A) ρ) +
      (1 + 1 / t) * (2 + t) * bellU q A * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hFP := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (insert e.1.2 A)
  have hEe := isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e
  have hXP : (𝔽 (insert e.1.2 A) ρ).PosDef := hFP.posDef hρ
  have hadmP : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α (insert e.1.2 A) := ⟨hXP, hFP.idem ρ⟩
  have hadmA : 𝔽 (insert e.1.2 A) ρ ∈ bellAdm α A := bellAdm_mono hq1 (Finset.subset_insert _ _) hadmP
  have hEρ : (gateCE (r + 1) (r' + 1) α e ρ).PosDef := posDef_gateCE e hρ
  have hY : (𝔽 A (gateCE (r + 1) (r' + 1) α e ρ)).PosDef := hF.posDef hEρ
  have hK := posSemidef_bellK (r := r) (r' := r') (α := α) hq1 A
  -- triangle through `XP`
  have h1 : bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + t) * whell (bellK α A) (gateCE (r + 1) (r' + 1) α e ρ) (𝔽 (insert e.1.2 A) ρ) +
        (1 + 1 / t) * whell (bellK α A) (𝔽 (insert e.1.2 A) ρ) (𝔽 A (gateCE (r + 1) (r' + 1) α e ρ)) := by
    have h5 : bellG α A (gateCE (r + 1) (r' + 1) α e ρ) =
        whell (bellK α A) (gateCE (r + 1) (r' + 1) α e ρ) (𝔽 A (gateCE (r + 1) (r' + 1) α e ρ)) := rfl
    rw [h5]
    exact whell_triangle hK _ _ _ ht
  -- the last term: both arguments are `F_A`-fixed, and data processing twice
  have h2 : whell (bellK α A) (𝔽 (insert e.1.2 A) ρ) (𝔽 A (gateCE (r + 1) (r' + 1) α e ρ)) ≤
      bellU q A * Drel ρ (𝔽 (insert e.1.2 A) ρ) := by
    rw [whell_bellK_of_fixed hq1 hadmA.2 (hF.idem _), whell_swap]
    refine mul_le_mul_of_nonneg_left ?_ (bellU_nonneg A)
    refine (whell_one_le_drelU hY hXP).trans ?_
    have hEX : gateCE (r + 1) (r' + 1) α e (𝔽 (insert e.1.2 A) ρ) = 𝔽 (insert e.1.2 A) ρ :=
      gateCE_of_mem_bellAdm e (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hadmP
    have d1 := hF.Drel_le hEρ hXP
    rw [hadmA.2] at d1
    have d2 := hEe.Drel_le hρ hXP
    rw [hEX] at d2
    have htr : (𝔽 A (gateCE (r + 1) (r' + 1) α e ρ)).trace.re = (𝔽 (insert e.1.2 A) ρ).trace.re := by
      rw [hF.trace, hEe.trace, hFP.trace]
    unfold drelU
    linarith
  -- (Tg) and the per-set bounds
  have h3 := whell_bellK_gateCE_cross_le hq e hx hy hρ hadmP
  have hsubM : A.erase e.1.1 ⊆ insert e.1.2 A := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  have hWM := whell_bellK_cross_le hq1 hsubM hρ ht
  have hWP := whell_bellK_cross_le hq1 (Finset.Subset.refl (insert e.1.2 A)) hρ ht
  have hU := bellU_cross_real hq1 hx hy
  have hcM : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hcP : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hs : (0 : ℝ) ≤ 1 + 1 / t := by positivity
  exact cross_arith_g ht hs hcM hcP h1 h2 h3 hWM hWP hU

/-- **The combined crossing estimate** for `h + β g`: for `β ≥ 0`, `12/m ≤ δ` and
`(1 + δ) β_± ≥ 2Λ + (1 + t)² β`,
`h_A(E_e ρ) + β g_A(E_e ρ) ≤ (1 + δ) Σ_± c_± (h_± + β_± g_±) + ((1 + R)(6 + 2Λ) + β (1 + 1/t)(2 + t)) u_A d`. -/
theorem bellHG_gateCE_cross_estimate (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hx : e.1.1 ∈ A) (hy : e.1.2 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t : ℝ} (ht : 0 < t) {β βM βP δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 12 / (m : ℝ) ≤ δ)
    (hβM : 2 * crossLam q r r' (insert e.1.2 A) + (1 + t) ^ 2 * β ≤ (1 + δ) * βM)
    (hβP : 2 * crossLam q r r' (insert e.1.2 A) + (1 + t) ^ 2 * β ≤ (1 + δ) * βP) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) + β * bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + δ) * (((q : ℝ) ^ 2 + 1)⁻¹ * (bellH α R (A.erase e.1.1) ρ + βM * bellG α (A.erase e.1.1) ρ) +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (bellH α R (insert e.1.2 A) ρ + βP * bellG α (insert e.1.2 A) ρ)) +
      ((1 + R) * (6 + 2 * crossLam q r r' (insert e.1.2 A)) + β * (1 + 1 / t) * (2 + t)) * bellU q A *
        Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.2 A) ρ) := by
  have hq1 : 1 ≤ q := by omega
  have hH := bellH_gateCE_cross_estimate hq hR e hx hy hρ hm1 hmR
  have hG := bellG_gateCE_cross_estimate hq e hx hy hρ ht
  have hcM : (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1)⁻¹ := by positivity
  have hcP : (0 : ℝ) ≤ (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by positivity
  exact cross_arith_comb hH hG hβ hδ hβM hβP hcM hcP (bellH_nonneg hq1 hR (A.erase e.1.1) hρ)
    (bellH_nonneg hq1 hR (insert e.1.2 A) hρ) (bellG_nonneg hq1 (A.erase e.1.1) ρ)
    (bellG_nonneg hq1 (insert e.1.2 A) ρ)

/-! ## The other orientation of the edge -/

/-- `bellH_gateCE_cross_estimate` for `e.1.2 ∈ A`, `e.1.1 ∉ A`. -/
theorem bellH_gateCE_cross_estimate' (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + 12 / (m : ℝ)) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellH α R (A.erase e.1.2) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellH α R (insert e.1.1 A) ρ) +
      2 * crossLam q r r' (insert e.1.1 A) * (((q : ℝ) ^ 2 + 1)⁻¹ * bellG α (A.erase e.1.2) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellG α (insert e.1.1 A) ρ) +
      (1 + R) * (6 + 2 * crossLam q r r' (insert e.1.1 A)) * bellU q A *
        Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.1 A) ρ) := by
  rw [← gateCE_revEdge]
  exact bellH_gateCE_cross_estimate hq hR (revEdge e) hy hx hρ hm1 hmR

/-- `bellG_gateCE_cross_estimate` for `e.1.2 ∈ A`, `e.1.1 ∉ A`. -/
theorem bellG_gateCE_cross_estimate' (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {t : ℝ} (ht : 0 < t) :
    bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + t) ^ 2 * (((q : ℝ) ^ 2 + 1)⁻¹ * bellG α (A.erase e.1.2) ρ +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellG α (insert e.1.1 A) ρ) +
      (1 + 1 / t) * (2 + t) * bellU q A * Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.1 A) ρ) := by
  rw [← gateCE_revEdge]
  exact bellG_gateCE_cross_estimate hq (revEdge e) hy hx hρ ht

/-- `bellHG_gateCE_cross_estimate` for `e.1.2 ∈ A`, `e.1.1 ∉ A`. -/
theorem bellHG_gateCE_cross_estimate' (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (hy : e.1.2 ∈ A) (hx : e.1.1 ∉ A) {ρ : LatM} (hρ : ρ.PosDef) {m : ℕ} (hm1 : 1 ≤ m)
    (hmR : (2 : ℝ) ^ (m + 1) ≤ 1 + R) {t : ℝ} (ht : 0 < t) {β βM βP δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 12 / (m : ℝ) ≤ δ)
    (hβM : 2 * crossLam q r r' (insert e.1.1 A) + (1 + t) ^ 2 * β ≤ (1 + δ) * βM)
    (hβP : 2 * crossLam q r r' (insert e.1.1 A) + (1 + t) ^ 2 * β ≤ (1 + δ) * βP) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) + β * bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤
      (1 + δ) * (((q : ℝ) ^ 2 + 1)⁻¹ * (bellH α R (A.erase e.1.2) ρ + βM * bellG α (A.erase e.1.2) ρ) +
        (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * (bellH α R (insert e.1.1 A) ρ + βP * bellG α (insert e.1.1 A) ρ)) +
      ((1 + R) * (6 + 2 * crossLam q r r' (insert e.1.1 A)) + β * (1 + 1 / t) * (2 + t)) * bellU q A *
        Drel ρ (latIndepCE (r + 1) (r' + 1) α (insert e.1.1 A) ρ) := by
  rw [← gateCE_revEdge]
  exact bellHG_gateCE_cross_estimate hq hR (revEdge e) hy hx hρ hm1 hmR ht hβ hδ hβM hβP

end CrossEstimate

end StrongKDesign

end
