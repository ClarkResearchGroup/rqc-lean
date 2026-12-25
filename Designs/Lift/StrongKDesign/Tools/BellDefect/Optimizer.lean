import StrongKDesign.Tools.BellDefect.Defect
import StrongKDesign.Tools.BellDefect.CrossTransfer
import RqcLean.Matrix.OperatorJensen
import RqcLean.Entropy.TraceJensen
import RqcLean.Entropy.JensenShannon.Skew
import StrongKDesign.Witness.K1

/-!
# The optimizer of the Bell-weighted defect

Sector `(r + 1, r' + 1)`, a set `A`, `F = F_A = latIndepCE A`, `K = K_A = bellK α A`, `u = u_A = bellU q A`,
`W = W_A = K + R u` (`bellW`), `R ≥ 0`, `ρ ≻ 0`. Put `X = F ρ`, `t₀ = 1/(1 + R)` and

* `Z = u⁻¹ F(√K ρ √K)` (`bellZ`), the image of `ρ` under the unital positive map `Ψ = u⁻¹ F(√K · √K)`
  (`bellPsi`);
* `ω = (1 − t₀) X + t₀ Z` (`bellOm`).

## Main results

All for `1 ≤ q`, `0 ≤ R` and `ρ ≻ 0`.

* `posDef_bellZ`, `latIndepCE_bellZ`, `mem_bellAdm_bellOm`: `Z ≻ 0`, `F Z = Z`, and `ω` is admissible;
* (cyc) `latIndepCE_bellK_mul`: `F(K ρ) = u Z`; `latIndepCE_bellW_mul`: `F(W ρ) = (1 + R) u ω`;
* (19) `bellV_eq_add_drelU`: `V_W(ρ, τ) = V_W(ρ, ω) + (1 + R) u D̃(ω‖τ)` for admissible `τ`; hence
  `bellH_eq_bellV_bellOm`: `h_A(ρ) = V_W(ρ, ω)`;
* (20) `bellU_mul_drelU_le_bellH`: `u (D̃(Z‖ω) + R D̃(X‖ω)) ≤ h_A(ρ)`;
* (L5) `qjs_bellOm_le_bellH`: `(1 + R) u m JS(X, ω) ≤ h_A(ρ)` for `2^{m+1} ≤ 1 + R`;
* (21) `whell_bellOm_le`: `(1 + R) u H²(ω, X) ≤ g_A(ρ) = tr(K (√ρ − √X)²)` (`whell K ρ X`);
* `posSemidef_smul_sub_bellZ`, `posSemidef_smul_sub_bellOm`: `Z ⪯ c X` and `ω ⪯ c X` for the index constant
  `c = (q^{|A|})^{2((r+1)+(r'+1))}`.

On the way: `IsCondExp.map_mul_comm` (a matrix commuting with all fixed points of a conditional expectation `E`
can be moved cyclically under `E`), `whell_eq` (expansion of the weighted Hellinger distance),
`posSemidef_one_sub_bellK` (`K ⪯ 1`), the bimodule properties of `Ψ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- **(cyc)** If `a` commutes with every fixed point of the conditional expectation `E`, then
`E(a b) = E(b a)`. -/
theorem IsCondExp.map_mul_comm {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {a : Mat}
    (ha : ∀ Y : Mat, E Y = Y → Commute a Y) (b : Mat) : E (a * b) = E (b * a) := by
  have key : ∀ Y : Mat, ((E (a * b) - E (b * a)) * Y).trace = 0 := by
    intro Y
    have hY : E (E Y) = E Y := hE.idem Y
    rw [Matrix.sub_mul, trace_sub, hE.trace_mul, hE.trace_mul, sub_eq_zero]
    calc (a * b * E Y).trace = (b * E Y * a).trace := by
          rw [Matrix.mul_assoc a b (E Y), trace_mul_comm a (b * E Y)]
      _ = (b * a * E Y).trace := by rw [Matrix.mul_assoc b (E Y) a, ← (ha _ hY).eq, ← Matrix.mul_assoc]
  have h := key (E (a * b) - E (b * a))ᴴ
  rw [Matrix.trace_mul_conjTranspose_self_eq_zero_iff, sub_eq_zero] at h
  exact h

/-- Expansion of the weighted Hellinger distance: for `x, y ⪰ 0` and `W` commuting with `√y`,
`tr(W (√x − √y)²) = tr(W x) + tr(W y) − 2 re tr(W √x √y)`. -/
theorem whell_eq {W x y : Mat} (hx : x.PosSemidef) (hy : y.PosSemidef) (hW : Commute W (msqrt y)) :
    whell W x y = (W * x).trace.re + (W * y).trace.re - 2 * (W * msqrt x * msqrt y).trace.re := by
  have e : (W * msqrt y * msqrt x).trace = (W * msqrt x * msqrt y).trace := by
    calc (W * msqrt y * msqrt x).trace = (msqrt y * W * msqrt x).trace := by rw [hW.eq]
      _ = (W * msqrt x * msqrt y).trace := by
          rw [Matrix.mul_assoc (msqrt y) W (msqrt x), trace_mul_comm (msqrt y) (W * msqrt x)]
  have hx2 := msqrt_mul_msqrt_of_posSemidef hx
  have hy2 := msqrt_mul_msqrt_of_posSemidef hy
  unfold whell
  rw [sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [hx2, hy2, ← Matrix.mul_assoc W (msqrt y) (msqrt x), e, ← Matrix.mul_assoc W (msqrt x) (msqrt y)]
  ring

end Rqc

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

section Optimizer

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ
local notation "𝔽" => latIndepCE (q := q) (r + 1) (r' + 1) α

/-- `Z_A(ρ) = u_A⁻¹ F_A(√K_A ρ √K_A)`. -/
def bellZ (A : Finset (Fin n)) (ρ : LatM) : LatM :=
  (bellU q A)⁻¹ • latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * ρ * msqrt (bellK α A))

/-- `ω_A(ρ) = (1 − t₀) F_A ρ + t₀ Z_A(ρ)`, `t₀ = 1/(1 + R)`: the optimal reference of `h_A(ρ)`. -/
def bellOm (R : ℝ) (A : Finset (Fin n)) (ρ : LatM) : LatM :=
  (1 - 1 / (1 + R)) • latIndepCE (r + 1) (r' + 1) α A ρ + (1 / (1 + R)) • bellZ α A ρ

/-- The unital positive map `Ψ_A(Y) = u_A⁻¹ F_A(√K_A Y √K_A)`. -/
def bellPsi (A : Finset (Fin n)) : LatM →ₗ[ℂ] LatM where
  toFun Y := (bellU q A)⁻¹ • latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * Y * msqrt (bellK α A))
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, map_add, smul_add]
  map_smul' c Y := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

variable {α}

theorem bellPsi_apply (A : Finset (Fin n)) (Y : LatM) :
    bellPsi α A Y = (bellU q A)⁻¹ • latIndepCE (r + 1) (r' + 1) α A
      ((msqrt (bellK α A) : LatM) * Y * msqrt (bellK α A)) := rfl

theorem bellZ_eq_bellPsi (A : Finset (Fin n)) (ρ : LatM) : bellZ α A ρ = bellPsi α A ρ := rfl

theorem bellU_pos (hq : 1 ≤ q) (A : Finset (Fin n)) : 0 < bellU q A := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold bellU
  positivity

/-- `K_A ⪯ 1`. -/
theorem posSemidef_one_sub_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) : ((1 : LatM) - bellK α A).PosSemidef := by
  have hP : ((((r + 1) * (r' + 1) : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (show (r + 1) * (r' + 1) ≠ 0 by positivity)
  have hc : (0 : ℂ) ≤ ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ := by
    rw [show ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = ((((((r + 1) * (r' + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  have hs : ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), (1 : LatM) = ((((r + 1) * (r' + 1) : ℕ) : ℂ)) • 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [Nat.cast_mul]
  have e : (1 : LatM) - bellK α A =
      ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ • ∑ i, ∑ j, (1 - latPair (q := q) α A i j) := by
    simp only [Finset.sum_sub_distrib, smul_sub, bellK]
    rw [hs, smul_smul, inv_mul_cancel₀ hP, one_smul]
  rw [e]
  exact (posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => posSemidef_one_sub_latPair α hq A i j).smul hc

theorem msqrt_bellK_mul_self (hq : 1 ≤ q) (A : Finset (Fin n)) :
    (msqrt (bellK α A) : LatM) * msqrt (bellK α A) = bellK α A :=
  msqrt_mul_msqrt_of_posSemidef (posSemidef_bellK hq A)

/-- `√K_A` commutes with every `F_A`-fixed matrix. -/
theorem commute_msqrt_bellK (hq : 1 ≤ q) {A : Finset (Fin n)} {Y : LatM}
    (hY : latIndepCE (r + 1) (r' + 1) α A Y = Y) : Commute (msqrt (bellK α A) : LatM) Y :=
  (commute_msqrt (commute_bellK_of_latIndepCE α hq hY).symm).symm

/-- `F_A(√K Y √K) = F_A(K Y)`. -/
theorem latIndepCE_msqrt_bellK_mul (hq : 1 ≤ q) (A : Finset (Fin n)) (Y : LatM) :
    latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * Y * msqrt (bellK α A)) =
      latIndepCE (r + 1) (r' + 1) α A (bellK α A * Y) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  calc latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * Y * msqrt (bellK α A))
      = latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * (msqrt (bellK α A) * Y)) :=
        (hF.map_mul_comm (fun Z hZ => commute_msqrt_bellK hq hZ) (msqrt (bellK α A) * Y)).symm
    _ = latIndepCE (r + 1) (r' + 1) α A (bellK α A * Y) := by
        rw [← Matrix.mul_assoc, msqrt_bellK_mul_self hq A]

/-! ## The map `Ψ` -/

theorem bellPsi_one (hq : 1 ≤ q) (A : Finset (Fin n)) : bellPsi α A (1 : LatM) = 1 := by
  rw [bellPsi_apply, Matrix.mul_one, msqrt_bellK_mul_self hq A, latIndepCE_bellK α hq A, real_smul_eq,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (bellU_pos hq A).ne', Complex.ofReal_one, one_smul]

theorem posSemidef_bellPsi (hq : 1 ≤ q) (A : Finset (Fin n)) {Y : LatM} (hY : Y.PosSemidef) :
    (bellPsi α A Y).PosSemidef := by
  have h1 := hY.conjTranspose_mul_mul_same (msqrt (bellK α A) : LatM)
  rw [msqrt_conjTranspose] at h1
  exact ((isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).posSemidef _ h1).smul
    (inv_nonneg.2 (bellU_pos hq A).le)

theorem latIndepCE_bellPsi (A : Finset (Fin n)) (Y : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (bellPsi α A Y) = bellPsi α A Y := by
  rw [bellPsi_apply, LinearMap.map_smul_of_tower, (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).idem]

/-- `Ψ(E Y) = E Ψ(Y)` for `F_A`-fixed `E`. -/
theorem bellPsi_fixed_mul (hq : 1 ≤ q) {A : Finset (Fin n)} {E : LatM}
    (hE : latIndepCE (r + 1) (r' + 1) α A E = E) (Y : LatM) : bellPsi α A (E * Y) = E * bellPsi α A Y := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have e : (msqrt (bellK α A) : LatM) * (E * Y) * msqrt (bellK α A) =
      E * (msqrt (bellK α A) * Y * msqrt (bellK α A)) := by
    rw [← Matrix.mul_assoc, (commute_msqrt_bellK hq hE).eq]
    simp only [Matrix.mul_assoc]
  have hml := hF.mul_left E (msqrt (bellK α A) * Y * msqrt (bellK α A))
  rw [hE] at hml
  rw [bellPsi_apply, bellPsi_apply, e, hml, Matrix.mul_smul]

/-- `Ψ(Y E) = Ψ(Y) E` for `F_A`-fixed `E`. -/
theorem bellPsi_mul_fixed (hq : 1 ≤ q) {A : Finset (Fin n)} {E : LatM}
    (hE : latIndepCE (r + 1) (r' + 1) α A E = E) (Y : LatM) : bellPsi α A (Y * E) = bellPsi α A Y * E := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have e : (msqrt (bellK α A) : LatM) * (Y * E) * msqrt (bellK α A) =
      msqrt (bellK α A) * Y * msqrt (bellK α A) * E := by
    rw [Matrix.mul_assoc _ (Y * E), Matrix.mul_assoc Y E, (commute_msqrt_bellK hq hE).symm.eq]
    simp only [Matrix.mul_assoc]
  have hmr := hF.mul_right (msqrt (bellK α A) * Y * msqrt (bellK α A)) E
  rw [hE] at hmr
  rw [bellPsi_apply, bellPsi_apply, e, hmr, Matrix.smul_mul]

theorem bellPsi_of_fixed (hq : 1 ≤ q) {A : Finset (Fin n)} {E : LatM}
    (hE : latIndepCE (r + 1) (r' + 1) α A E = E) : bellPsi α A E = E := by
  have h := bellPsi_fixed_mul hq hE 1
  rwa [Matrix.mul_one, bellPsi_one hq, Matrix.mul_one] at h

/-- `tr Ψ(Y) = u⁻¹ tr(K Y)`. -/
theorem trace_bellPsi (hq : 1 ≤ q) (A : Finset (Fin n)) (Y : LatM) :
    (bellPsi α A Y).trace = (((bellU q A)⁻¹ : ℝ) : ℂ) * (bellK α A * Y).trace := by
  rw [bellPsi_apply, trace_smul, (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).trace,
    Complex.real_smul, trace_mul_comm (msqrt (bellK α A) * Y) (msqrt (bellK α A)), ← Matrix.mul_assoc,
    msqrt_bellK_mul_self hq A]

/-- `u tr Ψ(Y) = tr(K Y)`, real parts. -/
theorem re_trace_bellK_mul (hq : 1 ≤ q) (A : Finset (Fin n)) (Y : LatM) :
    (bellK α A * Y).trace.re = bellU q A * (bellPsi α A Y).trace.re := by
  rw [trace_bellPsi hq, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (bellU_pos hq A).ne', one_mul]

/-- `tr(K T) = u tr T` for `F_A`-fixed `T`. -/
theorem trace_bellK_mul_fixed (hq : 1 ≤ q) {A : Finset (Fin n)} {T : LatM}
    (hT : latIndepCE (r + 1) (r' + 1) α A T = T) : (bellK α A * T).trace = (bellU q A : ℂ) * T.trace := by
  have h := (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).trace_mul (bellK α A) T
  rw [hT, latIndepCE_bellK α hq A, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at h
  exact h.symm

/-! ## Item 1: `Z` and `ω` -/

theorem posDef_bellZ (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) : (bellZ α A ρ).PosDef :=
  posDef_map_of_unital (bellPsi α A) (fun _ hX => posSemidef_bellPsi hq A hX) (bellPsi_one hq A) hρ

theorem latIndepCE_bellZ (A : Finset (Fin n)) (ρ : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (bellZ α A ρ) = bellZ α A ρ :=
  latIndepCE_bellPsi A ρ

theorem bellOm_coeffs {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ 1 - 1 / (1 + R) ∧ 0 ≤ 1 / (1 + R) ∧ (1 - 1 / (1 + R)) + 1 / (1 + R) = 1 := by
  refine ⟨?_, by positivity, by ring⟩
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem posDef_bellOm (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    (bellOm α R A ρ).PosDef :=
  posDef_convex_comb ((isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).posDef hρ) (posDef_bellZ hq A hρ)
    (bellOm_coeffs hR).1 (bellOm_coeffs hR).2.1 (bellOm_coeffs hR).2.2

theorem latIndepCE_bellOm (R : ℝ) (A : Finset (Fin n)) (ρ : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (bellOm α R A ρ) = bellOm α R A ρ := by
  rw [bellOm, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).idem, latIndepCE_bellZ]

/-- **(1)** `ω_A(ρ)` is an admissible reference. -/
theorem mem_bellAdm_bellOm (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) : bellOm α R A ρ ∈ bellAdm α A :=
  ⟨posDef_bellOm hq hR A hρ, latIndepCE_bellOm R A ρ⟩

/-! ## Item 2: the cyclic identities -/

/-- **(cyc)** `F_A(K ρ) = u Z`. -/
theorem latIndepCE_bellK_mul (hq : 1 ≤ q) (A : Finset (Fin n)) (ρ : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (bellK α A * ρ) = bellU q A • bellZ α A ρ := by
  rw [bellZ, smul_smul, mul_inv_cancel₀ (bellU_pos hq A).ne', one_smul, latIndepCE_msqrt_bellK_mul hq]

/-- `F_A(W) = (1 + R) u`. -/
theorem latIndepCE_bellW (hq : 1 ≤ q) (R : ℝ) (A : Finset (Fin n)) :
    latIndepCE (r + 1) (r' + 1) α A (bellW α R A : LatM) = ((((1 + R) * bellU q A : ℝ)) : ℂ) • 1 := by
  rw [bellW, map_add, map_smul, latIndepCE_bellK α hq A,
    (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A).map_one, ← add_smul]
  congr 1
  push_cast
  ring

/-- **(cyc)** `F_A(W ρ) = (1 + R) u ω`. -/
theorem latIndepCE_bellW_mul (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) (ρ : LatM) :
    latIndepCE (r + 1) (r' + 1) α A (bellW α R A * ρ) = ((1 + R) * bellU q A) • bellOm α R A ρ := by
  have h1 : (1 + R) ≠ 0 := (show (0 : ℝ) < 1 + R by linarith).ne'
  rw [bellW, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, map_add, map_smul, latIndepCE_bellK_mul hq,
    bellOm, smul_add, smul_smul, smul_smul]
  have e1 : (1 + R) * bellU q A * (1 - 1 / (1 + R)) = R * bellU q A := by field_simp; ring
  have e2 : (1 + R) * bellU q A * (1 / (1 + R)) = bellU q A := by field_simp
  rw [e1, e2, real_smul_eq (R * bellU q A)]
  exact add_comm _ _

/-! ## Item 3: the optimizer identity (19) -/

/-- `V_W(ρ, τ) = re tr(W ρ log ρ) − re tr(W ρ) − (1 + R) u re tr(ω log τ) + (1 + R) u re tr τ` for `F_A`-fixed `τ`. -/
theorem bellV_eq_aux (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) (ρ : LatM) {τ : LatM}
    (hτ : latIndepCE (r + 1) (r' + 1) α A τ = τ) :
    bellV α R A ρ τ = (bellW α R A * ρ * mlog ρ).trace.re - (bellW α R A * ρ).trace.re -
      (1 + R) * bellU q A * (bellOm α R A ρ * mlog τ).trace.re + (1 + R) * bellU q A * τ.trace.re := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have h1 : (bellW α R A * ρ * mlog τ).trace = (latIndepCE (r + 1) (r' + 1) α A (bellW α R A * ρ) * mlog τ).trace := by
    rw [hF.trace_mul, hF.mlog_mem hτ]
  have h2 : (bellW α R A * τ).trace = (latIndepCE (r + 1) (r' + 1) α A (bellW α R A) * τ).trace := by
    rw [hF.trace_mul, hτ]
  rw [latIndepCE_bellW_mul hq hR, Matrix.smul_mul, trace_smul] at h1
  rw [latIndepCE_bellW hq, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at h2
  rw [bellV, re_trace_mul_drelDens, Matrix.mul_sub, trace_sub, Complex.sub_re, h1, h2, Complex.smul_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- **(19)** For every admissible `τ`: `V_W(ρ, τ) = V_W(ρ, ω) + (1 + R) u D̃(ω‖τ)`. -/
theorem bellV_eq_add_drelU (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) (ρ : LatM) {τ : LatM}
    (hτ : τ ∈ bellAdm α A) :
    bellV α R A ρ τ = bellV α R A ρ (bellOm α R A ρ) + (1 + R) * bellU q A * drelU (bellOm α R A ρ) τ := by
  rw [bellV_eq_aux hq hR A ρ hτ.2, bellV_eq_aux hq hR A ρ (latIndepCE_bellOm R A ρ), drelU, Drel,
    Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

/-- **(19)** The defect is attained at `ω`: `h_A(ρ) = V_W(ρ, ω)`. -/
theorem bellH_eq_bellV_bellOm (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) : bellH α R A ρ = bellV α R A ρ (bellOm α R A ρ) := by
  refine le_antisymm (bellH_le hq hR hρ (mem_bellAdm_bellOm hq hR A hρ)) ?_
  refine le_csInf (bellV_image_nonempty R A ρ) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rw [bellV_eq_add_drelU hq hR A ρ hτ]
  have hD := drelU_nonneg (posDef_bellOm hq hR A hρ) hτ.1
  have hu := bellU_nonneg (q := q) A
  have : 0 ≤ (1 + R) * bellU q A * drelU (bellOm α R A ρ) τ := mul_nonneg (mul_nonneg (by linarith) hu) hD
  linarith

/-! ## Item 4: the lower bound (20) -/

theorem re_trace_drelDens (x y : LatM) : (drelDens x y).trace.re = drelU x y := by
  simp only [drelDens, drelU, Drel, trace_add, trace_sub, Complex.add_re, Complex.sub_re]

/-- `V_W(ρ, τ) = re tr(K f(ρ, τ)) + R u D̃(ρ‖τ)`. -/
theorem bellV_eq_bellK (R : ℝ) (A : Finset (Fin n)) (ρ τ : LatM) :
    bellV α R A ρ τ = (bellK α A * drelDens ρ τ).trace.re + R * bellU q A * drelU ρ τ := by
  rw [bellV, bellW, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul, re_trace_drelDens]

/-- **(20)** `u (D̃(Z‖ω) + R D̃(F ρ‖ω)) ≤ h_A(ρ)`. -/
theorem bellU_mul_drelU_le_bellH (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) :
    bellU q A * (drelU (bellZ α A ρ) (bellOm α R A ρ) +
      R * drelU (𝔽 A ρ) (bellOm α R A ρ)) ≤ bellH α R A ρ := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_pos hq A
  have hωF : 𝔽 A (bellOm α R A ρ) = bellOm α R A ρ := latIndepCE_bellOm R A ρ
  have hchain := hF.drelU_chain ρ hωF
  have hD0 := hF.Drel_nonneg_of_posDef hρ
  have hTJ : (bellZ α A ρ * mlog (bellZ α A ρ)).trace.re ≤ (bellPsi α A (ρ * mlog ρ)).trace.re :=
    re_trace_mul_mlog_map_le (bellPsi α A) (fun _ hX => posSemidef_bellPsi hq A hX) (bellPsi_one hq A)
      hρ.posSemidef
  have e1 : (bellK α A * ρ * mlog ρ).trace.re = bellU q A * (bellPsi α A (ρ * mlog ρ)).trace.re := by
    rw [Matrix.mul_assoc, re_trace_bellK_mul hq]
  have e2 : (bellK α A * ρ * mlog (bellOm α R A ρ)).trace.re =
      bellU q A * (bellZ α A ρ * mlog (bellOm α R A ρ)).trace.re := by
    have h := hF.trace_mul (bellK α A * ρ) (mlog (bellOm α R A ρ))
    rw [hF.mlog_mem hωF, latIndepCE_bellK_mul hq, Matrix.smul_mul, trace_smul] at h
    rw [← h, Complex.smul_re, smul_eq_mul]
  have e3 : (bellK α A * ρ).trace.re = bellU q A * (bellZ α A ρ).trace.re := by
    rw [bellZ_eq_bellPsi, re_trace_bellK_mul hq]
  have e4 : (bellK α A * bellOm α R A ρ).trace.re = bellU q A * (bellOm α R A ρ).trace.re := by
    rw [trace_bellK_mul_fixed hq hωF, Complex.re_ofReal_mul]
  have hK : bellU q A * drelU (bellZ α A ρ) (bellOm α R A ρ) ≤
      (bellK α A * drelDens ρ (bellOm α R A ρ)).trace.re := by
    rw [re_trace_mul_drelDens, Matrix.mul_sub, trace_sub, Complex.sub_re, e1, e2, e3, e4, drelU, Drel,
      Matrix.mul_sub, trace_sub, Complex.sub_re]
    nlinarith [mul_le_mul_of_nonneg_left hTJ hu.le]
  rw [bellH_eq_bellV_bellOm hq hR A hρ, bellV_eq_bellK, hchain]
  have : 0 ≤ R * bellU q A * Drel ρ (𝔽 A ρ) := mul_nonneg (mul_nonneg hR hu.le) hD0
  nlinarith

/-! ## Item 5: the skew Jensen–Shannon bound (L5) -/

/-- **(L5)** For `m` with `2^{m+1} ≤ 1 + R`: `(1 + R) u m JS(F ρ, ω) ≤ h_A(ρ)`. -/
theorem qjs_bellOm_le_bellH (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) {m : ℕ} (hm : (2 : ℝ) ^ (m + 1) ≤ 1 + R) :
    (1 + R) * bellU q A * m * qjs (𝔽 A ρ) (bellOm α R A ρ) ≤ bellH α R A ρ := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hR1 : 0 < 1 + R := by linarith
  have hm' : (2 : ℝ) ^ m * (1 / (1 + R)) ≤ 1 / 2 := by
    rw [pow_succ] at hm
    rw [mul_one_div, div_le_iff₀ hR1]
    linarith
  have hs : (m : ℝ) * qjs (𝔽 A ρ) (bellOm α R A ρ) ≤ 1 / (1 + R) * drelU (bellZ α A ρ) (bellOm α R A ρ) :=
    qjs_skew_le (hF.posDef hρ) (posDef_bellZ hq A hρ) (by positivity) hm'
  have h20 := bellU_mul_drelU_le_bellH hq hR A hρ
  have hD := drelU_nonneg (hF.posDef hρ) (posDef_bellOm hq hR A hρ)
  have hu := bellU_nonneg (q := q) A
  have hRD : 0 ≤ bellU q A * (R * drelU (𝔽 A ρ) (bellOm α R A ρ)) := mul_nonneg hu (mul_nonneg hR hD)
  calc (1 + R) * bellU q A * m * qjs (𝔽 A ρ) (bellOm α R A ρ)
      = bellU q A * ((1 + R) * ((m : ℝ) * qjs (𝔽 A ρ) (bellOm α R A ρ))) := by ring
    _ ≤ bellU q A * ((1 + R) * (1 / (1 + R) * drelU (bellZ α A ρ) (bellOm α R A ρ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hR1.le) hu
    _ = bellU q A * drelU (bellZ α A ρ) (bellOm α R A ρ) := by
        have := hR1.ne'
        field_simp
    _ ≤ bellH α R A ρ := by nlinarith

/-! ## Item 6: the Hellinger bound (21) -/

/-- **(21)** `(1 + R) u H²(ω, F ρ) ≤ g_A(ρ) = tr(K (√ρ − √(F ρ))²)`. -/
theorem whell_bellOm_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosDef) :
    (1 + R) * bellU q A * whell 1 (bellOm α R A ρ) (𝔽 A ρ) ≤ whell (bellK α A) ρ (𝔽 A ρ) := by
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_pos hq A
  have hR1 : 0 < 1 + R := by linarith
  have hX : (𝔽 A ρ).PosSemidef := (hF.posDef hρ).posSemidef
  have hXF : 𝔽 A (𝔽 A ρ) = 𝔽 A ρ := hF.idem ρ
  have hZ : (bellZ α A ρ).PosSemidef := (posDef_bellZ hq A hρ).posSemidef
  have hω : (bellOm α R A ρ).PosSemidef := (posDef_bellOm hq hR A hρ).posSemidef
  have ht0 : 0 ≤ 1 / (1 + R) := by positivity
  have ht1 : 1 / (1 + R) ≤ 1 := by rw [div_le_one hR1]; linarith
  have hsX : (msqrt (𝔽 A ρ)).PosSemidef := msqrt_posSemidef hX
  have hsXF : 𝔽 A (msqrt (𝔽 A ρ)) = msqrt (𝔽 A ρ) := hF.cfc_mem_fixed hXF Real.sqrt
  -- (SC) and the first estimate
  have hSC : (msqrt (bellOm α R A ρ) - ((1 - 1 / (1 + R)) • msqrt (𝔽 A ρ) +
      (1 / (1 + R)) • msqrt (bellZ α A ρ))).PosSemidef := posSemidef_msqrt_convex_sub hX hZ ht0 ht1
  have hSC' := Rqc.re_trace_mul_nonneg hSC hsX
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    msqrt_mul_msqrt_of_posSemidef hX] at hSC'
  have hω1 := whell_eq (W := (1 : LatM)) hω hX (Commute.one_left _)
  have hZ1 := whell_eq (W := (1 : LatM)) hZ hX (Commute.one_left _)
  simp only [Matrix.one_mul] at hω1 hZ1
  have htrω : (bellOm α R A ρ).trace.re =
      (1 - 1 / (1 + R)) * (𝔽 A ρ).trace.re + 1 / (1 + R) * (bellZ α A ρ).trace.re := by
    rw [bellOm, trace_add, trace_smul, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul]
  have hstep1 : whell 1 (bellOm α R A ρ) (𝔽 A ρ) ≤ 1 / (1 + R) * whell 1 (bellZ α A ρ) (𝔽 A ρ) := by
    rw [hω1, hZ1, htrω]
    nlinarith
  -- (JΨ)
  have hEF : 𝔽 A (bellPsi α A (msqrt ρ)) = bellPsi α A (msqrt ρ) := latIndepCE_bellPsi A _
  have hJ := posSemidef_msqrt_map_sub (bellPsi α A) (fun _ hY => posSemidef_bellPsi hq A hY) hρ.posSemidef
    (bellPsi_mul_fixed hq hEF _) (bellPsi_fixed_mul hq hEF _)
    ((bellPsi_fixed_mul hq hEF _).trans (by rw [bellPsi_of_fixed hq hEF]))
  have hJ' := Rqc.re_trace_mul_nonneg hJ hsX
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, ← bellZ_eq_bellPsi A ρ] at hJ'
  have eE : bellU q A * (bellPsi α A (msqrt ρ) * msqrt (𝔽 A ρ)).trace.re =
      (bellK α A * msqrt ρ * msqrt (𝔽 A ρ)).trace.re := by
    have h := hF.trace_mul ((msqrt (bellK α A) : LatM) * msqrt ρ * msqrt (bellK α A)) (msqrt (𝔽 A ρ))
    rw [hsXF] at h
    have hc : Commute (msqrt (bellK α A) : LatM) (msqrt (𝔽 A ρ)) := commute_msqrt_bellK hq hsXF
    have h2 : ((msqrt (bellK α A) : LatM) * msqrt ρ * msqrt (bellK α A) * msqrt (𝔽 A ρ)).trace =
        (bellK α A * msqrt ρ * msqrt (𝔽 A ρ)).trace := by
      rw [Matrix.mul_assoc _ (msqrt (bellK α A)), hc.eq, ← Matrix.mul_assoc,
        trace_mul_comm (msqrt (bellK α A) * msqrt ρ * msqrt (𝔽 A ρ)) (msqrt (bellK α A)),
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, msqrt_bellK_mul_self hq A]
    rw [bellPsi_apply, Matrix.smul_mul, trace_smul, h, h2, Complex.smul_re, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', one_mul]
  have eZ : bellU q A * (bellZ α A ρ).trace.re = (bellK α A * ρ).trace.re := by
    rw [bellZ_eq_bellPsi, re_trace_bellK_mul hq]
  have eX : bellU q A * (𝔽 A ρ).trace.re = (bellK α A * 𝔽 A ρ).trace.re := by
    rw [trace_bellK_mul_fixed hq hXF, Complex.re_ofReal_mul]
  have hK := whell_eq (W := bellK α A) hρ.posSemidef hX (commute_bellK_of_latIndepCE α hq hsXF)
  rw [hK]
  have hstep2 : bellU q A * whell 1 (bellZ α A ρ) (𝔽 A ρ) ≤ (bellK α A * ρ).trace.re +
      (bellK α A * 𝔽 A ρ).trace.re - 2 * (bellK α A * msqrt ρ * msqrt (𝔽 A ρ)).trace.re := by
    rw [hZ1, ← eZ, ← eX, ← eE]
    nlinarith [mul_nonneg hu.le hJ']
  have h1 : (1 + R) * (1 / (1 + R)) = 1 := by
    have := hR1.ne'
    field_simp
  have h2 : (1 + R) * bellU q A * whell 1 (bellOm α R A ρ) (𝔽 A ρ) ≤
      (1 + R) * bellU q A * (1 / (1 + R) * whell 1 (bellZ α A ρ) (𝔽 A ρ)) :=
    mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hR1.le hu.le)
  have h3 : (1 + R) * bellU q A * (1 / (1 + R) * whell 1 (bellZ α A ρ) (𝔽 A ρ)) =
      bellU q A * whell 1 (bellZ α A ρ) (𝔽 A ρ) := by
    rw [show (1 + R) * bellU q A * (1 / (1 + R) * whell 1 (bellZ α A ρ) (𝔽 A ρ)) =
      ((1 + R) * (1 / (1 + R))) * (bellU q A * whell 1 (bellZ α A ρ) (𝔽 A ρ)) by ring, h1, one_mul]
  linarith

/-! ## Item 7: domination by the index constant -/

/-- The index bound of `F_A` with the constant `c = (q^{|A|})^{2((r+1)+(r'+1))}`. -/
theorem posSemidef_smul_latIndepCE_sub' (A : Finset (Fin n)) {Y : LatM} (hY : Y.PosSemidef) :
    ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • latIndepCE (r + 1) (r' + 1) α A Y - Y).PosSemidef := by
  have h := posSemidef_smul_latIndepCE_sub (q := q) (p := r + 1) (p' := r' + 1) (α := α) A hY
  have e : (((q ^ A.card : ℕ) : ℝ) ^ (2 * ((r + 1) + (r' + 1)))) = ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) := by
    push_cast
    ring
  rwa [e] at h

/-- **(7)** `Z ⪯ c F_A ρ`. -/
theorem posSemidef_smul_sub_bellZ (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosSemidef) :
    ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • latIndepCE (r + 1) (r' + 1) α A ρ -
      bellZ α A ρ).PosSemidef := by
  set c := ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) with hcdef
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hu := bellU_pos hq A
  have h0 := posSemidef_smul_latIndepCE_sub' A hρ
  rw [← hcdef] at h0
  have h1 := hF.posSemidef _ (h0.conjTranspose_mul_mul_same (msqrt (bellK α A) : LatM))
  rw [msqrt_conjTranspose] at h1
  have hm : latIndepCE (r + 1) (r' + 1) α A
      ((msqrt (bellK α A) : LatM) * latIndepCE (r + 1) (r' + 1) α A ρ * msqrt (bellK α A)) =
        (bellU q A : ℂ) • latIndepCE (r + 1) (r' + 1) α A ρ := by
    rw [latIndepCE_msqrt_bellK_mul hq, hF.mul_right, latIndepCE_bellK α hq A, Matrix.smul_mul,
      Matrix.one_mul]
  have e : (msqrt (bellK α A) : LatM) * (c • latIndepCE (r + 1) (r' + 1) α A ρ - ρ) * msqrt (bellK α A) =
      c • ((msqrt (bellK α A) : LatM) * latIndepCE (r + 1) (r' + 1) α A ρ * msqrt (bellK α A)) -
        msqrt (bellK α A) * ρ * msqrt (bellK α A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, map_sub, LinearMap.map_smul_of_tower, hm] at h1
  have e2 : c • latIndepCE (r + 1) (r' + 1) α A ρ - bellZ α A ρ =
      (bellU q A)⁻¹ • (c • ((bellU q A : ℂ) • latIndepCE (r + 1) (r' + 1) α A ρ) -
        latIndepCE (r + 1) (r' + 1) α A ((msqrt (bellK α A) : LatM) * ρ * msqrt (bellK α A))) := by
    rw [smul_sub, bellZ, smul_comm (bellU q A)⁻¹ c, real_smul_eq (bellU q A)⁻¹ ((bellU q A : ℂ) • _), smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hu.ne', Complex.ofReal_one, one_smul]
  rw [e2]
  exact h1.smul (inv_nonneg.2 hu.le)

/-- **(7)** `ω ⪯ c F_A ρ`. -/
theorem posSemidef_smul_sub_bellOm (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM}
    (hρ : ρ.PosSemidef) :
    ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • latIndepCE (r + 1) (r' + 1) α A ρ -
      bellOm α R A ρ).PosSemidef := by
  set c := ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) with hcdef
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  have hX := posSemidef_smul_latIndepCE_sub' A (hF.posSemidef ρ hρ)
  rw [← hcdef, hF.idem] at hX
  have hZ := posSemidef_smul_sub_bellZ hq A hρ
  rw [← hcdef] at hZ
  obtain ⟨h0, h1, h01⟩ := bellOm_coeffs hR
  have e : c • latIndepCE (r + 1) (r' + 1) α A ρ - bellOm α R A ρ =
      (1 - 1 / (1 + R)) • (c • latIndepCE (r + 1) (r' + 1) α A ρ - latIndepCE (r + 1) (r' + 1) α A ρ) +
        (1 / (1 + R)) • (c • latIndepCE (r + 1) (r' + 1) α A ρ - bellZ α A ρ) := by
    have hc : c • latIndepCE (r + 1) (r' + 1) α A ρ = (1 - 1 / (1 + R)) • (c • latIndepCE (r + 1) (r' + 1) α A ρ) +
        (1 / (1 + R)) • (c • latIndepCE (r + 1) (r' + 1) α A ρ) := by
      rw [← add_smul, h01, one_smul]
    rw [bellOm]
    conv_lhs => rw [hc]
    rw [smul_sub, smul_sub]
    abel
  rw [e]
  exact (hX.smul h0).add (hZ.smul h1)

end Optimizer

end StrongKDesign

end
