import StrongKDesign.Tools.BellDefect.CrossTransfer
import RqcLean.Matrix.Factorization

/-!
# The Hellinger defect `g_A` and two generic Hellinger inequalities

**Generic part** (namespace `Rqc`), for `W ⪰ 0` and `U_W(x, y) = re tr(W (√x − √y)²)` (`whell`):

* **`whell_triangle`**: the weighted squared triangle inequality
  `U_W(x, z) ≤ (1 + t) U_W(x, y) + (1 + 1/t) U_W(y, z)` for every `t > 0` and all matrices `x, y, z`
  (the difference is `t⁻¹ re tr(W (t P − Q)²) ≥ 0`, `P = √x − √y`, `Q = √y − √z`);
* **`whell_le_wdiv`** ("`H² ≤ D`"): `U_W(x, y) ≤ re tr(W f(x, y))` for `x, y ≻ 0` and `Commute W y`
  (termwise in the double eigenbasis, from `(√a − √b)² ≤ a log a − a log b − a + b`, `hellFn_le_relEntFn`);
  in particular **`whell_one_le_drelU`**: `U_1(x, y) ≤ D̃(x‖y)`.

**Bell part** (namespace `StrongKDesign`, sector `(r + 1, r' + 1)`): the **Hellinger defect**
`g_A(ρ) = U_{K_A}(ρ, F_A ρ)` (`bellG`), `F_A = latIndepCE A`. For `ρ ≻ 0`:

* **`bellG_nonneg`**: `0 ≤ g_A(ρ)`;
* **`bellG_gateCE_le`**: `g_A(E_e ρ) ≤ g_A(ρ)` for an edge with both endpoints in `A` or both outside `A`
  (`2 ≤ q`);
* **`bellG_regionCE_le`**: `g_A(E_A ρ) ≤ g_A(ρ)`;
* **`bellG_empty`**: `g_∅ = 0`;
* **`whell_bellK_of_fixed`**: `U_{K_A}(X, Y) = u_A U_1(X, Y)` for `X, Y` fixed by `F_A`.

On the way: `bellG_groupTwirl_le` (a group twirl that fixes `K_A` and commutes with `F_A` does not increase `g_A`).
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

/-- `(√a − √b)² ≤ a log a − a log b − a + b` for `a, b > 0`. -/
theorem hellFn_le_relEntFn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : hellFn a b ≤ relEntFn a b := by
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have haa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have h := Real.log_le_sub_one_of_pos (div_pos sb sa)
  rw [Real.log_div sb.ne' sa.ne', Real.log_sqrt hb.le, Real.log_sqrt ha.le] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt a * Real.sqrt b - a := by
    calc a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt a * Real.sqrt a * (Real.sqrt b / Real.sqrt a) - a := by
          rw [haa]; ring
      _ = Real.sqrt a * Real.sqrt b - a := by field_simp
  rw [e] at h2
  have hh : hellFn a b = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
    unfold hellFn
    rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    ring
  rw [hh]
  unfold relEntFn
  linarith

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `0 ≤ re tr(W M²)` for `W ⪰ 0` and Hermitian `M`. -/
theorem re_trace_mul_sq_nonneg {W M : Mat} (hW : W.PosSemidef) (hM : Mᴴ = M) : 0 ≤ (W * M ^ 2).trace.re := by
  obtain ⟨K, hK, hKK, -⟩ := exists_hermitian_sqrt hW
  have e : (W * M ^ 2).trace = ((M * K)ᴴ * (M * K)).trace := by
    rw [← hKK, conjTranspose_mul, hM, hK, sq, Matrix.mul_assoc, trace_mul_comm K]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (M * K)).trace_nonneg).1

/-- **Weighted squared triangle inequality**: `U_W(x, z) ≤ (1 + t) U_W(x, y) + (1 + 1/t) U_W(y, z)` for `W ⪰ 0`
and `t > 0`. -/
theorem whell_triangle {W : Mat} (hW : W.PosSemidef) (x y z : Mat) {t : ℝ} (ht : 0 < t) :
    whell W x z ≤ (1 + t) * whell W x y + (1 + 1 / t) * whell W y z := by
  set P := msqrt x - msqrt y with hPdef
  set Q := msqrt y - msqrt z with hQdef
  have hPQ : msqrt x - msqrt z = P + Q := by rw [hPdef, hQdef]; abel
  have hPh : Pᴴ = P := by rw [hPdef, conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have hM : ((t : ℂ) • P - Q)ᴴ = (t : ℂ) • P - Q := by
    rw [conjTranspose_sub, conjTranspose_smul, hPh, hQh, Complex.star_def, Complex.conj_ofReal]
  have h0 := re_trace_mul_sq_nonneg hW hM
  have e1 : (W * (P + Q) ^ 2).trace =
      (W * (P * P)).trace + (W * (P * Q)).trace + (W * (Q * P)).trace + (W * (Q * Q)).trace := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, trace_add]
    ring
  have e2 : (W * ((t : ℂ) • P - Q) ^ 2).trace = ((t ^ 2 : ℝ) : ℂ) * (W * (P * P)).trace -
      (t : ℂ) * (W * (P * Q)).trace - (t : ℂ) * (W * (Q * P)).trace + (W * (Q * Q)).trace := by
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      smul_eq_mul]
    push_cast
    ring
  rw [e2] at h0
  unfold whell
  rw [hPQ, e1, sq P, sq Q]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at h0 ⊢
  set A := (W * (P * P)).trace.re
  set B := (W * (P * Q)).trace.re
  set C := (W * (Q * P)).trace.re
  set D := (W * (Q * Q)).trace.re
  have h1 := div_nonneg h0 ht.le
  have e3 : (t ^ 2 * A - t * B - t * C + D) / t = t * A - B - C + D / t := by
    field_simp
  have e4 : (1 + t) * A + (1 + 1 / t) * D - (A + B + C + D) = t * A - B - C + D / t := by ring
  linarith

/-- **`H² ≤ D`**: `U_W(x, y) ≤ re tr(W f(x, y))` for `W ⪰ 0`, `x, y ≻ 0` and `Commute W y`. -/
theorem whell_le_wdiv {W x y : Mat} (hW : W.PosSemidef) (hx : x.PosDef) (hy : y.PosDef) (hWy : Commute W y) :
    whell W x y ≤ (W * drelDens x y).trace.re := by
  obtain ⟨K, hK, hKK, hKc⟩ := exists_hermitian_sqrt hW
  unfold whell
  rw [← hKK, re_trace_whell_eq_sum hx.isHermitian hy.isHermitian hK (hKc _ hWy),
    re_trace_mul_drelDens_eq_sum hx.isHermitian hy.isHermitian hK (hKc _ hWy)]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hellFn_le_relEntFn (hx.eigenvalues_pos i) (hy.eigenvalues_pos j))
      (Complex.normSq_nonneg _)

/-- `U_1(x, y) ≤ D̃(x‖y)` for `x, y ≻ 0`. -/
theorem whell_one_le_drelU {x y : Mat} (hx : x.PosDef) (hy : y.PosDef) : whell 1 x y ≤ drelU x y := by
  refine (whell_le_wdiv PosSemidef.one hx hy (Commute.one_left y)).trans_eq ?_
  rw [re_trace_mul_drelDens]
  unfold drelU Drel
  simp only [Matrix.one_mul]

end Generic

end Rqc

/-! ## The Hellinger defect -/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

section HellDefect

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **The Hellinger defect** `g_A(ρ) = re tr(K_A (√ρ − √(F_A ρ))²)`. -/
def bellG (A : Finset (Fin n)) (ρ : LatM) : ℝ :=
  whell (bellK α A) ρ (latIndepCE (r + 1) (r' + 1) α A ρ)

variable {α}

/-- `0 ≤ g_A(ρ)`. -/
theorem bellG_nonneg (hq : 1 ≤ q) (A : Finset (Fin n)) (ρ : LatM) : 0 ≤ bellG α A ρ :=
  whell_nonneg (posSemidef_bellK hq A) _ _

/-- **A group twirl that fixes `K_A` and commutes with `F_A` does not increase `g_A`.** -/
theorem bellG_groupTwirl_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (π : G →ₜ* unitaryGroup (PReg n q (r + 1) (r' + 1) × α) ℂ) (hq : 1 ≤ q) {A : Finset (Fin n)}
    (hK : groupTwirl μ π (bellK α A) = bellK α A)
    (hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (groupTwirl μ π X) =
      groupTwirl μ π (latIndepCE (r + 1) (r' + 1) α A X))
    {ρ : LatM} (hρ : ρ.PosDef) : bellG α A (groupTwirl μ π ρ) ≤ bellG α A ρ := by
  have hKπ : ∀ g, Commute (bellK α A) (π g : LatM) := fun g => by
    have h := inRepCommutant_groupTwirl μ π (bellK α A) g
    rw [hK] at h
    exact h.symm
  have hE := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  unfold bellG
  rw [hF]
  exact whell_groupTwirl_le μ π (posSemidef_bellK hq A) hKπ hρ (hE.posDef hρ)
    (commute_bellK_of_latIndepCE α hq (hE.idem ρ))

/-- **`g_A(E_e ρ) ≤ g_A(ρ)`** for an edge `e` with both endpoints in `A` or both outside `A`. -/
theorem bellG_gateCE_le (hq : 2 ≤ q) (e : Edge n) {A : Finset (Fin n)}
    (he : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellG α A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellG α A ρ := by
  have hq1 : 1 ≤ q := by omega
  have hK : gateCE (q := q) (r + 1) (r' + 1) α e (bellK α A) = bellK α A := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gateCE_bellK_of_mem α hq e h1 h2
    · exact gateCE_bellK_of_not_mem α hq1 e h1 h2
  have hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (gateCE (r + 1) (r' + 1) α e X) =
      gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix : ∀ X : LatM, gateCE (r + 1) (r' + 1) α e (latIndepCE (r + 1) (r' + 1) α A X) =
          latIndepCE (r + 1) (r' + 1) α A X := fun X => by
        rw [← regionCE_latIndepCE (q := q) (r + 1) (r' + 1) α A X]
        exact gateCE_regionCE _ _ α e h1 h2 _
      intro X
      rw [hfix, (isCondExp_gateCE (q := q) (r + 1) (r' + 1) α e).comp_eq_of_comp_eq
        (isCondExp_latIndepCE (r + 1) (r' + 1) α A) hfix X]
    · have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      intro X
      exact (gateCE_latIndepCE_comm _ _ α e hd X).symm
  exact bellG_groupTwirl_le _ _ hq1 hK hF hρ

/-- **`g_A(E_A ρ) ≤ g_A(ρ)`** for the region twirl `E_A = regionCE A`. -/
theorem bellG_regionCE_le (hq : 1 ≤ q) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellG α A (regionCE (r + 1) (r' + 1) α A ρ) ≤ bellG α A ρ := by
  have hfix : ∀ X : LatM, regionCE (r + 1) (r' + 1) α A (latIndepCE (r + 1) (r' + 1) α A X) =
      latIndepCE (r + 1) (r' + 1) α A X := regionCE_latIndepCE (r + 1) (r' + 1) α A
  have hF : ∀ X : LatM, latIndepCE (r + 1) (r' + 1) α A (regionCE (r + 1) (r' + 1) α A X) =
      regionCE (r + 1) (r' + 1) α A (latIndepCE (r + 1) (r' + 1) α A X) := fun X => by
    rw [hfix, (isCondExp_regionCE (q := q) (r + 1) (r' + 1) α A).comp_eq_of_comp_eq
      (isCondExp_latIndepCE (r + 1) (r' + 1) α A) hfix X]
  exact bellG_groupTwirl_le _ _ hq (regionCE_bellK α hq A) hF hρ

/-- **`g_∅ = 0`.** -/
theorem bellG_empty (ρ : LatM) : bellG α (∅ : Finset (Fin n)) ρ = 0 := by
  unfold bellG
  rw [latIndepCE_empty]
  simp [whell]

/-- For `X, Y` fixed by `F_A`: `U_{K_A}(X, Y) = u_A U_1(X, Y)`. -/
theorem whell_bellK_of_fixed (hq : 1 ≤ q) {A : Finset (Fin n)} {X Y : LatM}
    (hX : latIndepCE (r + 1) (r' + 1) α A X = X) (hY : latIndepCE (r + 1) (r' + 1) α A Y = Y) :
    whell (bellK α A) X Y = bellU q A * whell 1 X Y := by
  have hE := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α A
  set D := msqrt X - msqrt Y with hDdef
  have hD : latIndepCE (r + 1) (r' + 1) α A D = D := by
    rw [hDdef, map_sub]
    exact congrArg₂ (· - ·) (hE.cfc_mem_fixed hX Real.sqrt) (hE.cfc_mem_fixed hY Real.sqrt)
  have hD2 : latIndepCE (r + 1) (r' + 1) α A (D ^ 2) = D ^ 2 := by
    have h := hE.mul_left D D
    rw [hD] at h
    rw [sq]
    exact h
  have e : (bellK α A * D ^ 2).trace = (bellU q A : ℂ) * (1 * D ^ 2).trace := by
    conv_lhs => rw [← hD2]
    rw [← hE.trace_mul, latIndepCE_bellK α hq A, smul_mul_assoc, trace_smul, smul_eq_mul]
  unfold whell
  rw [e, Complex.re_ofReal_mul]

end HellDefect

end StrongKDesign

end
