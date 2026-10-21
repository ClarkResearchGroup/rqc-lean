import RqcLean.Matrix.Basic
import RqcLean.Matrix.Loewner

/-!
# Noisy/TheoremA/Frame: the frame `F = V diag(√λ)` and the monitoring letters in `C_B = B² − 1` form

Plan `thmA_formal_plan.md`, §0 Decision 4 and §4 row `Frame`. For `σ ⪰ 0` with eigen-decomposition
`σ = V diag(λ) V†` the frame is `F = V diag(√λ)` (built by hand, no CFC), so that

* `frame_mul_conjTranspose`: `F F† = σ`; `conjTranspose_frame_mul`: `Γ := F† F = diag λ`;
* for *any* `F` with `F F† = σ`: `frame_pow`: `F Γᵏ F† = σᵏ⁺¹`, `trace_gram_pow`: `tr Γⁿ = tr σⁿ`, and
  `trace_conj_pow_eq_gram`: `tr (BσB)ⁿ = tr (Γ + M)ⁿ` with `M = F† C_B F`, `C_B = B·B − 1` (`B` Hermitian).

Loewner bounds (real scalars, `ε • 1` as in `NF`):
* `herm_sq_bounds`: if `a ⪯ H ⪯ b` (`H` Hermitian) and `lo ≤ x² ≤ hi` on `[a, b]`, then `lo ⪯ H² ⪯ hi`;
* `monC_bounds`: `‖B − 1‖ ≤ ε ≤ 1` (Loewner form) ⇒ `−3ε ⪯ C_B ⪯ 3ε`;
* `sq_le_four`: `−2 ⪯ H ⪯ 2` ⇒ `H² ⪯ 4` (used for `B_s = 1 + s(B − 1)` in `Pathwise`);
* `frame_monitor_bounds`: `−c ⪯ C ⪯ c` ⇒ `−cΓ ⪯ F† C F ⪯ cΓ`.

`tr (PQ)ⁿ = tr (QP)ⁿ` is `Rqc.trace_pow_mul_comm` (`RqcLean/Matrix/Basic.lean`).
-/

/-! **W3**: The frame algebra and `herm_sq_bounds` moved to `RqcLean.Matrix.{Frame,Loewner}` (W3); the monitoring-letter bounds stay. -/

open Rqc
open Matrix
open scoped ComplexOrder

noncomputable section

namespace NoisyA

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- **Monitoring letter bounds**: `‖B − 1‖ ≤ ε ≤ 1` (Loewner form, `B` Hermitian) ⇒ `−3ε ⪯ B·B − 1 ⪯ 3ε`. -/
theorem monC_bounds {B : Mat} (hB : B.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlo : (B - 1 + ε • (1 : Mat)).PosSemidef) (hhi : (ε • (1 : Mat) - (B - 1)).PosSemidef) :
    ((B * B - 1) + (3 * ε) • (1 : Mat)).PosSemidef ∧ ((3 * ε) • (1 : Mat) - (B * B - 1)).PosSemidef := by
  have hlo' : (B - (1 - ε) • (1 : Mat)).PosSemidef := by
    convert hlo using 1; rw [sub_smul, one_smul]; abel
  have hhi' : ((1 + ε) • (1 : Mat) - B).PosSemidef := by
    convert hhi using 1; rw [add_smul, one_smul]; abel
  obtain ⟨h1, h2⟩ := herm_sq_bounds hB hlo' hhi' (lo := 1 - 3 * ε) (hi := 1 + 3 * ε) (fun x hx1 hx2 => by
    constructor <;> nlinarith)
  constructor
  · convert h1 using 1; rw [sub_smul, one_smul]; abel
  · convert h2 using 1; rw [add_smul, one_smul]; abel

/-- `−2 ⪯ H ⪯ 2` ⇒ `H·H ⪯ 4` -/
theorem sq_le_four {H : Mat} (hH : H.IsHermitian) (hlo : (H - (-2 : ℝ) • (1 : Mat)).PosSemidef)
    (hhi : ((2 : ℝ) • (1 : Mat) - H).PosSemidef) : ((4 : ℝ) • (1 : Mat) - H * H).PosSemidef :=
  (herm_sq_bounds hH hlo hhi (lo := 0) (hi := 4) (fun x hx1 hx2 => by
    constructor <;> nlinarith)).2

/-- **Frame form of the monitoring letter**: `−c ⪯ C ⪯ c` ⇒ `−cΓ ⪯ F† C F ⪯ cΓ` (`Γ = F† F`). -/
theorem frame_monitor_bounds (F : Mat) {C : Mat} {c : ℝ} (hlo : (C + c • (1 : Mat)).PosSemidef)
    (hhi : (c • (1 : Mat) - C).PosSemidef) :
    (Fᴴ * C * F + c • (Fᴴ * F)).PosSemidef ∧ (c • (Fᴴ * F) - Fᴴ * C * F).PosSemidef := by
  have e1 : Fᴴ * C * F + c • (Fᴴ * F) = Fᴴ * (C + c • (1 : Mat)) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have e2 : c • (Fᴴ * F) - Fᴴ * C * F = Fᴴ * (c • (1 : Mat) - C) * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [e1, e2]
  exact ⟨hlo.conjTranspose_mul_mul_same F, hhi.conjTranspose_mul_mul_same F⟩

end NoisyA

#print axioms NoisyA.monC_bounds
#print axioms NoisyA.sq_le_four
#print axioms NoisyA.frame_monitor_bounds
