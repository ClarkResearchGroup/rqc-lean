import RqcLean.Entropy.BlockSum
import RqcLean.Entropy.Pinching

/-!
# The block conditional expectation of a projection, and relative entropies of blocks

Let `Q` be an orthogonal projection and `F` a conditional expectation (`Rqc.IsCondExp`) with `F Q = Q`. The
**block conditional expectation** is

  `blockCE Q F X = F (Q X Q) + (1 − Q) X (1 − Q)`:

it applies `F` on the block of `Q`, keeps the block of `1 − Q` and deletes the off-diagonal blocks.

## Main results

* `isCondExp_blockCE`: `blockCE Q F` is a conditional expectation;
* `blockCE_of_fixed`: `blockCE Q F Y = Y` when `Q` commutes with `Y` and `F (Q Y) = Q Y`;
* `pinch_blockCE`: the pinching by `Q` fixes the range of `blockCE Q F`;
* **`Drel_compress_le`** (the compression lemma): if `E` is a conditional expectation whose range commutes with
  `Q` and satisfies `F (Q · E X) = Q · E X`, then for every state `ρ ≻ 0`

    `D(QρQ ‖ F(QρQ)) ≤ D(ρ ‖ Eρ)`.

  Proof: `blockCE Q F` fixes `Eρ`, so `D(ρ‖Eρ) ≥ D(ρ‖Cρ) ≥ D(Zρ‖Cρ)` by two chain rules (`Z` the pinching by `Q`),
  and `D(Zρ‖Cρ) = D(QρQ‖F(QρQ)) + 0` is the relative entropy of a block sum.

Relative entropies of blocks `PρP`, which are neither positive definite nor of trace one (`P` an orthogonal
projection fixed by a conditional expectation `E`, `ρ ≻ 0`):

* `IsCondExp.Drel_nonneg_of_posDef`: `0 ≤ D(A‖E A)` for `A ≻ 0` of any trace;
* `IsCondExp.Drel_le_trace_mul_log`: `D(A‖E A) ≤ tr A · log r` for `A ≻ 0` when `X ≤ r · E X` for all `X ⪰ 0`;
* `posDef_proj_mul_mul_add`: `PρP + c (1 − P) ≻ 0` for `c > 0`;
* `IsCondExp.Drel_pad_proj`: `D(PρP + c(1 − P) ‖ E(…)) = D(PρP‖E(PρP))`;
* `IsCondExp.Drel_block_nonneg`: `0 ≤ D(PρP‖E(PρP))`;
* `IsCondExp.Drel_block_le_log`: `D(PρP‖E(PρP)) ≤ tr(Pρ) · log r` when `X ≤ r · E X` for all `X ⪰ 0`;
* `IsCondExp.Drel_sum_of_orthogonal`: `D(Σᵢ Xᵢ ‖ E Σᵢ Xᵢ) = Σᵢ D(Xᵢ‖E Xᵢ)` for Hermitian `Xᵢ` supported on pairwise
  orthogonal idempotents fixed by `E`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The two blocks of an idempotent -/

/-- `Q (1 − Q) = 0` for an idempotent `Q`. -/
theorem proj_mul_compl {Q : Mat} (hQQ : Q * Q = Q) : Q * (1 - Q) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]

/-- `(1 − Q) Q = 0` for an idempotent `Q`. -/
theorem compl_mul_proj {Q : Mat} (hQQ : Q * Q = Q) : (1 - Q) * Q = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]

/-- `(1 − Q)² = 1 − Q` for an idempotent `Q`. -/
theorem compl_mul_compl {Q : Mat} (hQQ : Q * Q = Q) : (1 - Q) * (1 - Q) = 1 - Q := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]

/-- `Q · (1 − Q) X (1 − Q) = 0`. -/
theorem proj_mul_compl_block {Q : Mat} (hQQ : Q * Q = Q) (X : Mat) : Q * ((1 - Q) * X * (1 - Q)) = 0 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul_compl hQQ, Matrix.zero_mul, Matrix.zero_mul]

/-- `(1 − Q) X (1 − Q) · Q = 0`. -/
theorem compl_block_mul_proj {Q : Mat} (hQQ : Q * Q = Q) (X : Mat) : (1 - Q) * X * (1 - Q) * Q = 0 := by
  rw [Matrix.mul_assoc, compl_mul_proj hQQ, Matrix.mul_zero]

omit [DecidableEq ι] in
/-- `Q (A + B) Q = A` for `A` supported on `Q` (`Q A = A = A Q`) and `Q B = 0`. -/
theorem mul_add_mul_of_supp {Q A B : Mat} (hQA : Q * A = A) (hAQ : A * Q = A) (hQB : Q * B = 0) :
    Q * (A + B) * Q = A := by
  rw [Matrix.mul_add, hQA, hQB, add_zero, hAQ]

/-- `(1 − Q) (A + B) (1 − Q) = B` for `Q A = A` and `Q B = 0 = B Q`. -/
theorem compl_mul_add_mul_of_supp {Q A B : Mat} (hQA : Q * A = A) (hQB : Q * B = 0) (hBQ : B * Q = 0) :
    (1 - Q) * (A + B) * (1 - Q) = B := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hQA, hQB, add_zero, add_sub_cancel_left, Matrix.mul_sub,
    Matrix.mul_one, hBQ, sub_zero]

/-- `Q · F (Q X Q) = F (Q X Q)` for a conditional expectation `F` that fixes the idempotent `Q`. -/
theorem IsCondExp.proj_mul_map_block {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hQQ : Q * Q = Q)
    (hFQ : F Q = Q) (X : Mat) : Q * F (Q * X * Q) = F (Q * X * Q) := by
  rw [hF.map_mul_mul_of_fixed hFQ hFQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]

/-- `F (Q X Q) · Q = F (Q X Q)` for a conditional expectation `F` that fixes the idempotent `Q`. -/
theorem IsCondExp.map_block_mul_proj {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hQQ : Q * Q = Q)
    (hFQ : F Q = Q) (X : Mat) : F (Q * X * Q) * Q = F (Q * X * Q) := by
  rw [hF.map_mul_mul_of_fixed hFQ hFQ, Matrix.mul_assoc (Q * F X) Q Q, hQQ]

/-! ## The block conditional expectation -/

/-- The **block conditional expectation** `C X = F (Q X Q) + (1 − Q) X (1 − Q)`. -/
def blockCE (Q : Mat) (F : Mat →ₗ[ℂ] Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := F (Q * X * Q) + (1 - Q) * X * (1 - Q)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, map_add]; abel
  map_smul' c X := by simp [smul_add]

theorem blockCE_apply (Q : Mat) (F : Mat →ₗ[ℂ] Mat) (X : Mat) :
    blockCE Q F X = F (Q * X * Q) + (1 - Q) * X * (1 - Q) := rfl

/-- `C (A + B) = F A + B` for `A` supported on `Q` and `B` supported on `1 − Q`. -/
theorem blockCE_add_of_supp (F : Mat →ₗ[ℂ] Mat) {Q A B : Mat} (hQA : Q * A = A) (hAQ : A * Q = A)
    (hQB : Q * B = 0) (hBQ : B * Q = 0) : blockCE Q F (A + B) = F A + B := by
  rw [blockCE_apply, mul_add_mul_of_supp hQA hAQ hQB, compl_mul_add_mul_of_supp hQA hQB hBQ]

/-- `C ((A + B) X) = (A + B) · C X` for `A` fixed by `F` and supported on `Q`, and `B` supported on `1 − Q`. -/
theorem blockCE_mul_left_of_supp {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hFQ : F Q = Q) {A B : Mat}
    (hFA : F A = A) (hQA : Q * A = A) (hAQ : A * Q = A) (hQB : Q * B = 0) (hBQ : B * Q = 0) (X : Mat) :
    blockCE Q F ((A + B) * X) = (A + B) * blockCE Q F X := by
  have e1 : Q * ((A + B) * X) * Q = A * (X * Q) := by
    rw [← Matrix.mul_assoc, Matrix.mul_add, hQA, hQB, add_zero, Matrix.mul_assoc]
  have e2 : (1 - Q) * ((A + B) * X) * (1 - Q) = B * X * (1 - Q) := by
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hQA, hQB, add_zero,
      add_sub_cancel_left]
  have e3 : F (A * (X * Q)) = A * F (X * Q) := by
    have h := hF.mul_left A (X * Q)
    rwa [hFA] at h
  have e4 : F (Q * X * Q) = Q * F (X * Q) := by
    have h := hF.mul_left Q (X * Q)
    rwa [hFQ, ← Matrix.mul_assoc] at h
  have e5 : (A + B) * Q = A := by rw [Matrix.add_mul, hAQ, hBQ, add_zero]
  have e6 : (A + B) * (1 - Q) = B := by rw [Matrix.mul_sub, Matrix.mul_one, e5, add_sub_cancel_left]
  rw [blockCE_apply, blockCE_apply, e1, e2, e3, e4, Matrix.mul_add, ← Matrix.mul_assoc (A + B) Q, e5,
    ← Matrix.mul_assoc (A + B) ((1 - Q) * X), ← Matrix.mul_assoc (A + B) (1 - Q), e6]

/-- `C (X (A + B)) = C X · (A + B)` for `A` fixed by `F` and supported on `Q`, and `B` supported on `1 − Q`. -/
theorem blockCE_mul_right_of_supp {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hFQ : F Q = Q) {A B : Mat}
    (hFA : F A = A) (hQA : Q * A = A) (hAQ : A * Q = A) (hQB : Q * B = 0) (hBQ : B * Q = 0) (X : Mat) :
    blockCE Q F (X * (A + B)) = blockCE Q F X * (A + B) := by
  have e5 : (A + B) * Q = A := by rw [Matrix.add_mul, hAQ, hBQ, add_zero]
  have e6 : (A + B) * (1 - Q) = B := by rw [Matrix.mul_sub, Matrix.mul_one, e5, add_sub_cancel_left]
  have e7 : Q * (A + B) = A := by rw [Matrix.mul_add, hQA, hQB, add_zero]
  have e8 : (1 - Q) * (A + B) = B := by rw [Matrix.sub_mul, Matrix.one_mul, e7, add_sub_cancel_left]
  have e1 : Q * (X * (A + B)) * Q = Q * X * A := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e5, ← Matrix.mul_assoc]
  have e2 : (1 - Q) * (X * (A + B)) * (1 - Q) = (1 - Q) * X * B := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e6, ← Matrix.mul_assoc]
  have e3 : F (Q * X * A) = F (Q * X) * A := by
    have h := hF.mul_right (Q * X) A
    rwa [hFA] at h
  have e4 : F (Q * X * Q) = F (Q * X) * Q := by
    have h := hF.mul_right (Q * X) Q
    rwa [hFQ] at h
  rw [blockCE_apply, blockCE_apply, e1, e2, e3, e4, Matrix.add_mul, Matrix.mul_assoc (F (Q * X)) Q, e7,
    Matrix.mul_assoc ((1 - Q) * X) (1 - Q), e8]

/-- **The block conditional expectation is a conditional expectation**, for an orthogonal projection `Q` fixed by
the conditional expectation `F`. -/
theorem isCondExp_blockCE {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hFQ : F Q = Q) : IsCondExp (blockCE Q F) := by
  have hQ'h : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have a1 := hF.proj_mul_map_block hQQ hFQ
  have a2 := hF.map_block_mul_proj hQQ hFQ
  have b1 := proj_mul_compl_block hQQ
  have b2 := compl_block_mul_proj hQQ
  have htr : ∀ A X Y : Mat, (A * X * A * Y).trace = (X * (A * Y * A)).trace := fun A X Y => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨fun X => ?_, ?_, fun X => ?_, fun X hX => ?_, fun A X => ?_, fun X B => ?_, fun X Y => ?_⟩
  · rw [blockCE_apply Q F X, blockCE_add_of_supp F (a1 X) (a2 X) (b1 X) (b2 X), hF.idem]
  · rw [blockCE_apply, Matrix.mul_one, hQQ, hFQ, Matrix.mul_one, compl_mul_compl hQQ]
    abel
  · rw [blockCE_apply, blockCE_apply, conjTranspose_add, ← hF.map_conjTranspose]
    simp only [conjTranspose_mul, hQh, hQ'h, Matrix.mul_assoc]
  · rw [blockCE_apply]
    have h1 := hX.conjTranspose_mul_mul_same Q
    have h2 := hX.conjTranspose_mul_mul_same (1 - Q)
    rw [hQh] at h1
    rw [hQ'h] at h2
    exact (hF.posSemidef _ h1).add h2
  · rw [blockCE_apply Q F A]
    exact blockCE_mul_left_of_supp hF hFQ (hF.idem _) (a1 A) (a2 A) (b1 A) (b2 A) X
  · rw [blockCE_apply Q F B]
    exact blockCE_mul_right_of_supp hF hFQ (hF.idem _) (a1 B) (a2 B) (b1 B) (b2 B) X
  · rw [blockCE_apply, blockCE_apply, Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, hF.trace_mul, htr,
      htr, hF.map_mul_mul_of_fixed hFQ hFQ Y]

/-- `C Y = Y` when the idempotent `Q` commutes with `Y` and `F` fixes `Q Y`. -/
theorem blockCE_of_fixed {F : Mat →ₗ[ℂ] Mat} {Q Y : Mat} (hQQ : Q * Q = Q) (hc : Q * Y = Y * Q)
    (hf : F (Q * Y) = Q * Y) : blockCE Q F Y = Y := by
  have h1 : Q * Y * Q = Q * Y := by rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hQQ]
  have h2 : (1 - Q) * Y * (1 - Q) = Y - Q * Y := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h1, ← hc, sub_self,
      sub_zero]
  rw [blockCE_apply, h1, hf, h2]
  abel

/-- The pinching by `Q` fixes the range of the block conditional expectation: `Z (C X) = C X`. -/
theorem pinch_blockCE {F : Mat →ₗ[ℂ] Mat} (hF : IsCondExp F) {Q : Mat} (hQQ : Q * Q = Q) (hFQ : F Q = Q)
    (X : Mat) : pinch Q (blockCE Q F X) = blockCE Q F X := by
  have a1 := hF.proj_mul_map_block hQQ hFQ X
  have a2 := hF.map_block_mul_proj hQQ hFQ X
  have b1 := proj_mul_compl_block hQQ X
  have b2 := compl_block_mul_proj hQQ X
  rw [blockCE_apply, pinch_apply, mul_add_mul_of_supp a1 a2 b1, compl_mul_add_mul_of_supp a1 b1 b2]

/-! ## The compression lemma -/

/-- **The compression lemma.** Let `E`, `F` be conditional expectations and `Q` an orthogonal projection with
`F Q = Q` such that `Q` commutes with the range of `E` and `F` fixes `Q · E X`. Then for every state `ρ ≻ 0`

  `D(QρQ ‖ F(QρQ)) ≤ D(ρ ‖ Eρ)`.

The block conditional expectation `C = blockCE Q F` fixes `Eρ`, so `D(ρ‖Eρ) = D(ρ‖Cρ) + D(Cρ‖Eρ)`; the pinching `Z`
by `Q` fixes `Cρ`, so `D(ρ‖Cρ) = D(ρ‖Zρ) + D(Zρ‖Cρ)`; and `D(Zρ‖Cρ) = D(QρQ‖F(QρQ))` because the blocks of
`1 − Q` agree. -/
theorem Drel_compress_le {E F : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) (hF : IsCondExp F) {Q : Mat} (hQh : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hFQ : F Q = Q) (hcomm : ∀ X, Q * E X = E X * Q) (hfix : ∀ X, F (Q * E X) = Q * E X)
    {ρ : Mat} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Drel (Q * ρ * Q) (F (Q * ρ * Q)) ≤ Drel ρ (E ρ) := by
  have hC := isCondExp_blockCE hF hQh hQQ hFQ
  have hZ := isCondExp_pinch hQh hQQ
  have hQ'h : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
  have hCE : blockCE Q F (E ρ) = E ρ := blockCE_of_fixed hQQ (hcomm ρ) (hfix ρ)
  have hZC : pinch Q (blockCE Q F ρ) = blockCE Q F ρ := pinch_blockCE hF hQQ hFQ ρ
  have hCtr : (blockCE Q F ρ).trace.re = 1 := by rw [hC.trace]; exact htr
  have hEtr : (E ρ).trace.re = 1 := by rw [hE.trace]; exact htr
  have hZtr : (pinch Q ρ).trace.re = 1 := by rw [hZ.trace]; exact htr
  -- chain rule for the block conditional expectation
  have c1 := hC.Drel_chain' ρ (E ρ)
  rw [hCE] at c1
  have n1 : 0 ≤ Drel (blockCE Q F ρ) (E ρ) :=
    Drel_nonneg (hC.posSemidef ρ hρ.posSemidef) (hE.posDef hρ) hCtr hEtr
  -- chain rule for the pinching
  have c2 := hZ.Drel_chain' ρ (blockCE Q F ρ)
  rw [hZC] at c2
  have n2 : 0 ≤ Drel ρ (pinch Q ρ) := Drel_nonneg hρ.posSemidef (hZ.posDef hρ) htr hZtr
  -- the two blocks
  have hA : (Q * ρ * Q).IsHermitian := by
    have h := hρ.posSemidef.conjTranspose_mul_mul_same Q
    rw [hQh] at h
    exact h.isHermitian
  have hB : ((1 - Q) * ρ * (1 - Q)).IsHermitian := by
    have h := hρ.posSemidef.conjTranspose_mul_mul_same (1 - Q)
    rw [hQ'h] at h
    exact h.isHermitian
  have hQA : Q * (Q * ρ * Q) = Q * ρ * Q := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQ]
  have hAQ : Q * ρ * Q * Q = Q * ρ * Q := by rw [Matrix.mul_assoc, hQQ]
  have hsplit : Drel (pinch Q ρ) (blockCE Q F ρ) = Drel (Q * ρ * Q) (F (Q * ρ * Q)) := by
    rw [pinch_apply, blockCE_apply, Drel_add_of_proj hQQ hA.isSelfAdjoint hB.isSelfAdjoint
      (hF.isHermitian hA).isSelfAdjoint hB.isSelfAdjoint hQA hAQ (hF.proj_mul_map_block hQQ hFQ ρ)
      (hF.map_block_mul_proj hQQ hFQ ρ) (proj_mul_compl_block hQQ ρ) (compl_block_mul_proj hQQ ρ)
      (proj_mul_compl_block hQQ ρ) (compl_block_mul_proj hQQ ρ), Drel_self, add_zero]
  linarith

/-! ## Relative entropy of positive definite matrices of any trace -/

/-- `0 ≤ D(A ‖ E A)` for a conditional expectation `E` and `A ≻ 0` (no trace condition). -/
theorem IsCondExp.Drel_nonneg_of_posDef {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A : Mat} (hA : A.PosDef) :
    0 ≤ Drel A (E A) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Drel, Matrix.trace]
  have ht : 0 < A.trace.re := (Complex.pos_iff.mp hA.trace_pos).1
  have hti : 0 < (A.trace.re)⁻¹ := inv_pos.2 ht
  have hN : ((A.trace.re)⁻¹ • A).PosDef := hA.smul hti
  have h1 : ((A.trace.re)⁻¹ • A).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have h2 : (E ((A.trace.re)⁻¹ • A)).trace.re = 1 := by rw [hE.trace]; exact h1
  have h := Drel_nonneg hN.posSemidef (hE.posDef hN) h1 h2
  rw [hE.Drel_smul hA.isHermitian hti] at h
  exact (mul_nonneg_iff_of_pos_left hti).1 h

/-- `D(A ‖ E A) ≤ tr A · log r` for a conditional expectation `E` with `X ≤ r · E X` for all `X ⪰ 0`, and `A ≻ 0`
(no trace condition). -/
theorem IsCondExp.Drel_le_trace_mul_log {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A : Mat} (hA : A.PosDef) {r : ℝ}
    (hr : 0 < r) (hidx : ∀ X : Mat, X.PosSemidef → (r • E X - X).PosSemidef) :
    Drel A (E A) ≤ A.trace.re * Real.log r := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Drel, Matrix.trace]
  have ht : 0 < A.trace.re := (Complex.pos_iff.mp hA.trace_pos).1
  have hti : 0 < (A.trace.re)⁻¹ := inv_pos.2 ht
  have hN : ((A.trace.re)⁻¹ • A).PosDef := hA.smul hti
  have h1 : ((A.trace.re)⁻¹ • A).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have h := Drel_le_log hN (hE.posDef hN) h1 hr (hidx _ hN.posSemidef)
  rw [hE.Drel_smul hA.isHermitian hti] at h
  calc Drel A (E A) = A.trace.re * ((A.trace.re)⁻¹ * Drel A (E A)) := by
        rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ ≤ A.trace.re * Real.log r := mul_le_mul_of_nonneg_left h ht.le

/-! ## Relative entropy of a block `PρP` -/

/-- `PρP + c (1 − P) ≻ 0` for `ρ ≻ 0`, an orthogonal projection `P` and `c > 0`. -/
theorem posDef_proj_mul_mul_add {P ρ : Mat} (hρ : ρ.PosDef) (hPh : Pᴴ = P) (hPP : P * P = P) {c : ℝ}
    (hc : 0 < c) : (P * ρ * P + c • (1 - P)).PosDef := by
  obtain ⟨l, hl, hsub⟩ := exists_pos_posSemidef_sub_smul_one_of_posDef hρ
  have hpsd := hsub.conjTranspose_mul_mul_same P
  rw [hPh] at hpsd
  have hcl : c * (l / c) = l := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have e1 : P * (ρ - l • (1 : Mat)) * P = P * ρ * P - l • P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP]
  have e : P * ρ * P + c • (1 - P) = c • ((l / c) • P + (1 - P)) + P * (ρ - l • (1 : Mat)) * P := by
    rw [e1, smul_add, smul_smul, hcl]
    abel
  rw [e]
  exact PosDef.add_posSemidef ((posDef_smul_proj_add hPh hPP (div_pos hl hc)).smul hc) hpsd

/-- **Padding a block**: for an orthogonal projection `P` fixed by the conditional expectation `E`, a Hermitian `ρ`
and `c ≥ 0`, `D(PρP + c(1 − P) ‖ E(PρP + c(1 − P))) = D(PρP ‖ E(PρP))`. -/
theorem IsCondExp.Drel_pad_proj {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P ρ : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hEP : E P = P) (hρ : ρ.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    Drel (P * ρ * P + c • (1 - P)) (E (P * ρ * P + c • (1 - P))) = Drel (P * ρ * P) (E (P * ρ * P)) := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hX : (P * ρ * P).IsHermitian := by
    show (P * ρ * P)ᴴ = P * ρ * P
    simp only [conjTranspose_mul, hPh, hρ.eq, Matrix.mul_assoc]
  have hY : (c • (1 - P)).IsHermitian := ((posSemidef_of_proj hQh (compl_mul_compl hPP)).smul hc).isHermitian
  have hPX : P * (P * ρ * P) = P * ρ * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
  have hXP : P * ρ * P * P = P * ρ * P := by rw [Matrix.mul_assoc, hPP]
  have hPY : P * (c • (1 - P)) = 0 := by rw [Matrix.mul_smul, proj_mul_compl hPP, smul_zero]
  have hYP : (c • (1 - P)) * P = 0 := by rw [Matrix.smul_mul, compl_mul_proj hPP, smul_zero]
  have hEY : E (c • (1 - P)) = c • (1 - P) := by
    rw [LinearMap.map_smul_of_tower, map_sub, hE.map_one, hEP]
  rw [hE.Drel_add_of_proj hPP hEP hX hY hPX hXP hPY hYP, hEY, Drel_self, add_zero]

/-- `0 ≤ D(PρP ‖ E(PρP))` for an orthogonal projection `P` fixed by the conditional expectation `E` and `ρ ≻ 0`
(the block `PρP` is neither positive definite nor of trace one). -/
theorem IsCondExp.Drel_block_nonneg {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P ρ : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hEP : E P = P) (hρ : ρ.PosDef) : 0 ≤ Drel (P * ρ * P) (E (P * ρ * P)) := by
  have h := hE.Drel_nonneg_of_posDef (posDef_proj_mul_mul_add hρ hPh hPP (zero_lt_one : (0 : ℝ) < 1))
  rwa [hE.Drel_pad_proj hPh hPP hEP hρ.isHermitian (zero_le_one : (0 : ℝ) ≤ 1)] at h

/-- `D(PρP ‖ E(PρP)) ≤ tr(Pρ) · log r` for an orthogonal projection `P` fixed by the conditional expectation `E`
with `X ≤ r · E X` for all `X ⪰ 0` (`r ≥ 1`), and `ρ ≻ 0`. -/
theorem IsCondExp.Drel_block_le_log {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {P ρ : Mat} (hPh : Pᴴ = P)
    (hPP : P * P = P) (hEP : E P = P) (hρ : ρ.PosDef) {r : ℝ} (hr : 1 ≤ r)
    (hidx : ∀ X : Mat, X.PosSemidef → (r • E X - X).PosSemidef) :
    Drel (P * ρ * P) (E (P * ρ * P)) ≤ (P * ρ).trace.re * Real.log r := by
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hm : 0 ≤ (1 - P).trace.re :=
    (Complex.nonneg_iff.mp (posSemidef_of_proj hQh (compl_mul_compl hPP)).trace_nonneg).1
  have hK : 0 ≤ (1 - P).trace.re * Real.log r := mul_nonneg hm (Real.log_nonneg hr)
  have htr : (P * ρ * P).trace = (P * ρ).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK1 : 0 < (1 - P).trace.re * Real.log r + 1 := by linarith
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ c * ((1 - P).trace.re * Real.log r) ≤ ε := by
    refine ⟨ε / ((1 - P).trace.re * Real.log r + 1), div_pos hε hK1, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hK1]
    nlinarith
  have h := hE.Drel_le_trace_mul_log (posDef_proj_mul_mul_add hρ hPh hPP hc) (by linarith) hidx
  rw [hE.Drel_pad_proj hPh hPP hEP hρ.isHermitian hc.le, trace_add, trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, htr] at h
  have e : ((P * ρ).trace.re + c * (1 - P).trace.re) * Real.log r =
      (P * ρ).trace.re * Real.log r + c * ((1 - P).trace.re * Real.log r) := by ring
  rw [e] at h
  linarith

/-! ## Relative entropy of a sum of orthogonal blocks -/

/-- **Relative entropy of a sum of orthogonal blocks.** Let `Pr i` (`i ∈ S`) be pairwise orthogonal idempotents
fixed by the conditional expectation `E`, and `X i` Hermitian with `Pr i · X i = X i = X i · Pr i`. Then
`D(Σᵢ Xᵢ ‖ E Σᵢ Xᵢ) = Σᵢ D(Xᵢ ‖ E Xᵢ)`. -/
theorem IsCondExp.Drel_sum_of_orthogonal {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {κ : Type*} (S : Finset κ)
    (Pr X : κ → Mat) (hPr : ∀ i ∈ S, Pr i * Pr i = Pr i)
    (hort : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Pr i * Pr j = 0) (hEPr : ∀ i ∈ S, E (Pr i) = Pr i)
    (hX : ∀ i ∈ S, (X i).IsHermitian) (hl : ∀ i ∈ S, Pr i * X i = X i) (hr : ∀ i ∈ S, X i * Pr i = X i) :
    Drel (∑ i ∈ S, X i) (E (∑ i ∈ S, X i)) = ∑ i ∈ S, Drel (X i) (E (X i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero, Drel_self]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    have hY : (∑ i ∈ s, X i).IsHermitian := by
      show (∑ i ∈ s, X i)ᴴ = ∑ i ∈ s, X i
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun i hi => (hX i (hs i hi)).eq
    have hPY : Pr a * ∑ i ∈ s, X i = 0 := by
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [← hl i (hs i hi), ← Matrix.mul_assoc, hort a has i (hs i hi) (ne_of_mem_of_not_mem hi ha).symm,
        Matrix.zero_mul]
    have hYP : (∑ i ∈ s, X i) * Pr a = 0 := by
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [← hr i (hs i hi), Matrix.mul_assoc, hort i (hs i hi) a has (ne_of_mem_of_not_mem hi ha),
        Matrix.mul_zero]
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hE.Drel_add_of_proj (hPr a has) (hEPr a has) (hX a has) hY (hl a has) (hr a has) hPY hYP,
      ih (fun i hi => hPr i (hs i hi)) (fun i hi j hj => hort i (hs i hi) j (hs j hj))
        (fun i hi => hEPr i (hs i hi)) (fun i hi => hX i (hs i hi)) (fun i hi => hl i (hs i hi))
        fun i hi => hr i (hs i hi)]

end Rqc

end
