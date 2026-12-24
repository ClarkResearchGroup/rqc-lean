import PathGap.Qubit.LowOrder
import PathGap.SmallOrder.Multiplicity

/-!
# Three qubits: the brickwork norm is at least `1/2` from order four on

For `t = 4` the norm of `E₀ E₁ - G` on three qubits is at least `1/2`. The test operators are those of Z. Dong and
X. Fan, arXiv:2609.40164, Section 6. On the exterior power `Λ⁴ ℂ⁸` let `P_j` be the projection onto spin `j` of the
one-qubit group `SU(2)` at the third site, and let `y = 3 P₀ - 2 P₁ + 6 P₂`. Then `y` is fixed by the twirl on the
first two sites, it is orthogonal to the range of the global twirl, and `⟨y, J y⟩ = ‖y‖² / 2` for the exchange `J` of
the first and the third site.

Here `y` is written with permutation operators. The class function `wt` on the permutations of four copies is `-3` at
the identity, `1` at the transpositions, `3` at the products of two disjoint transpositions and `0` elsewhere. It acts
on the third site as twice the combination of spin projections above, so that, up to a scalar factor,
`witL = ∑_{π, ρ} sign π • wt (π⁻¹ ρ) • |π⟩ ⊗ |π⟩ ⊗ |ρ⟩` is `y`, and `witR`, with the first and third factor
exchanged, is `J y`. All scalar products become sums over the 24 permutations, which the kernel evaluates.

For `t > 4` one tensors with the identity on the additional copies.

## Main results

* `trace_witL_witL`, `trace_witR_witR`, `trace_witL_witR`: the scalar products `24 · 51840`, `24 · 51840` and
  `24 · 25920`;
* `edgeTwirl_zero_witL`, `edgeTwirl_one_witR`, `globalTwirl_witL`: the action of the twirls;
* `brickworkBound_of_add`: a brickwork bound at order `t + s` holds at order `t`, for every `q ≥ 1` and `n`;
* **`half_le_of_brickworkBound_three`**: for `t ≥ 4` and `c ≥ 0`, `BrickworkBound 2 t 3 c` implies `1/2 ≤ c`.
-/

open Matrix Equiv Rqc Rqc.Weingarten
open scoped Kronecker

noncomputable section

namespace PathGap

/-! ## Class functions on the permutations of four copies -/

namespace ThreeSiteWitness

/-- The number of fixed points of a permutation of four copies. -/
def fixCount (σ : Perm (Fin 4)) : ℕ :=
  (if σ 0 = 0 then 1 else 0) + (if σ 1 = 1 then 1 else 0) + (if σ 2 = 2 then 1 else 0) + (if σ 3 = 3 then 1 else 0)

/-- The value `a, b, c, d, e` at the identity, the transpositions, the 3-cycles, the products of two disjoint
transpositions and the 4-cycles. -/
def byClass {α : Type*} (a b c d e : α) (σ : Perm (Fin 4)) : α :=
  if fixCount σ = 4 then a else if fixCount σ = 2 then b else if fixCount σ = 1 then c
  else if σ (σ 0) = 0 then d else e

/-- The number of cycles. -/
def cyc4 : Perm (Fin 4) → ℕ := byClass 4 3 2 2 1

/-- The sign. -/
def sgn4 : Perm (Fin 4) → ℤ := byClass 1 (-1) 1 1 (-1)

/-- The class function of the witness: `-3` at the identity, `1` at the transpositions, `3` at the products of two
disjoint transpositions. -/
def wt : Perm (Fin 4) → ℤ := byClass (-3) 1 0 3 0

/-- The convolution of `wt` with `2 ^ (number of cycles)`. -/
def conv : Perm (Fin 4) → ℤ := byClass 36 48 54 84 72

theorem cyc_eq_cyc4 : ∀ σ : Perm (Fin 4), cyc σ = cyc4 σ := by decide +kernel

theorem sgn4_mul : ∀ σ τ : Perm (Fin 4), sgn4 (σ * τ) = sgn4 σ * sgn4 τ := by decide +kernel

theorem sgn4_mul_self : ∀ σ : Perm (Fin 4), sgn4 σ * sgn4 σ = 1 := by decide +kernel

theorem conv_inv : ∀ σ : Perm (Fin 4), conv σ⁻¹ = conv σ := by decide +kernel

theorem sum_wt_mul_pow : ∀ τ : Perm (Fin 4), ∑ σ, wt σ * 2 ^ cyc4 (σ⁻¹ * τ) = conv τ := by decide +kernel

/-- The witness is orthogonal to the permutation operators. -/
theorem sum_check_global : ∑ τ, sgn4 τ * (2 ^ cyc4 τ * 2 ^ cyc4 τ * conv τ) = 0 := by decide +kernel

/-- The overlap of the witness with its image under the exchange of the outer sites. -/
theorem sum_check_cross : ∑ τ, sgn4 τ * (2 ^ cyc4 τ * conv τ * conv τ) = 25920 := by decide +kernel

/-- The squared norm of the witness. -/
theorem sum_check_norm :
    ∑ τ, sgn4 τ * (2 ^ cyc4 τ * 2 ^ cyc4 τ * ∑ σ, wt σ * conv (σ⁻¹ * τ)) = 51840 := by decide +kernel

/-! ## Sums with the Gram matrix -/

theorem gram_two (π ρ : Perm (Fin 4)) : gram 2 4 π ρ = ((2 ^ cyc4 (π⁻¹ * ρ) : ℤ) : ℂ) := by
  rw [gram_eq_pow_numCycles, numCycles_eq_card_cycleType_add_card_fixed, ← cyc_eq_cyc4]
  simp [cyc]

/-- Summation over `wt` on the right of the Gram matrix, on the left index. -/
theorem sum_wt_gram_left (π π' : Perm (Fin 4)) :
    ∑ ρ, (wt (π⁻¹ * ρ) : ℂ) * gram 2 4 ρ π' = (conv (π⁻¹ * π') : ℂ) := by
  rw [← sum_wt_mul_pow, ← Equiv.sum_comp (Equiv.mulLeft π), Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [gram_two, Equiv.coe_mulLeft, inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc, Int.cast_mul]

/-- The same on the right index. -/
theorem sum_wt_gram_right (π π' : Perm (Fin 4)) :
    ∑ ρ, (wt (π'⁻¹ * ρ) : ℂ) * gram 2 4 π ρ = (conv (π⁻¹ * π') : ℂ) := by
  have h : (π⁻¹ * π')⁻¹ = π'⁻¹ * π := by group
  rw [← conv_inv, h, ← sum_wt_gram_left]
  exact Finset.sum_congr rfl fun ρ _ => by rw [gram_symm]

theorem sum_wt_conv (π π' : Perm (Fin 4)) :
    ∑ ρ, (wt (π⁻¹ * ρ) : ℂ) * (conv (ρ⁻¹ * π') : ℂ) = ((∑ σ, wt σ * conv (σ⁻¹ * (π⁻¹ * π')) : ℤ) : ℂ) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft π), Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, _root_.mul_inv_rev, mul_assoc, Int.cast_mul]

theorem sum_sgn (β : Perm (Fin 4)) (F : Perm (Fin 4) → ℤ) :
    ∑ π, (sgn4 π : ℂ) * (F (β⁻¹ * π) : ℂ) = (sgn4 β : ℂ) * ((∑ τ, sgn4 τ * F τ : ℤ) : ℂ) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft β), Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, sgn4_mul]
  push_cast
  ring

theorem sum_sgn_sgn (F : Perm (Fin 4) → ℤ) :
    ∑ π, ∑ π', (sgn4 π : ℂ) * ((sgn4 π' : ℂ) * (F (π⁻¹ * π') : ℂ)) = 24 * ((∑ τ, sgn4 τ * F τ : ℤ) : ℂ) := by
  have h : ∀ π : Perm (Fin 4), ∑ π', (sgn4 π : ℂ) * ((sgn4 π' : ℂ) * (F (π⁻¹ * π') : ℂ)) =
      ((∑ τ, sgn4 τ * F τ : ℤ) : ℂ) := fun π => by
    rw [← Finset.mul_sum, sum_sgn, ← mul_assoc, ← Int.cast_mul, sgn4_mul_self, Int.cast_one, one_mul]
  rw [Finset.sum_congr rfl fun π _ => h π, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num [Nat.factorial]

end ThreeSiteWitness

open ThreeSiteWitness

/-! ## Products over the three sites -/

section Tri

variable {q t : ℕ}

theorem edgeOp_zero_duo (A B C : SiteOp q t) : edgeOp (0 : Fin (3 - 1)) C (duo A B) = tri A B C := rfl

/-- The Hilbert–Schmidt pairing of two products over the sites. -/
theorem trace_tri (A B C A' B' C' : SiteOp q t) : ((tri A B C)ᴴ * tri A' B' C').trace =
    (Aᴴ * A').trace * (Bᴴ * B').trace * (Cᴴ * C').trace := by
  rw [← edgeOp_zero_duo, ← edgeOp_zero_duo, edgeOp_apply, edgeOp_apply, conjTranspose_submatrix,
    submatrix_mul_equiv]
  refine (trace_reindex_equiv (splitOff 0).symm ((duo A B ⊗ₖ C)ᴴ * (duo A' B' ⊗ₖ C'))).trans ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker, trace_duo]

/-- An edge twirl fixes the products with the same permutation operator on both sites of the edge. -/
theorem edgeTwirl_edgeOp_perm (i : Fin (3 - 1)) (C : SiteOp q t) (π : Perm (Fin t)) :
    edgeTwirl q t i (edgeOp i C (duo (permOp q π) (permOp q π))) = edgeOp i C (duo (permOp q π) (permOp q π)) := by
  rw [edgeTwirl_edgeOp, ← permOpι_eq_duo]
  congr 1
  exact groupTwirl_of_inRepCommutant _ fun u => tpowι_mul_permOpι π _

theorem permOpι_reg_eq_diagTri (σ : Perm (Fin t)) : permOpι (Reg 3 q) σ = diagTri q σ := by
  have h1 : tri (permOp q 1) (permOp q 1) (permOp q 1) = (1 : Op 3 q t) := by
    ext x y
    simp only [tri, Matrix.of_apply, permOp_one, Matrix.one_apply, ← ite_and, mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff, Fin.forall_fin_succ (n := 2), Fin.forall_fin_two, forall_and]
    exact and_rotate.symm.trans (by tauto)
  have h := permOpι_mul_tri_mul (q := q) σ 1 1 1 1
  have hone : permOpι (Reg 3 q) (1 : Perm (Fin t)) = 1 := by
    ext x y
    simp [permOpι_apply, Matrix.one_apply, eq_comm]
  rw [h1, hone, Matrix.mul_one, Matrix.mul_one] at h
  simpa only [mul_one, diagTri] using h

end Tri

/-! ## The witness at order four -/

/-- `∑_{π, ρ} sign π • wt (π⁻¹ ρ) • |π⟩ ⊗ |π⟩ ⊗ |ρ⟩`. -/
def witL : Op 3 2 4 :=
  ∑ π, ∑ ρ, ((sgn4 π : ℂ) * (wt (π⁻¹ * ρ) : ℂ)) • tri (permOp 2 π) (permOp 2 π) (permOp 2 ρ)

/-- `∑_{π, ρ} sign π • wt (π⁻¹ ρ) • |ρ⟩ ⊗ |π⟩ ⊗ |π⟩`. -/
def witR : Op 3 2 4 :=
  ∑ π, ∑ ρ, ((sgn4 π : ℂ) * (wt (π⁻¹ * ρ) : ℂ)) • tri (permOp 2 ρ) (permOp 2 π) (permOp 2 π)

theorem edgeTwirl_zero_witL : edgeTwirl 2 4 (n := 3) 0 witL = witL := by
  rw [witL, ← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [edgeTwirlL_apply, ← edgeOp_zero_duo, edgeTwirl_edgeOp_perm]

theorem edgeTwirl_one_witR : edgeTwirl 2 4 (n := 3) 1 witR = witR := by
  rw [witR, ← edgeTwirlL_apply]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [edgeTwirlL_apply, ← edgeOp_one_duo, edgeTwirl_edgeOp_perm]

/-- The pairing of two double sums with integer coefficients. -/
theorem trace_sum_smul {κ : Type*} [Fintype κ] (a b : κ → κ → ℤ) (S T : κ → κ → Op 3 2 4) :
    ((∑ π, ∑ ρ, (a π ρ : ℂ) • S π ρ)ᴴ * ∑ π, ∑ ρ, (b π ρ : ℂ) • T π ρ).trace =
      ∑ π, ∑ π', ∑ ρ, ∑ ρ', (a π ρ : ℂ) * ((b π' ρ' : ℂ) * ((S π ρ)ᴴ * T π' ρ').trace) := by
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul, star_intCast, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun π π' => ∑ ρ, ∑ ρ', (a π ρ : ℂ) * ((b π' ρ' : ℂ) * ((S π ρ)ᴴ * T π' ρ').trace))]
  refine Finset.sum_congr rfl fun π' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => by ring

theorem trace_diagTri_witL (β : Perm (Fin 4)) : ((diagTri 2 β)ᴴ * witL).trace = 0 := by
  have h : ((diagTri 2 β)ᴴ * witL).trace = ∑ π, (sgn4 π : ℂ) *
      (((fun τ => 2 ^ cyc4 τ * 2 ^ cyc4 τ * conv τ) (β⁻¹ * π) : ℤ) : ℂ) := by
    simp only [witL, diagTri, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_tri,
      ← gram_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    push_cast
    rw [← sum_wt_gram_right β π, gram_two β π, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    push_cast
    ring
  rw [h, sum_sgn β fun τ => 2 ^ cyc4 τ * 2 ^ cyc4 τ * conv τ, sum_check_global, Int.cast_zero, mul_zero]

/-- The global twirl annihilates the witness. -/
theorem globalTwirl_witL : globalTwirl 2 4 3 witL = 0 := by
  have e : Reg 3 2 ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  rw [← globalTwirlL_apply, globalTwirlL, groupTwirl_tpowRepι_eq_sum e (by norm_num)]
  simp only [permOpι_reg_eq_diagTri, trace_diagTri_witL, mul_zero, Finset.sum_const_zero, zero_smul]

private theorem norm_sum (s : Perm (Fin 4) → Perm (Fin 4) → ℂ)
    (hs : ∀ π π', s π π' = ∑ ρ, ∑ ρ', ((sgn4 π * wt (π⁻¹ * ρ) : ℤ) : ℂ) * (((sgn4 π' * wt (π'⁻¹ * ρ') : ℤ) : ℂ) *
      (gram 2 4 π π' * gram 2 4 π π' * gram 2 4 ρ ρ'))) : ∑ π, ∑ π', s π π' = 24 * 51840 := by
  have h := sum_sgn_sgn fun τ => 2 ^ cyc4 τ * 2 ^ cyc4 τ * ∑ σ, wt σ * conv (σ⁻¹ * τ)
  rw [sum_check_norm] at h
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  have h2 := sum_wt_conv π π'
  push_cast at h2
  rw [hs, ← h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← sum_wt_gram_right ρ π', gram_two π π', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  push_cast
  ring

theorem witL_eq : witL = ∑ π, ∑ ρ, ((sgn4 π * wt (π⁻¹ * ρ) : ℤ) : ℂ) •
    tri (permOp 2 π) (permOp 2 π) (permOp 2 ρ) := by
  simp only [witL, Int.cast_mul]

theorem witR_eq : witR = ∑ π, ∑ ρ, ((sgn4 π * wt (π⁻¹ * ρ) : ℤ) : ℂ) •
    tri (permOp 2 ρ) (permOp 2 π) (permOp 2 π) := by
  simp only [witR, Int.cast_mul]

theorem trace_witL_witL : (witLᴴ * witL).trace = 24 * 51840 := by
  rw [witL_eq, trace_sum_smul (fun π ρ => sgn4 π * wt (π⁻¹ * ρ)) (fun π ρ => sgn4 π * wt (π⁻¹ * ρ))]
  refine norm_sum _ fun π π' => ?_
  simp only [trace_tri, ← gram_apply]

theorem trace_witR_witR : (witRᴴ * witR).trace = 24 * 51840 := by
  rw [witR_eq, trace_sum_smul (fun π ρ => sgn4 π * wt (π⁻¹ * ρ)) (fun π ρ => sgn4 π * wt (π⁻¹ * ρ))]
  refine norm_sum _ fun π π' => ?_
  simp only [trace_tri, ← gram_apply]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
  ring

theorem trace_witL_witR : (witLᴴ * witR).trace = 24 * 25920 := by
  rw [witL_eq, witR_eq, trace_sum_smul (fun π ρ => sgn4 π * wt (π⁻¹ * ρ)) (fun π ρ => sgn4 π * wt (π⁻¹ * ρ))]
  have h := sum_sgn_sgn fun τ => 2 ^ cyc4 τ * conv τ * conv τ
  rw [sum_check_cross] at h
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  have h1 := gram_two π π'
  push_cast at h1
  have h2 : (sgn4 π : ℂ) * ((sgn4 π' : ℂ) * (2 ^ cyc4 (π⁻¹ * π') * (conv (π⁻¹ * π') : ℂ) * (conv (π⁻¹ * π') : ℂ))) =
      (sgn4 π : ℂ) * (sgn4 π' : ℂ) * gram 2 4 π π' * ((∑ ρ, (wt (π⁻¹ * ρ) : ℂ) * gram 2 4 ρ π') *
        ∑ ρ', (wt (π'⁻¹ * ρ') : ℂ) * gram 2 4 π ρ') := by
    rw [sum_wt_gram_left, sum_wt_gram_right, h1]
    ring
  rw [h2, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ' _ => ?_
  rw [trace_tri, ← gram_apply, ← gram_apply, ← gram_apply]
  push_cast
  ring

/-! ## The lower bound at order four -/

/-- The lower bound `1/2` at order four. -/
theorem half_le_of_brickworkBound_three_four {c : ℝ} (hc : 0 ≤ c) (h : BrickworkBound 2 4 3 c) : 1 / 2 ≤ c := by
  have hX := h witR
  rw [layerTwirl_three_one, layerTwirl_three_zero, edgeTwirl_one_witR, trace_witR_witR] at hX
  set W := edgeTwirl 2 4 (n := 3) 0 witR - globalTwirl 2 4 3 witR with hW
  have hin : hsRe witL W = 24 * 25920 := by
    have h0 : (witLᴴ * edgeTwirl 2 4 (n := 3) 0 witR).trace = (witLᴴ * witR).trace := by
      have := (isHSProjection_edgeTwirlL 2 4 (n := 3) 0).trace_symm witL witR
      rw [edgeTwirlL_apply, edgeTwirlL_apply, edgeTwirl_zero_witL] at this
      exact this.symm
    have h1 : (witLᴴ * globalTwirl 2 4 3 witR).trace = 0 := by
      have := (isHSProjection_globalTwirlL 2 4 3).trace_symm witL witR
      rw [globalTwirlL_apply, globalTwirlL_apply, globalTwirl_witL, conjTranspose_zero, Matrix.zero_mul,
        trace_zero] at this
      exact this.symm
    rw [hsRe, hW, Matrix.mul_sub, trace_sub, h0, h1, trace_witL_witR]
    norm_num
  have hL : ‖vecE witL‖ ^ 2 = 24 * 51840 := by
    rw [norm_sq_vecE, hsRe, trace_witL_witL]
    norm_num
  have hR : ‖vecE W‖ ^ 2 ≤ c ^ 2 * (24 * 51840) := by
    rw [norm_sq_vecE, hsRe]
    refine hX.trans (le_of_eq ?_)
    norm_num
  have hcs : (24 * 25920 : ℝ) ≤ ‖vecE witL‖ * ‖vecE W‖ := by
    rw [← hin, ← re_inner_vecE]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : (24 * 25920 : ℝ) ^ 2 ≤ 24 * 51840 * (c ^ 2 * (24 * 51840)) := by
    refine (pow_le_pow_left₀ (by norm_num) hcs 2).trans ?_
    rw [mul_pow, hL]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  refine le_of_sq_le_sq ?_ hc
  linarith only [hsq]

/-! ## Additional copies -/

section Copies

variable {q t s n : ℕ}

/-- `t + s` copies as `t` copies and `s` copies. -/
def splitCopies (ι : Type*) (t s : ℕ) : (Fin (t + s) → ι) ≃ (Fin t → ι) × (Fin s → ι) := (Fin.appendEquiv t s).symm

/-- `X ↦ X ⊗ 1`, with the identity on `s` additional copies. -/
def padCopies (s : ℕ) : Op n q t →ₗ[ℂ] Op n q (t + s) where
  toFun X := (X ⊗ₖ (1 : Op n q s)).submatrix (splitCopies _ t s) (splitCopies _ t s)
  map_add' X Y := by rw [add_kronecker]; rfl
  map_smul' c X := by rw [smul_kronecker]; rfl

theorem padCopies_apply (X : Op n q t) :
    padCopies s X = (X ⊗ₖ (1 : Op n q s)).submatrix (splitCopies _ t s) (splitCopies _ t s) := rfl

theorem tpowι_add {ι : Type*} (A : Matrix ι ι ℂ) :
    tpowι (t + s) A = (tpowι t A ⊗ₖ tpowι s A).submatrix (splitCopies ι t s) (splitCopies ι t s) := by
  ext x y
  exact Fin.prod_univ_add _

theorem padCopies_conj (U : UGι (Reg n q)) (X : Op n q t) :
    padCopies s ((tpowRepι t (Reg n q) U : Op n q t) * X * (tpowRepι t (Reg n q) U : Op n q t)ᴴ) =
      (tpowRepι (t + s) (Reg n q) U : Op n q (t + s)) * padCopies s X *
        (tpowRepι (t + s) (Reg n q) U : Op n q (t + s))ᴴ := by
  have h1 : tpowι s (U : Matrix (Reg n q) (Reg n q) ℂ) * (tpowι s (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (tpowι_mem_unitaryGroup s U)
  rw [coe_tpowRepι, coe_tpowRepι, tpowι_add, padCopies_apply, padCopies_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, h1]

theorem edgeTwirl_padCopies (i : Fin (n - 1)) (X : Op n q t) :
    edgeTwirl q (t + s) i (padCopies s X) = padCopies s (edgeTwirl q t i X) :=
  (map_groupTwirl (haarι (Fin q × Fin q)) (π := (tpowRepι t (Reg n q)).comp (gateRep i))
    (σ := (tpowRepι (t + s) (Reg n q)).comp (gateRep i)) (padCopies s)
    (fun u X => padCopies_conj (gateRep i u) X) X).symm

theorem globalTwirl_padCopies (X : Op n q t) :
    globalTwirl q (t + s) n (padCopies s X) = padCopies s (globalTwirl q t n X) :=
  (map_groupTwirl (haarι (Reg n q)) (π := tpowRepι t (Reg n q)) (σ := tpowRepι (t + s) (Reg n q)) (padCopies s)
    (fun U X => padCopies_conj U X) X).symm

theorem layerTwirl_padCopies (p : ℕ) (X : Op n q t) :
    layerTwirl q (t + s) n p (padCopies s X) = padCopies s (layerTwirl q t n p X) := by
  unfold layerTwirl
  induction (List.finRange (n - 1)).filter fun i => i.1 % 2 = p with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, ih, edgeTwirl_padCopies]

theorem trace_padCopies (X : Op n q t) : ((padCopies s X)ᴴ * padCopies s X).trace.re =
    (Xᴴ * X).trace.re * Fintype.card (Fin s → Reg n q) := by
  have h : ((padCopies s X)ᴴ * padCopies s X).trace = (Xᴴ * X).trace * Fintype.card (Fin s → Reg n q) := by
    rw [padCopies_apply, conjTranspose_submatrix, submatrix_mul_equiv]
    refine (trace_reindex_equiv (splitCopies (Reg n q) t s).symm ((X ⊗ₖ (1 : Op n q s))ᴴ * (X ⊗ₖ 1))).trans ?_
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker, conjTranspose_one, Matrix.one_mul, trace_one]
  rw [h, ← Complex.ofReal_natCast, Complex.re_mul_ofReal]

/-- A brickwork bound at order `t + s` holds at order `t`. -/
theorem brickworkBound_of_add (hq : 1 ≤ q) {c : ℝ} (h : BrickworkBound q (t + s) n c) : BrickworkBound q t n c := by
  intro X
  have : NeZero q := ⟨by omega⟩
  have hpos : (0 : ℝ) < Fintype.card (Fin s → Reg n q) := Nat.cast_pos.2 Fintype.card_pos
  have hX := h (padCopies s X)
  rw [layerTwirl_padCopies, layerTwirl_padCopies, globalTwirl_padCopies, ← map_sub, trace_padCopies,
    trace_padCopies, ← mul_assoc] at hX
  exact le_of_mul_le_mul_right hX hpos

end Copies

/-- **On three qubits the norm of `E_even E_odd - G` is at least `1/2` at every order `t ≥ 4`.** -/
theorem half_le_of_brickworkBound_three {t : ℕ} (ht : 4 ≤ t) {c : ℝ} (hc : 0 ≤ c) (h : BrickworkBound 2 t 3 c) :
    1 / 2 ≤ c := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact half_le_of_brickworkBound_three_four hc (brickworkBound_of_add (by norm_num) h)

end PathGap

end
