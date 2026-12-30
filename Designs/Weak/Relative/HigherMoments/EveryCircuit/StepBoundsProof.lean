import Designs.Weak.Relative.HigherMoments.EveryCircuit.Meetings
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reading
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Transport

/-!
# The operator inequalities for one step, with explicit constants

`StepBounds` (`Reading.lean`) collects the operator inequalities that the reading of a window uses. Here it is proved
from the files `OneSite.lean`, `Transport.lean` and `Meetings.lean`, with constants that depend on the local dimension
`q` only.

## Main definitions and results

* `stepC q`: the common constant in front of the operators. It is the sum of the constant for the transport, with
  `blockConst q` for both comparisons of a block with one of its parts, and that for the two kinds of meetings.
* `stepc q`: the fraction of the exponent that remains when two middle parts of a path meet.
* `stepB q`: the ratio of the exponents when an end meets a middle part.
* `stepS = 1 / 1024`: the range of the exponents.
* **`stepBounds`**: the inequalities hold with these constants.

The constants are not optimized.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow)

/-- The common constant of the operator inequalities for one step. -/
def stepC (q : ℕ) : ℝ := 40960 * (blockConst q * blockConst q) ^ 4 + (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3

/-- The fraction of the exponent that remains when two middle parts of a path meet. -/
def stepc (q : ℕ) : ℝ := (2 * smallSetB q 3)⁻¹

/-- The ratio of the exponents when an end of a path meets a middle part. -/
def stepB (q : ℕ) : ℝ := smallSetB q 3

/-- The range of the exponents. -/
def stepS : ℝ := 1 / 1024

/-! ## The constants -/

theorem transport_const_le_stepC {q : ℕ} (hq : 1 ≤ q) : 40960 * (blockConst q * blockConst q) ^ 4 ≤ stepC q :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (by norm_num))
    (zero_le_one.trans (one_le_smallSetC hq 3)))

theorem blockConst_pow_le_stepC {q : ℕ} (hq : 1 ≤ q) : blockConst q ^ 4 ≤ stepC q := by
  have h1 := one_le_blockConst q
  have h0 : 0 ≤ blockConst q := zero_le_one.trans h1
  have h2 : blockConst q ^ 4 ≤ (blockConst q * blockConst q) ^ 4 :=
    pow_le_pow_left₀ h0 (le_mul_of_one_le_left h0 h1) 4
  have h3 : 0 ≤ (blockConst q * blockConst q) ^ 4 := pow_nonneg (mul_nonneg h0 h0) 4
  exact (h2.trans (by linarith only [h3])).trans (transport_const_le_stepC hq)

theorem blockConst_le_stepC {q : ℕ} (hq : 1 ≤ q) : blockConst q ≤ stepC q :=
  (le_self_pow₀ (one_le_blockConst q) (by norm_num)).trans (blockConst_pow_le_stepC hq)

theorem endMiddle_const_le_stepC (q : ℕ) : (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3 ≤ stepC q := by
  have h0 : 0 ≤ blockConst q := zero_le_one.trans (one_le_blockConst q)
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg h0 h0) 4))

theorem middleMiddle_const_le_stepC {q : ℕ} (hq : 1 ≤ q) :
    √(10 * (10 * smallSetC q 3)) * (q : ℝ) ^ (2 * 4) ≤ stepC q := by
  obtain ⟨S, hS⟩ : ∃ S, S = smallSetC q 3 := ⟨_, rfl⟩
  have h1 : 1 ≤ S := hS ▸ one_le_smallSetC hq 3
  have h2 : √(10 * (10 * S)) ≤ 10 * S := by
    refine Real.sqrt_le_iff.2 ⟨by linarith only [h1], ?_⟩
    have h3 := le_mul_of_one_le_left (zero_le_one.trans h1) h1
    calc 10 * (10 * S) ≤ 100 * (S * S) := by linarith only [h3]
      _ = (10 * S) ^ 2 := by ring
  have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) (2 * 4))
  have h5 := endMiddle_const_le_stepC q
  rw [← hS] at h5 ⊢
  exact (h4.trans_eq (by ring)).trans h5

/-! ## Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {P T X Y : H →L[ℂ] H}

/-- The constant in front of an upper bound for a nonnegative operator may be increased. -/
theorem le_smul_of_nonneg_of_le (hX : 0 ≤ X) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (h : X ≤ c • Y) : X ≤ d • Y := by
  have h1 := smul_nonneg (inv_nonneg.2 hc.le) (hX.trans h)
  rw [inv_smul_smul₀ hc.ne'] at h1
  exact OneSite.le_smul_of_le h1 hcd h

theorem conj_proj_nonneg (hP : IsStarProjection P) (hT : 0 ≤ T) : 0 ≤ P * T * P := by
  have h := hP.isSelfAdjoint.conjugate_le_conjugate hT
  rwa [mul_zero, zero_mul] at h

end Operators

/-! ## The inequalities -/

section Fields

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α] {L : ℝ}

theorem start_stepC_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {B B' S S' : Finset (Fin n)}
    (hS : S ⊆ B) (hS0 : S.Nonempty) (hS' : S' ⊆ B') (hS0' : S'.Nonempty) (hd : Disjoint B B') {r : ℝ}
    (hr : |r| ≤ stepS) :
    blockAvg q t α B * blockAvg q t α B' * shiftRpow L (regionV q t α (S ∪ S')) r *
        (blockAvg q t α B * blockAvg q t α B') ≤
      stepC q • (shiftRpow L (regionV q t α (S ∪ S')) r * (blockAvg q t α (B \ S) * blockAvg q t α S *
        (blockAvg q t α (B' \ S') * blockAvg q t α S'))) :=
  le_smul_of_nonneg_of_le (conj_proj_nonneg (isStarProjection_blockAvg_mul hd) (shiftRpow_regionV_nonneg hL _ r))
    (pow_pos (one_pos.trans_le (one_le_blockConst q)) 4) (blockConst_pow_le_stepC (one_le_two.trans hq))
    (start_shiftRpow_le hq hL hb hS hS0 hS' hS0' hd hr)

theorem forget_stepC_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {O S R : Finset (Fin n)}
    (hS : S ⊆ O) (hS0 : S.Nonempty) (hR : Disjoint O R) {r : ℝ} (hr : |r| ≤ stepS) :
    shiftRpow L (regionV q t α (O ∪ R)) r * (blockAvg q t α O * blockAvg q t α R) ≤
      stepC q • (shiftRpow L (regionV q t α (S ∪ R)) r *
        (blockAvg q t α (O \ S) * blockAvg q t α S * blockAvg q t α R)) :=
  le_smul_of_nonneg_of_le
    (OneSite.mul_proj_nonneg (isStarProjection_blockAvg_mul hR) (shiftRpow_regionV_nonneg hL _ r)
      (Rqc.commute_shiftRpow (commute_blockAvg_mul_regionV O R) r))
    (one_pos.trans_le (one_le_blockConst q)) (blockConst_le_stepC (one_le_two.trans hq))
    (forget_shiftRpow_le hq hL hb hS hS0 hR hr)

theorem transport_stepC_le (hq : 2 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1)
    {M D R T : Finset (Fin n)} {x y : Fin n} (h : JoinedBlocks M D R T x y) {s : ℝ} (hs : |s| ≤ stepS) :
    blockAvg q t α {x, y} * (blockAvg q t α M * blockAvg q t α D * blockAvg q t α R *
        shiftRpow L (regionV q t α (M ∪ R)) s) * blockAvg q t α {x, y} ≤
      (mergeP M.card D.card + stepC q * |s|) •
          (shiftRpow L (regionV q t α (M ∪ D ∪ R)) s * (blockAvg q t α (M ∪ D) * blockAvg q t α R)) +
        (1 - mergeP M.card D.card + stepC q * |s|) •
          (shiftRpow L (regionV q t α (T ∪ R)) s * h.splitAvg (blockAvg q t α)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hsys := isBlockSystem_blockAvg (n := n) q t α
  have hK := mul_le_mul_of_nonneg_right (transport_const_le_stepC (one_le_two.trans hq)) (abs_nonneg s)
  have h1 := h.transport_le hsys hL0 (one_le_blockConst q) (one_le_blockConst q) (mergeP_mem M.card D.card).1
    (mergeP_mem M.card D.card).2 (norm_sq_blockAvg_gate_le hq α h.hMD h.hMR h.hDR h.hx h.hy)
    (fun hS hS0 hR _ hr => site_shiftRpow_le hq hL hb hS hS0 hR hr)
    (fun hS hS0 hR _ hr => forget_shiftRpow_le hq hL hb hS hS0 hR hr) hs
  exact h1.trans (add_le_add
    (smul_le_smul_of_nonneg_right (add_le_add le_rfl hK) (h.mul_merged_nonneg hsys hL0 s))
    (smul_le_smul_of_nonneg_right (add_le_add le_rfl hK) (h.mul_splitAvg_nonneg hsys hL0 s)))

/-- The operators between two averages over a gate that joins two pairs. -/
theorem conj_two_pairs_nonneg (hL : 1 ≤ L) {x y r r' : Fin n} (h : [x, y, r, r'].Nodup) (a b : ℝ) :
    0 ≤ blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) a * shiftRpow L (regionV q t α {y, r'}) b) *
      blockAvg q t α {x, y} :=
  conj_proj_nonneg (isStarProjection_regionCE _)
    ((commute_shiftRpow_regionV (Or.inr (Or.inr (four_sites h).2.2.1)) L L a b).mul_nonneg
      (shiftRpow_regionV_nonneg hL _ a) (shiftRpow_regionV_nonneg hL _ b))

theorem stepS_le : stepS ≤ 1 / 512 := by
  unfold stepS
  norm_num

theorem endMiddle_stepC_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x y r r' : Fin n}
    (h : [x, y, r, r'].Nodup) {τ s : ℝ} (hτ : 0 ≤ τ) (hτs : stepB q * τ ≤ s) (hs : s ≤ stepS) :
    blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) τ * shiftRpow L (regionV q t α {y, r'}) (-s)) *
        blockAvg q t α {x, y} ≤
      stepC q • (shiftRpow L (regionV q t α {r, r'}) τ * blockAvg q t α {x, y}) :=
  le_smul_of_nonneg_of_le (conj_two_pairs_nonneg hL h τ (-s))
    (mul_pos (mul_pos (pow_pos (Nat.cast_pos.2 hq) _) (by norm_num)) (one_pos.trans_le (one_le_smallSetC hq 3)))
    (endMiddle_const_le_stepC q) (end_middle_le hq hL hb h hτ hτs (hs.trans stepS_le))

theorem middleMiddle_stepC_le (hq : 1 ≤ q) (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) {x y r r' : Fin n}
    (h : [x, y, r, r'].Nodup) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ stepS) :
    blockAvg q t α {x, y} * (shiftRpow L (regionV q t α {x, r}) (-s) * shiftRpow L (regionV q t α {y, r'}) (-s)) *
        blockAvg q t α {x, y} ≤
      stepC q • (shiftRpow L (regionV q t α {r, r'}) (-(stepc q * s)) * blockAvg q t α {x, y}) :=
  le_smul_of_nonneg_of_le (conj_two_pairs_nonneg hL h (-s) (-s))
    (mul_pos (Real.sqrt_pos.2 (by linarith only [one_le_smallSetC hq 3])) (pow_pos (Nat.cast_pos.2 hq) _))
    (middleMiddle_const_le_stepC hq) (middle_middle_le hq hL hb h hs0 (hs.trans stepS_le))

end Fields

/-- **The operator inequalities for one step** hold with explicit constants that depend on `q` only. -/
theorem stepBounds {q : ℕ} (hq : 2 ≤ q) {L : ℝ} (hL : 1 ≤ L) (hb : GateAverageBound q (1 / 10) L 0 1) :
    StepBounds q L (stepC q) (stepc q) (stepB q) stepS where
  one_le_L := hL
  one_le_C := (one_le_blockConst q).trans (blockConst_le_stepC (one_le_two.trans hq))
  c_pos := inv_pos.2 (by linarith only [one_le_smallSetB q 3])
  c_le := inv_le_one_of_one_le₀ (by linarith only [one_le_smallSetB q 3])
  one_le_b := one_le_smallSetB q 3
  s₀_pos := by
    unfold stepS
    norm_num
  s₀_le := by
    unfold stepS
    norm_num
  start := by
    intro n t α _ _ B B' S S' hS hS0 hS' hS0' hd r hr
    exact start_stepC_le hq hL hb hS hS0 hS' hS0' hd hr
  forget := by
    intro n t α _ _ O S R hS hS0 hR r hr
    exact forget_stepC_le hq hL hb hS hS0 hR hr
  transport := by
    intro n t α _ _ M D R T x y hMD hMR hDR hx hy hT s hs
    exact transport_stepC_le hq hL hb ⟨hMD, hMR, hDR, hx, hy, hT⟩ hs
  endMiddle := by
    intro n t α _ _ x y r r' h τ s hτ hτs hs
    exact endMiddle_stepC_le (one_le_two.trans hq) hL hb h hτ hτs hs
  middleMiddle := by
    intro n t α _ _ x y r r' h s hs0 hs
    exact middleMiddle_stepC_le (one_le_two.trans hq) hL hb h hs0 hs

end StrongKDesign

end
