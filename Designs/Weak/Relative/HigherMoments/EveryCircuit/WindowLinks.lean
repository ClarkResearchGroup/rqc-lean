import Designs.Weak.Relative.HigherMoments.EveryCircuit.Links
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Meetings
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reading
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Transport

/-!
# One window: the averaged state agrees along a tree of pairs of sites

Let `W` be a window, that is, a gate list that connects all sites, and `P` a partition of the sites into averaged
blocks. There are pairs of sites in different blocks, called links, that connect all blocks and can be divided into a
bounded number of classes, such that after the window the two blocks of each link agree on average: the product over the
links `{x, y}` of a class of `(L + V_{x,y})^τ` costs a constant factor for each block. Links of one class have no common
block. The links depend on the window and on the partition only, and all constants depend on `q` only. There is no
condition on the window besides connectedness: gates can be repeated, and their order and number are arbitrary.

## Main definitions and results

* `OneWindowBound q L a τ C m`: the statement for all windows and partitions, with at most `m` classes. Links are
  defined in `Instructions.lean` (`LinkFamily`), their product in `Reading.lean` (`linkWeight`).
* `oneWindowBound_of_stepBounds`: it follows from the operator inequalities for one step, with `a = 1` and `m = 5`.
* `stepBounds`: these inequalities, with the constants `stepConst q` and `smallSetB q 3`.
* **`oneWindowBound`** (Proposition B), with the constants `windowL q`, `windowA q = 1`, `windowTau q`, `windowC q` and
  `windowClasses q = 5`.

The hypothesis `FineBound potPhi t a b Y` says that the squared norm of `Y` after the averages over the blocks of a
partition `P'` is at most `exp (b + a potPhi P')`, for every partition `P'`. So the conclusion replaces the operator
inequality `W* E_P (linkWeight) E_P W ≤ ∑ᵢ wᵢ E_(Pᵢ)` with `∑ᵢ wᵢ exp (a potPhi Pᵢ) ≤ exp (C N)`, and this is the only
form in which it is used.

The links are pairs of single sites and not pairs of blocks. On a state that is averaged over the blocks a site sees
what its block sees (`OneSite.lean`), and the growth of a union of blocks along a link needs only the two sites
(`exists_mean_regionLog_le`).
-/

open Matrix
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow vecE)

variable {n : ℕ}

/-- **The bound for one window.** For every window `W` and every partition `P` there are links in at most `m` classes
such that the mean value of the product of each class in the state after the window and the averages over the blocks
costs at most `exp (C N)`, where `N` is the number of blocks. -/
def OneWindowBound (q : ℕ) (L a τ C : ℝ) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (W : List (Edge n)), IsWindow W → ∀ P : List (Finset (Fin n)), ValidP P →
    ∃ Λ : List (List (Edge n)), Λ.length ≤ m ∧ LinkFamily P Λ ∧
      ∀ c ∈ Λ, ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
        (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b : ℝ), FineBound potPhi t a b Y →
          (⟪vecE (partCE t α P (chanList t 0 α W Y)),
            linkWeight q t α L τ c (vecE (partCE t α P (chanList t 0 α W Y)))⟫_ℂ).re ≤ Real.exp (b + C * nBlocks P)

/-- **From the operator inequalities for one step to the bound for one window.** The threads of each class can be
finished with a bounded number of events for each block (`exists_links`), and each event has a bounded cost
(`reading_le`). -/
theorem oneWindowBound_of_stepBounds {q : ℕ} (hq : 2 ≤ q) {L C c b s₀ : ℝ} (h : StepBounds q L C c b s₀) :
    OneWindowBound q L 1 (readTau C c b s₀) (1 + 24 * readCost L C) 5 := by
  intro n W hW P hP
  obtain ⟨Λ, hΛ5, hΛ, hread⟩ := exists_links hW hP
  refine ⟨Λ, hΛ5, hΛ, fun d hd t α _ _ Y u hY => ?_⟩
  obtain ⟨W', T, k, f, hWW, hT, hrun, hk⟩ := hread d hd
  refine (reading_le hq h hP hΛ hd hT hWW hrun t α Y u hY).trans (Real.exp_le_exp.2 ?_)
  have h1 := potPhi_le P
  have h2 : ((k + (threadSites T).length : ℕ) : ℝ) ≤ 24 * nBlocks P := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_left h2 h.readCost_nonneg
  linarith only [h1, h3]

/-! ### The constants -/

/-- The constant of the operator inequalities for one step. It is a product of all constants that occur. -/
def stepConst (q : ℕ) : ℝ := 40960 * blockConst q ^ 8 * ((q : ℝ) ^ (2 * 4) * (100 * smallSetC q 3))

/-- A larger constant in an upper bound for a nonnegative operator. -/
theorem le_smul_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : H →L[ℂ] H} (hS : 0 ≤ S) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (h : S ≤ c • T) : S ≤ d • T := by
  have h1 : 0 ≤ c⁻¹ • (c • T) := smul_nonneg (inv_nonneg.2 hc.le) (hS.trans h)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
  exact h.trans (smul_le_smul_of_nonneg_right hcd h1)

/-- **The operator inequalities for one step**, with explicit constants. -/
theorem stepBounds {q : ℕ} (hq : 2 ≤ q) :
    StepBounds q (gateL q) (stepConst q) (2 * smallSetB q 3)⁻¹ (smallSetB q 3) (1 / 1024) := by
  have hq1 : 1 ≤ q := by omega
  have hL := one_le_gateL (q := q) hq1
  have hb : GateAverageBound q (1 / 10) (gateL q) 0 1 := gateAverageBound_gateL hq
  have hL0 : 0 < gateL q := zero_lt_one.trans_le hL
  have hB := one_le_blockConst q
  have hS := one_le_smallSetC (q := q) hq1 3
  have hb1 := one_le_smallSetB q 3
  have hQ := one_le_pow_dim (q := q) hq1 4
  have hB0 : 0 < blockConst q := zero_lt_one.trans_le hB
  have hB8 : 1 ≤ blockConst q ^ 8 := one_le_pow₀ hB
  have hQS : 1 ≤ (q : ℝ) ^ (2 * 4) * (100 * smallSetC q 3) :=
    one_le_mul_of_one_le_of_one_le hQ (by linarith only [hS])
  have h8 : 40960 * blockConst q ^ 8 ≤ stepConst q :=
    le_mul_of_one_le_right (by linarith only [hB8]) hQS
  have h1 : blockConst q ≤ stepConst q :=
    (le_self_pow₀ hB (by norm_num)).trans ((by linarith only [hB8] : blockConst q ^ 8 ≤ _).trans h8)
  have h4 : blockConst q ^ 4 ≤ stepConst q :=
    (pow_le_pow_right₀ hB (by norm_num)).trans ((by linarith only [hB8] : blockConst q ^ 8 ≤ _).trans h8)
  have hm : (q : ℝ) ^ (2 * 4) * (100 * smallSetC q 3) ≤ stepConst q :=
    le_mul_of_one_le_left (zero_le_one.trans hQS) (by linarith only [hB8])
  have h5 : (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3 ≤ stepConst q := by
    refine le_trans ?_ hm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hS]) (zero_le_one.trans hQ)
  have h6 : √(10 * (10 * smallSetC q 3)) * (q : ℝ) ^ (2 * 4) ≤ stepConst q := by
    refine le_trans ?_ hm
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by linarith only [hS], ?_⟩) (zero_le_one.trans hQ)
    have h7 : 100 * smallSetC q 3 ≤ (100 * smallSetC q 3) ^ 2 := le_self_pow₀ (by linarith only [hS]) (by norm_num)
    linarith only [h7]
  refine
    { one_le_L := hL
      one_le_C := hB.trans h1
      c_pos := inv_pos.2 (by linarith only [hb1])
      c_le := inv_le_one_of_one_le₀ (by linarith only [hb1])
      one_le_b := hb1
      s₀_pos := by norm_num
      s₀_le := by norm_num
      start := ?_
      forget := ?_
      transport := ?_
      endMiddle := ?_
      middleMiddle := ?_ }
  · intro n t α _ _ B B' S S' hS hS0 hS' hS0' hd r hr
    refine le_smul_of_nonneg ?_ (pow_pos hB0 4) h4 (start_shiftRpow_le hq hL hb hS hS0 hS' hS0' hd hr)
    exact (isStarProjection_blockAvg_mul hd).isSelfAdjoint.conjugate_nonneg
      (shiftRpow_nonneg hL0.le (regionV_nonneg _) r)
  · intro n t α _ _ O S R hS hS0 hR r hr
    refine le_smul_of_nonneg ?_ hB0 h1 (forget_shiftRpow_le hq hL hb hS hS0 hR hr)
    exact mul_proj_nonneg (isStarProjection_blockAvg_mul hR) (shiftRpow_nonneg hL0.le (regionV_nonneg _) r)
      (Rqc.commute_shiftRpow (commute_blockAvg_mul_regionV O R) r)
  · intro n t α _ _ M D R T x y hMD hMR hDR hx hy hT s hs
    have J : JoinedBlocks M D R T x y := ⟨hMD, hMR, hDR, hx, hy, hT⟩
    have hBS := isBlockSystem_blockAvg (n := n) q t α
    have key := J.transport_le hBS hL0 hB hB (mergeP_mem _ _).1 (mergeP_mem _ _).2
      (norm_sq_blockAvg_gate_le hq α hMD hMR hDR hx hy)
      (fun hS hS0 hR r hr => site_shiftRpow_le hq hL hb hS hS0 hR hr)
      (fun hS hS0 hR r hr => forget_shiftRpow_le hq hL hb hS hS0 hR hr) hs
    have hC : 40960 * (blockConst q * blockConst q) ^ 4 * |s| ≤ stepConst q * |s| := by
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h8) (abs_nonneg s)
      ring
    exact key.trans (add_le_add (smul_le_smul_of_nonneg_right (add_le_add_right hC _) (J.mul_merged_nonneg hBS hL0 s))
      (smul_le_smul_of_nonneg_right (add_le_add_right hC _) (J.mul_splitAvg_nonneg hBS hL0 s)))
  · intro n t α _ _ x y r r' h τ s hτ hτs hs
    obtain ⟨-, -, hd1, hd2⟩ := four_sites h
    have hC0 : 0 < (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3 :=
      mul_pos (mul_pos (zero_lt_one.trans_le hQ) (by norm_num)) (zero_lt_one.trans_le hS)
    refine le_smul_of_nonneg ?_ hC0 h5 (end_middle_le hq1 hL hb h hτ hτs (hs.trans (by norm_num)))
    exact (isStarProjection_regionCE _).isSelfAdjoint.conjugate_nonneg
      ((commute_shiftRpow_regionV (Or.inr (Or.inr hd1)) _ _ _ _).mul_nonneg
        (shiftRpow_nonneg hL0.le (regionV_nonneg _) _) (shiftRpow_nonneg hL0.le (regionV_nonneg _) _))
  · intro n t α _ _ x y r r' h s hs0 hs
    obtain ⟨-, -, hd1, hd2⟩ := four_sites h
    have hC0 : 0 < √(10 * (10 * smallSetC q 3)) * (q : ℝ) ^ (2 * 4) :=
      mul_pos (Real.sqrt_pos.2 (by linarith only [hS])) (zero_lt_one.trans_le hQ)
    refine le_smul_of_nonneg ?_ hC0 h6 (middle_middle_le hq1 hL hb h hs0 (hs.trans (by norm_num)))
    exact (isStarProjection_regionCE _).isSelfAdjoint.conjugate_nonneg
      ((commute_shiftRpow_regionV (Or.inr (Or.inr hd1)) _ _ _ _).mul_nonneg
        (shiftRpow_nonneg hL0.le (regionV_nonneg _) _) (shiftRpow_nonneg hL0.le (regionV_nonneg _) _))

/-- The number that is added to the Casimir operators: the constant of the bound for the average over one gate. -/
def windowL (q : ℕ) : ℝ := gateL q

/-- The weight of the potential in the hypothesis on the state before the window. -/
def windowA (_q : ℕ) : ℝ := 1

/-- The exponent of the links. -/
def windowTau (q : ℕ) : ℝ := readTau (stepConst q) (2 * smallSetB q 3)⁻¹ (smallSetB q 3) (1 / 1024)

/-- The price of one block. -/
def windowC (q : ℕ) : ℝ := 1 + 24 * readCost (gateL q) (stepConst q)

/-- The number of classes of links. -/
def windowClasses (_q : ℕ) : ℕ := 5

/-- **Proposition B: the bound holds for every window**, with constants that depend on `q` only. -/
theorem oneWindowBound {q : ℕ} (hq : 2 ≤ q) : 1 ≤ windowL q ∧ GateAverageBound q (1 / 10) (windowL q) 0 1 ∧
    0 < windowA q ∧ windowA q ≤ 1 ∧ 0 < windowTau q ∧ windowTau q ≤ 1 ∧ 0 ≤ windowC q ∧
      OneWindowBound q (windowL q) (windowA q) (windowTau q) (windowC q) (windowClasses q) := by
  have h := stepBounds hq
  exact ⟨h.one_le_L, gateAverageBound_gateL hq, one_pos, le_rfl, h.readTau_pos, h.readTau_le,
    by linarith only [h.readCost_nonneg, show windowC q = 1 + 24 * readCost (gateL q) (stepConst q) from rfl],
    oneWindowBound_of_stepBounds hq h⟩

end StrongKDesign

end
