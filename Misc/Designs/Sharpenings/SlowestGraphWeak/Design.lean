import Designs.Operational.Strong
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Misc.Designs.Sharpenings.PairsRelative.Proof
import Misc.Designs.Sharpenings.SlowestGraphWeak.EdgeMean

/-!
# From the number of blocks to weak relative error

`T` random gates with edge law `w` are a weak 2-design with relative error `ε` if the mean of `(16 λ²)^(N - 1)` after
`T` gates is at most `1 + ε` from every signed partition. Here `N` is the number of blocks of the process on signed
partitions and `λ = twirlConst q = q² (q² + 1)/2`. The circuit has no one-site gates. The proof is the one of
`relativeDesignPairsSharp` (`Misc/Designs/Sharpenings/PairsRelative/Proof.lean`) for a general edge law:

* A site that no gate touches costs a factor `λ` in the completely positive order (`momentLe_of_kernel`). It is a block
  of its own at the end of the process, so these factors are at most `λ^(2 (N - 1))`. This gives the upper side.
* The lower side of the error follows from the probability of ending with one block, which is at least
  `2 - E (16 λ²)^(N - 1)`.

## Main results

* `isRelativeDesign_of_edgeMean`: the bound on the mean of `(16 λ²)^(N - 1)` gives a weak 2-design.
* `one_le_twirlConst`, `one_le_blockCoeff`: `λ ≥ 1` and `16 λ² - 1 ≥ 1`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraphWeak

open BlockEquilibration StrongKDesign
open ApproxDesign (IsRelativeDesign randomEdgeLaw)

open private tilt tilt_const_mul mean_mul_const oneG den_pos kernel_eq from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private mem_untouched from Designs.Weak.Relative.SecondMoments.ChannelComparison
open private tilt_mono_untouched final_le from Misc.Designs.Sharpenings.PairsRelative.Proof

variable {n q T : ℕ} {w : Edge n → ℝ} {ε : ℝ}

/-! ## The process of a circuit of random edges -/

private theorem mean_randomEdges_tilt_eq (Q : ℝ) (G : SLab n → ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (X : SLab n) :
    (randomEdges w h0 h1 T).mean (fun S => tilt Q G S X) = (edgeMean Q w)^[T] G X := by
  induction T generalizing X with
  | zero => exact RandomSchedule.mean_concat_nil _
  | succ T ih =>
    have e : ∀ e : Edge n, (randomEdges w h0 h1 T).mean (fun S => tilt Q G (e :: S) X) =
        gateMean Q ((edgeMean Q w)^[T] G) e X := fun e => by
      simp only [tilt, gateMean]
      split_ifs
      · exact ih X
      · simp only [RandomSchedule.mean_add, RandomSchedule.mean_const_mul, ih]
    rw [Function.iterate_succ_apply', randomEdges, List.replicate_succ, RandomSchedule.mean_concat_cons]
    exact sum_congr rfl fun e' _ => congrArg _ (e e')

/-- The mean of the process over `T` independent random edges is `T` steps of `edgeMean`. -/
private theorem mean_iidSchedule_tilt (Q : ℝ) (G : SLab n → ℝ) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) (T : ℕ) (X : SLab n) :
    (StrongKDesign.iidSchedule w h0 h1 T).mean (fun S => tilt Q G S X) = (edgeMean Q w)^[T] G X :=
  calc (StrongKDesign.iidSchedule w h0 h1 T).mean (fun S => tilt Q G S X)
      = ∑ S : Fin T → Edge n, schedWeight w S * tilt Q G (List.ofFn S) X := rfl
    _ = (randomEdges w h0 h1 T).mean (fun S => tilt Q G S X) :=
        (Boundary.mean_concat_edgeBlock w h0 h1 T fun S => tilt Q G S X).symm
    _ = (edgeMean Q w)^[T] G X := mean_randomEdges_tilt_eq Q G w h0 h1 T X

/-! ## One circuit and one state -/

/-- The factor `λ` for an untouched site is at least `1`. -/
theorem one_le_twirlConst (hq : 2 ≤ q) : 1 ≤ twirlConst q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  unfold twirlConst
  nlinarith only [h4]

/-- The coefficient in the exponential of the number of blocks is at least `1`. -/
theorem one_le_blockCoeff (hq : 2 ≤ q) : 1 ≤ 16 * twirlConst q ^ 2 - 1 := by
  have hl := one_le_twirlConst hq
  nlinarith only [hl]

/-- The sign kernel of one circuit, with the factor for the untouched sites, is at most the process. -/
private theorem kernel_le_tilt (hn : 2 ≤ n) (hq : 2 ≤ q) {σ τ : Config n} (h : parity σ = parity τ)
    (S : List (Edge n)) :
    twirlConst q ^ (untouched S).card * schedKernel q (gateList S) σ τ *
        ((sectorWeight q τ)⁻¹ * (2 ^ n * piWeight q τ)) ≤
      tilt q (powParts q (16 * twirlConst q ^ 2 - 1)) S (SLab.init τ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith only [hq']
  have h3 := tilt_mono_untouched hq1 (untouched S) (parity τ)
    (G := fun Y => twirlConst q ^ (untouched S).card * (sectorMass n q (parity τ) * Y.g σ))
    (G' := powParts q (16 * twirlConst q ^ 2 - 1)) (fun Y hY hU => by
      have h2 := final_le hq' (one_le_twirlConst hq) hn σ (untouched S) Y (h.trans hY.symm) hU
      rwa [hY] at h2) S (Subset.refl _) (SLab.init τ) (SLab.init_sgn τ) fun k _ i hi => hi
  rw [tilt_const_mul, kernel_eq hq1] at h3
  refine le_trans (le_of_eq ?_) h3
  unfold gateList
  ring

/-- With `C = 16 λ² ≥ 2`, the indicator of one block is at least `2 - C^(N - 1)`. -/
private theorem two_h_sub_le (hn : 1 ≤ n) (hq : 2 ≤ q) (Y : SLab n) :
    2 * Y.h q + -1 * powParts q (16 * twirlConst q ^ 2 - 1) Y ≤ oneG q Y := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have ha := one_le_blockCoeff hq
  obtain ⟨a, hae⟩ : ∃ a, a = 16 * twirlConst q ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hae] at ha ⊢
  have hY := Y.h_nonneg hq1
  have hp := Y.one_le_parts hn
  unfold oneG powParts
  split_ifs with h
  · rw [h, Nat.sub_self, pow_zero]
    linarith only
  · have h3 : (2 : ℝ) ≤ (1 + a) ^ (Y.parts - 1) := by
      calc (2 : ℝ) ≤ (1 + a) ^ 1 := by linarith only [ha]
        _ ≤ (1 + a) ^ (Y.parts - 1) := pow_le_pow_right₀ (by linarith only [ha]) (by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 hY
    linarith only [h4]

/-! ## The two sides of the error -/

/-- The probability of ending with one block, times the weight of the starting state, is at least `1 - ε` times that
weight. -/
private theorem iterate_oneG_ge (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {X : SLab n}
    (hX : (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) X ≤ (1 + ε) * X.h q) :
    (1 - ε) * X.h q ≤ (edgeMean q w)^[T] (oneG q) X := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn1 : 1 ≤ n := by omega
  have h5 : (fun Y : SLab n => 2 * Y.h q + -1 * powParts q (16 * twirlConst q ^ 2 - 1) Y) ≤
      (oneG q : SLab n → ℝ) := fun Y => two_h_sub_le hn1 hq Y
  have h2 : (edgeMean q w)^[T] (fun Y : SLab n => 2 * Y.h q + -1 * powParts q (16 * twirlConst q ^ 2 - 1) Y) X ≤
      (edgeMean q w)^[T] (oneG q) X :=
    (edgeMean_monotone hq' h0).iterate T h5 X
  have h3 : (edgeMean q w)^[T] (fun Y : SLab n => 2 * Y.h q + -1 * powParts q (16 * twirlConst q ^ 2 - 1) Y) X =
      2 * (edgeMean q w)^[T] (SLab.h q) X +
        -1 * (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) X :=
    congrFun (edgeMean_iterate_add_mul (q : ℝ) 2 (-1) w (SLab.h q) (powParts q (16 * twirlConst q ^ 2 - 1)) T) X
  have h4 : (edgeMean q w)^[T] (SLab.h q) X = X.h q := congrFun (edgeMean_iterate_h hq' h1 T) X
  rw [h3, h4] at h2
  linarith only [h2, hX]

private theorem momentGe_of_edgeMean (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (hX : ∀ X : SLab n, (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) X ≤ (1 + ε) * X.h q) :
    (StrongKDesign.iidSchedule w h0 h1 T).MomentGe q (1 - ε) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine momentGe_of_kernel (by omega) hq (StrongKDesign.iidSchedule w h0 h1 T) (onePartProb q)
    (fun S σ τ h => onePartProb_mul_le hq1 S h) (fun S hS τ => ?_) fun τ => ?_
  · obtain ⟨k, hk⟩ := hS
    have hk := mem_untouched.1 hk
    exact onePartProb_eq_zero _ hn (fun e he => ⟨(hk e he).1.symm, (hk e he).2.symm⟩) τ
  have hD := den_pos hq1 τ
  have h4 : (StrongKDesign.iidSchedule w h0 h1 T).mean (fun S => onePartProb q S τ) =
      (edgeMean q w)^[T] (oneG q) (SLab.init τ) / (2 ^ n * piWeight q τ) := by
    simp only [onePartProb, div_eq_mul_inv, mean_mul_const]
    rw [mean_iidSchedule_tilt]
  rw [h4, le_div_iff₀ hD, ← SLab.init_h]
  exact iterate_oneG_ge hn hq h0 h1 (hX (SLab.init τ))

private theorem momentLe_of_edgeMean (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (hX : ∀ X : SLab n, (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) X ≤ (1 + ε) * X.h q) :
    (StrongKDesign.iidSchedule w h0 h1 T).MomentLe q (1 + ε) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  refine momentLe_of_kernel (by omega) hq (StrongKDesign.iidSchedule w h0 h1 T) fun σ τ h => ?_
  have hD := den_pos hq1 τ
  have hs := sectorWeight_pos hq1 τ
  have h3 := (StrongKDesign.iidSchedule w h0 h1 T).mean_mono (kernel_le_tilt hn hq h)
  rw [mean_mul_const, mean_iidSchedule_tilt] at h3
  have h4 := h3.trans (hX (SLab.init τ))
  rw [SLab.init_h, ← mul_assoc] at h4
  have h5 := le_of_mul_le_mul_right h4 hD
  rwa [← div_eq_mul_inv, div_le_iff₀ hs] at h5

/-- **Weak relative error from the number of blocks.** If the mean of `(16 λ²)^(N - 1)` after `T` random gates is at
most `1 + ε` from every signed partition, `N` the number of blocks, then `T` random gates with the edge law `w` are a
weak 2-design with relative error `ε`. -/
theorem isRelativeDesign_of_edgeMean (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (hX : ∀ X : SLab n, (edgeMean q w)^[T] (powParts q (16 * twirlConst q ^ 2 - 1)) X ≤ (1 + ε) * X.h q) :
    IsRelativeDesign (randomEdgeLaw q w T) 2 ε := by
  rw [← ApproxDesign.scheduleLaw_iidSchedule w h0 h1 T]
  exact (isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).2
    ((moment_iff_weakRelLe (q := q) (by omega) _ ε).1
      ⟨momentGe_of_edgeMean hn hq h0 h1 hX, momentLe_of_edgeMean hn hq h0 h1 hX⟩)

end StrongDesign.SlowestGraphWeak

end
