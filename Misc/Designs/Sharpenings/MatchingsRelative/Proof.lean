import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Misc.Designs.Sharpenings.LabelChain.TotalVariation
import Designs.Weak.Relative.SecondMoments.ChannelComparison
import Misc.Designs.Sharpenings.MatchingsRelative.BurnIn
import Misc.Designs.Sharpenings.MatchingsRelative.Giant
import Misc.Designs.Sharpenings.MatchingsRelative.Layer
import Misc.Designs.Sharpenings.MatchingsRelative.Parameters
import Misc.Designs.Sharpenings.MatchingsRelative.Statement

/-!
# Random perfect matchings, `k = 2`, relative error, at the sharp depth

## Main results

* `moment_of_kernel`: if every schedule touches all sites, two-sided relative bounds on the mean sign kernel are
  two-sided bounds on the two-copy channel.
* `abs_matchAvg_schedKernel_sub_le`: the mean sign kernel of `R + 1 + (t + 1)` random matchings has relative error at
  most `layerErr n q t r₀ R`.
* `relativeDesignMatchingsSharp`: `log (n/ε) / log ((q² + 1)/2)` random matchings, up to explicit lower-order terms,
  are a weak 2-design with relative error `ε`.

## Proof

The process on signed partitions (`tilt`) runs through the first `R + 1` layers. If it then has a part with at least
`n - 2 r₀` sites, the remaining `t + 1` layers bring the kernel to its limit (`matchAvg_kernel_giant_le` with the
majorant of `exists_dom_layers`). Otherwise the kernel is at most `4 ^ parts` times its limit, and these partitions have
small weight (`matchAvg_noGiant_le`).
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign

open private tilt tilt_append tilt_mono tilt_const_mul tilt_add tilt_h mean_tilt schedKernel_mulVec den_pos kernel_eq
  from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private isCPMap_mpMap mpMap_sub mpMap_smul mpMap_sum mem_untouched mean_kernel_parity from
  Designs.Weak.Relative.SecondMoments.ChannelComparison

variable {n : ℕ} {q : ℝ}

/-! ## From the sign kernel to the channel -/

/-- **From the sign kernel to the channel**, both sides, for schedules that touch every site. -/
theorem moment_of_kernel {q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) {ε : ℝ}
    (hu : ∀ ω, untouched (X.sched ω) = ∅)
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      |X.mean (fun S => schedKernel q (gateList S) σ τ) - sectorWeight q τ| ≤ ε * sectorWeight q τ) :
    X.MomentGe q (1 - ε) ∧ X.MomentLe q (1 + ε) := by
  have h1 : ∀ ω, (schedMoment (gateList (X.sched ω)) : OpMap n q) =
      mpMap fun σ τ => schedKernel q (gateList (X.sched ω)) σ τ := fun ω => schedMoment_eq_mpMap hq (hu ω)
  have h2 : X.channel q = mpMap fun σ τ => X.mean fun S => schedKernel q (gateList S) σ τ := by
    simp only [RandomSchedule.channel, h1, mpMap_smul, mpMap_sum, RandomSchedule.mean]
  constructor
  · rw [momentGe_iff hn hq, h2, haarMap, mpMap_smul, mpMap_sub]
    refine isCPMap_mpMap hq fun σ τ => ?_
    unfold sectorKernel
    split_ifs with hst
    · have h3 := (abs_le.1 (h σ τ hst)).1
      linarith only [h3]
    · rw [mean_kernel_parity hq X hst]
      simp
  · rw [momentLe_iff hn hq, h2, haarMap, mpMap_smul, mpMap_sub]
    refine isCPMap_mpMap hq fun σ τ => ?_
    unfold sectorKernel
    split_ifs with hst
    · have h3 := (abs_le.1 (h σ τ hst)).2
      linarith only [h3]
    · rw [mean_kernel_parity hq X hst]
      simp

/-! ## The kernel as a mean over the process -/

private theorem abs_matchAvg_le {T : ℕ} {F G : List (Edge n) → ℝ} (h : ∀ S, |F S| ≤ G S) :
    |matchAvg n T F| ≤ matchAvg n T G := by
  have h1 : matchAvg n T (fun S => -1 * G S) ≤ matchAvg n T F := matchAvg_mono fun σ => by
    have h2 := (abs_le.1 (h (matchSched σ))).1
    linarith only [h2]
  rw [matchAvg_const_mul] at h1
  exact abs_le.2 ⟨by linarith only [h1], matchAvg_mono fun σ => (abs_le.1 (h _)).2⟩

private theorem abs_tilt_le (hq : 1 < q) {G G' : SLab n → ℝ} (S : List (Edge n)) (X : SLab n)
    (h : ∀ Y : SLab n, Y.sgn = X.sgn → |G Y| ≤ G' Y) : |tilt q G S X| ≤ tilt q G' S X := by
  have h1 : tilt q (fun Y => -1 * G' Y) S X ≤ tilt q G S X := tilt_mono hq S X fun Y hY => by
    have h2 := (abs_le.1 (h Y hY)).1
    linarith only [h2]
  rw [tilt_const_mul] at h1
  exact abs_le.2 ⟨by linarith only [h1], tilt_mono hq S X fun Y hY => (abs_le.1 (h Y hY)).2⟩

private theorem tilt_const_mul_h (hq : 1 < q) (c : ℝ) (S : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => c * Y.h q) S X = c * X.h q :=
  (tilt_const_mul q c (SLab.h q) S X).trans (by rw [tilt_h hq])

/-- The deviation of the mean kernel from its limit, as a mean over the process. -/
private theorem kernel_sub_eq (hq : 1 < q) (T : ℕ) (σ τ : Config n) :
    matchAvg n T (fun S => schedKernel q (gateList S) σ τ) - sectorWeight q τ =
      sectorWeight q τ / (2 ^ n * piWeight q τ) * matchAvg n T fun S =>
        tilt q (fun Y => sectorMass n q (parity τ) * Y.g σ + -1 * Y.h q) S (SLab.init τ) := by
  have hD := den_pos hq τ
  have hs := sectorWeight_pos hq τ
  have h1 : ∀ S : List (Edge n),
      tilt q (fun Y => sectorMass n q (parity τ) * Y.g σ + -1 * Y.h q) S (SLab.init τ) =
        2 ^ n * piWeight q τ / sectorWeight q τ * schedKernel q (gateList S) σ τ - 2 ^ n * piWeight q τ := by
    intro S
    refine (tilt_add q (fun Y => sectorMass n q (parity τ) * Y.g σ) (fun Y => -1 * Y.h q) S (SLab.init τ)).trans ?_
    rw [kernel_eq hq, tilt_const_mul_h hq, SLab.init_h]
    unfold gateList
    ring
  have h2 : sectorWeight q τ / (2 ^ n * piWeight q τ) * (2 ^ n * piWeight q τ / sectorWeight q τ) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 ^ n * piWeight q τ) (sectorWeight q τ), div_self (mul_pos hs hD).ne']
  simp only [h1]
  rw [matchAvg_sub, matchAvg_const_mul, matchAvg_const, mul_sub, ← mul_assoc, h2, one_mul,
    div_mul_cancel₀ _ hD.ne']

/-- The mean kernel of `b` layers on the function of a signed partition, minus its limit. -/
private def dev (n : ℕ) (q : ℝ) (b : ℕ) (M : ℝ) (σ : Config n) (Y : SLab n) : ℝ :=
  matchAvg n b (fun S => M * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ) - Y.h q

/-- The process of `a + b` layers: the first `a` act on the partition, the last `b` on its function. -/
private theorem matchAvg_tilt_append (hq : 1 < q) (a b : ℕ) (M : ℝ) (σ : Config n) (X : SLab n) :
    matchAvg n (a + b) (fun S => tilt q (fun Y => M * Y.g σ + -1 * Y.h q) S X) =
      matchAvg n a fun S => tilt q (dev n q b M σ) S X := by
  have h1 : ∀ (S' : List (Edge n)) (Y : SLab n), tilt q (fun Y => M * Y.g σ + -1 * Y.h q) S' Y =
      M * (schedKernel q (S'.map toGate).reverse).mulVec Y.g σ - Y.h q := by
    intro S' Y
    refine (tilt_add q (fun Y => M * Y.g σ) (fun Y => -1 * Y.h q) S' Y).trans ?_
    have h2 : tilt q (fun Y => M * Y.g σ) S' Y = M * tilt q (fun Y => Y.g σ) S' Y :=
      tilt_const_mul q M (fun Y => Y.g σ) S' Y
    rw [h2, ← schedKernel_mulVec hq, tilt_const_mul_h hq]
    ring
  have h2 : ∀ S S' : List (Edge n), tilt q (fun Y => M * Y.g σ + -1 * Y.h q) (S ++ S') X =
      tilt q (fun Y => M * (schedKernel q (S'.map toGate).reverse).mulVec Y.g σ - Y.h q) S X := by
    intro S S'
    rw [tilt_append]
    exact congrArg (fun G => tilt q G S X) (funext (h1 S'))
  rw [matchAvg_append]
  refine congrArg (matchAvg n a) (funext fun S => ?_)
  simp only [h2]
  refine (mean_tilt (matchingSchedule n b) q
    (fun S' Y => M * (schedKernel q (S'.map toGate).reverse).mulVec Y.g σ - Y.h q) S X).trans ?_
  refine congrArg (fun G => tilt q G S X) (funext fun Y => ?_)
  change matchAvg n b (fun S' => M * (schedKernel q (S'.map toGate).reverse).mulVec Y.g σ - Y.h q) = _
  rw [matchAvg_sub, matchAvg_const]
  rfl

/-! ## The last `t + 1` layers -/

/-- The part of `layerErr` that comes from partitions with a giant part. -/
private def giantErr (n : ℕ) (q : ℝ) (t r₀ : ℕ) : ℝ :=
  4 * ((1 + 13 * (2 * (1 / (q ^ 2 + 1) + (16 * r₀ : ℕ) / (n - (16 * r₀ : ℕ)))) ^ (t - 1)) ^ (2 * r₀) - 1 +
      t * (1 / 4) ^ (2 * r₀) + (1 / 2) ^ (n - 2 * r₀))

private theorem one_le_base {m : ℕ} (hm : 20 * (q ^ 2 + 1) * m ≤ n - m) (j : ℕ) :
    1 ≤ 1 + 13 * (2 * (1 / (q ^ 2 + 1) + (m : ℝ) / (n - m))) ^ j := by
  have h0 : 0 ≤ (n : ℝ) - m := le_trans (by positivity) hm
  have h1 : 0 ≤ (m : ℝ) / (n - m) := div_nonneg (Nat.cast_nonneg m) h0
  have h2 : 0 ≤ 1 / (q ^ 2 + 1) := by positivity
  have h3 : 0 ≤ (2 * (1 / (q ^ 2 + 1) + (m : ℝ) / (n - m))) ^ j :=
    pow_nonneg (mul_nonneg zero_le_two (add_nonneg h2 h1)) j
  linarith only [h3]

private theorem two_mul_le {m : ℕ} (hq : 2 ≤ q) (hm : 20 * (q ^ 2 + 1) * m ≤ n - m) : 2 * m ≤ n := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (100 : ℝ) ≤ 20 * (q ^ 2 + 1) := by nlinarith only [hq]
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have h3 : 2 * (m : ℝ) ≤ n := by linarith only [h0, h2, hm]
  exact_mod_cast h3

/-- A partition with a giant part pays the weight `q²` for at most `2 r₀` sites, against a gain in `16 r₀` sites. -/
private theorem weight_le (hq : 2 ≤ q) {r₀ c : ℕ} (hc : c ≤ 2 * r₀) :
    (Real.sqrt (q ^ 2 + 2) / q ^ 2) ^ (16 * r₀) * (q ^ 2) ^ c ≤ (1 / 4) ^ (2 * r₀) := by
  have hQ : 4 ≤ q ^ 2 := by nlinarith only [hq]
  have hQ0 : 0 < q ^ 2 := by linarith only [hQ]
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.sqrt (q ^ 2 + 2) / q ^ 2 := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact div_nonneg (Real.sqrt_nonneg _) hQ0.le
  have hs : 0 ≤ q ^ 2 + 2 := by linarith only [hQ]
  have h1 : w ^ 2 * q ^ 2 ≤ 3 / 2 := by
    rw [hw, div_pow, Real.sq_sqrt hs, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hQ0 2)]
    linarith only [mul_nonneg hQ0.le (sub_nonneg.2 hQ)]
  have h2 : w ^ 2 ≤ 3 / 8 := by
    have h3 := mul_le_mul_of_nonneg_left hQ (sq_nonneg w)
    linarith only [h1, h3]
  have h3 : w ^ 16 * (q ^ 2) ^ 2 ≤ (1 / 4) ^ 2 :=
    calc w ^ 16 * (q ^ 2) ^ 2 = (w ^ 2 * q ^ 2) ^ 2 * (w ^ 2) ^ 6 := by ring
      _ ≤ (3 / 2) ^ 2 * (3 / 8) ^ 6 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (pow_le_pow_left₀ (sq_nonneg w) h2 6)
            (by positivity) (by norm_num)
      _ ≤ (1 / 4) ^ 2 := by norm_num
  calc w ^ (16 * r₀) * (q ^ 2) ^ c ≤ w ^ (16 * r₀) * (q ^ 2) ^ (2 * r₀) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hQ]) hc) (pow_nonneg hw0 _)
    _ = (w ^ 16 * (q ^ 2) ^ 2) ^ r₀ := by rw [pow_mul w, pow_mul (q ^ 2), mul_pow]
    _ ≤ ((1 / 4) ^ 2) ^ r₀ := pow_le_pow_left₀ (by positivity) h3 r₀
    _ = (1 / 4) ^ (2 * r₀) := (pow_mul _ _ _).symm

private theorem dev_giant_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {t r₀ : ℕ} (ht : 1 ≤ t) (hr : 21 * r₀ ≤ n)
    (hm : 20 * (q ^ 2 + 1) * (16 * r₀ : ℕ) ≤ n - (16 * r₀ : ℕ)) (σ : Config n) (Y : SLab n)
    (hσ : parity σ = Y.sgn) {g : Fin n} (hg : n - 2 * r₀ ≤ (Y.fib g).card) :
    |dev n q (t + 1) (sectorMass n q Y.sgn) σ Y| ≤ giantErr n q t r₀ * Y.h q := by
  unfold dev
  obtain ⟨Φ, h1, h2, h3⟩ := exists_dom_layers hq hn σ ht (two_mul_le hq hm) hm
  refine (matchAvg_kernel_giant_le hq (by omega) Y g hg σ hσ h1 h2).trans
    (mul_le_mul_of_nonneg_right ?_ (Y.h_nonneg (by linarith only [hq])))
  have hU : (univ \ Y.fib g).card ≤ 2 * r₀ := by
    have h := card_sdiff_add_card_inter univ (Y.fib g)
    rw [univ_inter, card_univ, Fintype.card_fin] at h
    omega
  have h4 := h3 (univ \ Y.fib g)
  have h5 := pow_le_pow_right₀ (one_le_base hm (t - 1)) hU
  have h6 := mul_le_mul_of_nonneg_left (weight_le hq hU) (Nat.cast_nonneg (α := ℝ) t)
  rw [← mul_assoc] at h6
  have h7 : q⁻¹ ^ (n - 2 * r₀) ≤ (1 / 2) ^ (n - 2 * r₀) := by
    refine pow_le_pow_left₀ (inv_nonneg.2 (by linarith only [hq])) ?_ _
    rw [one_div]
    exact inv_anti₀ two_pos hq
  unfold giantErr
  linarith only [h4, h5, h6, h7]

private theorem dev_noGiant_le (hq : 2 ≤ q) (T : ℕ) (σ : Config n) (Y : SLab n) :
    |dev n q T (sectorMass n q Y.sgn) σ Y| ≤ 4 ^ Y.parts * Y.h q := by
  have hq1 : 1 < q := by linarith only [hq]
  have hh := Y.h_nonneg hq1
  have hS0 : 0 ≤ sectorMass n q Y.sgn := sum_nonneg fun y _ => (piWeight_pos hq1 y).le
  have hS1 : sectorMass n q Y.sgn ≤ 1 := by
    rw [SLab.sectorMass_eq hq1 Y.sgn_cases]
    have hi : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
    have h3 : q⁻¹ ^ n ≤ 1 := pow_le_one₀ hi (inv_le_one_of_one_le₀ hq1.le)
    have h4 : 0 ≤ q⁻¹ ^ n := pow_nonneg hi n
    rcases Y.sgn_cases with h | h <;> rw [h] <;> linarith only [h3, h4]
  have hg : ∀ y, Y.g y ≤ 4 ^ Y.parts * Y.h q := fun y => by
    refine (Y.g_le_pow_mul_h hq1 y).trans (mul_le_mul_of_nonneg_right ?_ hh)
    refine pow_le_pow_left₀ (div_nonneg (by linarith only [hq]) (by linarith only [hq])) ?_ _
    rw [div_le_iff₀ (by linarith only [hq])]
    linarith only [hq]
  have hK0 : ∀ R : List (Gate n), 0 ≤ (schedKernel q R).mulVec Y.g σ := fun R => by
    change 0 ≤ ∑ y, schedKernel q R σ y * Y.g y
    exact sum_nonneg fun y _ => mul_nonneg (schedKernel_nonneg hq1 R σ y) (Y.g_nonneg y)
  have hK1 : ∀ R : List (Gate n), (schedKernel q R).mulVec Y.g σ ≤ 4 ^ Y.parts * Y.h q := fun R =>
    calc (schedKernel q R).mulVec Y.g σ = ∑ y, schedKernel q R σ y * Y.g y := rfl
      _ ≤ ∑ y, schedKernel q R σ y * (4 ^ Y.parts * Y.h q) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (schedKernel_nonneg hq1 R σ y)
      _ = 4 ^ Y.parts * Y.h q := by rw [← sum_mul, sum_schedKernel hq1, one_mul]
  have h1 : 0 ≤ matchAvg n T fun S =>
      sectorMass n q Y.sgn * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ :=
    matchAvg_nonneg fun S => mul_nonneg hS0 (hK0 _)
  have h2 : matchAvg n T (fun S => sectorMass n q Y.sgn * (schedKernel q (S.map toGate).reverse).mulVec Y.g σ) ≤
      matchAvg n T fun _ => 4 ^ Y.parts * Y.h q :=
    matchAvg_mono fun _ => (mul_le_of_le_one_left (hK0 _) hS1).trans (hK1 _)
  rw [matchAvg_const] at h2
  have h3 : Y.h q ≤ 4 ^ Y.parts * Y.h q := le_mul_of_one_le_left hh (one_le_pow₀ (by norm_num))
  unfold dev
  exact abs_le.2 ⟨by linarith only [h1, h3], by linarith only [h2, hh]⟩

/-! ## The theorem -/

/-- The bound on the kernel for partitions without a giant part, and `0` for the others. -/
private def noGiant (q : ℝ) (r₀ : ℕ) (Y : SLab n) : ℝ :=
  if ∃ k, n - 2 * r₀ ≤ (Y.fib k).card then 0 else 4 ^ Y.parts * Y.h q

/-- **The mean sign kernel** of `R + 1 + (t + 1)` random matchings has relative error at most `layerErr n q t r₀ R`. -/
theorem abs_matchAvg_schedKernel_sub_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {t r₀ : ℕ} (R : ℕ) (ht : 1 ≤ t)
    (hr : 21 * r₀ ≤ n) (hm : 20 * (q ^ 2 + 1) * (16 * r₀ : ℕ) ≤ n - (16 * r₀ : ℕ)) (σ τ : Config n)
    (h : parity σ = parity τ) :
    |matchAvg n (R + 1 + (t + 1)) (fun S => schedKernel q (gateList S) σ τ) - sectorWeight q τ| ≤
      layerErr n q t r₀ R * sectorWeight q τ := by
  have hq1 : 1 < q := by linarith only [hq]
  have hD := den_pos hq1 τ
  have hs := sectorWeight_pos hq1 τ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + 7 * n + Real.exp (7 * n * (1 - pPrime q / 4) ^ R)) * (9 / 10) ^ r₀ := ⟨_, rfl⟩
  have hsum : layerErr n q t r₀ R = giantErr n q t r₀ + c := by
    rw [hc]
    rfl
  have hG : 0 ≤ giantErr n q t r₀ := by
    have h1 := pow_le_pow_right₀ (one_le_base hm (t - 1)) (Nat.zero_le (2 * r₀))
    rw [pow_zero] at h1
    have h2 : 0 ≤ (t : ℝ) * (1 / 4) ^ (2 * r₀) := by positivity
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ (n - 2 * r₀) := by positivity
    unfold giantErr
    linarith only [h1, h2, h3]
  -- the deviation after the burn-in, for each partition in the sector of `τ`
  have hdev : ∀ Y : SLab n, Y.sgn = (SLab.init τ).sgn →
      |dev n q (t + 1) (sectorMass n q (parity τ)) σ Y| ≤ giantErr n q t r₀ * Y.h q + noGiant q r₀ Y := by
    intro Y hY
    have hY' : Y.sgn = parity τ := hY
    rw [← hY']
    unfold noGiant
    split_ifs with hg
    · obtain ⟨k, hk⟩ := hg
      rw [add_zero]
      exact dev_giant_le hq hn hn2 ht hr hm σ Y (h.trans hY'.symm) hk
    · exact (dev_noGiant_le hq (t + 1) σ Y).trans
        (le_add_of_nonneg_left (mul_nonneg hG (Y.h_nonneg hq1)))
  have h0 : ∀ S : List (Edge n), |tilt q (dev n q (t + 1) (sectorMass n q (parity τ)) σ) S (SLab.init τ)| ≤
      tilt q (fun Y => giantErr n q t r₀ * Y.h q + noGiant q r₀ Y) S (SLab.init τ) := fun S =>
    abs_tilt_le hq1 S (SLab.init τ) hdev
  have h1 := abs_matchAvg_le (T := R + 1) h0
  have h2 : ∀ S : List (Edge n), tilt q (fun Y => giantErr n q t r₀ * Y.h q + noGiant q r₀ Y) S (SLab.init τ) =
      giantErr n q t r₀ * (2 ^ n * piWeight q τ) + tilt q (noGiant q r₀) S (SLab.init τ) := by
    intro S
    refine (tilt_add q (fun Y => giantErr n q t r₀ * Y.h q) (noGiant q r₀) S (SLab.init τ)).trans ?_
    rw [tilt_const_mul_h hq1, SLab.init_h]
  have h3 : matchAvg n (R + 1) (fun S => tilt q (noGiant q r₀) S (SLab.init τ)) ≤ c * (2 ^ n * piWeight q τ) := by
    rw [hc]
    exact matchAvg_noGiant_le hq hn hn2 hr R τ
  simp only [h2] at h1
  rw [matchAvg_add, matchAvg_const (giantErr n q t r₀ * (2 ^ n * piWeight q τ))] at h1
  rw [kernel_sub_eq hq1, matchAvg_tilt_append hq1 (R + 1) (t + 1), abs_mul, abs_of_pos (div_pos hs hD), hsum]
  calc _ ≤ sectorWeight q τ / (2 ^ n * piWeight q τ) *
        ((giantErr n q t r₀ + c) * (2 ^ n * piWeight q τ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, h3]) (div_pos hs hD).le
    _ = (giantErr n q t r₀ + c) * sectorWeight q τ := by rw [mul_left_comm, div_mul_cancel₀ _ hD.ne']

private theorem untouched_matchSched (hn : Even n) {T : ℕ} (hT : 0 < T) (σ : Fin T → Equiv.Perm (Fin n)) :
    untouched (matchSched σ) = ∅ := by
  refine eq_empty_of_forall_notMem fun k hk => ?_
  obtain ⟨e, he, h⟩ := exists_mem_matchLayer hn (σ ⟨0, hT⟩) k
  have hmem : e ∈ matchSched σ := List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨0, hT⟩, rfl⟩, he⟩
  have h1 := mem_untouched.1 hk e hmem
  exact h.elim h1.1 h1.2

/-- **Random perfect matchings, two queries, relative error, at the sharp depth**: `log (n/ε) / log ((q² + 1)/2)`
layers up to explicit lower-order terms. -/
theorem relativeDesignMatchingsSharp : RelativeDesignMatchingsSharp := by
  intro n q T _ ε hq hn2 hn hε hε1 h1 h2
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨t, r₀, R, ht, hr, hm, rfl, hB⟩ := exists_layerErr_le hq' hn2 hε hε1 h1 h2
  refine (isRelativeDesign_scheduleLaw_iff (by omega) _ 2 ε).2
    ((moment_iff_weakRelLe (q := q) (by omega) _ ε).1 (moment_of_kernel (by omega) hq _
      (fun ω => untouched_matchSched hn (T := R + 1 + (t + 1)) (by omega) ω) fun σ τ h => ?_))
  exact (abs_matchAvg_schedKernel_sub_le hq' hn hn2 R ht hr hm σ τ h).trans
    (mul_le_mul_of_nonneg_right hB (sectorWeight_pos (by linarith only [hq']) τ).le)

end StrongDesign

end
