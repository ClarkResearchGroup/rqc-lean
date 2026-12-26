import Designs.Weak.Relative.SecondMoments.CriterionProof
import Designs.Weak.Relative.SecondMoments.Matchings
import Misc.Designs.Sharpenings.MatchingsRelative.CutAverage
import Misc.Designs.Sharpenings.MatchingsRelative.MatchingAverage
import Misc.Designs.Sharpenings.MatchingsRelative.Parameters

/-!
# Random perfect matchings, relative error: the burn-in

After `R + 1` random perfect matchings, the process on signed partitions has a part with at least `n - 2 r₀` sites,
except for a contribution that decays like `(9/10)^r₀`.

## Main results

* `matchAvg_noGiant_le`: the mean of `4^parts`, with the weight `h`, over the partitions without such a part is at most
  `(1 + 7 n + exp (7 n (1 - γ/4)^R)) (9/10)^r₀` times the weight of the start, `γ = ((q - 1)/(q + 1))²`.

## Proof

Without such a part `4^parts ≤ 8^parts · cutAvg`, and one layer brings the mean of `8^parts · cutAvg` below
`(9/10)^r₀ 8^parts`, because the sets in the window of `cutAvg` have more than `r₀` and fewer than `n - r₀` sites
(`permAvg_pow_cnt_le`). The mean of `8^parts` after the first `R` layers is that of the relative-error criterion.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration StrongKDesign Real

open private tilt tilt_append tilt_mono tilt_const_mul tilt_add tilt_h mean_tilt pot mean_tilt_pot_le from
  Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private blockRate from Designs.Weak.Relative.SecondMoments.CriterionProof

variable {n : ℕ} {q : ℝ}

/-! ## One layer -/

private theorem mean_matchingBlock_eq (f : List (Edge n) → ℝ) :
    (matchingBlock n).mean f = permAvg n fun v => f (matchLayer v) := by
  unfold permAvg
  rw [Finset.mul_sum]
  change ∑ v : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * f (matchLayer v) = _
  exact Finset.sum_congr rfl fun v _ => by rw [one_div]

/-- The number of gates of a matching across `A` is at most the number of sites outside `A`. -/
private theorem cnt_add_card_le (v : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    cnt A (matchLayer v) + A.card ≤ n := by
  have h := cnt_matchLayer_le v Aᶜ
  have e : cnt Aᶜ (matchLayer v) = cnt A (matchLayer v) := by
    unfold cnt
    refine List.countP_congr fun g _ => ?_
    by_cases x : g.1.1 ∈ A <;> by_cases y : g.1.2 ∈ A <;> simp [x, y]
  have hA : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  rw [e, Finset.card_compl, Fintype.card_fin] at h
  omega

private theorem permAvg_cutWt_le (hq : 2 ≤ q) (hn : Even n) {r₀ : ℕ} (hr : 21 * r₀ ≤ n) (A : Finset (Fin n)) :
    permAvg n (fun v => cutWt (2 * r₀) (1 - pPrime q) (matchLayer v) A) ≤ (9 / 10) ^ r₀ := by
  have h0 : 0 ≤ 1 - pPrime q := sub_nonneg.2 (pPrime_le_one (by linarith only [hq]))
  by_cases hA : r₀ < A.card ∧ A.card + r₀ < n
  · refine le_trans (permAvg_mono fun v => ?_)
      (permAvg_pow_cnt_le hn h0 (by linarith only [one_ninth_le_pPrime hq]) hr A hA.1 hA.2)
    unfold cutWt
    split_ifs
    · exact le_rfl
    · exact pow_nonneg h0 _
  · have e : (fun v : Equiv.Perm (Fin n) => cutWt (2 * r₀) (1 - pPrime q) (matchLayer v) A) = fun _ => 0 := by
      funext v
      have h1 := cnt_matchLayer_le v A
      have h2 := cnt_add_card_le v A
      unfold cutWt
      split_ifs with h
      · exfalso
        omega
      · rfl
    rw [e, permAvg_const]
    positivity

/-- One layer brings the mean of `8^parts · cutAvg` below `(9/10)^r₀ 8^parts`. -/
private theorem permAvg_tilt_cutAvg_le (hq : 2 ≤ q) (hn : Even n) {r₀ : ℕ} (hr : 21 * r₀ ≤ n) (X : SLab n) :
    permAvg n (fun v => tilt q (fun Y => 8 ^ Y.parts * cutAvg (2 * r₀) (1 - pPrime q) [] Y * Y.h q)
      (matchLayer v) X) ≤ (9 / 10) ^ r₀ * (8 ^ X.parts * X.h q) := by
  have hq1 : 1 < q := by linarith only [hq]
  have h1 : permAvg n (fun v => cutAvg (2 * r₀) (1 - pPrime q) (matchLayer v) X) ≤ (9 / 10) ^ r₀ := by
    unfold cutAvg
    rw [permAvg_const_mul, permAvg_sum]
    calc _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _D : Finset (Fin n), (9 / 10 : ℝ) ^ r₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => permAvg_cutWt_le hq hn hr _) (by positivity)
      _ = (9 / 10) ^ r₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  calc _ ≤ permAvg n (fun v => 8 ^ X.parts * X.h q * cutAvg (2 * r₀) (1 - pPrime q) (matchLayer v) X) :=
        permAvg_mono fun v => (tilt_cutAvg_le hq1 _ (matchLayer_pairwise v) X).trans (le_of_eq (by ring))
    _ = 8 ^ X.parts * X.h q * permAvg n (fun v => cutAvg (2 * r₀) (1 - pPrime q) (matchLayer v) X) :=
        permAvg_const_mul _ _
    _ ≤ 8 ^ X.parts * X.h q * (9 / 10) ^ r₀ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) (X.h_nonneg hq1))
    _ = _ := mul_comm _ _

/-- The last layer of the burn-in, for the partitions without a part of `n - 2 r₀` sites. -/
private theorem permAvg_tilt_noGiant_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {r₀ : ℕ} (hr : 21 * r₀ ≤ n)
    (X : SLab n) :
    permAvg n (fun v => tilt q (fun Y => if ∃ k, n - 2 * r₀ ≤ (Y.fib k).card then 0 else 4 ^ Y.parts * Y.h q)
      (matchLayer v) X) ≤ (9 / 10) ^ r₀ * (8 ^ X.parts * X.h q) := by
  have hq1 : 1 < q := by linarith only [hq]
  have hx : 0 ≤ 1 - pPrime q := sub_nonneg.2 (pPrime_le_one hq1)
  refine (permAvg_mono fun v => tilt_mono hq1
    (G' := fun Y => 8 ^ Y.parts * cutAvg (2 * r₀) (1 - pPrime q) [] Y * Y.h q) _ X fun Y _ => ?_).trans
    (permAvg_tilt_cutAvg_le hq hn hr X)
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (by positivity) ?_) (Y.h_nonneg hq1)
    unfold cutAvg cutWt
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => ?_)
    split_ifs
    · exact pow_nonneg hx _
    · exact le_rfl
  · exact mul_le_mul_of_nonneg_right
      (four_pow_parts_le (by omega) _ Y fun k => not_le.1 fun hk => h ⟨k, hk⟩) (Y.h_nonneg hq1)

/-! ## The first layers -/

/-- The mean of `8^parts` after `R` layers. -/
private theorem matchAvg_tilt_pow_parts_le (hq : 2 ≤ q) (hn2 : 2 ≤ n) (R : ℕ) (τ : Config n) :
    matchAvg n R (fun S => tilt q (fun Y => 8 ^ Y.parts * Y.h q) S (SLab.init τ)) ≤
      (1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (2 ^ n * piWeight q τ) := by
  have hq1 : 1 < q := by linarith only [hq]
  have hW : 0 ≤ 2 ^ n * piWeight q τ := by
    rw [← SLab.init_h]
    exact SLab.h_nonneg hq1 _
  -- `8^p = pot 7 p + 1 + 7 p` and `p ≤ n`
  have h8 : ∀ S : List (Edge n), tilt q (fun Y => 8 ^ Y.parts * Y.h q) S (SLab.init τ) ≤
      tilt q (fun Y => pot 7 Y.parts * Y.h q) S (SLab.init τ) + (1 + 7 * n) * (2 ^ n * piWeight q τ) := by
    intro S
    rw [← SLab.init_h, ← tilt_h hq1 S, ← tilt_const_mul, ← tilt_add]
    refine tilt_mono hq1 S _ fun Y _ => ?_
    have hp : Y.parts ≤ n := (Finset.card_le_univ (univ.image Y.l)).trans_eq (Fintype.card_fin n)
    have hp' : (Y.parts : ℝ) ≤ n := by exact_mod_cast hp
    have h1 := mul_le_mul_of_nonneg_right hp' (Y.h_nonneg hq1)
    have h2 : (8 : ℝ) ^ Y.parts = pot 7 Y.parts + 1 + 7 * Y.parts := by
      change _ = ((1 + 7 : ℝ) ^ Y.parts - 1 - 7 * Y.parts) + 1 + 7 * Y.parts
      rw [show (1 + 7 : ℝ) = 8 by norm_num]
      ring
    change 8 ^ Y.parts * Y.h q ≤ pot 7 Y.parts * Y.h q + (1 + 7 * n) * Y.h q
    rw [h2]
    linarith only [h1]
  have hpot : matchAvg n R (fun S => tilt q (fun Y => pot 7 Y.parts * Y.h q) S (SLab.init τ)) ≤
      pot (7 * (1 - pPrime q / 4) ^ R) n * (2 ^ n * piWeight q τ) := by
    have h := mean_tilt_pot_le (κ := 1 / 2) hq1 (by omega) (by norm_num) (blockRate hq (by norm_num) (by norm_num))
      (show (0 : ℝ) ≤ 7 by norm_num) (List.replicate R (matchingBlock n)) R
      (countBlocks_replicate (P := fun B => B.CrossesJointly (1 / 2)) (B := matchingBlock n)
        (RandomSchedule.crossesJointly_of_le_crossingRate (half_le_crossingRate_matchingBlock n)) R).ge (SLab.init τ)
    rwa [mean_concat_matchingBlock, SLab.init_parts, SLab.init_h,
      show 1 - 1 / 2 * pPrime q / 2 = 1 - pPrime q / 4 by ring] at h
  have hexp : pot (7 * (1 - pPrime q / 4) ^ R) n ≤ exp (7 * n * (1 - pPrime q / 4) ^ R) := by
    have hb : 0 ≤ 7 * (1 - pPrime q / 4) ^ R :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith only [pPrime_le_one hq1]) R)
    rw [show 7 * (n : ℝ) * (1 - pPrime q / 4) ^ R = n * (7 * (1 - pPrime q / 4) ^ R) by ring]
    generalize 7 * (1 - pPrime q / 4) ^ R = b at hb ⊢
    have h1 : (1 + b) ^ n ≤ exp (n * b) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith only [hb]) (by linarith only [Real.add_one_le_exp b]) n
    have h2 : 0 ≤ b * n := mul_nonneg hb (Nat.cast_nonneg n)
    change (1 + b) ^ n - 1 - b * n ≤ _
    linarith only [h1, h2]
  have h := hpot.trans (mul_le_mul_of_nonneg_right hexp hW)
  calc _ ≤ matchAvg n R (fun S => tilt q (fun Y => pot 7 Y.parts * Y.h q) S (SLab.init τ) +
          (1 + 7 * n) * (2 ^ n * piWeight q τ)) := matchAvg_mono fun _ => h8 _
    _ = matchAvg n R (fun S => tilt q (fun Y => pot 7 Y.parts * Y.h q) S (SLab.init τ)) +
          (1 + 7 * n) * (2 ^ n * piWeight q τ) := by rw [matchAvg_add, matchAvg_const]
    _ ≤ _ := by
      rw [add_mul _ (exp _)]
      linarith only [h]

/-! ## The result -/

/-- **Burn-in.** After `R + 1` random perfect matchings, the partitions without a part of at least `n - 2 r₀` sites
contribute little to the mean of `4^parts`. -/
theorem matchAvg_noGiant_le (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) {r₀ : ℕ} (hr : 21 * r₀ ≤ n) (R : ℕ)
    (τ : Config n) :
    matchAvg n (R + 1) (fun S => tilt q
        (fun Y => if ∃ k, n - 2 * r₀ ≤ (Y.fib k).card then 0 else 4 ^ Y.parts * Y.h q) S (SLab.init τ)) ≤
      (1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (9 / 10) ^ r₀ * (2 ^ n * piWeight q τ) := by
  have hq1 : 1 < q := by linarith only [hq]
  rw [matchAvg_succ_right]
  calc _ ≤ matchAvg n R
        (fun S => (9 / 10) ^ r₀ * tilt q (fun Y => 8 ^ Y.parts * Y.h q) S (SLab.init τ)) := by
        refine matchAvg_mono fun σ => ?_
        simp only [tilt_append]
        have e := mean_tilt (matchingBlock n) q (fun S => tilt q
          (fun Y => if ∃ k, n - 2 * r₀ ≤ (Y.fib k).card then 0 else 4 ^ Y.parts * Y.h q) S) (matchSched σ) (SLab.init τ)
        simp only [mean_matchingBlock_eq] at e
        refine e.le.trans ?_
        rw [← tilt_const_mul]
        exact tilt_mono hq1 _ _ fun Y _ => permAvg_tilt_noGiant_le hq hn hn2 hr Y
    _ = (9 / 10) ^ r₀ * matchAvg n R (fun S => tilt q (fun Y => 8 ^ Y.parts * Y.h q) S (SLab.init τ)) :=
        matchAvg_const_mul _ _
    _ ≤ (9 / 10) ^ r₀ * ((1 + 7 * n + exp (7 * n * (1 - pPrime q / 4) ^ R)) * (2 ^ n * piWeight q τ)) :=
        mul_le_mul_of_nonneg_left (matchAvg_tilt_pow_parts_le hq hn2 R τ) (by positivity)
    _ = _ := by ring

end StrongDesign

end
