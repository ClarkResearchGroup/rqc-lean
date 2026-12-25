import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Additive.SecondMoments.Matchings.SeedLaw
import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerNorm
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Misc.Designs.Sharpenings.BurnIn.General
import Misc.Designs.Sharpenings.BurnIn.Statement

/-!
# Independent random matchings with a burn-in

The first `T₀` layers contain many disjoint windows with high probability. If they do, they are a weak `k`-design with
relative error `1` (`relKDesign`), and the quadratic forms of their Choi matrix are at most `2 k!` at the matrices `R(V)`. If they
do not, the forms are at most `q^(2nk)`, so the probability of this case must be at most `q^(−2nk)`.

Eight layers are not a window with probability at most `1/n` (`matchAvg_noWindow_eight_le`). So `8 (2 R + m)` layers contain
fewer than `R` windows with probability at most `(2/λ)^m` for every `λ` with `4 ≤ λ ≤ n` (`matchAvg_fail_le_pow`). Hence
`m = 2 n k log q / log (λ/2)` is enough. For large `λ` this is a small part of the total depth, and it is absorbed by the
difference between `r` and `2 / (q² + 1)`.

## Main results

* `matchAvg_noWindow_eight_le`, `matchAvg_fail_le_pow`: the probabilities of too few windows;
* `formAvg_matching_le`: the forms after the burn-in;
* **`matchingBurnInDesign : MatchingBurnInDesign`**.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsStrongRelativeDesign circuitLaw scheduleLaw)

variable {n q : ℕ}

/-! ## Few windows are unlikely -/

theorem le_choose_of_two_mul_le {s : ℕ} (hs : 1 ≤ s) (h : 2 * s ≤ n) : n ≤ n.choose s := by
  induction s, hs using Nat.le_induction with
  | base => rw [Nat.choose_one_right]
  | succ s hs ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Eight independent matching layers are disconnected with probability at most `1/n`. -/
theorem matchAvg_noWindow_eight_le (hn : 2 ≤ n) : matchAvg n 8 noWindowInd ≤ 1 / n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set F := (univ : Finset (Finset (Fin n))).filter fun A => 1 ≤ A.card ∧ 2 * A.card ≤ n with hF
  have h1 : matchAvg n 8 noWindowInd ≤ ∑ A ∈ F, matchAvg n 8 (noCrossInd A) := by
    rw [← matchAvg_sum]
    refine matchAvg_mono fun σ => ?_
    have h0 : ∀ A ∈ F, 0 ≤ noCrossInd A (matchSched σ) := fun A _ => by
      unfold noCrossInd; split_ifs <;> norm_num
    unfold noWindowInd
    split_ifs with h
    · exact sum_nonneg h0
    · obtain ⟨A, hA1, hA2, hA⟩ := exists_noCross_of_not_isWindow hn h
      refine le_trans ?_ (single_le_sum h0 (show A ∈ F from mem_filter.2 ⟨mem_univ _, hA1, hA2⟩))
      simp [noCrossInd, hA]
  have hch : ∀ s, 2 * s ≤ n → (0 : ℝ) < n.choose s := fun s hs => by
    exact_mod_cast Nat.choose_pos (show s ≤ n by omega)
  have h2 : ∀ A ∈ F, matchAvg n 8 (noCrossInd A) ≤ ((n.choose A.card : ℝ) ^ 4)⁻¹ := by
    intro A hA
    have hc := hch A.card (mem_filter.1 hA).2.2
    have hp : matchAvg n 1 (noCrossInd A) ^ 2 ≤ ((n.choose A.card : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hc]
      exact matchAvg_noCross_sq_le A
    rw [matchAvg_noCrossInd, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hp 4
  refine h1.trans ((sum_le_sum h2).trans ?_)
  have hmaps : ∀ A ∈ F, A.card ∈ Ico 1 (n / 2 + 1) := fun A hA => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hA
    rw [mem_Ico]
    omega
  have hgeom : ∑ s ∈ Ico 1 (n / 2 + 1), ((1 : ℝ) / 2) ^ s ≤ 1 := by
    refine (geom_sum_Ico_le_of_lt_one (m := 1) (n := n / 2 + 1) (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine le_trans (sum_le_sum (g := fun s => 1 / (n : ℝ) * (1 / 2) ^ s) fun s hs => ?_) ?_
  · rw [mem_Ico] at hs
    have hs2 : 2 * s ≤ n := by omega
    have hc := hch s hs2
    have h8 : (2 : ℝ) ^ s ≤ n.choose s := by exact_mod_cast two_pow_le_choose hs2
    have h9 : (n : ℝ) ≤ n.choose s := by exact_mod_cast le_choose_of_two_mul_le hs.1 hs2
    have h10 : (1 : ℝ) ≤ n.choose s := (one_le_pow₀ one_le_two).trans h8
    have hcard : (F.filter fun A => A.card = s).card ≤ n.choose s := by
      have h : (F.filter fun A => A.card = s) ⊆ univ.powersetCard s := fun A hA =>
        mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hA).2⟩
      refine (card_le_card h).trans ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    rw [sum_congr rfl (g := fun _ => ((n.choose s : ℝ) ^ 4)⁻¹) (fun A hA => by rw [(mem_filter.1 hA).2]),
      sum_const, nsmul_eq_mul]
    calc ((F.filter fun A => A.card = s).card : ℝ) * ((n.choose s : ℝ) ^ 4)⁻¹
        ≤ n.choose s * ((n.choose s : ℝ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (n.choose s * (n.choose s * n.choose s) : ℝ)⁻¹ := by field_simp
      _ ≤ (n * 2 ^ s : ℝ)⁻¹ := by
          refine inv_anti₀ (by positivity) (mul_le_mul h9 (h8.trans ?_) (by positivity) hc.le)
          exact le_mul_of_one_le_left hc.le h10
      _ = _ := by rw [mul_inv, div_pow, one_pow, one_div, one_div]
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hgeom

/-- Fewer than `R` windows among `8 J` matching layers with probability at most `λ^R (2/λ)^J`, if eight layers are not a
window with probability at most `1/λ`. -/
theorem matchAvg_fail_le_of_rate {x : ℝ} (hx : 1 ≤ x) (hp : matchAvg n 8 noWindowInd ≤ 1 / x) (J R : ℕ) :
    matchAvg n (8 * J) (failInd R) ≤ x ^ R * (2 / x) ^ J := by
  classical
  have hx0 : 0 < x := by linarith only [hx]
  have hle1 : ∀ (a R : ℕ), matchAvg n a (failInd (n := n) R) ≤ 1 := fun a R =>
    (matchAvg_mono (G := fun _ => 1) fun σ => by unfold failInd; split_ifs <;> norm_num).trans_eq (matchAvg_const 1)
  have h0 : ∀ a : ℕ, matchAvg n a (failInd (n := n) 0) = 0 := fun a =>
    (matchAvg_congr (G := fun _ => 0) fun σ => by simp [failInd, hasW_zero]).trans (matchAvg_const 0)
  induction J generalizing R with
  | zero =>
    rw [pow_zero, mul_one]
    exact (hle1 _ R).trans (one_le_pow₀ hx)
  | succ J ih =>
    cases R with
    | zero =>
      rw [h0]
      positivity
    | succ R =>
      set y : ℝ := x ^ R * (2 / x) ^ J with hy
      have hy0 : 0 ≤ y := by positivity
      have hyx : x ^ (R + 1) * (2 / x) ^ J = x * y := by rw [hy, pow_succ]; ring
      rw [show 8 * (J + 1) = 8 + 8 * J by ring, matchAvg_append]
      have hstep : ∀ σ : Fin 8 → Equiv.Perm (Fin n),
          matchAvg n (8 * J) (fun l' => failInd (R + 1) (matchSched σ ++ l')) ≤
            y + x * y * noWindowInd (matchSched σ) := by
        intro σ
        unfold noWindowInd
        split_ifs with h
        · rw [mul_zero, add_zero]
          refine le_trans (matchAvg_mono fun τ => ?_) (ih R)
          unfold failInd
          split_ifs with h1 h2 h2
          · exact le_rfl
          · norm_num
          · exact absurd (hasW_cons h h2) h1
          · exact le_rfl
        · rw [mul_one, ← hyx]
          refine (le_trans (matchAvg_mono fun τ => ?_) (ih (R + 1))).trans (le_add_of_nonneg_left hy0)
          unfold failInd
          split_ifs with h1 h2 h2
          · exact le_rfl
          · norm_num
          · exact absurd (hasW_append_left _ h2) h1
          · exact le_rfl
      refine (matchAvg_mono (G := fun l => y + x * y * noWindowInd l) hstep).trans ?_
      rw [matchAvg_add, matchAvg_const, matchAvg_const_mul]
      have h8 := mul_le_mul_of_nonneg_left hp (mul_nonneg hx0.le hy0)
      refine (add_le_add le_rfl h8).trans (le_of_eq ?_)
      rw [hy, pow_succ, pow_succ]
      field_simp
      ring

/-- `8 (2 R + m)` matching layers contain fewer than `R` windows with probability at most `(2/x)^m`, for `4 ≤ x ≤ n`. -/
theorem matchAvg_fail_le_pow {x : ℝ} (hx : 4 ≤ x) (hxn : x ≤ n) (R m : ℕ) :
    matchAvg n (8 * (2 * R + m)) (failInd R) ≤ (2 / x) ^ m := by
  have hx0 : 0 < x := by linarith only [hx]
  have hn : 2 ≤ n := by
    have h : (2 : ℝ) ≤ n := by linarith only [hx, hxn]
    exact_mod_cast h
  refine (matchAvg_fail_le_of_rate (by linarith only [hx])
    ((matchAvg_noWindow_eight_le hn).trans (one_div_le_one_div_of_le hx0 hxn)) _ R).trans ?_
  have h1 : x ^ R * ((2 / x) ^ 2) ^ R ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (by positivity) ?_
    rw [div_pow, mul_div_assoc', div_le_one (by positivity)]
    nlinarith only [hx]
  rw [pow_add, pow_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h1

/-! ## The burn-in -/

/-- The forms for random matchings are the averages of the forms for the fixed schedules. -/
theorem formAvg_scheduleLaw {p p' : ℕ} (T : ℕ) (z : PReg n q p p' × PReg n q p p' → ℂ) :
    formAvg (scheduleLaw q (matchingSchedule n T)) z = matchAvg n T fun l => formAvg (circuitLaw q l.get) z := by
  have hc : Continuous fun U : Matrix (Reg n q) (Reg n q) ℂ => Complex.normSq (secForm z U) :=
    Complex.continuous_normSq.comp (continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_parRep_apply p p' s.1 s.2 continuous_id))
  refine (ApproxDesign.integral_scheduleLaw (matchingSchedule n T) hc).trans (sum_congr rfl fun σ _ => ?_)
  exact congrArg _ (ApproxDesign.integral_circuitLaw (matchSched σ).get hc).symm

/-- **The forms after the burn-in**: at most `2 k! + Pr(fewer than R windows) q^(2nk)`, if `R` windows are a weak `k`-design with
relative error `1`. -/
theorem formAvg_matching_le (hq : 1 ≤ q) {k T R : ℕ}
    (hweak : ∀ l : List (Edge n), HasW l R → IsRelativeDesign (circuitLaw q l.get) k 1) {p p' : ℕ} (hp : p + p' ≤ k)
    (V : UG (Reg n q)) :
    formAvg (scheduleLaw q (matchingSchedule n T)) (sectorVec p p' (V : Matrix (Reg n q) (Reg n q) ℂ)) ≤
      2 * (k.factorial : ℝ) + ((q : ℝ) ^ (k * n)) ^ 2 * matchAvg n T (failInd R) := by
  have := nonempty_reg (n := n) hq
  rw [formAvg_scheduleLaw, ← matchAvg_const_mul]
  nth_rewrite 1 [← matchAvg_const (n := n) (T := T) (2 * (k.factorial : ℝ))]
  rw [← matchAvg_add]
  refine matchAvg_mono fun σ => ?_
  unfold failInd
  split_ifs with h
  · rw [mul_zero, add_zero]
    exact formAvg_sectorVec_le (hweak _ h) hp V
  · rw [mul_one]
    exact (formAvg_sectorVec_le_pow hq hp V).trans (le_add_of_nonneg_left (by positivity))

/-- The Choi matrix of `T` random matching layers is the image of the entangled state under their averaged channel. -/
theorem measChoi_matchingSchedule (p p' T : ℕ) : measChoi p p' (scheduleLaw q (matchingSchedule n T)) =
    matchOut p p' (PReg n q p p') n T (bellOmega (PReg n q p p')) := by
  rw [← (isLawOf_scheduleLaw (matchingSchedule n T)).secChoi_eq p p', randLaw_matchingSchedule, secChoi_matchLaw,
    secChoi_matchAvgC]

/-! ## The design -/

/-- **Strong relative-error `k`-designs from independent random matchings, with a burn-in.** -/
theorem matchingBurnInDesign : MatchingBurnInDesign := by
  intro q r hq hr hr1
  have hq1 : 1 ≤ q := by omega
  have hr0 : 0 < r := lt_trans (by positivity) hr
  -- a smaller rate `κ`, and the size `x` of the reciprocal failure probability
  obtain ⟨κ, hκ, hκr⟩ := exists_between hr
  have hκ0 : 0 < κ := lt_trans (by positivity) hκ
  have hρ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  have hρκ : Real.log (1 / r) < Real.log (1 / κ) := Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hκ0 hκr)
  have hρ' := hρ.trans hρκ
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / Real.log (1 / r) - 1 / Real.log (1 / κ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact sub_pos.2 (one_div_lt_one_div_of_lt hρ hρκ)
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * Real.exp (16 / s + 1) := ⟨_, rfl⟩
  have hx4 : 4 ≤ x := by
    have h := Real.add_one_le_exp (16 / s + 1)
    have h1 : 0 ≤ 16 / s := by positivity
    linarith only [hx, h, h1]
  obtain ⟨C, hC, hweak⟩ := relKDesign q hq
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hκ
  have hb := burnC_nonneg hq1
  refine ⟨16 * C + 72 + burnC q / Real.log (1 / κ), max n₁ ⌈x⌉₊, by positivity, fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hxn : x ≤ n := (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := by
    have h : (2 : ℝ) ≤ n := by linarith only [hx4, hxn]
    exact_mod_cast h
  have hR1 := one_le_relCount (n := n) hk (by omega)
  have hR : 0 ≤ relCount k n 1 := by linarith only [hR1]
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hQ : 0 ≤ n * k * Real.log q := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq1))
  -- the numbers of windows and of layers of the burn-in
  set R := ⌈C * relCount k n 1⌉₊ with hRdef
  have hRlt : (R : ℝ) < C * relCount k n 1 + 1 := Nat.ceil_lt_add_one (mul_nonneg hC.le hR)
  set m := ⌈n * k * Real.log q / (8 / s)⌉₊ with hm
  have hmlt : (m : ℝ) < n * k * Real.log q / (8 / s) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmle : n * k * Real.log q / (8 / s) ≤ m := Nat.le_ceil _
  set T₀ := 8 * (2 * R + m) with hT₀
  have hmain : (n * k * Real.log q + Real.log (1 / ε) + burnC q * relCount k n 1) / Real.log (1 / κ) + T₀ ≤ T := by
    refine le_trans ?_ hT
    have e1 : n * k * Real.log q / (8 / s) = n * k * Real.log q * s / 8 := by field_simp
    have e2 : n * k * Real.log q * s = n * k * Real.log q / Real.log (1 / r) - n * k * Real.log q / Real.log (1 / κ) := by
      rw [hs]; ring
    have h3 : Real.log (1 / ε) / Real.log (1 / κ) ≤ Real.log (1 / ε) / Real.log (1 / r) :=
      div_le_div_of_nonneg_left hE hρ hρκ.le
    rw [e1] at hmlt
    rw [add_div, add_div, add_div, mul_div_right_comm (burnC q), hT₀]
    push_cast
    linarith only [hRlt, hmlt, e2, h3, hR1]
  have h0 : 0 ≤ (n * k * Real.log q + Real.log (1 / ε) + burnC q * relCount k n 1) / Real.log (1 / κ) := by positivity
  obtain ⟨T₁, rfl⟩ : ∃ T₁, T = T₀ + T₁ := by
    have h1 : T₀ ≤ T := by
      have : (T₀ : ℝ) ≤ T := by linarith only [hmain, h0]
      exact_mod_cast this
    exact ⟨T - T₀, by omega⟩
  -- the probability of too few windows
  have hfail : ((q : ℝ) ^ (k * n)) ^ 2 * matchAvg n T₀ (failInd R) ≤ 1 := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have h1 : 2 / x = Real.exp (-(16 / s + 1)) := by rw [hx, Real.exp_neg]; field_simp
    have h2 := matchAvg_fail_le_pow hx4 hxn R m
    rw [h1, ← Real.exp_nat_mul] at h2
    have h3 : ((q : ℝ) ^ (k * n)) ^ 2 = Real.exp (((k * n * 2 : ℕ) : ℝ) * Real.log q) := by
      rw [← pow_mul, Real.exp_nat_mul, Real.exp_log hq0]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [h3, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    rw [div_le_iff₀ (by positivity)] at hmle
    have e : (m : ℝ) * (16 / s) = 2 * (m * (8 / s)) := by ring
    push_cast
    linarith only [hmle, e, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine isStrongRelativeDesign_of_burnIn_count (ν₁ := scheduleLaw q (matchingSchedule n T₀))
    (D := T₁ * Real.log (1 / κ)) hq1 hk hε (fun p p' hp V => ?_) (fun p p' _ => ?_) ?_
  · have h1 := formAvg_matching_le (T := T₀) hq1
      (fun l hl => hweak k n _ R l.get 1 hk hn2 one_pos le_rfl hl (Nat.le_ceil _)) hp V
    have h2 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    linarith only [h1, h2, hfail]
  · have h := hsN_matchOut_sub_haarCE_le_of_layer
      (hnorm n ((le_max_left _ _).trans hn) p p' (PReg n q p p')) T₁
      (measChoi p p' (scheduleLaw q (matchingSchedule n T₀)))
    have e : κ ^ T₁ = Real.exp (-(T₁ * Real.log (1 / κ))) := by
      rw [← mul_neg, Real.exp_nat_mul, one_div, Real.log_inv, neg_neg, Real.exp_log hκ0]
    rw [e, measChoi_matchingSchedule p p' T₀, ← matchOut_add, haarCE_matchOut, ← measChoi_haar,
      ← measChoi_matchingSchedule, ← measChoi_matchingSchedule] at h
    exact h
  · rw [← div_le_iff₀ hρ']
    push_cast at hmain ⊢
    linarith only [hmain]

end StrongKDesign

end
