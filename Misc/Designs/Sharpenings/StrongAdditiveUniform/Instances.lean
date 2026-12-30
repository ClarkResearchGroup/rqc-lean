import Misc.Designs.Sharpenings.StrongAdditiveUniform.CompDecay
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Good
import Misc.Designs.Sharpenings.StrongAdditiveUniform.MatchCones
import Misc.Designs.Sharpenings.StrongAdditiveUniform.MatchEntropy
import Misc.Designs.Sharpenings.StrongAdditiveUniform.MatchSupport
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairCones
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairEntropy
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairSupport
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Symmetrize

/-!
# The two circuits have the required properties

* `exists_good_matchCircuit`: random perfect matchings, time unit `1`, leading terms `log n / log (2 - u)` for the growth of the
  support and `(1 + η) log n / (2 log (1/u))` for the decay of the components, with `u = 2/(q² + 1)`;
* `exists_good_pairCircuit`: random pairs of sites, time unit `n`, leading terms `(1 + η) n log n / (2 (1 - u))` and
  `n log n / (4 (1 - u))`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q : ℕ}

theorem CompDecays_mono {𝒞 : Circuit n} {t J J' T : ℕ} {z D D' : ℝ} (h : 𝒞.CompDecays q t J J' z D T) (hD : D ≤ D') :
    𝒞.CompDecays q t J J' z D' T := fun α _ _ Z π N hN hs =>
  (h α Z π N hN hs).trans (mul_le_mul_of_nonneg_right hD (sq_nonneg N))

theorem HasGap_mono {𝒞 : Circuit n} {k : ℕ} {g g' : ℝ} (h : 𝒞.HasGap q k g) (hg : 0 ≤ g) (hgg : g ≤ g') : 𝒞.HasGap q k g' :=
  fun p p' hp α _ _ X T => (h p p' hp α X T).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hgg T) (hsN_nonneg X))

/-- The base of the moment of the bad cones lies between `exp (-a L)` and one. -/
theorem cone_base (hq : 2 ≤ q) {K k : ℕ} {a L : ℝ} (hK : K ≤ k) (hkL : (k : ℝ) ≤ L) (ha : 4 * Real.log q ≤ a) :
    Real.exp (-(a * L)) ≤ (q : ℝ) ^ (2 * K) * Real.exp (-(a * L)) ∧ (q : ℝ) ^ (2 * K) * Real.exp (-(a * L)) ≤ 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq2])
  refine ⟨le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith only [hq2])), ?_⟩
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  have hKL : (K : ℝ) ≤ L := (by exact_mod_cast hK : (K : ℝ) ≤ k).trans hkL
  have hL0 : 0 ≤ L := (Nat.cast_nonneg K).trans hKL
  have h1 := mul_le_mul_of_nonneg_left hKL hlq
  have h2 := mul_le_mul_of_nonneg_right ha hL0
  have h3 := mul_nonneg hlq hL0
  push_cast
  linarith only [h1, h2, h3]

/-- The normalized trace of a light cone of depth `j`. -/
theorem cone_trace (hq : 2 ≤ q) {j : ℕ} {a L : ℝ} (hL : 2 ≤ L) (hj : (a + 2) * L ≤ j) :
    Real.exp 1 * (1 / ((q : ℝ) ^ 2 + 1)) ^ j ≤ Real.exp (-(a * L)) / 2 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 1 / ((q : ℝ) ^ 2 + 1) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ?_
    nlinarith only [hq2, Real.exp_one_lt_d9]
  have h2 := pow_le_pow_left₀ (by positivity) h1 j
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp ((j : ℝ) * -1) ≤ Real.exp (-(a * L)) * Real.exp (-4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hj, hL])
  have h4 : Real.exp 1 * Real.exp (-4) ≤ 1 / 2 := by
    rw [← Real.exp_add, show (1 : ℝ) + -4 = -3 by norm_num, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (3 : ℝ)]
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos 1).le
  have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(a * L))).le
  linarith only [h5, h6]

theorem pow_two_le_exp (s : ℕ) : (2 : ℝ) ^ s ≤ Real.exp s := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h2 := pow_le_pow_left₀ zero_le_two h1 s
  rwa [← Real.exp_nat_mul, mul_one] at h2

theorem pow_four_le_exp (s : ℕ) : (4 : ℝ) ^ s ≤ Real.exp (2 * s) := by
  have h1 := pow_le_pow_left₀ (by positivity) (pow_two_le_exp s) 2
  rw [← Real.exp_nat_mul, ← pow_mul, mul_comm s 2, pow_mul] at h1
  norm_num at h1
  exact h1

theorem exp_neg_le_seventh {L : ℝ} (hL : 2 ≤ L) : Real.exp (-L) ≤ 1 / 7 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  refine le_trans ?_ (Real.exp_le_exp.2 hL)
  rw [h5]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
    (show (2.7 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 2)

/-- **The light cones of random perfect matchings.** -/
theorem cones_matchCircuit (hq : 2 ≤ q) (hn2 : 2 ≤ n) (hn : Even n) {a : ℝ} (ha : 3 + 4 * Real.log q ≤ a) (k : ℕ) (L : ℝ)
    (hL : 2 ≤ L) (hkL : (k : ℝ) ≤ L) : ∃ s b : ℕ, (s : ℝ) ≤ (4 * a + 8) * L ∧ (b : ℝ) ≤ Real.exp ((4 * a + 8) * L) ∧
      ∀ J : ℕ, (J : ℝ) ≤ Real.exp (-((4 * a + 8) * L)) * n → ∀ p p' : ℕ, p + p' ≤ k → ∃ κ : ℝ, 0 < κ ∧
        Real.exp 1 * κ ≤ Real.exp (-(a * L)) / 2 ∧ ∀ B : Finset (Fin n), B.card ≤ J →
          ConeLaw ((matchCircuit n).many s) q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * Real.exp (-(a * L)))⁻¹ := by
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hL0 : 0 < L := by linarith only [hL]
  have ha0 : 0 ≤ a := by linarith only [ha, hlq]
  have haL : 0 ≤ a * L := mul_nonneg ha0 hL0.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈(a + 2) * L⌉₊ := ⟨_, rfl⟩
  have hsl : (a + 2) * L ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hsu : (s : ℝ) ≤ (a + 3) * L := by
    have h1 : (s : ℝ) ≤ (a + 2) * L + 1 := by
      rw [hs]
      exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith only [ha0]) hL0.le)).le
    linarith only [h1, hL]
  refine ⟨s, 2 ^ s, by linarith only [hsu, haL, hL0], ?_, fun J hJ p p' hp =>
    ⟨(1 / ((q : ℝ) ^ 2 + 1)) ^ s, by positivity, cone_trace hq hL hsl, fun B hB => ?_⟩⟩
  · push_cast
    exact (pow_two_le_exp s).trans (Real.exp_le_exp.2 (by linarith only [hsu, haL, hL0]))
  · obtain ⟨h1, h2⟩ := cone_base hq hp hkL (show 4 * Real.log q ≤ a by linarith only [ha])
    have hX0 := lt_of_lt_of_le (Real.exp_pos _) h1
    refine coneLaw_matchSL hq hn2 hn B s hX0 h2 ?_
    have h3 : ((q : ℝ) ^ (2 * (p + p')) * Real.exp (-(a * L)))⁻¹ ≤ Real.exp (a * L) := by
      rw [show Real.exp (a * L) = (Real.exp (-(a * L)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (Real.exp_pos _) h1
    have h4 := pow_le_pow_left₀ (inv_nonneg.2 hX0.le) h3 2
    have h5 : (B.card : ℝ) ≤ Real.exp (-((4 * a + 8) * L)) * n := le_trans (by exact_mod_cast hB) hJ
    have h6 := mul_le_mul (mul_le_mul h4 (pow_four_le_exp s) (by positivity) (by positivity)) h5 (Nat.cast_nonneg _)
      (by positivity)
    refine h6.trans ?_
    rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    have h7 : Real.exp (((2 : ℕ) : ℝ) * (a * L) + 2 * s + -((4 * a + 8) * L)) ≤ Real.exp (-L) := by
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith only [hsu, hL0]
    have h8 := mul_le_mul_of_nonneg_right (h7.trans (exp_neg_le_seventh hL)) hn0
    linarith only [h8, hn0]

/-- **The light cones of random pairs.** -/
theorem cones_pairCircuit (hq : 2 ≤ q) (hn : 2 ≤ n) {a : ℝ} (ha : 3 + 4 * Real.log q ≤ a) (k : ℕ) (L : ℝ)
    (hL : 2 ≤ L) (hkL : (k : ℝ) ≤ L) : ∃ s b : ℕ, (s : ℝ) ≤ (51 * a + 122) * n * L ∧ (b : ℝ) ≤ Real.exp ((51 * a + 122) * L) ∧
      ∀ J : ℕ, (J : ℝ) ≤ Real.exp (-((51 * a + 122) * L)) * n → ∀ p p' : ℕ, p + p' ≤ k → ∃ κ : ℝ, 0 < κ ∧
        Real.exp 1 * κ ≤ Real.exp (-(a * L)) / 2 ∧ ∀ B : Finset (Fin n), B.card ≤ J →
          ConeLaw ((pairCircuit hn).many s) q p p' B b κ ((q : ℝ) ^ (2 * (p + p')) * Real.exp (-(a * L)))⁻¹ := by
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hL0 : 0 < L := by linarith only [hL]
  have ha3 : 3 ≤ a := by linarith only [ha, hlq]
  have haL : 3 * L ≤ a * L := mul_le_mul_of_nonneg_right ha3 hL0.le
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hnL : 1 ≤ n * L := one_le_mul_of_one_le_of_one_le (by linarith only [hn2]) (by linarith only [hL])
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈(a + 2) * L⌉₊ := ⟨_, rfl⟩
  have hjl : (a + 2) * L ≤ j := by rw [hj]; exact Nat.le_ceil _
  have hju : (j : ℝ) ≤ (a + 3) * L := by
    have h1 : (j : ℝ) ≤ (a + 2) * L + 1 := by
      rw [hj]
      exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith only [ha3]) hL0.le)).le
    linarith only [h1, hL]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈2 * n * ((3 * a + 7) * L)⌉₊ := ⟨_, rfl⟩
  have h37 : 0 ≤ (3 * a + 7) * L := mul_nonneg (by linarith only [ha3]) hL0.le
  have hsl : 2 * n * ((3 * a + 7) * L) ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hsu : (s : ℝ) ≤ (6 * a + 15) * (n * L) := by
    have h1 : (s : ℝ) ≤ 2 * n * ((3 * a + 7) * L) + 1 := by
      rw [hs]
      exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity) h37)).le
    linarith only [h1, hnL]
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 24 * a + 60 := ⟨_, rfl⟩
  have hsv : 4 * (s : ℝ) / n ≤ v * L := by
    rw [div_le_iff₀ hn0, hv]
    linarith only [hsu]
  have hv1L : 0 ≤ (v + 1) * L := mul_nonneg (by linarith only [hv, ha3]) hL0.le
  have hE1 : 1 ≤ Real.exp ((v + 1) * L) := Real.one_le_exp hv1L
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌈a * L * Real.exp ((v + 1) * L)⌉₊ := ⟨_, rfl⟩
  have haL0 : 0 < a * L := by linarith only [haL, hL0]
  have hbl : a * L * Real.exp ((v + 1) * L) ≤ b := by rw [hb]; exact Nat.le_ceil _
  have hbu : (b : ℝ) ≤ Real.exp ((v + 1 + a) * L) := by
    have h1 : (b : ℝ) ≤ a * L * Real.exp ((v + 1) * L) + 1 := by
      rw [hb]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a * L)) (Real.exp_pos ((v + 1) * L)).le
    have h3 : Real.exp ((v + 1 + a) * L) = Real.exp (a * L) * Real.exp ((v + 1) * L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3]
    linarith only [h1, h2, hE1]
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hbl
  refine ⟨s, b, ?_, hbu.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hv, ha3]) hL0.le)),
    fun J hJ p p' hp => ⟨(1 / ((q : ℝ) ^ 2 + 1)) ^ j, by positivity, cone_trace hq hL hjl, fun B hB => ?_⟩⟩
  · have := mul_nonneg (show 0 ≤ 45 * a + 107 by linarith only [ha3]) (show 0 ≤ (n : ℝ) * L by linarith only [hnL])
    linarith only [hsu, this]
  · obtain ⟨h1, h2⟩ := cone_base hq hp hkL (show 4 * Real.log q ≤ a by linarith only [ha])
    obtain ⟨X, hX⟩ : ∃ X, X = (q : ℝ) ^ (2 * (p + p')) * Real.exp (-(a * L)) := ⟨_, rfl⟩
    rw [← hX] at h1 h2 ⊢
    have hX0 := lt_of_lt_of_le (Real.exp_pos _) h1
    have h3 : X⁻¹ ≤ Real.exp (a * L) := by
      rw [show Real.exp (a * L) = (Real.exp (-(a * L)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (Real.exp_pos _) h1
    have e7 := exp_neg_le_seventh hL
    refine coneLaw_pairSL hq hn B j b s (κ := Real.exp (-((v + 1) * L))) hX0 h2 (Real.exp_pos _)
      (by exact_mod_cast hb0) ?_ ?_ ?_
    · have h4 : Real.exp (-((s : ℝ) / (2 * n))) ≤ Real.exp (-((3 * a + 7) * L)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [le_div_iff₀ (by positivity)]
        linarith only [hsl]
      have h5 := mul_le_mul (mul_le_mul h3 (pow_four_le_exp j) (by positivity) (Real.exp_pos _).le) h4 (Real.exp_pos _).le
        (by positivity)
      refine h5.trans (le_trans ?_ (e7.trans (by norm_num)))
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith only [hju])
    · have h4 : Real.log (1 / X) ≤ a * L := by
        rw [Real.log_le_iff_le_exp (by positivity), one_div]
        exact h3
      have h5 : Real.log (1 / X) / b ≤ Real.exp (-((v + 1) * L)) := by
        rw [div_le_iff₀ hb0]
        have h6 := mul_le_mul_of_nonneg_left hbl (Real.exp_pos (-((v + 1) * L))).le
        have h7 : Real.exp (-((v + 1) * L)) * (a * L * Real.exp ((v + 1) * L)) = a * L := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        linarith only [h4, h6, h7]
      have h6 : Real.exp (4 * (s : ℝ) / n) ≤ Real.exp (v * L) := Real.exp_le_exp.2 hsv
      have h7 := mul_le_mul (add_le_add h5 (le_refl (Real.exp (-((v + 1) * L))))) h6 (Real.exp_pos _).le (by positivity)
      have h8 : Real.exp (-((v + 1) * L)) * Real.exp (v * L) = Real.exp (-L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith only [h7, h8, e7]
    · have h5 : (B.card : ℝ) ≤ Real.exp (-((51 * a + 122) * L)) * n := le_trans (by exact_mod_cast hB) hJ
      have h6 := mul_le_mul hbu h5 (Nat.cast_nonneg _) (Real.exp_pos _).le
      have h7 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-((v + 1) * L))).le) hn0.le
      refine h6.trans (le_trans ?_ h8)
      rw [← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hn0.le
      push_cast
      rw [hv]
      linarith only [haL0]

/-- **Random perfect matchings have the required properties.** -/
theorem exists_good_matchCircuit (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∃ (C C₂ β z a : ℝ) (n₀ : ℕ), 1 ≤ C ∧ 0 ≤ C₂ ∧
    ∀ n, n₀ ≤ n → 2 ≤ n → Even n → (matchCircuit n).Good q 1 (Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)))
      ((1 + η) * (Real.log n / (2 * Real.log (1 / rateU q))) + C₂) C β z a := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq2])
  obtain ⟨x₀, C₁, n₀, hx₀, hx₁, hC₁, hgrow⟩ := exists_growsConst_matchCircuit hq
  obtain ⟨z, c, D, C₂, hz0, hz1, hc, hD, hcomp⟩ := exists_compDecays_matchCircuit hq hη
  obtain ⟨C₃, hC₃, hent⟩ := exists_entropyDecays_matchCircuit hq
  have hlz : 0 < Real.log (1 / z) := Real.log_pos (by rw [lt_div_iff₀ hz0]; linarith only [hz1])
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 3 + 4 * Real.log q + 2 * Real.log (1 / z) := ⟨_, rfl⟩
  have ha3 : 3 ≤ a := by linarith only [ha, hlq, hlz]
  have p1 : 0 < 1 / Real.log (1 / z) := one_div_pos.2 hlz
  have p2 : 0 < 10 / x₀ := by positivity
  have p3 : 0 < 1 / c := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2000 + 1 / Real.log (1 / z) + (4 * a + 8) + 10 / x₀ + C₁ + C₃ + 1 / c + D := ⟨_, rfl⟩
  have hC1 : 2000 ≤ C := by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, hD]
  have hC0 : 0 < C := by linarith only [hC1]
  have hlg : 0 < Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := log_two_sub_pos hq
  have hlu : 0 < Real.log (1 / rateU q) := by
    have h1 := rateU_pos q
    have h2 := rateU_le hq
    exact Real.log_pos (by rw [lt_div_iff₀ h1]; linarith only [h2])
  refine ⟨C, max C₂ 0, 1 - x₀, z, a, n₀, by linarith only [hC1], le_max_right _ _, fun n hn hn2 he => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hs : 1 - (1 - x₀) = x₀ := by ring
  have hlog2 : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Real.log 2 ≤ Real.log (2 / δ) := fun δ h0 h1 =>
    Real.log_le_log two_pos (by rw [le_div_iff₀ h0]; linarith only [h1])
  exact {
    one_le_u := le_rfl
    t₁_nonneg := div_nonneg hlogn hlg.le
    t₂_nonneg := add_nonneg (mul_nonneg (by linarith only [hη]) (div_nonneg hlogn (by linarith only [hlu]))) (le_max_right _ _)
    one_le_C := by linarith only [hC1]
    z_pos := hz0
    z_lt_one := hz1
    le_log_z := by
      rw [div_le_iff₀ hC0]
      have h1 := mul_le_mul_of_nonneg_left (show 1 / Real.log (1 / z) ≤ C by
        linarith only [hC, ha3, p2, hC₁, hC₃, p3, hD]) hlz.le
      rwa [mul_one_div_cancel hlz.ne'] at h1
    a_ge := ha.ge
    a_le := by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, hD]
    β_ge := by rw [hs]; exact hx₁
    β_le := by
      rw [hs, div_le_iff₀ hC0]
      have h1 := mul_le_mul_of_nonneg_left (show 10 / x₀ ≤ C by linarith only [hC, p1, ha3, hC₁, hC₃, p3, hD]) hx₀.le
      rw [mul_div_cancel₀ _ hx₀.ne'] at h1
      linarith only [h1]
    disj := disj_matchCircuit
    grows := fun δ hδ hδ1 => by
      have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
      have h1 := hlog2 δ hδ0 hδ1
      have h2 : 0 ≤ Real.log (2 / δ) := by linarith only [h1, Real.log_two_gt_d9]
      rw [hs, mul_one]
      refine ⟨⌈Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + C₁ * Real.log (2 / δ)⌉₊, ?_,
        hgrow n hn he δ hδ hδ1 _ (Nat.le_ceil _)⟩
      refine (Nat.ceil_lt_add_one (add_nonneg (div_nonneg hlogn hlg.le) (mul_nonneg hC₁.le h2))).le.trans ?_
      have h3 := mul_le_mul_of_nonneg_right (show C₁ ≤ C by linarith only [hC, p1, ha3, p2, hC₃, p3, hD]) h2
      linarith only [h3]
    sym := by
      refine ⟨1 / 2, by norm_num, by norm_num, ?_, fun r r' α _ _ X hX hT =>
        Circuit.exists_symmetrized hq shiftInv_matchCircuit (by norm_num) (by norm_num) (split_matchSL he)
          (by linarith only [hx₁]) (by linarith only [hx₀]) hX hT⟩
      rw [hs, mul_one]
      have h1 : 5 / (x₀ * (1 / 2)) = 10 / x₀ := by
        field_simp
        norm_num
      rw [h1]
      linarith only [hC, p1, ha3, hC₁, hC₃, p3, hD]
    ent := fun k e hk he0 he1 hkn => by
      have h1 : 0 ≤ (k : ℝ) + Real.log (1 / e) :=
        add_nonneg (Nat.cast_nonneg k) (Real.log_nonneg ((one_le_div he0).2 he1))
      have h2 : C₃ ≤ C := by linarith only [hC, p1, ha3, p2, hC₁, p3, hD]
      have h3 := mul_le_mul_of_nonneg_right h2 h1
      obtain ⟨ℓ, T₀, h4, h5, h6, h7⟩ := hent k e hk he0 he1 n hn2 he (h3.trans hkn)
      refine ⟨ℓ, T₀, h4.trans h3, h5.trans ?_, h6, h7⟩
      rw [mul_one]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg k) ?_)) h1
      exact Real.log_nonneg (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this])
    cones := fun k L hL hkL => by
      have hCa : 4 * a + 8 ≤ C := by linarith only [hC, p1, p2, hC₁, hC₃, p3, hD]
      have hCaL := mul_le_mul_of_nonneg_right hCa (show 0 ≤ L by linarith only [hL])
      obtain ⟨s, b, h1, h2, h3⟩ := cones_matchCircuit hq hn2 he (a := a) (by linarith only [ha, hlz]) k L hL hkL
      refine ⟨s, b, by rw [mul_one]; exact h1.trans hCaL, h2.trans (Real.exp_le_exp.2 hCaL), fun J hJ => h3 J (hJ.trans ?_)⟩
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hCaL)) hn0.le
    comp := fun J J' hJ hJ' hJn hlog t => by
      refine CompDecays_mono (hcomp n J J' hn2 he hJ hJ' (hJn.trans (mul_le_mul_of_nonneg_right ?_ hn0.le)) hlog _
        (le_trans (add_le_add le_rfl (le_max_left _ _)) (Nat.le_ceil _)) t) (by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3])
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hc, ← one_div]
      exact (show 1 / c ≤ C by linarith only [hC, p1, ha3, p2, hC₁, hC₃, hD]).trans (le_exp_self C)
    merges := ⟨1 / 2000, by norm_num, by norm_num, by norm_num; exact hC1, fun t => merges_matchCircuit hq (by omega) t⟩
    gap := fun k => by
      refine HasGap_mono (hasGap_matchCircuit hq hn2 he) (by norm_num) ?_
      have h1 : 1 / (C * 1) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hC1])
      linarith only [h1]
    cover := fun ε hε hε1 T hT p p' α _ _ X hX => by
      have h1 := hlog2 ε hε hε1
      have h2 : 0 < C * 1 * Real.log (2 / ε) := mul_pos (by linarith only [hC0]) (by linarith only [h1, Real.log_two_gt_d9])
      have h3 : 0 ≤ Real.log n / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) := div_nonneg hlogn hlg.le
      have h4 : 0 ≤ (1 + η) * (Real.log n / (2 * Real.log (1 / rateU q))) :=
        mul_nonneg (by linarith only [hη]) (div_nonneg hlogn (by linarith only [hlu]))
      have h5 : (0 : ℝ) < T := by linarith only [hT, h2, h3, h4, le_max_right C₂ 0]
      refine (covers_matchCircuit he (Nat.cast_pos.1 h5) p p' α X hX).trans
        (mul_le_mul_of_nonneg_right hε.le (re_trace_nonneg_of_posSemidef' hX)) }

/-- The growth of the support takes fewer than `n²` gates. -/
theorem exists_log_le (A B : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * Real.log n + B ≤ n := by
  have h1 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * (|A| + 1)) by positivity)).filter_mono le_rfl
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  obtain ⟨n₁, h3⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max n₁ ⌈2 * |B|⌉₊, fun n hn => ?_⟩
  have h4 := h3 n ((le_max_left _ _).trans hn)
  have h5 : 2 * |B| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [id_eq, Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg hn0, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at h4
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_natCast_nonneg n)
  have h7 := Real.log_natCast_nonneg n
  linarith only [h4, h5, h6, h7, le_abs_self B]

/-- **Random pairs of sites have the required properties.** -/
theorem exists_good_pairCircuit (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∃ (C C₂ β z a : ℝ) (n₀ : ℕ), 1 ≤ C ∧ 0 ≤ C₂ ∧
    ∀ n (hn : 2 ≤ n), n₀ ≤ n → (pairCircuit hn).Good q n ((1 + η) * (n * Real.log n / (2 * (1 - rateU q))))
      (n * Real.log n / (4 * (1 - rateU q)) + C₂ * n) C β z a := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by linarith only [hq2])
  obtain ⟨x₀, C₁, n₀, hx₀, hx₁, hC₁, hgrow⟩ := exists_growsConst_pairCircuit hq hη
  obtain ⟨z, c, D, C₂, hz0, hz1, hc, hD, hcomp⟩ := exists_compDecays_pairCircuit hq
  obtain ⟨C₃, hC₃, hent⟩ := exists_entropyDecays_pairCircuit hq
  obtain ⟨g, hg0, hg1, hgap⟩ := hasGap_pairCircuit hq
  have hlz : 0 < Real.log (1 / z) := Real.log_pos (by rw [lt_div_iff₀ hz0]; linarith only [hz1])
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 3 + 4 * Real.log q + 2 * Real.log (1 / z) := ⟨_, rfl⟩
  have ha3 : 3 ≤ a := by linarith only [ha, hlq, hlz]
  have p1 : 0 < 1 / Real.log (1 / z) := one_div_pos.2 hlz
  have p2 : 0 < 5 / x₀ := by positivity
  have p3 : 0 < 1 / c := by positivity
  have p4 : 0 < 1 / g := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 200 + 1 / Real.log (1 / z) + (51 * a + 122) + 5 / x₀ + C₁ + C₃ + 1 / c + D + 1 / g := ⟨_, rfl⟩
  have hC1 : 200 ≤ C := by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, hD, p4]
  have hC0 : 0 < C := by linarith only [hC1]
  have hu0 := rateU_pos q
  have hu1 := rateU_le hq
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - rateU q := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith only [hρ, hu1]
  have hρ1 : ρ ≤ 1 := by linarith only [hρ, hu0]
  obtain ⟨n₁, hn₁⟩ := exists_log_le ((1 + η) / (2 * ρ) + C₁) (C₁ + 1)
  rw [← hρ]
  refine ⟨C, max C₂ 0, 1 - x₀, z, a, max (max n₀ n₁) 5, by linarith only [hC1], le_max_right _ _, fun n hn hn' => ?_⟩
  have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn')
  have hnn₁ : n₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn')
  have hn5 : 5 ≤ n := (le_max_right _ _).trans hn'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hnl : 0 ≤ n * Real.log n := mul_nonneg hn0.le hlogn
  have ht1 : 0 ≤ (1 + η) * (n * Real.log n / (2 * ρ)) :=
    mul_nonneg (by linarith only [hη]) (div_nonneg hnl (by linarith only [hρ0]))
  have ht2 : 0 ≤ n * Real.log n / (4 * ρ) := div_nonneg hnl (by linarith only [hρ0])
  have ht3 : 0 ≤ max C₂ 0 * n := mul_nonneg (le_max_right _ _) hn0.le
  have hs : 1 - (1 - x₀) = x₀ := by ring
  have hlog2 : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Real.log 2 ≤ Real.log (2 / δ) := fun δ h0 h1 =>
    Real.log_le_log two_pos (by rw [le_div_iff₀ h0]; linarith only [h1])
  have hCn : 0 < C * n := mul_pos hC0 hn0
  exact {
    one_le_u := hn1
    t₁_nonneg := ht1
    t₂_nonneg := add_nonneg ht2 ht3
    one_le_C := by linarith only [hC1]
    z_pos := hz0
    z_lt_one := hz1
    le_log_z := by
      rw [div_le_iff₀ hC0]
      have h1 := mul_le_mul_of_nonneg_left (show 1 / Real.log (1 / z) ≤ C by
        linarith only [hC, ha3, p2, hC₁, hC₃, p3, hD, p4]) hlz.le
      rwa [mul_one_div_cancel hlz.ne'] at h1
    a_ge := ha.ge
    a_le := by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, hD, p4]
    β_ge := by rw [hs]; exact hx₁
    β_le := by
      rw [hs, div_le_iff₀ hC0]
      have h1 := mul_le_mul_of_nonneg_left (show 5 / x₀ ≤ C by linarith only [hC, p1, ha3, hC₁, hC₃, p3, hD, p4]) hx₀.le
      rw [mul_div_cancel₀ _ hx₀.ne'] at h1
      linarith only [h1]
    disj := disj_pairCircuit hn
    grows := fun δ hδ hδ1 => by
      have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
      have h1 := hlog2 δ hδ0 hδ1
      have h2 : 0 ≤ Real.log (2 / δ) := by linarith only [h1, Real.log_two_gt_d9]
      have h3 : Real.log (2 / δ) ≤ 1 + Real.log n := by
        have h4 : 2 / δ ≤ 2 * n := by
          rw [div_le_iff₀ hδ0]
          have h5 : 1 ≤ δ * √n := by
            rwa [div_le_iff₀ (by positivity)] at hδ
          have h6 : √(n : ℝ) ≤ n := by
            rw [Real.sqrt_le_left hn0.le]
            exact le_self_pow₀ hn1 two_ne_zero
          have h7 := mul_le_mul_of_nonneg_left h6 hδ0.le
          linarith only [h5, h7]
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_mul two_ne_zero hn0.ne'] at h5
        linarith only [h5, Real.log_two_lt_d9]
      have hpos : 0 ≤ (1 + η) * (n * Real.log n / (2 * ρ)) + C₁ * n * Real.log (2 / δ) :=
        add_nonneg ht1 (mul_nonneg (mul_nonneg hC₁.le hn0.le) h2)
      have hceil := (Nat.ceil_lt_add_one hpos).le
      refine ⟨⌈(1 + η) * (n * Real.log n / (2 * ρ)) + C₁ * n * Real.log (2 / δ)⌉₊, hceil.trans ?_, ?_⟩
      · have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show C₁ ≤ C by linarith only [hC, p1, ha3, p2, hC₃, p3, hD, p4]) hn0.le) h2
        linarith only [h4]
      · rw [hs]
        refine hgrow n hn hnn₀ δ hδ hδ1 _ (by rw [← hρ]; exact Nat.le_ceil _) ?_
        have h4 := mul_le_mul_of_nonneg_left (hn₁ n hnn₁) hn0.le
        have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₁.le hn0.le)
        have h6 : (1 + η) * (n * Real.log n / (2 * ρ)) = n * ((1 + η) / (2 * ρ) * Real.log n) := by ring
        rw [h6] at hceil
        have h7 : ((⌈(1 + η) * (n * Real.log n / (2 * ρ)) + C₁ * n * Real.log (2 / δ)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [h6]
          linarith only [hceil, h4, h5, hn1]
        exact_mod_cast h7
    sym := by
      have hc1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn0).2 hn1
      refine ⟨1 / n, by positivity, hc1, ?_, fun r r' α _ _ X hX hT =>
        Circuit.exists_symmetrized hq (shiftInv_pairCircuit hn) (by positivity) hc1 (split_pairSL hn)
          (by linarith only [hx₁]) (by linarith only [hx₀]) hX hT⟩
      rw [hs]
      have h1 : 5 / (x₀ * (1 / n)) = 5 / x₀ * n := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC, p1, ha3, hC₁, hC₃, p3, hD, p4]) hn0.le
    ent := fun k e hk he0 he1 hkn => by
      have h1 : 0 ≤ (k : ℝ) + Real.log (1 / e) :=
        add_nonneg (Nat.cast_nonneg k) (Real.log_nonneg ((one_le_div he0).2 he1))
      have h2 : C₃ ≤ C := by linarith only [hC, p1, ha3, p2, hC₁, p3, hD, p4]
      have h3 := mul_le_mul_of_nonneg_right h2 h1
      obtain ⟨ℓ, T₀, h4, h5, h6, h7⟩ := hent k e hk he0 he1 n hn (h3.trans hkn)
      refine ⟨ℓ, T₀, h4.trans h3, h5.trans ?_, h6, h7⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hn0.le)
        (mul_nonneg (Nat.cast_nonneg k) ?_)) h1
      exact Real.log_nonneg (by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith only [this])
    cones := fun k L hL hkL => by
      have hL0 : 0 ≤ L := by linarith only [hL]
      have hCa : 51 * a + 122 ≤ C := by linarith only [hC, p1, p2, hC₁, hC₃, p3, hD, p4]
      have hCaL := mul_le_mul_of_nonneg_right hCa hL0
      obtain ⟨s, b, h1, h2, h3⟩ := cones_pairCircuit hq hn (a := a) (by linarith only [ha, hlz]) k L hL hkL
      refine ⟨s, b, h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hn0.le) hL0),
        h2.trans (Real.exp_le_exp.2 hCaL), fun J hJ => h3 J (hJ.trans ?_)⟩
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hCaL)) hn0.le
    comp := fun J J' hJ hJ' hJn hlog t => by
      refine CompDecays_mono (hcomp n hn J J' hn5 hJ hJ' (hJn.trans (mul_le_mul_of_nonneg_right ?_ hn0.le)) hlog _
        (le_trans ?_ (Nat.le_ceil _)) t) (by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, p4])
      · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hc, ← one_div]
        exact (show 1 / c ≤ C by linarith only [hC, p1, ha3, p2, hC₁, hC₃, hD, p4]).trans (le_exp_self C)
      · rw [← hρ]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le)
    merges := by
      refine ⟨1 / (200 * n), by positivity, ?_, ?_, fun t => merges_pairCircuit hq hn t⟩
      · rw [div_le_one (by positivity)]
        linarith only [hn1]
      · rw [one_div_one_div]
        exact mul_le_mul_of_nonneg_right hC1 hn0.le
    gap := fun k => by
      have h1 : g / n ≤ 1 := (div_le_one hn0).2 (hg1.trans hn1)
      refine HasGap_mono (hgap n hn k) (by linarith only [h1]) ?_
      have h2 : 1 / (C * n) ≤ g / n := by
        rw [div_le_div_iff₀ hCn hn0]
        have h3 := mul_le_mul_of_nonneg_left (show 1 / g ≤ C by linarith only [hC, p1, ha3, p2, hC₁, hC₃, p3, hD]) hg0.le
        rw [mul_one_div_cancel hg0.ne'] at h3
        have h4 := mul_le_mul_of_nonneg_right h3 hn0.le
        linarith only [h4]
      linarith only [h2]
    cover := fun ε hε hε1 T hT => by
      refine covers_pairCircuit hn hε hε1 (le_trans ?_ hT)
      have h1 := hlog2 ε hε hε1
      have h2 : 2 * (n : ℝ) / ε = n * (2 / ε) := by ring
      rw [h2, Real.log_mul hn0.ne' (by positivity)]
      have h3 : n * Real.log n / 2 ≤ (1 + η) * (n * Real.log n / (2 * ρ)) := by
        have h4 : n * Real.log n / 2 ≤ n * Real.log n / (2 * ρ) :=
          div_le_div_of_nonneg_left hnl (by linarith only [hρ0]) (by linarith only [hρ1])
        have h5 := mul_nonneg hη.le (hnl.trans (le_of_eq rfl) |> fun h => div_nonneg h (show 0 ≤ 2 * ρ by linarith only [hρ0]))
        linarith only [h4, h5]
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 1 / 2 ≤ C by linarith only [hC1]) hn0.le)
        (show 0 ≤ Real.log (2 / ε) by linarith only [h1, Real.log_two_gt_d9])
      linarith only [h3, h4, ht2, ht3] }

end StrongKDesign.UnifAdd

end
