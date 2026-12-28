import Designs.LowerBounds.EveryCircuitDepth.Layers
import Designs.LowerBounds.EveryCircuitDepth.SubsetMixture
import Designs.LowerBounds.SharpTwoDesign.Experiment
import Designs.TwoCopies.VoterReduction.LightConeProof
import Results.LowerBounds.EveryCircuit

/-!
# Strong additive error: the sharp lower bound on the depth of every circuit

Take a Pauli string on one site and evolve it through the circuit. Its support is a random subset of the voter set of
`SubsetMixture.lean`, conditioned on being nonempty. After `s` layers with `(2p)^s` much smaller than `n` the voter set has
at most `n/2` sites; after `r` more layers, with `u^r √n` large, it leaves many more than `√n` holes (`Layers.lean`). Each
hole is a site outside the support, and so the support is smaller than the support of a uniformly random string by more
than the fluctuations. The experiment `SharpLower.mean_support_le` sees the difference.

The coefficients are `1 / log (2p)` for the first phase and `1 / (2 log (1/u))` for the second one. The layers may be
different from each other, need not touch every site, and may be random with any correlations.

## Main results

* `suppEx_large_le`: after `s + r` layers the support is small, except with probability of order `(2p)^s / n + n / c²`,
  where `c ≤ u^r n / 2`.
* `StrongKDesign.strongDepthLowerSharp : StrongDepthLowerSharp`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace LayerHoles

open SharpLower

variable {n q : ℕ}

/-! ## Large supports -/

/-- `1` if the set has more than `τ` sites, otherwise `0`. -/
def large (τ : ℝ) (V : Finset (Fin n)) : ℝ := if (V.card : ℝ) ≤ τ then 0 else 1

theorem large_nonneg (τ : ℝ) (V : Finset (Fin n)) : 0 ≤ large τ V := by
  unfold large
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem large_le_one (τ : ℝ) (V : Finset (Fin n)) : large τ V ≤ 1 := by
  unfold large
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Chebyshev's inequality for the size of a random subset. -/
theorem mixEx_large_le {b w t τ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hw0 : 0 ≤ w) (ht : 0 ≤ t) (hw : 1 ≤ w * t ^ 2)
    {D : Finset (Fin n)} (h : (1 - b) * D.card + t ≤ τ) :
    mixEx b D (large τ) ≤ w * (b * (1 - b) * D.card) := by
  have hpt : ∀ T : Finset (Fin n), large τ T ≤ w * ((T.card : ℝ) - (1 - b) * D.card) ^ 2 := by
    intro T
    by_cases hT : (T.card : ℝ) ≤ τ
    · have h1 : large τ T = 0 := by
        unfold large
        exact ite_eq_left hT
      rw [h1]
      exact mul_nonneg hw0 (sq_nonneg _)
    · have h1 : large τ T = 1 := by
        unfold large
        exact ite_eq_right hT
      rw [h1]
      have h2 : t ≤ (T.card : ℝ) - (1 - b) * D.card := by linarith only [h, not_le.1 hT]
      have h3 : t ^ 2 ≤ ((T.card : ℝ) - (1 - b) * D.card) ^ 2 := pow_le_pow_left₀ ht h2 2
      exact hw.trans (mul_le_mul_of_nonneg_left h3 hw0)
  have h1 := mixEx_mono hb0 hb1 D hpt
  have h2 := mixEx_const_mul b D w (fun T => ((T.card : ℝ) - (1 - b) * D.card) ^ 2)
  have h3 := mixEx_card_sq b D ((1 - b) * D.card)
  rw [sub_self, zero_pow two_ne_zero, zero_add] at h3
  rw [h3] at h2
  exact h1.trans h2.le

theorem mixEx_large_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (τ : ℝ) (D : Finset (Fin n)) :
    mixEx b D (large τ) ≤ 1 :=
  (mixEx_mono hb0 hb1 D (G := fun _ => 1) (large_le_one τ)).trans (mixEx_one b D).le

/-- The layers of the reversed gate list. -/
theorem exists_layers_reverse {S : List (Edge n)} {T : ℕ} (hS : IsLayered S.get T) :
    ∃ Ls : List (List (Edge n)), Ls.length = T ∧ (∀ M ∈ Ls, M.Pairwise GateDisjoint) ∧ S.reverse = Ls.flatten := by
  obtain ⟨Ls, h1, h2, h3⟩ := isLayered_rev hS
  refine ⟨Ls, h1, h2, ?_⟩
  rw [ofFn_rev, List.ofFn_get] at h3
  exact h3

/-- **The support after `s + r` layers.** If `c ≤ u^r n / 2`, the support started at one site is larger than
`meanSize n q - c/8` with probability at most of order `(2p)^s / n + n / c²`. -/
theorem suppEx_large_le (hq : 2 ≤ q) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c) {s r : ℕ}
    (hc : c ≤ holeRate q ^ r * (n / 2)) {S : List (Edge n)} (hS : IsLayered S.get (s + r)) (x : Fin n) :
    suppEx q S (fun φ => large (meanSize n q - c / 8) (φ {x})) ≤
      4 / 3 * (8 * ((2 * coefP q) ^ s / n) + 8 * (n / c ^ 2)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 1 ≤ q := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact div_nonneg zero_le_one (sq_nonneg _)
  have hb4 : b ≤ 1 / 4 := by
    rw [hb]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hq'])
  have hb1 : b ≤ 1 := by linarith only [hb4]
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = 1 / c ^ 2 := ⟨_, rfl⟩
  have hc2 : 0 < c ^ 2 := pow_pos hc0 2
  have hw0 : 0 ≤ w := by
    rw [hwdef]
    exact div_nonneg zero_le_one hc2.le
  have hw : w * c ^ 2 = 1 := by
    rw [hwdef]
    exact div_mul_cancel₀ _ hc2.ne'
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = meanSize n q - c / 8 := ⟨_, rfl⟩
  have hτ' : τ = 1 + (1 - b) * ((n : ℝ) - 1) - c / 8 := by rw [hτ, meanSize, ← hb]
  rw [← hτ]
  -- a random subset of a set with many holes is small
  have hpt : ∀ D : Finset (Fin n), mixEx b D (large τ) ≤ 4 * w * (max (c - holes D) 0) ^ 2 + 4 * w * n := by
    intro D
    have hwn : 0 ≤ 4 * w * n := mul_nonneg (mul_nonneg (by norm_num) hw0) hn0.le
    have hw4 : 0 ≤ 4 * w := mul_nonneg (by norm_num) hw0
    rcases le_total (holes D) (c / 2) with h | h
    · have h1 : c / 2 ≤ max (c - holes D) 0 := le_max_of_le_left (by linarith only [h])
      have h2 : (c / 2) ^ 2 ≤ (max (c - holes D) 0) ^ 2 := pow_le_pow_left₀ (by linarith only [hc0]) h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 hw4
      have h4 : 4 * w * (c / 2) ^ 2 = 1 := by linear_combination hw
      have h5 := mixEx_large_le_one hb0 hb1 τ D
      linarith only [h3, h4, h5, hwn]
    · have hH : holes D = (n : ℝ) - D.card := rfl
      have h1 : 3 / 4 * (c / 2) ≤ (1 - b) * holes D :=
        mul_le_mul (by linarith only [hb4]) h (by linarith only [hc0]) (by linarith only [hb1])
      rw [hH] at h1
      have h2 : (1 - b) * D.card + c / 4 ≤ τ := by
        rw [hτ']
        linarith only [h1, hb0]
      have h3 : 16 * w * (c / 4) ^ 2 = 1 := by linear_combination hw
      have h4 := mixEx_large_le hb0 hb1 (w := 16 * w) (mul_nonneg (by norm_num) hw0) (by linarith only [hc0]) h3.ge h2
      have h5 : b * (1 - b) ≤ 1 / 4 := by nlinarith only [sq_nonneg (b - 1 / 2)]
      have h6 : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ D).trans_eq (Fintype.card_fin n)
      have h7 : b * (1 - b) * D.card ≤ 1 / 4 * n := mul_le_mul h5 h6 (Nat.cast_nonneg _) (by norm_num)
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 16 * w from mul_nonneg (by norm_num) hw0)
      have h9 := mul_nonneg hw4 (sq_nonneg (max (c - holes D) 0))
      linarith only [h4, h8, h9]
  -- the voter model
  obtain ⟨Ls, hlen, hL, hfl⟩ := exists_layers_reverse hS
  have hvoter := sq_two_phases hq hn hc hL hlen x
  have h1 : Coins.ex q Ls.flatten {x} (fun D => mixEx b D (large τ)) ≤
      Coins.ex q Ls.flatten {x} (fun D => 4 * w * (max (c - holes D) 0) ^ 2 + 4 * w * n) :=
    Coins.ex_mono q _ _ hpt
  have h2 : Coins.ex q Ls.flatten {x} (fun D => 4 * w * (max (c - holes D) 0) ^ 2 + 4 * w * n) =
      4 * w * Coins.ex q Ls.flatten {x} (fun D => (max (c - holes D) 0) ^ 2) + 4 * w * n :=
    (isMarkov_ex q Ls.flatten).affine (4 * w) (4 * w * n) (fun D => (max (c - holes D) 0) ^ 2) {x}
  have h3 := mul_le_mul_of_nonneg_left hvoter (show 0 ≤ 4 * w from mul_nonneg (by norm_num) hw0)
  -- the support chain
  have h4 : b * suppEx q S (fun φ => large τ (φ ∅)) + (1 - b) * suppEx q S (fun φ => large τ (φ {x})) =
      Coins.ex q Ls.flatten {x} (fun D => mixEx b D (large τ)) := by
    have h5 := mixEx_suppEx hq1 S (large τ) {x}
    rw [← hb, hfl] at h5
    exact (mixEx_singleton b x fun V => suppEx q S fun φ => large τ (φ V)).symm.trans h5
  have hnn : ∀ V : Finset (Fin n), 0 ≤ suppEx q S (fun φ => large τ (φ V)) := by
    intro V
    have h5 := suppEx_mono_nested hq1 S (F := fun _ => 0) (G := fun φ => large τ (φ V))
      fun φ _ _ => large_nonneg τ (φ V)
    rw [suppEx_const] at h5
    exact h5
  have h5 := mul_nonneg hb0 (hnn ∅)
  have h6 := mul_le_mul_of_nonneg_right (show 3 / 4 ≤ 1 - b by linarith only [hb4]) (hnn {x})
  have h7 : 4 * w * (c ^ 2 * (2 / n) * (2 * coefP q) ^ s + n) =
      8 * ((2 * coefP q) ^ s / n) + 4 * (w * n) := by
    linear_combination (8 * ((2 * coefP q) ^ s / n)) * hw
  have h8 : (n : ℝ) / c ^ 2 = w * n := by
    rw [hwdef]
    ring
  rw [h2] at h1
  rw [h7] at h3
  rw [h8]
  linarith only [h1, h3, h4, h5, h6]

/-- The same for the event that the support is small. -/
theorem le_suppEx_small (hq : 2 ≤ q) (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c) {s r : ℕ}
    (hc : c ≤ holeRate q ^ r * (n / 2)) {S : List (Edge n)} (hS : IsLayered S.get (s + r)) (x : Fin n) :
    1 - 4 / 3 * (8 * ((2 * coefP q) ^ s / n) + 8 * (n / c ^ 2)) ≤
      suppEx q S (fun φ => if ((φ {x}).card : ℝ) ≤ meanSize n q - c / 8 then 1 else 0) := by
  have h1 := suppEx_large_le hq hn hc0 hc hS x
  have e : (fun φ : Finset (Fin n) → Finset (Fin n) =>
      if ((φ {x}).card : ℝ) ≤ meanSize n q - c / 8 then (1 : ℝ) else 0) =
        fun φ : Finset (Fin n) → Finset (Fin n) => 1 - large (meanSize n q - c / 8) (φ {x}) := by
    funext φ
    unfold large
    split_ifs
    · rw [sub_zero]
    · rw [sub_self]
  have h2 := suppEx_sub q S (fun _ => 1) (fun φ => large (meanSize n q - c / 8) (φ {x}))
  rw [suppEx_const] at h2
  rw [e, h2]
  linarith only [h1]

/-! ## Numbers -/

/-- A number of layers below the sum of two bounds splits into two parts. -/
theorem exists_split_two {T : ℕ} {G R : ℝ} (hG : 0 ≤ G) (hR : 0 ≤ R) (h : (T : ℝ) < G + R) :
    ∃ s r : ℕ, s + r = T ∧ (s : ℝ) ≤ G ∧ (r : ℝ) ≤ R + 1 := by
  by_cases h1 : T ≤ ⌊G⌋₊
  · refine ⟨T, 0, by omega, (Nat.cast_le.2 h1).trans (Nat.floor_le hG), ?_⟩
    rw [Nat.cast_zero]
    linarith only [hR]
  · refine ⟨⌊G⌋₊, T - ⌊G⌋₊, by omega, Nat.floor_le hG, ?_⟩
    have h2 : ((T - ⌊G⌋₊ : ℕ) : ℝ) = (T : ℝ) - (⌊G⌋₊ : ℝ) := Nat.cast_sub (by omega)
    rw [h2]
    linarith only [h, Nat.lt_floor_add_one G]

theorem pow_mul_rpow_le {m η : ℝ} (hm : 0 < m) (hn : 1 ≤ n) {s : ℕ}
    (h : (s : ℝ) * Real.log m ≤ (1 - η) * Real.log n) : m ^ s * (n : ℝ) ^ η ≤ n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have e1 : m ^ s = Real.exp (s * Real.log m) := by rw [Real.exp_nat_mul, Real.exp_log hm]
  have e2 : (n : ℝ) ^ η = Real.exp (Real.log n * η) := Real.rpow_def_of_pos hn0 η
  calc m ^ s * (n : ℝ) ^ η = Real.exp (s * Real.log m + Real.log n * η) := by rw [e1, e2, Real.exp_add]
    _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.2 (by linarith only [h])
    _ = n := Real.exp_log hn0

theorem rpow_le_pow_mul {u η : ℝ} (hu : 0 < u) (hn : 1 ≤ n) {r : ℕ}
    (h : ((r : ℝ) - 1) * (2 * -Real.log u) ≤ (1 - η) * Real.log n) : u ^ 2 * (n : ℝ) ^ η ≤ (u ^ r) ^ 2 * n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have e1 : u ^ r = Real.exp (r * Real.log u) := by rw [Real.exp_nat_mul, Real.exp_log hu]
  have e2 : (n : ℝ) ^ η = Real.exp (Real.log n * η) := Real.rpow_def_of_pos hn0 η
  have e3 : Real.exp (Real.log u + Real.log u + Real.log n * η) = u * u * (n : ℝ) ^ η := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hu, e2]
  have e4 : Real.exp (r * Real.log u + r * Real.log u + Real.log n) = u ^ r * u ^ r * n := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hn0, ← e1]
  calc u ^ 2 * (n : ℝ) ^ η = Real.exp (Real.log u + Real.log u + Real.log n * η) := by
        rw [e3]
        ring
    _ ≤ Real.exp (r * Real.log u + r * Real.log u + Real.log n) := Real.exp_le_exp.2 (by linarith only [h])
    _ = (u ^ r) ^ 2 * n := by
        rw [e4]
        ring

theorem mul_exp_neg_le_one (z : ℝ) : z * Real.exp (-z) ≤ 1 := by
  have h1 : z ≤ Real.exp z := by linarith only [Real.add_one_le_exp z]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
  have h3 : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith only [h2, h3]

theorem le_mean_of_prob (X : RandomSchedule n) {f : List (Edge n) → ℝ} {c : ℝ}
    (h : ∀ ω, X.prob ω ≠ 0 → c ≤ f (X.sched ω)) : c ≤ X.mean f := by
  have h1 : ∑ ω, X.prob ω * c = c := by rw [← sum_mul, X.sum_prob, one_mul]
  have h2 : ∑ ω, X.prob ω * c ≤ ∑ ω, X.prob ω * f (X.sched ω) := by
    refine sum_le_sum fun ω _ => ?_
    by_cases h0 : X.prob ω = 0
    · have h3 : X.prob ω * c = X.prob ω * f (X.sched ω) := by rw [h0, zero_mul, zero_mul]
      exact h3.le
    · exact mul_le_mul_of_nonneg_left (h ω h0) (X.prob_nonneg ω)
  exact h1.symm.trans_le h2

theorem holeRate_eq_inv (q : ℕ) : holeRate q = (((q : ℝ) ^ 2 + 1) / 2)⁻¹ := by
  have h1 : holeRate q = 2 * (1 / ((q : ℝ) ^ 2 + 1)) := rfl
  rw [h1, inv_div, mul_one_div]

/-- **The bound with explicit error terms.** Let `y = n^η` and `v = 1/u²`. If `s + r` layers are a strong `k`-design and
`s` and `r` are below the two bounds, then `(1 - ε) y ≤ 11 + 4140 v`. -/
theorem error_bound [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) {k : ℕ} (hk : 2 ≤ k) {ε η v : ℝ} {s r : ℕ}
    (hv : v * holeRate q ^ 2 = 1) (hv0 : 0 < v) (hy : 256 * v ≤ (n : ℝ) ^ η)
    (hs : (s : ℝ) * Real.log (2 * coefP q) ≤ (1 - η) * Real.log n)
    (hr : ((r : ℝ) - 1) * (2 * -Real.log (holeRate q)) ≤ (1 - η) * Real.log n) (X : RandomSchedule n)
    (hX : ∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get (s + r))
    (h : ApproxDesign.IsStrongDesign (ApproxDesign.scheduleLaw q X) k ε) :
    (n : ℝ) ^ η * (1 - ε) ≤ 11 + 4140 * v := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu0 := holeRate_pos q
  have hu1 := holeRate_le hq
  have hm0 : 0 < 2 * coefP q := by linarith only [hu1, two_mul_coefP q]
  have hgrow := pow_mul_rpow_le hm0 hn hs
  have hdec := rpow_le_pow_mul hu0 hn hr
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (n : ℝ) ^ η := ⟨_, rfl⟩
  rw [← hydef] at hy hgrow hdec ⊢
  have hy0 : 0 < y := by linarith only [hy, hv0]
  obtain ⟨u, hudef⟩ : ∃ u, u = holeRate q := ⟨_, rfl⟩
  rw [← hudef] at hv hu0 hdec
  -- the threshold
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = u ^ r * (n / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact mul_pos (pow_pos hu0 r) (by linarith only [hn0])
  have hc : c ≤ holeRate q ^ r * (n / 2) := by
    rw [← hudef]
    exact hcdef.le
  have hc4 : u ^ 2 * y * n ≤ 4 * c ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hdec hn0.le
    have h2 : 4 * c ^ 2 = (u ^ r) ^ 2 * n * n := by
      rw [hcdef]
      ring
    rw [h2]
    exact h1
  have huy : 256 ≤ u ^ 2 * y := by
    have h1 := mul_le_mul_of_nonneg_left hy (sq_nonneg u)
    have h2 : u ^ 2 * (256 * v) = 256 := by linear_combination 256 * hv
    linarith only [h1, h2]
  have hc8 : 8 ≤ c := by
    have h1 : u ^ 2 * y * 1 ≤ u ^ 2 * y * n := mul_le_mul_of_nonneg_left hn1 (by linarith only [huy])
    have h2 : 64 ≤ c ^ 2 := by linarith only [h1, hc4, huy]
    by_contra h3
    have h4 : c < 8 := not_le.1 h3
    have h5 : 0 < (8 - c) * c := mul_pos (sub_pos.2 h4) hc0
    have h6 : (8 - c) * c = 8 * c - c ^ 2 := by ring
    linarith only [h2, h4, h5, h6]
  -- the test
  have hcirc : 1 - 4 / 3 * (8 * ((2 * coefP q) ^ s / n) + 8 * (n / c ^ 2)) ≤
      X.mean fun S => suppEx q S fun φ =>
        if ((φ {(⟨0, by omega⟩ : Fin n)}).card : ℝ) ≤ meanSize n q - c / 8 then 1 else 0 :=
    le_mean_of_prob X fun ω h0 => le_suppEx_small hq hn hc0 hc (hX ω h0) ⟨0, by omega⟩
  have hhaar := card_small_supp_le (n := n) (q := q) hq hn (θ := c / 8) (by linarith only [hc8])
  have htest : (X.mean fun S => suppEx q S fun φ =>
      if ((φ {(⟨0, by omega⟩ : Fin n)}).card : ℝ) ≤ meanSize n q - c / 8 then 1 else 0) ≤
        ε + 2 * Real.exp (-((c / 8) ^ 2 / (8 * n))) :=
    (mean_support_le hq hk X h ⟨0, by omega⟩ fun W => (W.card : ℝ) ≤ meanSize n q - c / 8).trans
      (add_le_add le_rfl hhaar)
  -- the three error terms
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-((c / 8) ^ 2 / (8 * n))) := ⟨_, rfl⟩
  have hEy : y * E ≤ 2048 * v := by
    have h1 : u ^ 2 * y / 2048 ≤ (c / 8) ^ 2 / (8 * n) := by
      rw [le_div_iff₀ (by linarith only [hn0])]
      linarith only [hc4]
    have h2 : E ≤ Real.exp (-(u ^ 2 * y / 2048)) := by
      rw [hE]
      exact Real.exp_le_exp.2 (neg_le_neg h1)
    have h3 : 0 ≤ u ^ 2 * y / 2048 := by linarith only [huy]
    have h4 := (mul_le_mul_of_nonneg_left h2 h3).trans (mul_exp_neg_le_one _)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2048 * v by linarith only [hv0])
    have h6 : 2048 * v * (u ^ 2 * y / 2048 * E) = y * E := by linear_combination (y * E) * hv
    linarith only [h5, h6]
  have hMy : y * ((2 * coefP q) ^ s / n) ≤ 1 := by
    have h1 : y * ((2 * coefP q) ^ s / n) = (2 * coefP q) ^ s * y / n := by ring
    rw [h1, div_le_one hn0]
    exact hgrow
  have hNy : y * (n / c ^ 2) ≤ 4 * v := by
    have h1 : y * (n / c ^ 2) = y * n / c ^ 2 := by ring
    rw [h1, div_le_iff₀ (pow_pos hc0 2)]
    have h2 := mul_le_mul_of_nonneg_left hc4 hv0.le
    have h3 : v * (u ^ 2 * y * n) = y * n := by linear_combination (y * n) * hv
    linarith only [h2, h3]
  rw [← hE] at htest
  have h1 := mul_le_mul_of_nonneg_left (hcirc.trans htest) hy0.le
  obtain ⟨M, hM⟩ : ∃ M, M = (2 * coefP q) ^ s / (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n : ℝ) / c ^ 2 := ⟨_, rfl⟩
  rw [← hM] at hMy h1
  rw [← hN] at hNy h1
  have h2 : y * (1 - 4 / 3 * (8 * M + 8 * N)) = y - 32 / 3 * (y * M) - 32 / 3 * (y * N) := by ring
  have h3 : y * (ε + 2 * E) = y * ε + 2 * (y * E) := by ring
  have h4 : y * (1 - ε) = y - y * ε := by ring
  rw [h2, h3] at h1
  rw [h4]
  linarith only [h1, hEy, hMy, hNy, hv0]

end LayerHoles

open LayerHoles StrongKDesign

/-- **Every circuit: the sharp lower bound on the depth for strong additive error.** -/
theorem _root_.StrongKDesign.strongDepthLowerSharp : StrongDepthLowerSharp := by
  intro q η ε hq hη hε
  have : NeZero q := ⟨by omega⟩
  have hu0 := holeRate_pos q
  have hu1 := holeRate_le hq
  have hu2 : 0 < holeRate q ^ 2 := pow_pos hu0 2
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = 1 / holeRate q ^ 2 := ⟨_, rfl⟩
  have hv : v * holeRate q ^ 2 = 1 := by
    rw [hvdef]
    exact div_mul_cancel₀ _ hu2.ne'
  have hv0 : 0 < v := by
    rw [hvdef]
    exact div_pos one_pos hu2
  have hε1 : 0 < 1 - ε := sub_pos.2 hε
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (11 + 4140 * v) / (1 - ε) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact div_pos (by linarith only [hv0]) hε1
  -- `n^η` is large
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (htend.eventually (Filter.eventually_ge_atTop (A + 256 * v + 1)))
  refine ⟨max N 1, fun n k T X hn hk hX hdes => ?_⟩
  have hy : A + 256 * v + 1 ≤ (n : ℝ) ^ η := hN n ((le_max_left N 1).trans hn)
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  -- the two rates
  have hm : 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) = 2 * coefP q := by
    rw [coefP, mul_div_assoc]
  have hL : Real.log (((q : ℝ) ^ 2 + 1) / 2) = -Real.log (holeRate q) := by
    rw [holeRate_eq_inv, Real.log_inv, neg_neg]
  rw [hm, hL]
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = Real.log (2 * coefP q) := ⟨_, rfl⟩
  obtain ⟨lu, hlu⟩ : ∃ lu, lu = 2 * -Real.log (holeRate q) := ⟨_, rfl⟩
  have hlm0 : 0 < lm := by
    rw [hlm]
    exact Real.log_pos (by linarith only [hu1, two_mul_coefP q])
  have hlu0 : 0 < lu := by
    rw [hlu]
    have := Real.log_neg hu0 (by linarith only [hu1])
    linarith only [this]
  rw [← hlm, ← hlu]
  have hsum : 0 ≤ Real.log n / lm + Real.log n / lu := add_nonneg (div_nonneg hl hlm0.le) (div_nonneg hl hlu0.le)
  rcases le_total 1 η with hη1 | hη1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hη1]) hsum).trans (Nat.cast_nonneg T)
  by_contra hT
  have hT' : (T : ℝ) < (1 - η) * (Real.log n / lm) + (1 - η) * (Real.log n / lu) := by
    rw [← mul_add]
    exact not_le.1 hT
  have hη2 : 0 ≤ 1 - η := sub_nonneg.2 hη1
  obtain ⟨s, r, hsr, hs, hr⟩ := exists_split_two (mul_nonneg hη2 (div_nonneg hl hlm0.le))
    (mul_nonneg hη2 (div_nonneg hl hlu0.le)) hT'
  have hs' : (s : ℝ) * lm ≤ (1 - η) * Real.log n := by
    have h1 := mul_le_mul_of_nonneg_right hs hlm0.le
    rw [mul_assoc, div_mul_cancel₀ _ hlm0.ne'] at h1
    exact h1
  have hr' : ((r : ℝ) - 1) * lu ≤ (1 - η) * Real.log n := by
    have h0 : (r : ℝ) - 1 ≤ (1 - η) * (Real.log n / lu) := by linarith only [hr]
    have h1 := mul_le_mul_of_nonneg_right h0 hlu0.le
    rw [mul_assoc, div_mul_cancel₀ _ hlu0.ne'] at h1
    exact h1
  rw [hlm] at hs'
  rw [hlu] at hr'
  have hbound := error_bound hq hn1 hk hv hv0 (by linarith only [hy, hA0]) hs' hr' X
    (fun ω h0 => by
      rw [hsr]
      exact hX ω h0) hdes
  have h1 : A * (1 - ε) = 11 + 4140 * v := by
    rw [hA]
    exact div_mul_cancel₀ _ hε1.ne'
  have h2 : A * (1 - ε) < (n : ℝ) ^ η * (1 - ε) :=
    mul_lt_mul_of_pos_right (by linarith only [hy, hv0]) hε1
  linarith only [hbound, h1, h2]

end StrongDesign

end
