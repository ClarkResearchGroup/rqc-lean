import Designs.LowerBounds.SharpTwoDesign.Assembly
import Designs.LowerBounds.SharpTwoDesign.MatchingMoments
import Results.LowerBounds.TwoDesignsSharp

/-!
# Random perfect matchings: the sharp lower bound for strong 2-designs

One layer of gates on a uniformly random perfect matching is an averaging operator on functions of the support. With
`p = 2/(q² + 1)` and `m = 2 - p`:

* the size of the support stays at `1` with probability `p` and grows in the mean at most by `m`;
* its distance to `meanSize n q` contracts in the mean at most by `p - m / (2 (n - 1))`;
* its variance after one layer is at most `3 n`.

`depth_lower_of_chain` turns this into the bound.

## Main results

* `matchAvg_suppEx_eq_iterate`: `T` layers are `T` steps of `layerOp`.
* `layerOp_card`, `layerOp_drift`, `layerOp_var_le`: the mean and the variance of the size after one layer.
* `StrongDesign.twoDesignPerfectMatchingsLower : TwoDesignPerfectMatchingsLower`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace SharpLower

open Graphical StrongKDesign LayerGates

variable {n q : ℕ}

/-! ## One layer as an operator -/

/-- The mean of `F` after one layer of gates on a uniformly random perfect matching. -/
def layerOp (q : ℕ) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ :=
  permAvg n fun σ => suppEx q (matchLayer σ) fun φ => F (φ V)

/-- `T` layers. -/
theorem matchAvg_suppEx_eq_iterate (q T : ℕ) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    matchAvg n T (fun l => suppEx q l fun φ => F (φ V)) = (layerOp q)^[T] F V := by
  induction T generalizing V with
  | zero =>
    rw [matchAvg_zero, suppEx_nil]
    rfl
  | succ T ih =>
    rw [matchAvg_succ_right, Function.iterate_succ_apply', layerOp]
    simp only [← ih, suppEx_append, Function.comp_apply]
    simp only [permAvg, suppEx, markEx, matchAvg_const_mul, matchAvg_sum]

theorem isMarkov_layerOp (hq1 : 1 ≤ q) : IsMarkov Finset.Nonempty (layerOp (n := n) q) where
  mono F G h V hV := permAvg_mono fun σ => suppEx_mono_nested hq1 (matchLayer σ) fun φ _ hφ => h (φ V) (hφ V hV)
  const c V := by
    simp only [layerOp, suppEx_const, permAvg_const]
  linear a b F G V := by
    have h1 : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => a * F (φ V) + b * G (φ V)) =
        a * suppEx q (matchLayer σ) (fun φ => F (φ V)) + b * suppEx q (matchLayer σ) (fun φ => G (φ V)) := by
      intro σ
      rw [suppEx_add, suppEx_const_mul, suppEx_const_mul]
    simp only [layerOp, h1, permAvg_add, permAvg_const_mul]

/-- The law of the size of the support after one layer, given the matching. -/
theorem suppEx_size (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (h : ℕ → ℝ) :
    suppEx q (matchLayer σ) (fun φ => h (φ V).card) =
      sizeEx (oneSiteProb q) (meetCount V (matchLayer σ)) h := by
  have := suppEx_card q (matchLayer σ) (matchLayer_pairwise σ) V h
  rw [freeSites_matchLayer hn, card_empty] at this
  exact this

/-- The mean size of the support after one layer. -/
theorem layerOp_card (hn : Even n) (V : Finset (Fin n)) :
    layerOp q (fun W => (W.card : ℝ)) V =
      (2 - oneSiteProb q) * (V.card - ((n / 2 : ℕ) : ℝ) * pairProb n V.card) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => ((φ V).card : ℝ)) =
      (2 - oneSiteProb q) * (V.card - ∑ i, pairIn V σ i) := by
    intro σ
    rw [← meetCount_eq hn σ V, ← sizeEx_cast]
    exact suppEx_size hn σ V fun w => (w : ℝ)
  have h2 : layerOp q (fun W => (W.card : ℝ)) V =
      permAvg n fun σ => (2 - oneSiteProb q) * (V.card - ∑ i, pairIn V σ i) := congrArg (permAvg n) (funext h1)
  rw [h2, permAvg_const_mul, permAvg_sub, permAvg_const, permAvg_sum_pairIn]

/-- The variance of the size of the support after one layer is at most `3 n`. -/
theorem layerOp_var_le (hq : 2 ≤ q) (hn : Even n) (hn4 : 4 ≤ n) {V : Finset (Fin n)} (hV : V.Nonempty) :
    layerOp q (fun W => ((W.card : ℝ) - layerOp q (fun W => (W.card : ℝ)) V) ^ 2) V ≤ 3 * n := by
  have hp0 := oneSiteProb_pos q
  have hp1 := oneSiteProb_le_one hq
  have hw := card_eq_one_or V hV
  have hvar := permAvg_var_pairIn_le hn4 hw
  have hM := two_mul_half hn
  have hwn : (V.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ V).trans_eq (Fintype.card_fin n)
  have hw1 : 1 ≤ (V.card : ℝ) := by
    rcases hw with h | h
    · exact h.ge
    · linarith only [h]
  have hP0 := pairProb_nonneg (n := n) (by omega) hw1
  have hM0 : 0 ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [layerOp_card hn]
  obtain ⟨p, hp⟩ : ∃ p, p = oneSiteProb q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ((n / 2 : ℕ) : ℝ) * pairProb n (V.card : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg hM0 hP0
  have hmean : permAvg n (fun σ => ∑ i, pairIn V σ i) = c := by
    rw [hc]
    exact permAvg_sum_pairIn V
  rw [← hp, ← hc]
  rw [← hp] at hp0 hp1
  rw [← hc] at hvar
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      suppEx q (matchLayer σ) (fun φ => (((φ V).card : ℝ) - (2 - p) * (V.card - c)) ^ 2) =
        (2 - p) ^ 2 * (∑ i, pairIn V σ i - c) ^ 2 + p * (1 - p) * (V.card - ∑ i, pairIn V σ i) := by
    intro σ
    have h2 := suppEx_size (q := q) hn σ V fun w => ((w : ℝ) - (2 - p) * (V.card - c)) ^ 2
    rw [← hp, sizeEx_sq, meetCount_eq hn σ V] at h2
    refine h2.trans ?_
    ring
  have h2 : layerOp q (fun W => ((W.card : ℝ) - (2 - p) * (V.card - c)) ^ 2) V =
      permAvg n fun σ => (2 - p) ^ 2 * (∑ i, pairIn V σ i - c) ^ 2 + p * (1 - p) * (V.card - ∑ i, pairIn V σ i) :=
    congrArg (permAvg n) (funext h1)
  rw [h2, permAvg_add, permAvg_const_mul, permAvg_const_mul, permAvg_sub, permAvg_const, hmean]
  have g1 : (2 - p) ^ 2 ≤ 4 := by nlinarith only [hp0, hp1]
  have g2 : 0 ≤ p * (1 - p) := mul_nonneg hp0.le (sub_nonneg.2 hp1)
  have g3 : p * (1 - p) ≤ 1 := by nlinarith only [hp0, hp1]
  have g4 := mul_le_mul_of_nonneg_left hvar (sq_nonneg (2 - p))
  have g5 := mul_le_mul_of_nonneg_right g1 hM0
  have g6 : p * (1 - p) * ((V.card : ℝ) - c) ≤ p * (1 - p) * n :=
    mul_le_mul_of_nonneg_left (by linarith only [hwn, hc0]) g2
  have g7 := mul_le_mul_of_nonneg_right g3 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [g4, g5, g6, g7, hM, hM0]

/-! ## The drift -/

theorem drift_identity {m β a t w : ℝ} (hβ : β * (2 * t) = m) (hm : m * (2 - a) = 2) :
    (1 + a * t) - (m * w - β * (w * (w - 1))) - (2 - m - β) * ((1 + a * t) - w) = β * ((1 + a * t) - w) ^ 2 := by
  linear_combination (2 * w - (1 + a * t)) * (a / 2) * hβ - (2 * w - (1 + a * t)) * (1 / 2) * hm

/-- The mean size after one layer, as a polynomial in the size. -/
theorem layerOp_card' (hn : Even n) (hn2 : 2 ≤ n) (V : Finset (Fin n)) :
    layerOp q (fun W => (W.card : ℝ)) V = (2 - oneSiteProb q) * V.card -
      (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1)) * (V.card * (V.card - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h0 : (n : ℝ) ≠ 0 := by
    intro h
    linarith only [hn', h]
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    intro h
    linarith only [hn', h]
  have hM : ((n / 2 : ℕ) : ℝ) = n / 2 := by
    have := two_mul_half hn
    linarith only [this]
  have key : (n : ℝ) / 2 * (V.card * (V.card - 1) / ((n : ℝ) * (n - 1))) =
      V.card * (V.card - 1) / (2 * ((n : ℝ) - 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero h0 h1)) (mul_ne_zero two_ne_zero h1)]
    ring
  rw [layerOp_card hn, hM, pairProb, key]
  ring

/-- The drift of the size of the support towards `meanSize n q`. -/
theorem layerOp_drift (hq : 2 ≤ q) (hn : Even n) (hn2 : 2 ≤ n) (V : Finset (Fin n)) :
    (oneSiteProb q - (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1))) * (meanSize n q - V.card) ≤
      meanSize n q - layerOp q (fun W => (W.card : ℝ)) V := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ht : 0 < 2 * ((n : ℝ) - 1) := by linarith only [hn']
  have hp1 := oneSiteProb_le_one hq
  have hQ : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (by linarith only [hq']) 2
  have hm : (2 - oneSiteProb q) * (2 - (1 - 1 / (q : ℝ) ^ 2)) = 2 := by
    have h1 : oneSiteProb q * ((q : ℝ) ^ 2 + 1) = 2 :=
      div_mul_cancel₀ _ (add_pos hQ one_pos).ne'
    have h2 : 1 / (q : ℝ) ^ 2 * (q : ℝ) ^ 2 = 1 := div_mul_cancel₀ _ hQ.ne'
    linear_combination (-(1 / (q : ℝ) ^ 2)) * h1 + oneSiteProb q * h2
  have hβ0 : 0 ≤ (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1)) := div_nonneg (by linarith only [hp1]) ht.le
  have h := drift_identity (w := (V.card : ℝ)) (div_mul_cancel₀ (2 - oneSiteProb q) ht.ne') hm
  have h2 := mul_nonneg hβ0 (sq_nonneg ((1 + (1 - 1 / (q : ℝ) ^ 2) * ((n : ℝ) - 1)) - (V.card : ℝ)))
  rw [layerOp_card' hn hn2, meanSize]
  linarith only [h, h2]

theorem oneSiteProb_le (hq : 2 ≤ q) : oneSiteProb q ≤ 2 / 5 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold oneSiteProb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hq']

/-! ## The rate -/

/-- The logarithm of the contraction factor, up to a correction of order `1/n`. -/
theorem neg_log_rate_le {a p x r : ℝ} (hp : 0 < p) (ha : a = -Real.log p) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hr : p * (1 - x) ≤ r) : -Real.log r ≤ a + 2 * x := by
  have h1 : 0 < 1 - x := by linarith only [hx]
  have h2 : Real.log (p * (1 - x)) ≤ Real.log r := Real.log_le_log (mul_pos hp h1) hr
  rw [Real.log_mul hp.ne' h1.ne'] at h2
  have h3 : -Real.log (1 - x) ≤ 2 * x := by
    rw [← Real.log_inv]
    have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ h1]
      have h6 := mul_nonneg hx0 (sub_nonneg.2 hx)
      linarith only [h6]
    have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
    linarith only [h4, h5]
  linarith only [h2, h3, ha]

/-- Division by a denominator that is slightly larger. -/
theorem div_ge_sub {y N a x d : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hd0 : 0 < d) (hd : d ≤ a + x) (hy0 : 0 ≤ y)
    (hyN : y ≤ N) : y / a - N * x / a ^ 2 ≤ y / d := by
  have hax : 0 < a + x := by linarith only [ha, hx]
  have h1 : y / (a + x) ≤ y / d := div_le_div_of_nonneg_left hy0 hd0 hd
  have h2 : y / a - y * x / a ^ 2 ≤ y / (a + x) := by
    rw [le_div_iff₀ hax]
    have h3 : (y / a - y * x / a ^ 2) * (a + x) = y - y * x ^ 2 / a ^ 2 := by
      have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
      linear_combination (y - y * x * a⁻¹) * hi
    rw [h3]
    have h4 : 0 ≤ y * x ^ 2 / a ^ 2 := div_nonneg (mul_nonneg hy0 (sq_nonneg x)) (sq_nonneg a)
    linarith only [h4]
  have h5 : y * x / a ^ 2 ≤ N * x / a ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyN hx) (sq_nonneg a)
  linarith only [h1, h2, h5]

end SharpLower

open SharpLower StrongKDesign

/-- **Random perfect matchings: the sharp lower bound for strong 2-designs.** -/
theorem twoDesignPerfectMatchingsLower : TwoDesignPerfectMatchingsLower := by
  intro q hq
  have : NeZero q := ⟨by omega⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log ((Q + 1) / 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.log_pos (by linarith only [hQ4])
  have hpdef : oneSiteProb q = 2 / (Q + 1) := by rw [hQ, oneSiteProb]
  have hp0 := oneSiteProb_pos q
  have hp25 := oneSiteProb_le hq
  have hap : a = -Real.log (oneSiteProb q) := by rw [ha, hpdef, ← Real.log_inv, inv_div]
  have hm : 2 * Q / (Q + 1) = 2 - oneSiteProb q := by
    have h1 : Q + 1 ≠ 0 := by linarith only [hQ4]
    rw [hpdef, eq_sub_iff_add_eq, ← add_div, div_eq_iff h1]
    ring
  refine ⟨Real.log 8 / a + Real.log 6 / Real.log (2 * Q / (Q + 1)) + Real.log (6 * √(8 + 4 * 4)) / a +
    (Q + 1) / a ^ 2 + 3, 1 / 864, 2 * (q ^ 2 + 1), by norm_num, ?_⟩
  intro n k T ε hn hev hk hε hε8 hL hdes
  rw [← hQ, ← ha]
  have hnR : 2 * (Q + 1) ≤ (n : ℝ) := by
    rw [hQ]
    exact_mod_cast hn
  have hn10 : (10 : ℝ) ≤ n := by linarith only [hnR, hQ4]
  have hn10' : 10 ≤ n := by exact_mod_cast hn10
  have hn0 : (0 : ℝ) < n := by linarith only [hn10]
  -- the contraction factor
  obtain ⟨r, hr⟩ : ∃ r, r = oneSiteProb q - (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1)) := ⟨_, rfl⟩
  have hr1 : r ≤ oneSiteProb q := by
    have h1 : 0 ≤ (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1)) :=
      div_nonneg (by linarith only [hp25]) (by linarith only [hn10])
    linarith only [hr, h1]
  have hx : (Q + 1) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith only [hnR]
  have hx0 : 0 ≤ (Q + 1) / n := div_nonneg (by linarith only [hQ4]) hn0.le
  have hr2 : oneSiteProb q * (1 - (Q + 1) / n) ≤ r := by
    have h1 : oneSiteProb q * ((Q + 1) / n) = 2 / n := by
      have h2 : Q + 1 ≠ 0 := by linarith only [hQ4]
      rw [hpdef, div_mul_div_comm, mul_comm (Q + 1) (n : ℝ), mul_div_mul_right _ _ h2]
    have h3 : (2 - oneSiteProb q) / (2 * ((n : ℝ) - 1)) ≤ 2 / n := by
      rw [div_le_div_iff₀ (by linarith only [hn10]) hn0]
      have h4 := mul_nonneg hp0.le hn0.le
      linarith only [h4, hn10]
    rw [mul_sub, mul_one, h1, hr]
    linarith only [h3]
  have hr0 : 0 < r := by
    refine lt_of_lt_of_le (mul_pos hp0 ?_) hr2
    linarith only [hx]
  -- the chain
  have hK := isMarkov_layerOp (n := n) (q := q) (by omega)
  have hvB : 3 * (n : ℝ) ≤ (1 - r ^ 2) * (4 * n) := by
    have h1 : r ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ hr0.le (hr1.trans hp25) 2
    have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
    linarith only [h2, hn0]
  have hlog : 36 * (8 + 4 * 4) * Real.log (2 / ε) ≤ (n : ℝ) := by linarith only [hL]
  have hmean : ∀ (u : Fin n) (F : Finset (Fin n) → ℝ),
      (matchingSchedule n T).mean (fun S => suppEx q S fun f => F (f {u})) = (layerOp q)^[T] F {u} :=
    fun u F => matchAvg_suppEx_eq_iterate q T F {u}
  have hstay : ∀ V : Finset (Fin n), V.Nonempty → (V.card : ℝ) = 1 →
      layerOp q (fun W => (W.card : ℝ)) V ≤ 2 - oneSiteProb q := by
    intro V _ hV1
    have h := layerOp_card' (q := q) hev (by omega) V
    rw [hV1, sub_self, mul_zero, mul_zero, sub_zero, mul_one] at h
    exact h.le
  have hgrow : ∀ V : Finset (Fin n), V.Nonempty →
      layerOp q (fun W => (W.card : ℝ)) V ≤ (2 - oneSiteProb q) * V.card := by
    intro V hV
    rw [layerOp_card hev]
    have h1 : 1 ≤ (V.card : ℝ) := by exact_mod_cast hV.card_pos
    have h2 := mul_nonneg (Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ))
      (pairProb_nonneg (n := n) (by omega) h1)
    exact mul_le_mul_of_nonneg_left (by linarith only [h2]) (by linarith only [hp25])
  have hdepth := depth_lower_of_chain (μ := 2 - oneSiteProb q) (ρ := r) (B := 4) hq hk (by omega) hε hε8 hp0
    (by linarith only [hp25]) (by linarith only [hp25]) hr0 (by linarith only [hr1, hp25]) (by norm_num) hK
    (fun V _ => by
      rw [hr]
      exact layerOp_drift hq hev (by omega) V)
    (fun V hV => layerOp_var_le hq hev (by omega) hV) hgrow hstay hvB (matchingSchedule n T) ⟨0, by omega⟩ (hmean _)
    hdes hlog
  rw [← hap, ← hm] at hdepth
  -- the last term
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (2 / ε) := ⟨_, rfl⟩
  rw [← hLdef] at hdepth hlog ⊢
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (div_pos two_pos hε), le_div_iff₀ hε]
    have h1 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 1).le
    linarith only [Real.exp_one_lt_d9, h1]
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (6 * √(8 + 4 * 4)) := ⟨_, rfl⟩
  have hA : (0 : ℝ) < 8 + 4 * 4 := by norm_num
  have hA1 : 1 ≤ √((8 : ℝ) + 4 * 4) := Real.one_le_sqrt.2 (by norm_num)
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact Real.log_nonneg (by linarith only [hA1])
  have hy0 : 0 ≤ Real.log n / 2 - Real.log L / 2 - b := by
    have h1 : Real.log (36 * (8 + 4 * 4) * L) ≤ Real.log n :=
      Real.log_le_log (mul_pos (by norm_num) hL0) hlog
    have h3 : (36 : ℝ) * (8 + 4 * 4) = (6 * √(8 + 4 * 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA.le]
      norm_num
    have h4 : Real.log (36 * (8 + 4 * 4)) = 2 * b := by rw [h3, Real.log_pow, hb, Nat.cast_ofNat]
    have h2 : Real.log (36 * (8 + 4 * 4) * L) = 2 * b + Real.log L := by
      rw [Real.log_mul (by norm_num) hL0.ne', h4]
    linarith only [h1, h2]
  have hyN : Real.log n / 2 - Real.log L / 2 - b ≤ n / 2 := by
    have h1 := Real.log_le_sub_one_of_pos hn0
    have h2 := Real.log_nonneg hL1
    linarith only [h1, h2, hb0]
  have hrlog : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 (by linarith only [hr1, hp25]))
  have hlast := div_ge_sub ha0 (mul_nonneg two_pos.le hx0) hrlog (neg_log_rate_le hp0 hap hx0 hx hr2) hy0 hyN
  have e1 : (n : ℝ) / 2 * (2 * ((Q + 1) / n)) = Q + 1 := by
    have e3 : (n : ℝ) / 2 * (2 * ((Q + 1) / n)) = (Q + 1) * (n * (n : ℝ)⁻¹) := by ring
    rw [e3, mul_inv_cancel₀ hn0.ne', mul_one]
  rw [e1] at hlast
  rw [← hb] at hdepth ⊢
  obtain ⟨m', hm'⟩ : ∃ m', m' = Real.log (2 * Q / (Q + 1)) := ⟨_, rfl⟩
  rw [← hm'] at hdepth ⊢
  have e2 : Real.log n / (2 * a) = Real.log n / 2 / a := (div_div _ _ _).symm
  rw [e2]
  simp only [sub_div] at hdepth hlast ⊢
  linarith only [hdepth, hlast]

end StrongDesign

end
