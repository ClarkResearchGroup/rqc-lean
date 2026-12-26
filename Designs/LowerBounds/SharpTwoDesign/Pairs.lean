import Designs.LowerBounds.SharpTwoDesign.Assembly
import Designs.Model.RandomEdgeUniform
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer
import Designs.TwoCopies.Criteria.ScheduleAverages
import Results.LowerBounds.TwoDesignsSharp

/-!
# Gates on random pairs of sites: the sharp lower bound for strong 2-designs

One gate on a uniformly random pair of sites is an averaging operator on functions of the support. With
`p = 2/(q² + 1)`, `G = 2 (1 - p)` and `r = (G n + p) / (n (n - 1))`:

* the size of the support stays at `1` with probability at least `1 - G/n` and grows in the mean at most by `1 + r`;
* its distance to `meanSize n q` contracts in the mean at most by `1 - r`;
* its variance after one gate is at most `1`.

`depth_lower_of_chain` turns this into the bound. In each of the three phases the number of gates per unit of logarithm
is `n/G`, up to an additive constant.

## Main results

* `mean_suppEx_eq_iterate`: `T` gates are `T` steps of `pairOp`.
* `pairOp_card`: the mean of the size after one gate.
* `StrongDesign.twoDesignPairsLower : TwoDesignPairsLower`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace SharpLower

open Graphical StrongKDesign RandomSchedule

variable {n q : ℕ}

/-! ## One gate as an operator -/

/-- The mean of `F` after one gate on a random pair with law `w`. -/
def pairOp (w : Edge n → ℝ) (q : ℕ) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ :=
  ∑ e, w e * ∑ mk, wt q mk * F (gateS e mk V)

theorem suppEx_sum {ι : Type*} (s : Finset ι) (S : List (Edge n))
    (F : ι → (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    suppEx q S (fun φ => ∑ i ∈ s, F i φ) = ∑ i ∈ s, suppEx q S (F i) := by
  simp only [suppEx, markEx, mul_sum]
  exact sum_comm

/-- `T` gates. -/
theorem mean_suppEx_eq_iterate (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) :
    ∀ (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)),
      (concat (List.replicate T (edgeBlock w h0 h1))).mean (fun S => suppEx q S fun φ => F (φ V)) =
        (pairOp w q)^[T] F V := by
  induction T with
  | zero =>
    intro F V
    rw [List.replicate_zero, mean_concat_nil, suppEx_nil]
    rfl
  | succ T ih =>
    intro F V
    have h2 : ∀ S : List (Edge n), suppEx q S (fun φ => pairOp w q F (φ V)) =
        ∑ e, w e * suppEx q ([e] ++ S) (fun φ => F (φ V)) := by
      intro S
      refine (suppEx_sum univ S fun e φ => w e * ∑ mk, wt q mk * F (gateS e mk (φ V))).trans
        (sum_congr rfl fun e _ => ?_)
      refine (suppEx_const_mul q S (w e) fun φ => ∑ mk, wt q mk * F (gateS e mk (φ V))).trans
        (congrArg (fun x => w e * x) ?_)
      refine (suppEx_sum univ S fun mk φ => wt q mk * F (gateS e mk (φ V))).trans ?_
      refine Eq.trans (sum_congr rfl fun mk _ => ?_) (suppEx_cons q e S fun φ => F (φ V)).symm
      exact suppEx_const_mul q S (wt q mk) fun φ => F (gateS e mk (φ V))
    rw [List.replicate_succ, Function.iterate_succ_apply, ← ih]
    refine (mean_concat_cons _ _ _).trans ?_
    change ∑ e : Edge n, w e * (concat (List.replicate T (edgeBlock w h0 h1))).mean
      (fun S => suppEx q ([e] ++ S) fun φ => F (φ V)) = _
    simp only [h2]
    rw [mean_sum]
    exact sum_congr rfl fun e _ => (mean_const_mul _ (w e) _).symm

theorem isMarkov_pairOp (hq1 : 1 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) :
    IsMarkov Finset.Nonempty (pairOp w q) where
  mono F G h V hV := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h _ (gateS_nonempty e mk hV)) (wt_nonneg hq1 mk)) (h0 e)
  const c V := by
    unfold pairOp
    simp only [← sum_mul, sum_wt, one_mul, h1]
  linear a b F G V := by
    have h2 : ∀ e : Edge n, ∑ mk, wt q mk * (a * F (gateS e mk V) + b * G (gateS e mk V)) =
        a * (∑ mk, wt q mk * F (gateS e mk V)) + b * ∑ mk, wt q mk * G (gateS e mk V) := by
      intro e
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun mk _ => by ring
    unfold pairOp
    simp only [h2]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring

/-! ## The size after one gate on a fixed pair -/

theorem gate_sum (e : Edge n) (V : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ mk, wt q mk * f (gateS e mk V).card = if e.1.1 ∈ V ∨ e.1.2 ∈ V then
      (1 - oneSiteProb q) * f ((rest e V).card + 1 + 1) + oneSiteProb q * f ((rest e V).card + 1)
        else f (rest e V).card := by
  have w0 : wt q 0 = 1 - oneSiteProb q := coefA_eq_oneSiteProb q
  have w1 : wt q 1 = oneSiteProb q / 2 := coefB_eq_oneSiteProb q
  have w2 : wt q 2 = oneSiteProb q / 2 := coefB_eq_oneSiteProb q
  obtain ⟨t, ht⟩ : ∃ t : Bool, t = (decide (e.1.1 ∈ V) || decide (e.1.2 ∈ V)) := ⟨_, rfl⟩
  have c0 : (gateS e 0 V).card = (rest e V).card + (if t = true then 1 else 0) + (if t = true then 1 else 0) := by
    rw [ht]
    exact card_setPair e _ _ V
  have c1 : (gateS e 1 V).card =
      (rest e V).card + (if t = true then 1 else 0) + (if false = true then 1 else 0) := by
    rw [ht]
    exact card_setPair e _ false V
  have c2 : (gateS e 2 V).card =
      (rest e V).card + (if false = true then 1 else 0) + (if t = true then 1 else 0) := by
    rw [ht]
    exact card_setPair e false _ V
  rw [Fin.sum_univ_three, w0, w1, w2, c0, c1, c2]
  by_cases h : e.1.1 ∈ V ∨ e.1.2 ∈ V
  · have ht' : t = true := by
      rw [ht, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact h
    rw [ite_eq_left h, ht']
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    ring
  · have ht' : ¬ t = true := by
      rw [ht, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact h
    rw [ite_eq_right h]
    simp only [ht', ↓reduceIte, Bool.false_eq_true, add_zero]
    ring

/-- The indicator of `V`. -/
def ind (V : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ V then 1 else 0

theorem ind_mul_self (V : Finset (Fin n)) (i : Fin n) : ind V i * ind V i = ind V i := by
  unfold ind
  split_ifs
  exacts [mul_one 1, mul_zero 0]

theorem sum_ind (V : Finset (Fin n)) : ∑ i, ind V i = V.card := by
  unfold ind
  simp

/-- The mean change of the size under a gate on the pair `(i, j)`. -/
def gain (p : ℝ) (V : Finset (Fin n)) (i j : Fin n) : ℝ :=
  (1 - p) * (ind V i + ind V j - 2 * (ind V i * ind V j)) - p * (ind V i * ind V j)

theorem gate_card (e : Edge n) (V : Finset (Fin n)) :
    ∑ mk, wt q mk * ((gateS e mk V).card : ℝ) = V.card + gain (oneSiteProb q) V e.1.1 e.1.2 := by
  refine (gate_sum e V fun m => (m : ℝ)).trans ?_
  have hV := card_rest e V
  unfold gain ind
  by_cases ha : e.1.1 ∈ V <;> by_cases hb : e.1.2 ∈ V <;>
    simp only [ha, hb, true_or, or_true, or_self, ↓reduceIte, add_zero] at hV ⊢ <;> rw [hV] <;> push_cast <;> ring

/-- A gate changes the size by at most one. -/
theorem gate_sq_le (hq : 2 ≤ q) (e : Edge n) (V : Finset (Fin n)) :
    ∑ mk, wt q mk * (((gateS e mk V).card : ℝ) - V.card) ^ 2 ≤ 1 := by
  have hp0 := oneSiteProb_pos q
  have hp1 := oneSiteProb_le_one hq
  refine (gate_sum e V fun m => ((m : ℝ) - V.card) ^ 2).trans_le ?_
  have hV := card_rest e V
  by_cases ha : e.1.1 ∈ V <;> by_cases hb : e.1.2 ∈ V <;>
    simp only [ha, hb, true_or, or_true, or_self, ↓reduceIte, add_zero] at hV ⊢ <;> rw [hV] <;> push_cast <;>
    linarith only [hp0, hp1]

/-! ## The mean over the pairs -/

theorem sum_edge (F : Fin n → Fin n → ℝ) : ∑ e : Edge n, F e.1.1 e.1.2 = ∑ i, ∑ j, F i j - ∑ i, F i i := by
  have h1 : ∑ e : Edge n, F e.1.1 e.1.2 = ∑ x : Fin n × Fin n, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    rw [← sum_subtype (univ.filter fun x : Fin n × Fin n => x.1 ≠ x.2) (by simp)
      (fun x : Fin n × Fin n => F x.1 x.2), sum_filter]
  have h2 : ∀ i, ∑ j, (if i ≠ j then F i j else 0) = ∑ j, F i j - F i i := by
    intro i
    have h3 : ∀ j, (if i ≠ j then F i j else 0) = F i j - if i = j then F i j else 0 := by
      intro j
      by_cases h : i = j <;> simp [h]
    simp only [h3, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [h1, Fintype.sum_prod_type, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => h2 i

theorem sum_gain (p : ℝ) (V : Finset (Fin n)) :
    ∑ e : Edge n, gain p V e.1.1 e.1.2 = V.card * (2 * (1 - p) * n + p - (2 - p) * V.card) := by
  have h1 : ∀ i, ∑ j, gain p V i j = ((1 - p) * n - (2 - p) * V.card) * ind V i + (1 - p) * V.card := by
    intro i
    have h2 : ∀ j, gain p V i j = (1 - p) * ind V i + ((1 - p) - (2 - p) * ind V i) * ind V j := by
      intro j
      unfold gain
      ring
    simp only [h2]
    rw [sum_add_distrib, sum_const, ← mul_sum, sum_ind, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : ∀ i, gain p V i i = -p * ind V i := by
    intro i
    unfold gain
    rw [ind_mul_self]
    ring
  rw [sum_edge (gain p V)]
  simp only [h1, h3]
  rw [sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, sum_ind, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The mean size of the support after one gate on a uniformly random pair. -/
theorem pairOp_card (hn : 2 ≤ n) (V : Finset (Fin n)) :
    pairOp (unifW n) q (fun W => (W.card : ℝ)) V = V.card + 1 / ((n : ℝ) * (n - 1)) *
      (V.card * (2 * (1 - oneSiteProb q) * n + oneSiteProb q - (2 - oneSiteProb q) * V.card)) := by
  have h1 : pairOp (unifW n) q (fun W => (W.card : ℝ)) V =
      ∑ e : Edge n, (unifW n e * V.card + 1 / ((n : ℝ) * (n - 1)) * gain (oneSiteProb q) V e.1.1 e.1.2) := by
    refine sum_congr rfl fun e _ => ?_
    refine (congrArg (fun x => unifW n e * x) (gate_card e V)).trans ?_
    exact mul_add _ _ _
  rw [h1, sum_add_distrib, ← sum_mul, sum_unifW hn, one_mul, ← mul_sum, sum_gain]

/-- The variance of the size of the support after one gate is at most `1`. -/
theorem pairOp_var_le (hq : 2 ≤ q) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (V : Finset (Fin n)) :
    pairOp w q (fun W => ((W.card : ℝ) - pairOp w q (fun W => (W.card : ℝ)) V) ^ 2) V ≤ 1 := by
  refine ((isMarkov_pairOp (by omega) h0 h1).var_le (fun W => (W.card : ℝ)) V.card V).trans ?_
  calc pairOp w q (fun W => ((W.card : ℝ) - V.card) ^ 2) V
      ≤ ∑ e, w e * 1 := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gate_sq_le hq e V) (h0 e)
    _ = 1 := by simp only [mul_one, h1]

/-! ## Arithmetic -/

/-- `1 / (-log (1 - x)) ≥ 1/x - 1`. -/
theorem mul_le_div_neg_log {N x : ℝ} (hN : 0 ≤ N) (hx0 : 0 < x) (hx1 : x < 1) :
    N * (1 / x - 1) ≤ N / -Real.log (1 - x) := by
  have h1 : 0 < 1 - x := sub_pos.2 hx1
  have hd : 0 < -Real.log (1 - x) := neg_pos.2 (Real.log_neg h1 (by linarith only [hx0]))
  have h2 : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  have h3 : 0 ≤ 1 / x - 1 := by
    have : 1 ≤ 1 / x := (one_le_div hx0).2 hx1.le
    linarith only [this]
  have h4 : (1 / x - 1) * ((1 - x)⁻¹ - 1) = 1 := by
    have hy : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
    have hi : 1 / x * x = 1 := div_mul_cancel₀ 1 hx0.ne'
    linear_combination 1 / x * hy + (1 - x)⁻¹ * hi
  rw [le_div_iff₀ hd]
  calc N * (1 / x - 1) * -Real.log (1 - x) ≤ N * (1 / x - 1) * ((1 - x)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hN h3)
    _ = N := by rw [mul_assoc, h4, mul_one]

/-- `1 / log (1 + x) ≥ 1/x`. -/
theorem mul_le_div_log {N x : ℝ} (hN : 0 ≤ N) (hx0 : 0 < x) : N * (1 / x) ≤ N / Real.log (1 + x) := by
  have h1 : 0 < Real.log (1 + x) := Real.log_pos (by linarith only [hx0])
  have h2 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith only [hx0])
    linarith only [this]
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hN h1 h2

/-- The last step: `R` is the number of gates per unit of logarithm and `W` the sum of the logarithms. -/
theorem pairs_arith {R W N T δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR0 : 0 < R) (hR : 12 ≤ δ * R) (hW : 1 ≤ W)
    (hC : 4 * C ≤ δ * W) (hN : (1 - δ / 4) * W - C ≤ N) (hT : (R - 3) * N - 3 ≤ T) : (1 - δ) * (R * W) ≤ T := by
  have h1 : (1 - δ / 2) * W ≤ N := by linarith only [hC, hN]
  have h2 : 0 ≤ (1 - δ / 2) * W := mul_nonneg (by linarith only [hδ1]) (by linarith only [hW])
  have h3 : (1 - δ / 4) * R ≤ R - 3 := by linarith only [hR]
  have h4 : 0 ≤ R - 3 := by
    have h5 := mul_nonneg (sub_nonneg.2 hδ1) hR0.le
    linarith only [h5, hR]
  have h5 : (R - 3) * ((1 - δ / 2) * W) ≤ (R - 3) * N := mul_le_mul_of_nonneg_left h1 h4
  have h6 : (1 - δ / 4) * R * ((1 - δ / 2) * W) ≤ (R - 3) * ((1 - δ / 2) * W) := mul_le_mul_of_nonneg_right h3 h2
  have h7 : 12 * W ≤ δ * R * W := mul_le_mul_of_nonneg_right hR (by linarith only [hW])
  have h8 : 0 ≤ δ ^ 2 * (R * W) := mul_nonneg (sq_nonneg δ) (mul_nonneg hR0.le (by linarith only [hW]))
  linarith only [h5, h6, h7, h8, hT, hW]

/-- `r = (G n + p) / (n (n - 1))` is at most `1 / (R - 2)`, where `R = n / G`. -/
theorem sub_two_le_one_div {R G n p r : ℝ} (hn : 10 ≤ n) (hp0 : 0 < p) (hp : p ≤ 2 / 5) (hG : G = 2 - 2 * p)
    (hRG : R * G = n) (hr0 : 0 < r) (hr : r * (n * (n - 1)) = G * n + p) : R - 2 ≤ 1 / r := by
  have hG1 : 6 / 5 ≤ G := by linarith only [hG, hp]
  have hG0 : 0 < G := by linarith only [hG1]
  have hn0 : 0 < n := by linarith only [hn]
  have hD : 0 < n * (n - 1) := mul_pos hn0 (by linarith only [hn])
  rw [le_div_iff₀ hr0]
  refine le_of_mul_le_mul_right ?_ (mul_pos hG0 hD)
  have e : (R - 2) * r * (G * (n * (n - 1))) = (n - 2 * G) * (G * n + p) := by
    linear_combination (r * (n * (n - 1))) * hRG + (n - 2 * G) * hr
  have g1 : 0 ≤ 2 * G ^ 2 - G - p := by linarith only [hG1, hp, sq_nonneg (G - 6 / 5)]
  have g2 := mul_nonneg hn0.le g1
  have g3 := mul_nonneg hG0.le hp0.le
  rw [e]
  linarith only [g2, g3]

/-- `log L ≤ t L - 1 - log t`. -/
theorem log_le_mul_sub {L t : ℝ} (hL : 0 < L) (ht : 0 < t) : Real.log L ≤ t * L - 1 - Real.log t := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos ht hL)
  rw [Real.log_mul ht.ne' hL.ne'] at h1
  linarith only [h1]

end SharpLower

open SharpLower StrongKDesign RandomSchedule

/-- **Random pairs of sites: the sharp lower bound for strong 2-designs.** -/
theorem twoDesignPairsLower : TwoDesignPairsLower := by
  intro q δ hq hδ
  haveI : NeZero q := ⟨by omega⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hQ4 : 4 ≤ Q := by
    rw [hQ]
    nlinarith only [hq']
  obtain ⟨p, hpq⟩ : ∃ p, p = oneSiteProb q := ⟨_, rfl⟩
  have hpQ : p * (Q + 1) = 2 := by
    rw [hpq, hQ]
    exact div_mul_cancel₀ _ (add_pos (pow_pos (by linarith only [hq']) 2) one_pos).ne'
  have hp0 : 0 < p := by
    rw [hpq]
    exact oneSiteProb_pos q
  have hp : p ≤ 2 / 5 := by
    have h1 := mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ Q + 1 by linarith only [hQ4]) hp0.le
    linarith only [h1, hpQ]
  obtain ⟨G, hG⟩ : ∃ G, G = 2 - 2 * p := ⟨_, rfl⟩
  have hG0 : 0 < G := by linarith only [hG, hp]
  have hG2 : G < 2 := by linarith only [hG, hp0]
  -- the constants
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (6 * √(8 + 4 * 1)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Real.log 8 + Real.log 6 + b + δ / 4 - Real.log (δ / 2) / 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 24 / δ + Real.exp (4 * |C| / δ + 1) := ⟨_, rfl⟩
  refine ⟨1 / 432, ⌈M⌉₊ + 10, by norm_num, ?_⟩
  intro n k T ε h0 h1 hn hk hε hε8 hL hdes
  have hn10 : 10 ≤ n := by omega
  have hn10' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hn0 : (0 : ℝ) < n := by linarith only [hn10']
  have hnM : M ≤ n := (Nat.le_ceil M).trans (by exact_mod_cast (by omega : ⌈M⌉₊ ≤ n))
  have hexp0 := Real.exp_pos (4 * |C| / δ + 1)
  have hδn : 24 ≤ δ * n := by
    have h2 : 24 / δ ≤ n := by linarith only [hnM, hM, hexp0]
    have h3 := (div_le_iff₀ hδ).1 h2
    linarith only [h3]
  have hlogn : 4 * |C| / δ + 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have h2 : 0 < 24 / δ := div_pos (by norm_num) hδ
    linarith only [hnM, hM, h2]
  have hC0 : 0 ≤ 4 * |C| / δ := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) hδ.le
  have hlogn1 : 1 ≤ Real.log n := by linarith only [hlogn, hC0]
  have hlogε : 0 ≤ Real.log (1 / ε) - Real.log 8 := by
    have h2 : (8 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      linarith only [hε8]
    have h3 := Real.log_le_log (by norm_num) h2
    linarith only [h3]
  have hlog8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  obtain ⟨W, hW⟩ : ∃ W, W = 3 / 2 * Real.log n + Real.log (1 / ε) := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by linarith only [hW, hlogn1, hlogε, hlog8]
  -- the number of gates per unit of logarithm
  obtain ⟨R, hR⟩ : ∃ R, R = (Q + 1) / (2 * (Q - 1)) * n := ⟨_, rfl⟩
  have hRG : R * G = n := by
    have h3 : (Q + 1) * G = 2 * (Q - 1) := by
      rw [hG]
      linarith only [hpQ]
    have h4 : (Q + 1) / (2 * (Q - 1)) * G = 1 := by
      have h5 : (0 : ℝ) < 2 * (Q - 1) := by linarith only [hQ4]
      rw [div_mul_eq_mul_div, h3, div_self h5.ne']
    rw [hR]
    linear_combination (n : ℝ) * h4
  have hR0 : 0 < R := by
    rw [hR]
    exact mul_pos (div_pos (by linarith only [hQ4]) (by linarith only [hQ4])) hn0
  have hgoal : (1 - δ) * ((Q + 1) / (2 * (Q - 1))) * n * W = (1 - δ) * (R * W) := by
    rw [hR]
    ring
  rw [← hQ, ← hW, hgoal]
  rcases le_total 1 δ with hδ1 | hδ1
  · have h2 := mul_nonneg (sub_nonneg.2 hδ1) (mul_nonneg hR0.le (by linarith only [hW1] : 0 ≤ W))
    have h3 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith only [h2, h3]
  have hδR : 12 ≤ δ * R := by
    have h2 : δ * R * G ≤ δ * R * 2 := mul_le_mul_of_nonneg_left hG2.le (mul_pos hδ hR0).le
    have h3 : δ * R * G = δ * n := by rw [mul_assoc, hRG]
    linarith only [h2, h3, hδn]
  -- the parameters of the chain
  have hD : (0 : ℝ) < n * (n - 1) := mul_pos hn0 (by linarith only [hn10'])
  obtain ⟨r, hr⟩ : ∃ r, r = (G * n + p) / ((n : ℝ) * (n - 1)) := ⟨_, rfl⟩
  have hrD : r * ((n : ℝ) * (n - 1)) = G * n + p := by
    rw [hr]
    exact div_mul_cancel₀ _ hD.ne'
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos (add_pos (mul_pos hG0 hn0) hp0) hD
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hD]
    have h2 := mul_lt_mul_of_pos_right hG2 hn0
    have h3 := mul_le_mul_of_nonneg_left hn10' hn0.le
    linarith only [h2, h3, hp, hn10']
  obtain ⟨x, hx⟩ : ∃ x, x = G / n := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    exact div_pos hG0 hn0
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hn0]
    linarith only [hG2, hn10']
  have hxR : 1 / x = R := by
    rw [hx, one_div_div, div_eq_iff hG0.ne']
    exact hRG.symm
  have hxr : x ≤ r := by
    rw [hx, hr, div_le_div_iff₀ hn0 hD]
    have h2 := mul_nonneg hG0.le hn0.le
    have h3 := mul_nonneg hp0.le hn0.le
    linarith only [h2, h3]
  have hrR := sub_two_le_one_div hn10' hp0 hp hG hRG hr0 hrD
  -- the mean size after one gate
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / ((n : ℝ) * (n - 1)) := ⟨_, rfl⟩
  have hcard : ∀ V : Finset (Fin n), pairOp (unifW n) q (fun W => (W.card : ℝ)) V =
      V.card + c * (V.card * (G * n + p - (2 - p) * V.card)) := by
    intro V
    rw [pairOp_card (by omega) V, ← hpq, ← hc, hG]
    ring
  have hc0 : 0 < c := by
    rw [hc]
    exact one_div_pos.2 hD
  have hrc : r = c * (G * n + p) := by
    rw [hr, hc]
    ring
  have hms : (2 - p) * meanSize n q = G * n + p := by
    have h2 : 1 / Q * Q = 1 := div_mul_cancel₀ _ (by linarith only [hQ4])
    have h3 : 1 / Q * 2 = p + p * (1 / Q) := by linear_combination -(1 / Q) * hpQ + p * h2
    rw [meanSize, ← hQ, hG]
    linear_combination -((n : ℝ) - 1) * h3
  have hK := isMarkov_pairOp (q := q) (by omega) h0 h1
  have hdrift : ∀ V : Finset (Fin n), V.Nonempty →
      (1 - r) * (meanSize n q - V.card) ≤ meanSize n q - pairOp (unifW n) q (fun W => (W.card : ℝ)) V := by
    intro V _
    have h2 : 0 ≤ c * (2 - p) * (meanSize n q - V.card) ^ 2 :=
      mul_nonneg (mul_nonneg hc0.le (by linarith only [hp])) (sq_nonneg _)
    rw [hcard, hrc, ← hms]
    linarith only [h2]
  have hgrow : ∀ V : Finset (Fin n), V.Nonempty →
      pairOp (unifW n) q (fun W => (W.card : ℝ)) V ≤ (1 + r) * V.card := by
    intro V _
    have h2 : 0 ≤ c * (2 - p) * (V.card : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg hc0.le (by linarith only [hp])) (sq_nonneg _)
    rw [hcard, hrc]
    linarith only [h2]
  have hstay : ∀ V : Finset (Fin n), V.Nonempty → (V.card : ℝ) = 1 →
      pairOp (unifW n) q (fun W => (W.card : ℝ)) V ≤ 2 - (1 - x) := by
    intro V _ hV1
    have h2 : c * (G * n + p - (2 - p)) = x := by
      have h3 : G * n + p - (2 - p) = G * (n - 1) := by
        rw [hG]
        ring
      have h4 : (n : ℝ) - 1 ≠ 0 := by linarith only [hn10']
      rw [h3, hc, hx, one_div_mul_eq_div, mul_div_mul_right _ _ h4]
    rw [hcard, hV1, mul_one, one_mul, h2]
    linarith only [hx0]
  have hv : (1 : ℝ) ≤ (1 - (1 - r) ^ 2) * (1 * n) := by
    have h2 : 0 ≤ r * (1 - r) := mul_nonneg hr0.le (sub_nonneg.2 hr1.le)
    have h3 := mul_nonneg h2 hn0.le
    have h4 := mul_le_mul_of_nonneg_right hxr hn0.le
    have h5 : x * n = G := by
      rw [hx]
      exact div_mul_cancel₀ _ hn0.ne'
    linarith only [h3, h4, h5, hG, hp]
  have hlog : 36 * (8 + 4 * 1) * Real.log (2 / ε) ≤ (n : ℝ) := by linarith only [hL]
  have hdepth := depth_lower_of_chain (κ := 1 - x) (μ := 1 + r) (ρ := 1 - r) (B := 1) (T := T) hq hk (by omega) hε hε8
    (sub_pos.2 hx1) (by linarith only [hx0]) (by linarith only [hr0]) (sub_pos.2 hr1) (by linarith only [hr0])
    zero_le_one hK hdrift (fun V _ => pairOp_var_le hq h0 h1 V) hgrow hstay hv (randomEdges (unifW n) h0 h1 T)
    ⟨0, by omega⟩ (fun F => mean_suppEx_eq_iterate (unifW n) h0 h1 T F _) hdes hlog
  -- the three numerators
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (2 / ε) := ⟨_, rfl⟩
  rw [← hLdef, ← hb] at hdepth
  rw [← hLdef] at hlog
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (div_pos two_pos hε), le_div_iff₀ hε]
    have h2 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 1).le
    linarith only [Real.exp_one_lt_d9, h2]
  have hL0 : 0 < L := by linarith only [hL1]
  have hN2 : 0 ≤ Real.log n - Real.log 6 :=
    sub_nonneg.2 (Real.log_le_log (by norm_num) (by linarith only [hn10']))
  have hN3 : 0 ≤ Real.log n / 2 - Real.log L / 2 - b := by
    have h2 : Real.log (36 * (8 + 4 * 1) * L) ≤ Real.log n := Real.log_le_log (mul_pos (by norm_num) hL0) hlog
    have h3 : (36 : ℝ) * (8 + 4 * 1) = (6 * √(8 + 4 * 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h4 : Real.log (36 * (8 + 4 * 1)) = 2 * b := by rw [h3, Real.log_pow, hb, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) hL0.ne', h4] at h2
    linarith only [h2]
  have g1 := mul_le_div_neg_log hlogε hx0 hx1
  have g2 := mul_le_div_log hN2 hr0
  have g3 := mul_le_div_neg_log hN3 hr0 hr1
  rw [hxR] at g1
  have g4 := mul_le_mul_of_nonneg_left hrR hN2
  have g5 := mul_le_mul_of_nonneg_left hrR hN3
  -- the logarithm of `log (2/ε)`
  have hLW : L ≤ 1 + W := by
    have h2 : Real.log (2 / ε) = Real.log 2 + Real.log (1 / ε) := by
      rw [← Real.log_mul two_ne_zero (one_div_pos.2 hε).ne', mul_one_div]
    have h3 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith only [hLdef, h2, h3, hW, hlogn1]
  have hloglog := log_le_mul_sub hL0 (half_pos hδ)
  have hLW' := mul_le_mul_of_nonneg_left hLW hδ.le
  have hCW : 4 * C ≤ δ * W := by
    have h2 := mul_le_mul_of_nonneg_left hlogn hδ.le
    have h3 : δ * (4 * |C| / δ + 1) = 4 * |C| + δ := by
      have h5 : 4 * |C| / δ * δ = 4 * |C| := div_mul_cancel₀ _ hδ.ne'
      linear_combination h5
    have h4 : δ * Real.log n ≤ δ * W :=
      mul_le_mul_of_nonneg_left (by linarith only [hW, hlogn1, hlogε, hlog8]) hδ.le
    linarith only [h2, h3, h4, le_abs_self C, hδ]
  refine pairs_arith (N := (Real.log (1 / ε) - Real.log 8) + (Real.log n - Real.log 6) +
    (Real.log n / 2 - Real.log L / 2 - b)) hδ hδ1 hR0 hδR hW1 hCW ?_ ?_
  · linarith only [hC, hW, hloglog, hLW']
  · linarith only [hdepth, g1, g2, g3, g4, g5, hlogε, hN2, hN3]

end StrongDesign

end
