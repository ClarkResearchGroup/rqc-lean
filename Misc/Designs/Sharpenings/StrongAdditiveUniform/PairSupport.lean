import Designs.LowerBounds.SharpTwoDesign.Pairs
import Misc.Designs.Sharpenings.PairsStrong.SizeChain
import Misc.Designs.Sharpenings.StrongAdditiveUniform.Circuit
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairOneGate

/-!
# The support under gates on random pairs: growth and persistence

One gate on a uniformly random pair acts on functions of the size of the support by the size chain
`StrongDesign.PairSize.sizeOp` with `u = 2/(q² + 1)`.

## Main results

* `suppStep_pairCircuit_card`, `iterate_suppStep_pairCircuit_card`: the reduction to the size chain;
* `stays_pairCircuit`: for `8 ≤ n` and `x ≤ n/8`, a support with more than `2 x` sites has more than `x` sites after `T`
  gates, except with probability `exp (-x/2) + T exp (-n/32)`;
* `exists_grows_pairCircuit`: after `(1 + η) n log n / (2 (1 - u))` gates (and at most `n²`), a nonempty support has more
  than `c δ n` sites, except with probability `δ + exp (-c n)`;
* `exists_growsConst_pairCircuit`: with `C n log (2/δ)` further gates and `δ ≥ 1/√n`, a nonempty support has more than
  `x₀ n` sites, except with probability `δ`.
-/

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd
open StrongDesign.PairSize StrongDesign.Graphical StrongDesign.SharpLower

variable {n q : ℕ}

/-! ## The reduction to the size chain -/

theorem suppStep_pairCircuit_eq_pairOp (hn : 2 ≤ n) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    (pairCircuit hn).suppStep q F V = pairOp (unifW n) q F V := by
  show ∑ ω : Fin 1 → Edge n, schedWeight (unifW n) ω * suppEx q (List.ofFn ω) (fun φ => F (φ V)) = _
  rw [← (Equiv.funUnique (Fin 1) (Edge n)).symm.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : schedWeight (unifW n) ((Equiv.funUnique (Fin 1) (Edge n)).symm e) = unifW n e := by
    simp [schedWeight]
  have h2 : List.ofFn ((Equiv.funUnique (Fin 1) (Edge n)).symm e) = [e] := by
    simp [List.ofFn_succ]
  rw [h1, h2, suppEx_cons]
  simp only [suppEx_nil, Function.comp_id]

/-- The mean over the outcomes of a gate on a given pair, for a function of the size. -/
theorem sum_wt_gate_card (e : Edge n) (V : Finset (Fin n)) (h : ℕ → ℝ) :
    ∑ mk, wt q mk * h (gateS e mk V).card = h V.card +
      (if (e.1.1 ∈ V ∧ e.1.2 ∉ V) ∨ (e.1.1 ∉ V ∧ e.1.2 ∈ V) then (1 - rateU q) * (h (V.card + 1) - h V.card) else 0) +
      (if e.1.1 ∈ V ∧ e.1.2 ∈ V then rateU q * (h (V.card - 1) - h V.card) else 0) := by
  have hu : oneSiteProb q = rateU q := rfl
  rw [gate_sum e V h, hu]
  have hV := card_rest e V
  by_cases ha : e.1.1 ∈ V <;> by_cases hb : e.1.2 ∈ V <;>
    simp only [ha, hb, true_or, or_true, or_self, and_self, and_true, and_false, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, add_zero] at hV ⊢
  · have e1 : (rest e V).card + 1 + 1 = V.card := by omega
    have e2 : (rest e V).card + 1 = V.card - 1 := by omega
    rw [e1, e2]
    ring
  · have e1 : (rest e V).card + 1 = V.card := by omega
    rw [e1]
    ring
  · have e1 : (rest e V).card + 1 = V.card := by omega
    rw [e1]
    ring
  · rw [← hV]

/-- One gate on a random pair acts on functions of the size by the size chain. -/
theorem suppStep_pairCircuit_card (_hq : 2 ≤ q) (hn : 2 ≤ n) (h : ℕ → ℝ) (V : Finset (Fin n)) :
    (pairCircuit hn).suppStep q (fun W => h W.card) V = sizeOp (rateU q) n h V.card := by
  rw [suppStep_pairCircuit_eq_pairOp, pairOp]
  simp only [sum_wt_gate_card, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_unifW_one, sum_unifW_two, ← Finset.sum_mul,
    sum_unifW hn, one_mul]
  unfold sizeOp upProb downProb pairOne pairTwo
  ring

theorem iterate_suppStep_pairCircuit_card (hq : 2 ≤ q) (hn : 2 ≤ n) (h : ℕ → ℝ) (V : Finset (Fin n)) (T : ℕ) :
    ((pairCircuit hn).suppStep q)^[T] (fun W => h W.card) V = (sizeOp (rateU q) n)^[T] h V.card := by
  have key : ∀ T : ℕ, ((pairCircuit hn).suppStep q)^[T] (fun W => h W.card) =
      fun W => (sizeOp (rateU q) n)^[T] h W.card := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      rw [Function.iterate_succ_apply', ih]
      funext W
      rw [suppStep_pairCircuit_card hq hn, Function.iterate_succ_apply']
  exact congrFun (key T) V

/-! ## Monotonicity and linearity of the size chain -/

theorem rateU_le_two_fifths (hq : 2 ≤ q) : rateU q ≤ 2 / 5 := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (5 : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by nlinarith only [h]
  unfold rateU
  rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]
  linarith only [h2]

theorem sizeOp_le_sizeOp {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {h h' : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w ≤ n → h w ≤ h' w) {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) :
    sizeOp u n h w ≤ sizeOp u n h' w := by
  have h1 := upProb_nonneg hu (by omega) hw
  have h2 := downProb_nonneg hu0 (n := n) (by omega) w
  have h3 := up_add_down_le hu0 hu hn hw
  have e : ∀ f : ℕ → ℝ, sizeOp u n f w = (1 - upProb u n w - downProb u n w) * f w + upProb u n w * f (w + 1) +
      downProb u n w * f (w - 1) := by
    intro f
    unfold sizeOp
    ring
  have t1 : upProb u n w * h (w + 1) ≤ upProb u n w * h' (w + 1) := by
    rcases hw.eq_or_lt with rfl | hlt
    · simp [upProb_self]
    · exact mul_le_mul_of_nonneg_left (hh _ (by omega) hlt) h1
  have t2 : downProb u n w * h (w - 1) ≤ downProb u n w * h' (w - 1) := by
    rcases hw1.eq_or_lt with rfl | hlt
    · simp [downProb_one]
    · exact mul_le_mul_of_nonneg_left (hh _ (by omega) (by omega)) h2
  have t3 := mul_le_mul_of_nonneg_left (hh w hw1 hw)
    (show 0 ≤ 1 - upProb u n w - downProb u n w by linarith only [h3])
  rw [e, e]
  linarith only [t1, t2, t3]

theorem iterate_sizeOp_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) {h h' : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w ≤ n → h w ≤ h' w) (T : ℕ) :
    ∀ w, 1 ≤ w → w ≤ n → (sizeOp u n)^[T] h w ≤ (sizeOp u n)^[T] h' w := by
  induction T with
  | zero => exact hh
  | succ T ih =>
    intro w hw1 hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sizeOp_le_sizeOp hu0 hu hn ih hw1 hw

theorem iterate_sizeOp_const_mul (u c : ℝ) (h : ℕ → ℝ) (T : ℕ) :
    (sizeOp u n)^[T] (fun w => c * h w) = fun w => c * (sizeOp u n)^[T] h w := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih]
    funext w
    rw [Function.iterate_succ_apply']
    unfold sizeOp
    ring

theorem sizeOp_add_const (u c : ℝ) (h : ℕ → ℝ) (w : ℕ) :
    sizeOp u n (fun v => h v + c) w = sizeOp u n h w + c := by
  unfold sizeOp
  ring

/-! ## Persistence -/

/-- One gate raises the function `c (1/2)^w` by at most `c (1/2)^(n/4)`. -/
theorem sizeOp_half_pow_le {u c : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) (hc : 0 ≤ c) {w : ℕ}
    (hw1 : 1 ≤ w) (hw : w ≤ n) :
    sizeOp u n (fun v => c * (1 / 2 : ℝ) ^ v) w ≤ c * (1 / 2 : ℝ) ^ w + c * (1 / 2 : ℝ) ^ ((n : ℝ) / 4) := by
  have h1 := upProb_nonneg hu (by omega) hw
  have h2 := downProb_nonneg hu0 (n := n) (by omega) w
  have h3 := up_add_down_le hu0 hu hn hw
  have hg : 0 ≤ c * (1 / 2 : ℝ) ^ w := mul_nonneg hc (pow_nonneg (by norm_num) _)
  have e : sizeOp u n (fun v => c * (1 / 2 : ℝ) ^ v) w =
      c * (1 / 2 : ℝ) ^ w + c * (1 / 2 : ℝ) ^ w * (downProb u n w - upProb u n w / 2) := by
    have d : (1 / 2 : ℝ) ^ (w - 1) = 2 * (1 / 2 : ℝ) ^ w := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      ring
    unfold sizeOp
    simp only [d, pow_succ]
    ring
  rw [e]
  refine add_le_add le_rfl ?_
  by_cases h : (w : ℝ) ≤ (n : ℝ) / 4
  · have hD := denom_pos (n := n) (by omega)
    have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have k0 : downProb u n w - upProb u n w / 2 ≤ 0 := by
      have e2 : downProb u n w - upProb u n w / 2 = w * (u * (w - 1) - (1 - u) * (n - w)) / (n * (n - 1)) := by
        unfold downProb upProb
        ring
      rw [e2]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hw']) ?_) hD.le
      have k1 : u * ((w : ℝ) - 1) ≤ 2 / 5 * ((w : ℝ) - 1) := mul_le_mul_of_nonneg_right hu (by linarith only [hw'])
      have k2 : 3 / 5 * ((n : ℝ) - w) ≤ (1 - u) * ((n : ℝ) - w) :=
        mul_le_mul_of_nonneg_right (by linarith only [hu]) (by linarith only [h, hn'])
      linarith only [k1, k2, h, hw']
    exact (mul_nonpos_of_nonneg_of_nonpos hg k0).trans (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _))
  · have k0 : downProb u n w - upProb u n w / 2 ≤ 1 := by linarith only [h1, h3]
    refine (mul_le_of_le_one_right hg k0).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (not_le.1 h).le

theorem iterate_sizeOp_half_pow_le {u c : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) (hc : 0 ≤ c) (s : ℕ) :
    ∀ w, 1 ≤ w → w ≤ n → (sizeOp u n)^[s] (fun v => c * (1 / 2 : ℝ) ^ v) w ≤
      c * (1 / 2 : ℝ) ^ w + s * (c * (1 / 2 : ℝ) ^ ((n : ℝ) / 4)) := by
  induction s with
  | zero =>
    intro w _ _
    simp
  | succ s ih =>
    intro w hw1 hw
    rw [Function.iterate_succ_apply']
    refine (sizeOp_le_sizeOp hu0 hu hn ih hw1 hw).trans ?_
    rw [sizeOp_add_const]
    have k := sizeOp_half_pow_le hu0 hu hn hc hw1 hw
    push_cast
    linarith only [k]

/-- The size chain from a size above `2 x` is at most `x` with small probability. -/
theorem iterate_sizeOp_smallSize_le {u x : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 8 ≤ n) (hx' : x ≤ n / 8)
    {s w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) (h2x : 2 * x < w) (hx : 0 ≤ x) :
    (sizeOp u n)^[s] (fun v => if (v : ℝ) ≤ x then 1 else 0) w ≤
      Real.exp (-(x / 2)) + s * Real.exp (-((n : ℝ) / 32)) := by
  have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hpow : ∀ y : ℝ, (2 : ℝ) ^ x * (1 / 2 : ℝ) ^ y = Real.exp (Real.log 2 * (x - y)) := by
    intro y
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
      Real.rpow_def_of_pos (by norm_num), ← sub_eq_add_neg]
  have hc : (0 : ℝ) ≤ (2 : ℝ) ^ x := Real.rpow_nonneg (by norm_num) _
  have hdom : ∀ v : ℕ, 1 ≤ v → v ≤ n → (if (v : ℝ) ≤ x then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ x * (1 / 2 : ℝ) ^ v := by
    intro v _ _
    split_ifs with h
    · rw [← Real.rpow_natCast, hpow]
      exact Real.one_le_exp (mul_nonneg (by linarith only [hl]) (by linarith only [h]))
    · exact mul_nonneg hc (pow_nonneg (by norm_num) _)
  refine (iterate_sizeOp_le hu0 hu (by omega) hdom s w hw1 hw).trans ?_
  refine (iterate_sizeOp_half_pow_le hu0 hu (by omega) hc s w hw1 hw).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · rw [← Real.rpow_natCast, hpow]
    refine Real.exp_le_exp.2 ?_
    have k := mul_le_mul_of_nonneg_left (show x - (w : ℝ) ≤ -x by linarith only [h2x])
      (show 0 ≤ Real.log 2 by linarith only [hl])
    have k2 := mul_le_mul_of_nonneg_right hl.le hx
    linarith only [k, k2]
  · rw [hpow]
    refine Real.exp_le_exp.2 ?_
    have k := mul_le_mul_of_nonneg_left (show x - (n : ℝ) / 4 ≤ -((n : ℝ) / 8) by linarith only [hx'])
      (show 0 ≤ Real.log 2 by linarith only [hl])
    have k2 := mul_le_mul_of_nonneg_right hl.le (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
    have k3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith only [k, k2, k3]

/-- **Large supports stay large** under gates on random pairs. -/
theorem stays_pairCircuit (hq : 2 ≤ q) (hn : 8 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ n / 8) (T : ℕ) :
    (pairCircuit (show 2 ≤ n by omega)).Stays q T (2 * x) x
      (Real.exp (-(x / 2)) + T * Real.exp (-((n : ℝ) / 32))) := by
  intro s hs V hV
  have hn2 : 2 ≤ n := by omega
  have e : (smallInd x : Finset (Fin n) → ℝ) = fun W => (fun v : ℕ => if (v : ℝ) ≤ x then (1 : ℝ) else 0) W.card := rfl
  rw [e, iterate_suppStep_pairCircuit_card hq hn2 (fun v : ℕ => if (v : ℝ) ≤ x then (1 : ℝ) else 0)]
  have hw : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hw1 : 1 ≤ V.card := by
    have : (0 : ℝ) < V.card := by linarith only [hV, hx]
    exact_mod_cast this
  refine (iterate_sizeOp_smallSize_le (rateU_pos q) (rateU_le_two_fifths hq) hn hx' hw1 hw hV hx).trans ?_
  have hsT : (s : ℝ) ≤ T := by exact_mod_cast hs
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsT (Real.exp_nonneg _))

/-! ## Growth -/

/-- The increments of the mean of `1/w` decay. -/
theorem abs_inc_iterate_inv_le {u κ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) (hκ : 2 ≤ κ) (T : ℕ) :
    ∀ w, 1 ≤ w → w < n →
      |inc ((sizeOp u n)^[T] (fun v : ℕ => 1 / (v : ℝ))) w| ≤ sizeRate u n κ ^ T * pot κ w := by
  have hρ := sizeRate_nonneg (n := n) hu0 hu (by omega) (show 0 < κ by linarith only [hκ])
  induction T with
  | zero =>
    intro w hw1 _
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have hw0 : (0 : ℝ) < w := by linarith only [hw']
    have e : inc (fun v : ℕ => 1 / (v : ℝ)) w = -(1 / (((w : ℝ) + 1) * w)) := by
      have a : (w : ℝ) ≠ 0 := hw0.ne'
      have b : (w : ℝ) + 1 ≠ 0 := by positivity
      unfold inc
      push_cast
      field_simp
      ring
    rw [Function.iterate_zero, id_eq, pow_zero, one_mul, e, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg (by linarith only [hw0]) hw0.le))]
    obtain h1 | h1 : w = 1 ∨ 2 ≤ w := by omega
    · subst h1
      rw [pot_one]
      norm_num
      linarith only [hκ]
    · have h2 : (2 : ℝ) ≤ w := by exact_mod_cast h1
      rw [pot_of_ne (show w ≠ 1 by omega)]
      refine one_div_le_one_div_of_le (mul_pos hw0 (by linarith only [h2])) ?_
      nlinarith only [h2]
  | succ T ih =>
    intro w hw1 hw
    rw [Function.iterate_succ_apply', pow_succ]
    exact abs_inc_sizeOp_le hu0 hu hn hκ (pow_nonneg hρ T) ih hw1 hw

/-- A function with increments at most `A pot κ` varies by at most `A (κ + 1)`. -/
theorem sub_le_of_abs_inc_le {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) {h : ℕ → ℝ}
    (hh : ∀ w, 1 ≤ w → w < n → |inc h w| ≤ A * pot κ w) {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) :
    h w - h n ≤ A * (κ + 1) := by
  have key : ∀ m, w ≤ m → m ≤ n → h w - h m ≤ A * (potSum κ m - potSum κ w) := by
    intro m hwm
    induction m, hwm using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ m hm ih =>
      intro hmn
      have h1 := ih (by omega)
      have h2 := (neg_le_abs _).trans (hh m (by omega) (by omega))
      unfold inc at h2
      rw [potSum_succ κ (by omega : 1 ≤ m)]
      linarith only [h1, h2]
  refine (key n hw le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hA)
  have a := (potSum_mem hκ (show 1 ≤ n by omega)).2
  have b := (potSum_mem hκ hw1).1
  linarith only [a, b]

/-- The mean of `1/w` after `T` gates, from any size. -/
theorem iterate_sizeOp_inv_le {u κ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 8 ≤ n) (hκ : 2 ≤ κ) (T : ℕ)
    {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) :
    (sizeOp u n)^[T] (fun v : ℕ => 1 / (v : ℝ)) w ≤
      16 / n + (1 + T) * Real.exp (-((n : ℝ) / 32)) + sizeRate u n κ ^ T * (κ + 1) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hρ := sizeRate_nonneg (n := n) hu0 hu (by omega) (show 0 < κ by linarith only [hκ])
  have hvar := sub_le_of_abs_inc_le (by linarith only [hκ]) (pow_nonneg hρ T)
    (abs_inc_iterate_inv_le hu0 hu (by omega) hκ T) hw1 hw
  have hdom : ∀ v : ℕ, 1 ≤ v → v ≤ n →
      1 / (v : ℝ) ≤ (if (v : ℝ) ≤ (n : ℝ) / 16 then (1 : ℝ) else 0) + 16 / n := by
    intro v hv _
    have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
    split_ifs with h
    · have a : 1 / (v : ℝ) ≤ 1 := (div_le_one (by linarith only [hv'])).2 hv'
      have b : (0 : ℝ) ≤ 16 / n := by positivity
      linarith only [a, b]
    · rw [zero_add, div_le_div_iff₀ (by linarith only [hv']) hn0]
      linarith only [not_le.1 h]
  have hconst : (sizeOp u n)^[T] (fun v : ℕ => (if (v : ℝ) ≤ (n : ℝ) / 16 then (1 : ℝ) else 0) + 16 / n) n =
      (sizeOp u n)^[T] (fun v : ℕ => if (v : ℝ) ≤ (n : ℝ) / 16 then (1 : ℝ) else 0) n + 16 / n := by
    have key : ∀ (f : ℕ → ℝ) (c : ℝ) (t : ℕ), (sizeOp u n)^[t] (fun v => f v + c) =
        fun v => (sizeOp u n)^[t] f v + c := by
      intro f c t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        funext v
        rw [sizeOp_add_const, Function.iterate_succ_apply']
    rw [key]
  have htop := iterate_sizeOp_le hu0 hu (by omega) hdom T n (by omega) le_rfl
  rw [hconst] at htop
  have hst := iterate_sizeOp_smallSize_le (x := (n : ℝ) / 16) hu0 hu hn (by linarith only [hn0]) (s := T) (w := n)
    (by omega) le_rfl (by linarith only [hn0]) (by positivity)
  have he : Real.exp (-((n : ℝ) / 16 / 2)) = Real.exp (-((n : ℝ) / 32)) := by
    congr 1
    ring
  rw [he] at hst
  linarith only [hvar, htop, hst]

/-- With `κ` large and `n` large, `n log n / (2 (1 - u))` gates shrink the increments by the factor `1/n`. -/
theorem mul_sizeRate_pow_le_one {u η κ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hη : 0 < η) (hn : 8 ≤ n) (hκ : 2 ≤ κ)
    (hκη : 2 * (1 + η) ≤ η * κ) (hnκ : 8 * κ * (1 + η) ≤ 3 * η * ((n : ℝ) - 1)) {T : ℕ}
    (hT : (1 + η) * (n * Real.log n / (2 * (1 - u))) ≤ T) : (n : ℝ) * sizeRate u n κ ^ T ≤ 1 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hη1 : 0 < 1 + η := by linarith only [hη]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (1 - u) := ⟨_, rfl⟩
  have hG1 : 6 / 5 ≤ G := by linarith only [hG, hu]
  have hG0 : 0 < G := by linarith only [hG1]
  have hρ := sizeRate_nonneg (n := n) hu0 hu (by omega) hκ0
  have h1 : 1 / κ ≤ η / (1 + η) / 2 := by
    rw [div_div, div_le_div_iff₀ hκ0 (mul_pos hη1 two_pos)]
    linarith only [hκη]
  have h2 : 4 * u * κ / (G * ((n : ℝ) - 1)) ≤ η / (1 + η) / 2 := by
    rw [div_div, div_le_div_iff₀ (mul_pos hG0 hn1) (mul_pos hη1 two_pos)]
    have a : u * (κ * (1 + η)) ≤ 2 / 5 * (κ * (1 + η)) :=
      mul_le_mul_of_nonneg_right hu (mul_nonneg hκ0.le hη1.le)
    have b : 6 / 5 * (η * ((n : ℝ) - 1)) ≤ G * (η * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hG1 (mul_nonneg hη.le hn1.le)
    linarith only [a, b, hnκ]
  have hrate : sizeRate u n κ ≤ 1 - G / n * (1 - η / (1 + η)) := by
    have e : sizeRate u n κ = 1 - G / n + G / n * (1 / κ + 4 * u * κ / (G * ((n : ℝ) - 1))) := by
      have a : (n : ℝ) ≠ 0 := hn0.ne'
      have b : (n : ℝ) - 1 ≠ 0 := hn1.ne'
      have c : κ ≠ 0 := hκ0.ne'
      have d : G ≠ 0 := hG0.ne'
      unfold sizeRate
      rw [← hG]
      field_simp
      ring
    have k := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg hG0.le hn0.le)
    rw [add_halves] at k
    rw [e]
    linarith only [k]
  have hexp : sizeRate u n κ ≤ Real.exp (-(G / n * (1 - η / (1 + η)))) := by
    refine hrate.trans ?_
    linarith only [Real.add_one_le_exp (-(G / n * (1 - η / (1 + η))))]
  have hpow : sizeRate u n κ ^ T ≤ Real.exp (-Real.log n) := by
    refine (pow_le_pow_left₀ hρ hexp T).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : 1 - η / (1 + η) = 1 / (1 + η) := by
      have a : 1 + η ≠ 0 := hη1.ne'
      field_simp
      ring
    have hT' : (1 + η) * (n * Real.log n) ≤ T * G := by
      rw [← hG, ← mul_div_assoc, div_le_iff₀ hG0] at hT
      exact hT
    have k : Real.log n ≤ T * (G / n * (1 / (1 + η))) := by
      have e2 : (T : ℝ) * (G / n * (1 / (1 + η))) = T * G / (n * (1 + η)) := by
        rw [div_mul_div_comm, mul_one, mul_div_assoc]
      rw [e2, le_div_iff₀ (mul_pos hn0 hη1)]
      linarith only [hT']
    rw [e]
    linarith only [k]
  rw [Real.exp_neg, Real.exp_log hn0] at hpow
  have := mul_le_mul_of_nonneg_left hpow hn0.le
  rwa [mul_inv_cancel₀ hn0.ne'] at this

/-- The exponentially small term is at most `1/n` for large `n`. -/
theorem exists_cube_mul_exp_le : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 * (n : ℝ) ^ 3 * Real.exp (-((n : ℝ) / 32)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 32) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h1).const_mul (2 * 32 ^ 3)
  rw [mul_zero] at h2
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h2.eventually (gt_mem_nhds one_pos))
  refine ⟨n₀, fun n hn => le_of_lt (lt_of_eq_of_lt ?_ (hn₀ n hn))⟩
  simp only [Function.comp_apply]
  ring

/-- **Growth** under gates on random pairs: `(1 + η) n log n / (2 (1 - u))` gates suffice for a support of `c δ n` sites. -/
theorem exists_grows_pairCircuit (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, ∃ n₀ : ℕ, 0 < c ∧ c ≤ 1 / 4 ∧
    ∀ n (hn : 2 ≤ n), n₀ ≤ n → ∀ T : ℕ, (1 + η) * (n * Real.log n / (2 * (1 - rateU q))) ≤ T → T ≤ n ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (pairCircuit hn).Grows q T (c * δ * n) (δ + Real.exp (-c * n)) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = max 2 (2 * (1 + η) / η) := ⟨_, rfl⟩
  have hκ : 2 ≤ κ := hκdef ▸ le_max_left _ _
  have hκη : 2 * (1 + η) ≤ η * κ := by
    have h := (le_max_right (2 : ℝ) (2 * (1 + η) / η)).trans hκdef.ge
    rw [div_le_iff₀ hη] at h
    linarith only [h]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (1 / 4) (1 / (κ + 18)) := ⟨_, rfl⟩
  have hκ18 : 0 < κ + 18 := by linarith only [hκ]
  have hc0 : 0 < c := hcdef ▸ lt_min (by norm_num) (one_div_pos.2 hκ18)
  have hcκ : c * (κ + 18) ≤ 1 := by
    rw [← le_div_iff₀ hκ18, hcdef]
    exact min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := exists_cube_mul_exp_le
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (8 * κ * (1 + η) / (3 * η) + 1)
  refine ⟨c, max 8 (max n₁ n₂), hc0, hcdef ▸ min_le_left _ _, ?_⟩
  intro n hn hn0 T hT hT2 δ hδ _ V hV
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn0
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn0)
  have hnn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn0)
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith only [hn']
  have hnκ : 8 * κ * (1 + η) ≤ 3 * η * ((n : ℝ) - 1) := by
    have a : (n₂ : ℝ) ≤ n := by exact_mod_cast hnn₂
    have b : 8 * κ * (1 + η) / (3 * η) ≤ (n : ℝ) - 1 := by linarith only [a, hn₂]
    rw [div_le_iff₀ (mul_pos three_pos hη)] at b
    linarith only [b]
  have hu0 := rateU_pos q
  have hu := rateU_le_two_fifths hq
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = c * δ * n := ⟨_, rfl⟩
  have hx0 : 0 < x := hxdef ▸ mul_pos (mul_pos hc0 hδ) hnpos
  rw [← hxdef]
  have e : (smallInd x : Finset (Fin n) → ℝ) = fun W => (fun v : ℕ => if (v : ℝ) ≤ x then (1 : ℝ) else 0) W.card := rfl
  rw [e, iterate_suppStep_pairCircuit_card hq hn (fun v : ℕ => if (v : ℝ) ≤ x then (1 : ℝ) else 0)]
  have hw : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hw1 : 1 ≤ V.card := Finset.card_pos.2 hV
  have hdom : ∀ v : ℕ, 1 ≤ v → v ≤ n → (if (v : ℝ) ≤ x then (1 : ℝ) else 0) ≤ x * (1 / (v : ℝ)) := by
    intro v hv _
    have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
    split_ifs with h
    · rw [mul_one_div, one_le_div (by linarith only [hv'])]
      exact h
    · exact mul_nonneg hx0.le (div_nonneg zero_le_one (Nat.cast_nonneg _))
  refine (iterate_sizeOp_le hu0 hu (by omega) hdom T V.card hw1 hw).trans ?_
  rw [iterate_sizeOp_const_mul]
  refine (mul_le_mul_of_nonneg_left (iterate_sizeOp_inv_le hu0 hu hn8 hκ T hw1 hw) hx0.le).trans ?_
  have hρn := mul_sizeRate_pow_le_one hu0 hu hη hn8 hκ hκη hnκ hT
  have hexp : (n : ℝ) * ((1 + T) * Real.exp (-((n : ℝ) / 32))) ≤ 1 := by
    have hTr : (T : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hT2
    have a : (n : ℝ) * (1 + T) ≤ 2 * (n : ℝ) ^ 3 := by
      have b : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hn'])
      have d := mul_le_mul_of_nonneg_left (show (1 : ℝ) + T ≤ 2 * (n : ℝ) ^ 2 by linarith only [b, hTr]) hnpos.le
      linarith only [d]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right a (Real.exp_nonneg _)).trans (hn₁ n hnn₁)
  have htot : (n : ℝ) * (16 / n + (1 + T) * Real.exp (-((n : ℝ) / 32)) +
      sizeRate (rateU q) n κ ^ T * (κ + 1)) ≤ κ + 18 := by
    have h16 : (n : ℝ) * (16 / n) = 16 := by
      have a : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp
    have k := mul_le_mul_of_nonneg_right hρn (show 0 ≤ κ + 1 by linarith only [hκ])
    linarith only [h16, hexp, k]
  have hfin : x * (16 / n + (1 + T) * Real.exp (-((n : ℝ) / 32)) + sizeRate (rateU q) n κ ^ T * (κ + 1)) ≤ δ := by
    have a := mul_le_mul_of_nonneg_left htot (mul_pos hc0 hδ).le
    have b := mul_le_mul_of_nonneg_left hcκ hδ.le
    rw [hxdef, mul_assoc (c * δ)]
    linarith only [a, b]
  exact hfin.trans (le_add_of_nonneg_right (Real.exp_nonneg _))

/-! ## Growth to a constant fraction -/

theorem iterate_sizeOp_add_const (u c : ℝ) (f : ℕ → ℝ) (t : ℕ) :
    (sizeOp u n)^[t] (fun v => f v + c) = fun v => (sizeOp u n)^[t] f v + c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext v
    rw [sizeOp_add_const, Function.iterate_succ_apply']

/-- One gate on the exponential of a small size raises the exponent by the factor `1 + 1/(2n)`. -/
theorem sizeOp_exp_small_le {u θ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 8 ≤ n) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10)
    {w : ℕ} (hw1 : 1 ≤ w) (hw : (w : ℝ) ≤ n / 4) :
    sizeOp u n (fun v : ℕ => Real.exp (-(θ * v))) w ≤ Real.exp (-(θ * (1 + 1 / (2 * n)) * w)) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hwn : w ≤ n := by
    have : (w : ℝ) ≤ n := by linarith only [hw, hn0]
    exact_mod_cast this
  have h1 := upProb_nonneg hu (by omega) hwn
  have h2 := downProb_nonneg hu0 (n := n) (by omega) w
  have hD := denom_pos (n := n) (by omega)
  have e : sizeOp u n (fun v : ℕ => Real.exp (-(θ * v))) w = Real.exp (-(θ * w)) *
      (1 + upProb u n w * (Real.exp (-θ) - 1) + downProb u n w * (Real.exp θ - 1)) := by
    have a : Real.exp (-(θ * ((w + 1 : ℕ) : ℝ))) = Real.exp (-(θ * w)) * Real.exp (-θ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have b : Real.exp (-(θ * ((w - 1 : ℕ) : ℝ))) = Real.exp (-(θ * w)) * Real.exp θ := by
      rw [← Real.exp_add, Nat.cast_sub hw1]
      congr 1
      push_cast
      ring
    unfold sizeOp
    simp only [a, b]
    ring
  have e1 : Real.exp (-θ) - 1 ≤ -θ + θ ^ 2 := by
    have k := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -θ)
      (by rw [abs_neg, abs_of_nonneg hθ0]; linarith only [hθ]))).2
    rw [neg_sq] at k
    linarith only [k]
  have e2 : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
    have k := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := θ)
      (by rw [abs_of_nonneg hθ0]; linarith only [hθ]))).2
    linarith only [k]
  have hup : 9 / 10 * (w / n) ≤ upProb u n w := by
    unfold upProb
    rw [show 9 / 10 * ((w : ℝ) / n) = 9 / 10 * w / n by ring, div_le_div_iff₀ hn0 hD]
    have a : 3 / 5 * ((n : ℝ) - w) ≤ (1 - u) * ((n : ℝ) - w) :=
      mul_le_mul_of_nonneg_right (by linarith only [hu]) (by linarith only [hw, hn0])
    have b : 9 / 10 * ((n : ℝ) - 1) ≤ 2 * ((1 - u) * ((n : ℝ) - w)) := by linarith only [a, hw, hn']
    have d := mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg w) hn0.le)
    linarith only [d]
  have hdown : downProb u n w ≤ 1 / 10 * (w / n) * (n / (n - 1)) := by
    unfold downProb
    have a : (1 : ℝ) / 10 * (w / n) * (n / (n - 1)) = 1 / 10 * n * w / (n * (n - 1)) := by
      have b : (n : ℝ) ≠ 0 := hn0.ne'
      have c : (n : ℝ) - 1 ≠ 0 := (by linarith only [hn'] : (0 : ℝ) < n - 1).ne'
      field_simp
    rw [a]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have b : u * ((w : ℝ) - 1) ≤ 2 / 5 * (n / 4) :=
      mul_le_mul hu (by linarith only [hw]) (by linarith only [hw']) (by norm_num)
    have d := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ w by positivity)
    linarith only [d]
  have hdown' : downProb u n w ≤ 4 / 35 * (w / n) := by
    refine hdown.trans ?_
    have a : (n : ℝ) / (n - 1) ≤ 8 / 7 := by
      rw [div_le_div_iff₀ (by linarith only [hn']) (by norm_num)]
      linarith only [hn']
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 / 10 * ((w : ℝ) / n) by positivity)
    linarith only [b]
  have key : upProb u n w * (Real.exp (-θ) - 1) + downProb u n w * (Real.exp θ - 1) ≤ -(θ * (w / n) / 2) := by
    have a := mul_le_mul_of_nonneg_left e1 h1
    have b := mul_le_mul_of_nonneg_left e2 h2
    have c : -θ + θ ^ 2 ≤ 0 := by
      have := mul_nonneg hθ0 (show 0 ≤ 1 - θ by linarith only [hθ])
      linarith only [this]
    have d := mul_le_mul_of_nonpos_right hup c
    have f := mul_le_mul_of_nonneg_right hdown' (show 0 ≤ θ + θ ^ 2 by positivity)
    have g : θ * θ ≤ θ * (1 / 10) := mul_le_mul_of_nonneg_left hθ hθ0
    have i := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ w / n by positivity)
    have j : 0 ≤ θ * ((w : ℝ) / n) := mul_nonneg hθ0 (by positivity)
    linarith only [a, b, d, f, i, j]
  rw [e]
  have k : 1 + upProb u n w * (Real.exp (-θ) - 1) + downProb u n w * (Real.exp θ - 1) ≤
      Real.exp (-(θ * (w / n) / 2)) := by
    linarith only [key, Real.add_one_le_exp (-(θ * ((w : ℝ) / n) / 2))]
  refine (mul_le_mul_of_nonneg_left k (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- One gate raises the exponential of the size at most by `exp θ`. -/
theorem sizeOp_exp_le {u θ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 6 ≤ n) (hθ0 : 0 ≤ θ) {w : ℕ} (hw1 : 1 ≤ w)
    (hw : w ≤ n) : sizeOp u n (fun v : ℕ => Real.exp (-(θ * v))) w ≤ Real.exp (θ - θ * w) := by
  have hle : ∀ v : ℕ, w - 1 ≤ v → Real.exp (-(θ * v)) ≤ Real.exp (θ - θ * w) := by
    intro v hv
    refine Real.exp_le_exp.2 ?_
    have a : (w : ℝ) ≤ v + 1 := by exact_mod_cast (by omega : w ≤ v + 1)
    have b := mul_le_mul_of_nonneg_left a hθ0
    linarith only [b]
  refine (sizeOp_le_sizeOp hu0 hu hn (h' := fun v => max (Real.exp (-(θ * v))) 0) (fun v _ _ => le_max_left _ _)
    hw1 hw).trans ?_
  have h1 := upProb_nonneg hu (by omega) hw
  have h2 := downProb_nonneg hu0 (n := n) (by omega) w
  have h3 := up_add_down_le hu0 hu hn hw
  have e : sizeOp u n (fun v : ℕ => max (Real.exp (-(θ * v))) 0) w =
      (1 - upProb u n w - downProb u n w) * Real.exp (-(θ * w)) + upProb u n w * Real.exp (-(θ * (w + 1 : ℕ))) +
        downProb u n w * Real.exp (-(θ * (w - 1 : ℕ))) := by
    unfold sizeOp
    simp only [max_eq_left (Real.exp_nonneg _)]
    ring
  rw [e]
  have a := mul_le_mul_of_nonneg_left (hle w (by omega))
    (show 0 ≤ 1 - upProb u n w - downProb u n w by linarith only [h3])
  have b := mul_le_mul_of_nonneg_left (hle (w + 1) (by omega)) h1
  have c := mul_le_mul_of_nonneg_left (hle (w - 1) le_rfl) h2
  linarith only [a, b, c]

/-- The indicator of the sizes at most `x`. -/
def sizeInd (x : ℝ) (v : ℕ) : ℝ := if (v : ℝ) ≤ x then 1 else 0

theorem sizeInd_mono {x y : ℝ} (h : x ≤ y) (v : ℕ) : sizeInd x v ≤ sizeInd y v := by
  unfold sizeInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact zero_le_one
  · exact le_rfl

theorem sizeInd_le_one (x : ℝ) (v : ℕ) : sizeInd x v ≤ 1 := by
  unfold sizeInd
  split_ifs <;> norm_num

/-- **The exponent grows backwards in time** from `θ` up to `1/10`. -/
theorem iterate_sizeOp_sizeInd_le_exp {u θ x : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 8 ≤ n) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 10) (m : ℕ) : ∀ w, 1 ≤ w → w ≤ n → (sizeOp u n)^[m] (sizeInd x) w ≤
      Real.exp (θ * x) * (Real.exp (-(min (1 / 10) (θ * (1 + 1 / (2 * n)) ^ m) * w)) +
        m * Real.exp (1 / 10 - θ * n / 4)) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hr : (1 : ℝ) ≤ 1 + 1 / (2 * n) := le_add_of_nonneg_right (by positivity)
  induction m with
  | zero =>
    intro w _ _
    rw [Function.iterate_zero, id_eq, pow_zero, mul_one, min_eq_right hθ, Nat.cast_zero, zero_mul, add_zero,
      ← Real.exp_add]
    unfold sizeInd
    split_ifs with h
    · refine Real.one_le_exp ?_
      have a := mul_le_mul_of_nonneg_left h hθ0
      linarith only [a]
    · exact Real.exp_nonneg _
  | succ m ih =>
    intro w hw1 hw
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 10) (θ * (1 + 1 / (2 * n)) ^ m) := ⟨_, rfl⟩
    obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = min (1 / 10) (θ * (1 + 1 / (2 * n)) ^ (m + 1)) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (1 / 10 - θ * n / 4) := ⟨_, rfl⟩
    rw [← ht, ← hE] at ih
    rw [← ht', ← hE]
    have htθ : θ ≤ t := ht ▸ le_min hθ (le_mul_of_one_le_right hθ0 (one_le_pow₀ hr))
    have ht1 : t ≤ 1 / 10 := ht ▸ min_le_left _ _
    have ht0 : 0 ≤ t := hθ0.trans htθ
    have htt : t' ≤ t * (1 + 1 / (2 * n)) := by
      rw [ht, min_mul_of_nonneg _ _ (by linarith only [hr]), ht', pow_succ, ← mul_assoc]
      exact min_le_min (by linarith only [hr]) le_rfl
    have hstep : sizeOp u n (fun v : ℕ => Real.exp (-(t * v))) w ≤ Real.exp (-(t' * w)) + E := by
      by_cases h : (w : ℝ) ≤ n / 4
      · refine (sizeOp_exp_small_le hu0 hu hn ht0 ht1 hw1 h).trans ((Real.exp_le_exp.2 ?_).trans
          (le_add_of_nonneg_right (hE ▸ Real.exp_nonneg _)))
        have a := mul_le_mul_of_nonneg_right htt (show (0 : ℝ) ≤ w by positivity)
        linarith only [a]
      · refine (sizeOp_exp_le hu0 hu (by omega) ht0 hw1 hw).trans ?_
        refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_nonneg _))
        rw [hE]
        refine Real.exp_le_exp.2 ?_
        have a := mul_le_mul htθ (not_le.1 h).le (by positivity) ht0
        linarith only [a, ht1]
    rw [Function.iterate_succ_apply']
    refine (sizeOp_le_sizeOp hu0 hu (by omega) ih hw1 hw).trans ?_
    have e : sizeOp u n (fun v : ℕ => Real.exp (θ * x) * (Real.exp (-(t * v)) + m * E)) w =
        Real.exp (θ * x) * (sizeOp u n (fun v : ℕ => Real.exp (-(t * v))) w + m * E) := by
      unfold sizeOp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    push_cast
    linarith only [hstep]

/-- After `s ≥ 4 n log (1/(10 θ))` gates, a size above `y` is at most `x` with small probability. -/
theorem iterate_sizeOp_sizeInd_le_of_gt {u c δ : ℝ} (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hn : 8 ≤ n) (hc0 : 0 < c)
    (hc : c ≤ 1 / 64) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {s : ℕ} (hs : s ≤ n ^ 2)
    (hsl : 4 * n * Real.log (1 / (32 * c * δ)) ≤ s) {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n) (hy : c * δ * n < w) :
    (sizeOp u n)^[s] (sizeInd (1 / 64 * n)) w ≤ 3 * (n : ℝ) ^ 2 * Real.exp (-(c * δ * n / 20)) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hcδ : c * δ ≤ 1 / 64 := (mul_le_of_le_one_right hc0.le hδ1).trans hc
  have hcδ0 : 0 < c * δ := mul_pos hc0 hδ
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = 1 / 10 * (32 * c * δ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθd]
    linarith only [hcδ0]
  have hθ : θ ≤ 1 / 10 := by linarith only [hθd, hcδ]
  have hfull : 1 / 10 ≤ θ * (1 + 1 / (2 * n)) ^ s := by
    have hz : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
    have hr0 : (0 : ℝ) < 1 + 1 / (2 * n) := by linarith only [hz]
    have hlog : 1 / (4 * (n : ℝ)) ≤ Real.log (1 + 1 / (2 * n)) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hr0)
      have e : 1 - (1 + 1 / (2 * (n : ℝ)))⁻¹ = 1 / (2 * n + 1) := by
        have a : (n : ℝ) ≠ 0 := hn0.ne'
        have b : (2 : ℝ) * n + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hn'])
    have hL : Real.log (1 / (32 * c * δ)) ≤ s * Real.log (1 + 1 / (2 * n)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg s))
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith only [hsl]
    have h32 : (0 : ℝ) < 32 * c * δ := by linarith only [hcδ0]
    have k : 1 / (32 * c * δ) ≤ (1 + 1 / (2 * n)) ^ s := by
      have a := Real.exp_le_exp.2 hL
      rwa [Real.exp_log (one_div_pos.2 h32), Real.exp_nat_mul, Real.exp_log hr0] at a
    rw [div_le_iff₀ h32] at k
    rw [hθd]
    linarith only [k]
  refine (iterate_sizeOp_sizeInd_le_exp (x := 1 / 64 * n) hu0 hu hn hθ0.le hθ s w hw1 hw).trans ?_
  rw [min_eq_left hfull]
  have hθx : θ * (1 / 64 * n) = c * δ * n / 20 := by
    rw [hθd]
    ring
  have hθn : θ * n / 4 = 4 / 5 * (c * δ * n) := by
    rw [hθd]
    ring
  have hy0 : 0 ≤ c * δ * n := mul_nonneg hcδ0.le hn0.le
  have t1 : Real.exp (θ * (1 / 64 * n)) * Real.exp (-(1 / 10 * w)) ≤ Real.exp (-(c * δ * n / 20)) := by
    rw [← Real.exp_add, hθx]
    exact Real.exp_le_exp.2 (by linarith only [hy])
  have he : Real.exp (1 / 10) ≤ 2 := by
    have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 10) (by norm_num))).2
    linarith only [a]
  have t2 : Real.exp (θ * (1 / 64 * n)) * Real.exp (1 / 10 - θ * n / 4) ≤
      2 * Real.exp (-(c * δ * n / 20)) := by
    rw [← Real.exp_add, hθx, hθn]
    have a : Real.exp (c * δ * n / 20 + (1 / 10 - 4 / 5 * (c * δ * n))) ≤
        Real.exp (1 / 10 + -(c * δ * n / 20)) := Real.exp_le_exp.2 (by linarith only [hy0])
    rw [Real.exp_add (1 / 10)] at a
    exact a.trans (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
  have hsr : (s : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hs
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hn'])
  have t3 := mul_le_mul hsr t2 (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (by positivity)
  have t4 := mul_le_mul_of_nonneg_right hn2 (Real.exp_nonneg (-(c * δ * n / 20)))
  rw [mul_add, mul_left_comm (Real.exp (θ * (1 / 64 * n))) (s : ℝ)]
  linarith only [t1, t3, t4]

theorem eventually_mul_pow_mul_exp_le (M a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, M * x ^ k * Real.exp (-(a * x)) ≤ 1 := by
  have h1 : Filter.Tendsto (fun x : ℝ => a * x) Filter.atTop Filter.atTop := Filter.tendsto_id.const_mul_atTop ha
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1).const_mul (M / a ^ k)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos)] with x hx
  refine le_of_eq_of_le ?_ hx.le
  have b : a ^ k ≠ 0 := pow_ne_zero _ ha.ne'
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- **Growth to a constant fraction** under gates on random pairs. -/
theorem exists_growsConst_pairCircuit (hq : 2 ≤ q) {η : ℝ} (hη : 0 < η) : ∃ (x₀ C : ℝ) (n₀ : ℕ),
    0 < x₀ ∧ x₀ ≤ 1 / 64 ∧ 0 < C ∧ ∀ n (hn : 2 ≤ n), n₀ ≤ n → ∀ δ : ℝ, 1 / √n ≤ δ → δ ≤ 1 → ∀ T : ℕ,
      (1 + η) * (n * Real.log n / (2 * (1 - rateU q))) + C * n * Real.log (2 / δ) ≤ T → T ≤ n ^ 2 →
        (pairCircuit hn).Grows q T (x₀ * n) δ := by
  obtain ⟨c, m₀, hc0, -, hgrow⟩ := exists_grows_pairCircuit hq hη
  obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = min (c / 3) (1 / 64) := ⟨_, rfl⟩
  have hd0 : 0 < d := hdd ▸ lt_min (by linarith only [hc0]) (by norm_num)
  have hd : d ≤ 1 / 64 := hdd ▸ min_le_right _ _
  have hdc : d ≤ c / 3 := hdd ▸ min_le_left _ _
  have hld : 0 ≤ Real.log (1 / d) :=
    Real.log_nonneg ((one_le_div hd0).2 (by linarith only [hd]))
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 8 * Real.log (1 / d) + 8 := ⟨_, rfl⟩
  have hC : 0 < C := by linarith only [hCd, hld]
  have hsqrt : Filter.Tendsto (fun n : ℕ => √(n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ev1 := tendsto_natCast_atTop_atTop.eventually (eventually_mul_pow_mul_exp_le 3 c hc0 1)
  have ev2 := hsqrt.eventually (eventually_mul_pow_mul_exp_le 9 (d / 20) (by linarith only [hd0]) 6)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (ev1.and ev2)
  refine ⟨1 / 64, C, max 8 (max m₀ n₁), by norm_num, le_rfl, hC, ?_⟩
  intro n hn hn0 δ hδn hδ1 T hT hT2 V hV
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn0
  have hnm : m₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn0)
  have hnn₁ : n₁ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn0)
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith only [hn']
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by linarith only [hn'])
  have hsn : √(n : ℝ) ≤ n := by
    have := mul_le_mul_of_nonneg_right hs1 hs0.le
    linarith only [this, hss]
  have hδ : 0 < δ := lt_of_lt_of_le (one_div_pos.2 hs0) hδn
  have hδinv : 1 / (n : ℝ) ≤ δ := (one_div_le_one_div_of_le hs0 hsn).trans hδn
  have hδs : √(n : ℝ) ≤ δ * n := by
    have a := mul_le_mul_of_nonneg_right hδn hnpos.le
    have b : 1 / √(n : ℝ) * n = √(n : ℝ) := by
      rw [one_div_mul_eq_div, div_eq_iff hs0.ne', hss]
    linarith only [a, b]
  have hu0 := rateU_pos q
  have hu := rateU_le_two_fifths hq
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (1 + η) * (n * Real.log n / (2 * (1 - rateU q))) := ⟨_, rfl⟩
  rw [← hLd] at hT
  have hL0 : 0 ≤ L := by
    rw [hLd]
    refine mul_nonneg (by linarith only [hη]) (div_nonneg (mul_nonneg hnpos.le (Real.log_nonneg ?_)) ?_)
    · linarith only [hn']
    · linarith only [hu]
  obtain ⟨l, hld'⟩ : ∃ l : ℝ, l = Real.log (2 / δ) := ⟨_, rfl⟩
  rw [← hld'] at hT
  have hl : 1 / 2 ≤ l := by
    have a : (2 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ]
      linarith only [hδ1]
    have b := Real.log_le_log two_pos a
    linarith only [b, hld', Real.log_two_gt_d9]
  have hCnl : 1 ≤ C * n * l := by
    have a : 8 ≤ C := by linarith only [hCd, hld]
    have b := mul_le_mul (mul_le_mul a hn' (by norm_num) hC.le) hl (by norm_num) (mul_nonneg hC.le hnpos.le)
    linarith only [b]
  obtain ⟨T₁, hT₁d⟩ : ∃ T₁ : ℕ, T₁ = ⌈L⌉₊ := ⟨_, rfl⟩
  have hT₁l : L ≤ T₁ := hT₁d ▸ Nat.le_ceil L
  have hT₁u : (T₁ : ℝ) < L + 1 := hT₁d ▸ Nat.ceil_lt_add_one hL0
  have hT₁T : T₁ ≤ T := by
    rw [hT₁d, Nat.ceil_le]
    linarith only [hT, hCnl]
  obtain ⟨s, hsd⟩ : ∃ s : ℕ, T = T₁ + s := ⟨T - T₁, by omega⟩
  have hsn2 : s ≤ n ^ 2 := by omega
  have hsl : 4 * n * Real.log (1 / (32 * d * δ)) ≤ s := by
    have hTr : (T : ℝ) = T₁ + s := by exact_mod_cast hsd
    have h1 : C * n * l - 1 ≤ s := by linarith only [hT, hT₁u, hTr]
    have h2 : Real.log (1 / (32 * d * δ)) ≤ (2 * Real.log (1 / d) + 1) * l := by
      have a : 1 / (32 * d * δ) ≤ 1 / d * (2 / δ) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (mul_pos hd0 hδ)]
        have := mul_pos hd0 hδ
        linarith only [this]
      have b := Real.log_le_log (one_div_pos.2 (by positivity)) a
      rw [Real.log_mul (one_div_pos.2 hd0).ne' (div_pos two_pos hδ).ne', ← hld'] at b
      have e := mul_le_mul_of_nonneg_left hl hld
      linarith only [b, e]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * n by positivity)
    have h4 : 1 ≤ 4 * (n : ℝ) * l := by
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 4 * n by positivity)
      linarith only [this, hn']
    have e : C * n * l = 4 * n * ((2 * Real.log (1 / d) + 1) * l) + 4 * n * l := by
      rw [hCd]
      ring
    linarith only [h1, h3, h4, e]
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = 3 * (n : ℝ) ^ 2 * Real.exp (-(d * √(n : ℝ) / 20)) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hεd]
    positivity
  have hinner : ∀ v : ℕ, 1 ≤ v → v ≤ n →
      (sizeOp (rateU q) n)^[s] (sizeInd (1 / 64 * n)) v ≤ sizeInd (c * (δ / 3) * n) v + ε := by
    intro v hv1 hv
    by_cases h : (v : ℝ) ≤ d * δ * n
    · have hle : (v : ℝ) ≤ c * (δ / 3) * n := by
        refine h.trans ?_
        have := mul_le_mul_of_nonneg_right hdc (mul_nonneg hδ.le hnpos.le)
        linarith only [this]
      have e : sizeInd (c * (δ / 3) * n) v = 1 := by rw [sizeInd, ite_eq_left hle]
      have a := iterate_sizeOp_le hu0 hu (n := n) (by omega) (h := sizeInd (1 / 64 * n)) (h' := fun _ => 0 + 1)
        (fun v _ _ => by rw [zero_add]; exact sizeInd_le_one _ _) s v hv1 hv
      have b : (sizeOp (rateU q) n)^[s] (fun _ => (0 : ℝ)) = fun _ => 0 := by
        have := iterate_sizeOp_const_mul (n := n) (rateU q) 0 (fun _ => (0 : ℝ)) s
        simpa only [zero_mul] using this
      rw [iterate_sizeOp_add_const, b] at a
      linarith only [a, e, hε0]
    · have a := iterate_sizeOp_sizeInd_le_of_gt hu0 hu hn8 hd0 hd hδ hδ1 hsn2 hsl hv1 hv (not_le.1 h)
      have b : Real.exp (-(d * δ * n / 20)) ≤ Real.exp (-(d * √(n : ℝ) / 20)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hδs hd0.le
        linarith only [this]
      have c0 : 0 ≤ sizeInd (c * (δ / 3) * n) v := by
        unfold sizeInd
        split_ifs <;> norm_num
      have b' := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 3 * (n : ℝ) ^ 2 by positivity)
      linarith only [a, b', c0, hεd]
  have e : (smallInd (1 / 64 * n) : Finset (Fin n) → ℝ) = fun W => sizeInd (1 / 64 * n) W.card := rfl
  rw [e, iterate_suppStep_pairCircuit_card hq hn (sizeInd (1 / 64 * n)), hsd, Function.iterate_add_apply]
  have hw : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hw1 : 1 ≤ V.card := Finset.card_pos.2 hV
  refine (iterate_sizeOp_le hu0 hu (by omega) hinner T₁ V.card hw1 hw).trans ?_
  rw [iterate_sizeOp_add_const]
  have hg := hgrow n hn hnm T₁ (hLd ▸ hT₁l) (by omega) (δ / 3) (by linarith only [hδ]) (by linarith only [hδ1]) V hV
  have e' : (smallInd (c * (δ / 3) * n) : Finset (Fin n) → ℝ) = fun W => sizeInd (c * (δ / 3) * n) W.card := rfl
  rw [e', iterate_suppStep_pairCircuit_card hq hn (sizeInd (c * (δ / 3) * n))] at hg
  obtain ⟨h1, h2⟩ := hn₁ n hnn₁
  have hcn : Real.exp (-c * n) ≤ δ / 3 := by
    rw [pow_one] at h1
    have a : Real.exp (-(c * n)) ≤ 1 / n / 3 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith only [h1]
    rw [neg_mul]
    linarith only [a, hδinv]
  have hεδ : ε ≤ δ / 3 := by
    have h6 : √(n : ℝ) ^ 6 = (n : ℝ) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hnpos.le]
    have ex : d / 20 * √(n : ℝ) = d * √(n : ℝ) / 20 := by ring
    rw [h6, ex] at h2
    have a : ε ≤ 1 / n / 3 := by
      rw [div_div, le_div_iff₀ (by positivity), hεd]
      linarith only [h2]
    linarith only [a, hδinv]
  linarith only [hg, hcn, hεδ]

end StrongKDesign.UnifAdd

end
