import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion
import Misc.Designs.Sharpenings.PairsStrong.Positions
import Misc.Designs.Sharpenings.PairsStrong.SameDirection
import Misc.Designs.Sharpenings.PairsStrong.Statement
import Misc.Designs.StrongDesign.RandomEdge.Same

/-!
# Random pairs of sites, two queries: the sharp constants for strong additive error (proof)

Two queries in the same direction are bounded in `SameDirection.lean`. Two queries in opposite directions follow from
the averaged support chain (`Positions.lean`). The criterion for the averaged support chain needs schedules that touch
every site. A schedule that misses a site is replaced by the list of all pairs, which costs a multiple of the
probability of such schedules.

## Main results

* `RandomSchedule.advantage_opposite_le_osc_add`: the averaged support-chain criterion for every random schedule.
* `pairOppositeDirection`: two queries in opposite directions against `t + s` gates on random pairs, `s ≈ n/8`.
* **`twoDesignPairsSharp`**.
-/

open MeasureTheory Finset

noncomputable section

namespace StrongDesign

open StrongKDesign SharpLower

variable {n q : ℕ}

/-! ## Schedules that miss a site -/

/-- `S` if it touches every site, and otherwise the list of all pairs. -/
def orAllPairs (S : List (Edge n)) : List (Edge n) :=
  if EveryTouched S.get then S else (univ : Finset (Edge n)).toList

theorem everyTouched_orAllPairs (hn : 2 ≤ n) (S : List (Edge n)) : EveryTouched (orAllPairs S).get := by
  unfold orAllPairs
  by_cases h : EveryTouched S.get
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    intro v
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨v', hv⟩ := exists_ne v
    have hmem : (⟨(v, v'), hv.symm⟩ : Edge n) ∈ (univ : Finset (Edge n)).toList := Finset.mem_toList.2 (mem_univ _)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    exact ⟨i, Or.inl (congrArg (fun e : Edge n => e.1.1) hi)⟩

/-- `X`, with every schedule that misses a site replaced by the list of all pairs. -/
def RandomSchedule.patch (X : RandomSchedule n) : RandomSchedule n where
  Ω := X.Ω
  prob := X.prob
  prob_nonneg := X.prob_nonneg
  sum_prob := X.sum_prob
  sched ω := orAllPairs (X.sched ω)

theorem RandomSchedule.abs_mean_patch_sub_le (X : RandomSchedule n) {f : List (Edge n) → ℝ}
    (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) : |X.patch.mean f - X.mean f| ≤ X.mean untouchedInd := by
  have h : ∀ S : List (Edge n), |f (orAllPairs S) - f S| ≤ untouchedInd S := by
    intro S
    by_cases hS : EveryTouched S.get
    · have e : orAllPairs S = S := by
        unfold orAllPairs
        rw [ite_eq_left hS]
      rw [e, sub_self, abs_zero]
      exact untouchedInd_nonneg S
    · have e : untouchedInd S = 1 := by
        unfold untouchedInd
        rw [ite_eq_right hS]
      rw [e, abs_le]
      constructor <;> linarith only [(hf S).1, (hf S).2, (hf (orAllPairs S)).1, (hf (orAllPairs S)).2]
  have e : X.patch.mean f - X.mean f = X.mean fun S => f (orAllPairs S) - f S :=
    (X.mean_sub (fun S => f (orAllPairs S)) f).symm
  rw [e]
  unfold RandomSchedule.mean
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (X.prob_nonneg ω)]
  exact mul_le_mul_of_nonneg_left (h (X.sched ω)) (X.prob_nonneg ω)

theorem suppEx_mem_unit (hq : 1 ≤ q) (S : List (Edge n)) {F : (Finset (Fin n) → Finset (Fin n)) → ℝ}
    (hF : ∀ φ, 0 ≤ F φ ∧ F φ ≤ 1) : 0 ≤ suppEx q S F ∧ suppEx q S F ≤ 1 :=
  ⟨(suppEx_const q S 0).symm.le.trans (suppEx_mono_nested hq S fun φ _ _ => (hF φ).1),
    (suppEx_mono_nested hq S fun φ _ _ => (hF φ).2).trans (suppEx_const q S 1).le⟩

private theorem abs_sub_le_add {a b c m : ℝ} (h : |b - a| ≤ m) : |a - c| ≤ |b - c| + m := by
  have h1 := abs_sub_le a b c
  rw [abs_sub_comm a b] at h1
  linarith only [h, h1]

private theorem abs_sub_le_of_near {a b a' b' d m : ℝ} (ha : |a' - a| ≤ m) (hb : |b' - b| ≤ m) (h : |a - b| ≤ d) :
    |a' - b'| ≤ d + 2 * m := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, h1, h2]

/-- **The averaged support-chain criterion** for schedules that may miss a site. -/
theorem RandomSchedule.advantage_opposite_le_osc_add [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (X : RandomSchedule n)
    {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) {d : ℝ}
    (hd : ∀ g : Finset (Fin n) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin n), V.Nonempty → W.Nonempty →
      |(X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) -
        (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤ d)
    {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    X.advantage Q₁ Q₂ x ≤ d + 3 * X.mean untouchedInd := by
  have h1 : X.advantage Q₁ Q₂ x ≤ X.patch.advantage Q₁ Q₂ x + X.mean untouchedInd := by
    have h := X.abs_mean_patch_sub_le
      (f := fun S => ∫ g, accept Q₁ Q₂ x (circuit S.get g) ∂gateMeasure q S.length)
      fun S => integral_accept_circuit_mem Q₁ Q₂ x S.get
    unfold RandomSchedule.advantage
    exact abs_sub_le_add h
  have h2 : X.patch.advantage Q₁ Q₂ x ≤ d + 2 * X.mean untouchedInd := by
    refine X.patch.advantage_opposite_le_osc hq (by omega) (fun ω => everyTouched_orAllPairs hn (X.sched ω)) hQ
      (fun g hg V W hV hW => ?_) x
    have h3 : ∀ A : Finset (Fin n), |(X.patch.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ A)) -
        (X.orient Q₂).mean (fun S => suppEx q S fun φ => g (φ A))| ≤ X.mean untouchedInd := by
      intro A
      have h4 := X.abs_mean_patch_sub_le (f := fun S => suppEx q (lastSched Q₂ S) fun φ => g (φ A))
        fun S => suppEx_mem_unit (by omega) (lastSched Q₂ S) fun φ => hg (φ A)
      have e1 := X.patch.mean_lastSched Q₂ fun S => suppEx q S fun φ => g (φ A)
      have e2 := X.mean_lastSched Q₂ fun S => suppEx q S fun φ => g (φ A)
      rw [← e1, ← e2]
      exact h4
    exact abs_sub_le_of_near (h3 V) (h3 W) (hd g hg V W hV hW)
  linarith only [h1, h2]

/-! ## Random pairs -/

/-- The probability that `T` random pairs miss a site. -/
theorem mean_untouchedInd_le (hn : 2 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ) :
    (randomEdges (unifW n) h0 h1 T).mean untouchedInd ≤ n * (1 - 2 / n) ^ T := by
  have e1 : (randomEdges (unifW n) h0 h1 T).mean untouchedInd =
      ∑ S ∈ univ.filter (fun S : Fin T → Edge n => ¬ EveryTouched S), schedWeight (unifW n) S := by
    refine (Boundary.mean_concat_edgeBlock (unifW n) h0 h1 T untouchedInd).trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    have h : EveryTouched (List.ofFn S).get = EveryTouched S :=
      Boundary.apply_get_ofFn S fun _ R => EveryTouched R
    by_cases hS : EveryTouched S
    · have e : untouchedInd (List.ofFn S) = 0 := by
        unfold untouchedInd
        rw [ite_eq_left (h.mpr hS)]
      rw [e, mul_zero, ite_eq_right (not_not.2 hS)]
    · have e : untouchedInd (List.ofFn S) = 1 := by
        unfold untouchedInd
        rw [ite_eq_right fun h' => hS (h.mp h')]
      rw [e, mul_one, ite_eq_left hS]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (show (0 : ℝ) < n by linarith only [hn']).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := (show (0 : ℝ) < n - 1 by linarith only [hn']).ne'
  have h2 : ∀ v : Fin n, cutW (unifW n) {v} = 2 / n := by
    intro v
    rw [TwoDesign.cutW_unifW hn, card_singleton, Nat.cast_one, mul_one,
      div_eq_div_iff (mul_ne_zero hn0 hn1) hn0]
    ring
  rw [e1]
  refine (sum_untouched_le (unifW n) h0 h1 T).trans (le_of_eq ?_)
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The averaged support chain of `T` random pairs, for both orders of the gates. -/
theorem mean_orient_suppEx (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (T : ℕ) (Q : Query)
    (g : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    ((randomEdges (unifW n) h0 h1 T).orient Q).mean (fun S => suppEx q S fun φ => g (φ V)) =
      (pairOp (unifW n) q)^[T] g V := by
  have hf := mean_suppEx_eq_iterate (q := q) (unifW n) h0 h1 T g V
  have hB : (edgeBlock (unifW n) h0 h1).rev = edgeBlock (unifW n) h0 h1 := rfl
  have hr : (randomEdges (unifW n) h0 h1 T).rev.mean (fun S => suppEx q S fun φ => g (φ V)) =
      (pairOp (unifW n) q)^[T] g V := by
    refine (RandomSchedule.mean_rev_concat (List.replicate T (edgeBlock (unifW n) h0 h1))
      fun S => suppEx q S fun φ => g (φ V)).trans ?_
    rw [List.map_replicate, List.reverse_replicate, hB]
    exact hf
  cases Q
  · exact hr
  · exact hf
  · exact hf
  · exact hr

/-- **Two queries in opposite directions.** -/
theorem pairOppositeDirection [NeZero q] (hq : 2 ≤ q) (hn : 100 ≤ n) (h0 : ∀ e, 0 ≤ unifW n e)
    (h1 : ∑ e, unifW n e = 1) {κ : ℝ} (hκ : 2 ≤ κ) {s t : ℕ} (hs : n ≤ 8 * s) (hs' : 8 * s ≤ n + 8) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (randomEdges (unifW n) h0 h1 (t + s)).advantage Q₁ Q₂ x ≤ 6 * (q : ℝ) ^ 2 * n * swapRate n q ^ (t + s) +
      16 * q * (n * √n) * (κ + 1) * PairSize.sizeRate (oneSiteProb q) n κ ^ t + 3 * (n * (1 - 2 / n) ^ (t + s)) := by
  have hn2 : 2 ≤ n := by omega
  have hd : ∀ g : Finset (Fin n) → ℝ, (∀ A, 0 ≤ g A ∧ g A ≤ 1) → ∀ V W : Finset (Fin n), V.Nonempty → W.Nonempty →
      |((randomEdges (unifW n) h0 h1 (t + s)).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) -
        ((randomEdges (unifW n) h0 h1 (t + s)).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ W))| ≤
      6 * (q : ℝ) ^ 2 * n * swapRate n q ^ (t + s) +
        16 * q * (n * √n) * (κ + 1) * PairSize.sizeRate (oneSiteProb q) n κ ^ t := by
    intro g hg V W hV hW
    have e : ∀ A : Finset (Fin n),
        ((randomEdges (unifW n) h0 h1 (t + s)).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ A)) =
          (pairOp (unifW n) q)^[t + s] g A := fun A => mean_orient_suppEx h0 h1 (t + s) Q₂ g A
    rw [e V, e W]
    exact abs_pairOp_iterate_sub_le hq hn hκ hg hs hs' hV hW
  refine (RandomSchedule.advantage_opposite_le_osc_add hq hn2 _ hQ hd x).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_untouchedInd_le hn2 h0 h1 (t + s)) (by norm_num))

/-! ## The rates

In the lemmas on real numbers, `N` is the number of sites, `r = √N`, `y = 8/√N` and `u = oneSiteProb q`. -/

/-- `T` gates with a rate at most `1 - a/n`. -/
theorem rate_pow_le {ρ a B : ℝ} (hn : 0 < n) (hρ : 0 ≤ ρ) {T : ℕ} (h : ρ ≤ 1 - a / n) (hB : n * B ≤ a * T) :
    ρ ^ T ≤ Real.exp (-B) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ρ ≤ Real.exp (-(a / n)) := h.trans (Real.one_sub_le_exp_neg _)
  refine (pow_le_pow_left₀ hρ h1 T).trans ?_
  have h2 : B ≤ a * T / n := (le_div_iff₀ hn').2 (by linarith only [hB])
  have h3 : (T : ℝ) * -(a / n) = -(a * T / n) := by ring
  rw [← Real.exp_nat_mul, h3]
  exact Real.exp_le_exp.2 (neg_le_neg h2)

private theorem swap_arith {N r y u : ℝ} (hr : 100 ≤ r) (hN : r * r = N) (hy0 : 0 ≤ y) (hy : y * r = 8) (hu0 : 0 < u) :
    0 ≤ 1 - 2 * (1 - u) * (N - 2) / (N * (N - 1)) ∧
      1 - 2 * (1 - u) * (N - 2) / (N * (N - 1)) ≤ 1 - (2 * (1 - u) - y) / N := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hNr : r ≤ N - 1 := by linarith only [hN, hr, mul_nonneg (sub_nonneg.2 hr) hr0]
  have hN0 : 0 < N := by linarith only [hNr, hr]
  have hN1 : 0 < N - 1 := by linarith only [hNr, hr]
  have h1 : y * r ≤ y * (N - 1) := mul_le_mul_of_nonneg_left hNr hy0
  constructor
  · rw [sub_nonneg, div_le_one (mul_pos hN0 hN1)]
    exact mul_le_mul (by linarith only [hNr, hr, hu0]) (by linarith only) (by linarith only [hNr, hr]) hN0.le
  · have h2 : (2 * (1 - u) - y) * (N - 1) ≤ 2 * (1 - u) * (N - 2) := by linarith only [h1, hy, hu0]
    have h3 : (2 * (1 - u) - y) / N ≤ 2 * (1 - u) * (N - 2) / (N * (N - 1)) := by
      rw [div_le_div_iff₀ hN0 (mul_pos hN0 hN1)]
      linarith only [mul_le_mul_of_nonneg_right h2 hN0.le]
    linarith only [h3]

private theorem size_arith {N r y u κ A : ℝ} (hr : 100 ≤ r) (hN : r * r = N) (hy0 : 0 ≤ y) (hy : y * r = 8)
    (hu0 : 0 < u) (hu : u ≤ 2 / 5) (hκ : 2 ≤ κ) (hκr : κ ≤ r) (hκA : 1 / κ ≤ 1 / A + y / 8) :
    0 ≤ 1 - 2 * (1 - u) / N + 2 * (1 - u) / (N * κ) + 4 * u * κ / (N * (N - 1)) ∧
      1 - 2 * (1 - u) / N + 2 * (1 - u) / (N * κ) + 4 * u * κ / (N * (N - 1)) ≤
        1 - (2 * (1 - u) - y - 2 * (1 - u) / A) / N := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hNr : r ≤ N - 1 := by linarith only [hN, hr, mul_nonneg (sub_nonneg.2 hr) hr0]
  have hN0 : 0 < N := by linarith only [hNr, hr]
  have hN1 : 0 < N - 1 := by linarith only [hNr, hr]
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hG0 : 0 ≤ 2 * (1 - u) := by linarith only [hu]
  constructor
  · have t1 : 2 * (1 - u) / N ≤ 1 := (div_le_one hN0).2 (by linarith only [hNr, hr, hu0])
    have t2 : 0 ≤ 2 * (1 - u) / (N * κ) := div_nonneg hG0 (mul_pos hN0 hκ0).le
    have t3 : 0 ≤ 4 * u * κ / (N * (N - 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0.le) hκ0.le) (mul_pos hN0 hN1).le
    linarith only [t1, t2, t3]
  · have hy1 : y * 100 ≤ y * r := mul_le_mul_of_nonneg_left hr hy0
    have hyN : y * N = 8 * r := by
      rw [← hN]
      linear_combination r * hy
    have huκ : u * κ ≤ 2 / 5 * κ := mul_le_mul_of_nonneg_right hu hκ0.le
    have h1 : 4 * u * κ / (N - 1) ≤ y / 4 := by
      rw [div_le_iff₀ hN1]
      linarith only [hy1, hy, hyN, huκ, hκr, hr]
    have h2 : 2 * (1 - u) * (1 / κ) ≤ 2 * (1 - u) * (1 / A + y / 8) := mul_le_mul_of_nonneg_left hκA hG0
    have e0 : 2 * (1 - u) * (1 / A + y / 8) = 2 * (1 - u) * (1 / A) + y / 4 - u * y / 4 := by ring
    rw [e0] at h2
    have h3 : 0 ≤ u * y := mul_nonneg hu0.le hy0
    have e1 : 4 * u * κ / (N * (N - 1)) = 4 * u * κ / (N - 1) / N := by
      rw [mul_comm N (N - 1)]
      exact (div_div _ _ _).symm
    have e2 : 2 * (1 - u) / (N * κ) = 2 * (1 - u) * (1 / κ) / N := by
      rw [mul_comm N κ, mul_one_div]
      exact (div_div _ _ _).symm
    have e3 : 2 * (1 - u) / A = 2 * (1 - u) * (1 / A) := (mul_one_div _ _).symm
    have h4 : 2 * (1 - u) - y - 2 * (1 - u) / A ≤ 2 * (1 - u) - 2 * (1 - u) * (1 / κ) - 4 * u * κ / (N - 1) := by
      rw [e3]
      linarith only [h1, h2, h3, hy0]
    have h5 := div_le_div_of_nonneg_right h4 hN0.le
    have e4 : (2 * (1 - u) - 2 * (1 - u) * (1 / κ) - 4 * u * κ / (N - 1)) / N =
        2 * (1 - u) / N - 2 * (1 - u) * (1 / κ) / N - 4 * u * κ / (N - 1) / N := by rw [sub_div, sub_div]
    rw [e4] at h5
    rw [e1, e2]
    linarith only [h5]

/-- The exponent of the last phase: the `s` gates of the first phase and the term `G/A` in the rate cost at most `3`. -/
private theorem exponent_arith {N A L g G s t : ℝ} (hN : 10000 ≤ N) (hA : 2 ≤ A) (hL : L ≤ A) (hg0 : 0 ≤ g)
    (hg2 : g ≤ 2) (hG : G ≤ 11 / 10 * g) (hs0 : 0 ≤ s) (hs : 8 * s ≤ N + 8) (ht : 0 ≤ t)
    (hT : N * (A + L) ≤ g * (t + s)) : N * (A + L - 3) ≤ (g - G / A) * t := by
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hA0 : 0 < A := by linarith only [hA]
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / A := ⟨_, rfl⟩
  have hzA : z * A = 1 := by
    rw [hz]
    exact one_div_mul_cancel hA0.ne'
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact (one_div_pos.2 hA0).le
  have hz1 : 11 / 10 * z ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hA hz0, hzA]
  have e : G / A = G * z := by rw [hz, mul_one_div]
  have p1 := mul_nonneg (mul_nonneg ht hz0) (sub_nonneg.2 hG)
  have p2 := mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hT)
  have p3 := mul_nonneg (mul_nonneg hz0 hN0) (sub_nonneg.2 hL)
  have p4 := mul_nonneg hs0 (sub_nonneg.2 hg2)
  have p5 := mul_nonneg (mul_nonneg hs0 hz0) hg0
  have e1 : N * (z * A) = N := by rw [hzA, mul_one]
  rw [e]
  linarith only [p1, p2, p3, p4, p5, e1, hs, hN]

/-! ## The sum of the error terms -/

private theorem exp_three_le : Real.exp 3 ≤ 21 := by
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  rw [h1]
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le h2 3).trans (by norm_num)

private theorem same_arith {q N r A E : ℝ} (hq : 2 ≤ q) (hN : 0 ≤ N) (hr : 100 ≤ r) (hA : 2 ≤ A) (hE : 0 ≤ E) :
    9 / 2 * (N * r) * E + N * E ≤ E * A * (700 * q * (N * r)) := by
  have hNE : 0 ≤ N * E := mul_nonneg hN hE
  have hM : 0 ≤ r * (N * E) := mul_nonneg (by linarith only [hr]) hNE
  have a1 : 0 ≤ (r - 1) * (N * E) := mul_nonneg (by linarith only [hr]) hNE
  have a2 : 2 * 2 ≤ q * A := mul_le_mul hq hA (by norm_num) (by linarith only [hq])
  have a3 : 0 ≤ (q * A - 2 * 2) * (r * (N * E)) := mul_nonneg (sub_nonneg.2 a2) hM
  linarith only [a1, a3, hM]

private theorem opposite_arith {q N r A κ E : ℝ} (hq : 2 ≤ q) (hN : 0 ≤ N) (hr : 50 * q ≤ r) (hA : 2 ≤ A)
    (hκ : κ ≤ A) (hE : 0 ≤ E) :
    6 * q ^ 2 * N * E + 16 * q * (N * r) * (κ + 1) * (21 * E) + 3 * (N * E) ≤ E * A * (700 * q * (N * r)) := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  have hr0 : 0 ≤ r := by linarith only [hr, hq]
  have hNE : 0 ≤ N * E := mul_nonneg hN hE
  have hM : 0 ≤ r * (N * E) := mul_nonneg hr0 hNE
  have hqM : 0 ≤ q * (r * (N * E)) := mul_nonneg hq0 hM
  have a1 : 0 ≤ q * (N * E) * (r - 6 * q) := mul_nonneg (mul_nonneg hq0 hNE) (by linarith only [hr, hq])
  have a2 : 0 ≤ q * (r * (N * E)) * (3 / 2 * A - (κ + 1)) := mul_nonneg hqM (by linarith only [hA, hκ])
  have a3 : 0 ≤ (r - 3) * (N * E) := mul_nonneg (by linarith only [hr, hq]) hNE
  have a4 : 0 ≤ (A - 2) * (q * (r * (N * E))) := mul_nonneg (sub_nonneg.2 hA) hqM
  have a5 : 0 ≤ (q - 2) * (r * (N * E)) := mul_nonneg (sub_nonneg.2 hq) hM
  linarith only [a1, a2, a3, a4, a5, hqM]

/-! ## The number of gates -/

theorem exp_neg_pairsLog (hn : 0 < n) (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-pairsLog n q ε) * (700 * q * (n * √n)) = ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hK : 0 < (n : ℝ) * √(n : ℝ) := mul_pos hn' hr
  have hε' : 0 < 1 / ε := one_div_pos.2 hε
  have h7 : (0 : ℝ) < 700 * q := mul_pos (by norm_num) hq'
  have e1 : Real.log ((n : ℝ) * √(n : ℝ) * (1 / ε) * (700 * q)) =
      Real.log ((n : ℝ) * √(n : ℝ) * (1 / ε)) + Real.log (700 * q) :=
    Real.log_mul (mul_pos hK hε').ne' h7.ne'
  have e2 : Real.log ((n : ℝ) * √(n : ℝ) * (1 / ε)) = Real.log ((n : ℝ) * √(n : ℝ)) + Real.log (1 / ε) :=
    Real.log_mul hK.ne' hε'.ne'
  have e3 : Real.log ((n : ℝ) * √(n : ℝ)) = Real.log n + Real.log n / 2 := by
    rw [Real.log_mul hn'.ne' hr.ne', Real.log_sqrt hn'.le]
  have e4 : pairsLog n q ε = Real.log ((n : ℝ) * √(n : ℝ) * (1 / ε) * (700 * q)) := by
    rw [e1, e2, e3]
    unfold pairsLog
    ring
  have h1 : Real.exp (pairsLog n q ε) = (n : ℝ) * √(n : ℝ) * (1 / ε) * (700 * q) := by
    rw [e4]
    exact Real.exp_log (mul_pos (mul_pos hK hε') h7)
  have h2 : Real.exp (-pairsLog n q ε) * Real.exp (pairsLog n q ε) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 1 / ε * ε = 1 := one_div_mul_cancel hε.ne'
  rw [h1] at h2
  linear_combination ε * h2 - Real.exp (-pairsLog n q ε) * ((n : ℝ) * √(n : ℝ) * (700 * q)) * h3

theorem two_le_pairsLog (hn : 10000 ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 2 ≤ pairsLog n q ε := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : Real.log ((2 : ℝ) ^ 13) ≤ Real.log n := Real.log_le_log (by norm_num) (le_trans (by norm_num) hn')
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε hε1)
  have h3 : 0 ≤ Real.log (700 * q) := Real.log_nonneg (by linarith only [hq'])
  have l2 := Real.log_two_gt_d9
  norm_num at l2
  unfold pairsLog
  linarith only [h1, h2, h3, l2]

/-- `G = 2 (q² - 1)/(q² + 1)` in terms of `oneSiteProb q`. -/
theorem two_mul_one_sub_oneSiteProb (q : ℕ) :
    2 * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = 2 * (1 - oneSiteProb q) := by
  have hQ : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h : oneSiteProb q * ((q : ℝ) ^ 2 + 1) = 2 := by
    unfold oneSiteProb
    exact div_mul_cancel₀ _ hQ
  rw [div_eq_iff hQ]
  linear_combination 2 * h

/-- **Uniformly random pairs of sites, strong additive error.** -/
theorem twoDesignPairsSharp : TwoDesignPairsSharp := by
  intro n q _ ε T h0 h1 hq hnq hε hε1 hT
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : 10000 ≤ n := by
    have h : (50 * 2) ^ 2 ≤ (50 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_trans (by norm_num) (h.trans hnq)
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hrq : 50 * (q : ℝ) ≤ √(n : ℝ) :=
    (Real.le_sqrt' (by linarith only [hq'])).2 (by exact_mod_cast hnq)
  have hr : 100 ≤ √(n : ℝ) := by linarith only [hrq, hq']
  have hr0 : 0 < √(n : ℝ) := by linarith only [hr]
  have hrr : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hu0 := oneSiteProb_pos q
  have hu := oneSiteProb_le hq
  -- the logarithm
  obtain ⟨A, hA⟩ : ∃ A, A = pairsLog n q ε := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by
    rw [hA]
    exact two_le_pairsLog hn (by omega) hε hε1
  have hA0 : 0 < A := by linarith only [hA2]
  have hL0 : 0 ≤ Real.log A := Real.log_nonneg (by linarith only [hA2])
  have hLA : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos hA0]
  -- the rate
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 8 / √(n : ℝ) := ⟨_, rfl⟩
  have hyr : y * √(n : ℝ) = 8 := by
    rw [hy]
    exact div_mul_cancel₀ _ hr0.ne'
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact (div_pos (by norm_num) hr0).le
  have hy1 : y * 100 ≤ 8 := (mul_le_mul_of_nonneg_left hr hy0).trans_eq hyr
  have hg0 : 0 < 2 * (1 - oneSiteProb q) - y := by linarith only [hu, hy1]
  have hg2 : 2 * (1 - oneSiteProb q) - y ≤ 2 := by linarith only [hu0, hy0]
  rw [← hA, two_mul_one_sub_oneSiteProb, ← hy, div_le_iff₀ hg0] at hT
  -- the unit of error
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(A + Real.log A)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hEε : E * A * (700 * q * (n * √(n : ℝ))) = ε := by
    have h2 : E * A = Real.exp (-A) := by
      rw [hE, neg_add, Real.exp_add, Real.exp_neg (Real.log A), Real.exp_log hA0, mul_assoc,
        inv_mul_cancel₀ hA0.ne', mul_one]
    rw [h2, hA]
    exact exp_neg_pairsLog (by omega) (by omega) hε
  have hrate : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 - (2 * (1 - oneSiteProb q) - y) / n → ρ ^ T ≤ E := by
    intro ρ h h'
    rw [hE]
    exact rate_pow_le (by omega) h h' (by linarith only [hT])
  have h2n : (1 - 2 / (n : ℝ)) ^ T ≤ E := by
    refine hrate _ (sub_nonneg.2 ((div_le_one hn0).2 (by linarith only [hn']))) ?_
    linarith only [div_le_div_of_nonneg_right hg2 hn0.le]
  have h2n' : (n : ℝ) * (1 - 2 / (n : ℝ)) ^ T ≤ n * E := mul_le_mul_of_nonneg_left h2n hn0.le
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (randomEdges (unifW n) h0 h1 T) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · -- the same direction
    have e : pairSameRate n q = 1 - (2 * (1 - oneSiteProb q) - y) / n := by
      unfold pairSameRate
      rw [hy, sub_div, div_div, mul_comm (√(n : ℝ)) (n : ℝ)]
      ring
    have h2 : 0 ≤ pairSameRate n q := by
      rw [e]
      exact sub_nonneg.2 ((div_le_one hn0).2 (by linarith only [hg2, hn']))
    have h3 := mul_le_mul_of_nonneg_left (hrate _ h2 e.le)
      (mul_nonneg (by norm_num) (mul_pos hn0 hr0).le : (0 : ℝ) ≤ 9 / 2 * (n * √(n : ℝ)))
    have h4 := mean_untouchedInd_le (by omega) h0 h1 T
    have h5 := same_arith hq' hn0.le hr hA2 hE0.le
    rw [hEε] at h5
    refine (pairSameDirection hq hn h0 h1 T hQ x).trans ?_
    linarith only [h2n', h3, h4, h5]
  · -- opposite directions
    obtain ⟨s, hs⟩ : ∃ s, s = (n + 7) / 8 := ⟨_, rfl⟩
    have hs1 : n ≤ 8 * s := by omega
    have hs2 : 8 * s ≤ n + 8 := by omega
    have hnT : n ≤ T := by
      have a1 := mul_le_mul_of_nonneg_left (show 2 ≤ A + Real.log A by linarith only [hA2, hL0]) hn0.le
      have a2 := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg (α := ℝ) T)
      have a3 : (n : ℝ) ≤ T := by linarith only [a1, a2, hT]
      exact_mod_cast a3
    obtain ⟨t, rfl⟩ : ∃ t, T = t + s := ⟨T - s, by omega⟩
    push_cast at hT
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = min A √(n : ℝ) := ⟨_, rfl⟩
    have hκ2 : 2 ≤ κ := by
      rw [hκ]
      exact le_min hA2 (by linarith only [hr])
    have hκA : κ ≤ A := by
      rw [hκ]
      exact min_le_left _ _
    have hκr : κ ≤ √(n : ℝ) := by
      rw [hκ]
      exact min_le_right _ _
    have hκi : 1 / κ ≤ 1 / A + y / 8 := by
      have e : y / 8 = 1 / √(n : ℝ) := by
        rw [hy]
        ring
      have b1 : 0 ≤ 1 / A := (one_div_pos.2 hA0).le
      have b2 : 0 ≤ 1 / √(n : ℝ) := (one_div_pos.2 hr0).le
      rw [e, hκ]
      rcases le_total A √(n : ℝ) with h | h
      · rw [min_eq_left h]
        linarith only [b2]
      · rw [min_eq_right h]
        linarith only [b1]
    -- moving one site
    have hswap : swapRate n q ^ (t + s) ≤ E := by
      have h := swap_arith hr hrr hy0 hyr hu0
      exact hrate _ h.1 h.2
    -- the size
    have hsize : PairSize.sizeRate (oneSiteProb q) n κ ^ t ≤ 21 * E := by
      have h := size_arith hr hrr hy0 hyr hu0 hu hκ2 hκr hκi
      have hs2' : 8 * (s : ℝ) ≤ n + 8 := by exact_mod_cast hs2
      have h2 : (n : ℝ) * (A + Real.log A - 3) ≤
          (2 * (1 - oneSiteProb q) - y - 2 * (1 - oneSiteProb q) / A) * t :=
        exponent_arith hn' hA2 hLA hg0.le hg2 (by linarith only [hu, hy1]) (Nat.cast_nonneg s) hs2'
          (Nat.cast_nonneg t) (by linarith only [hT])
      refine (rate_pow_le (ρ := PairSize.sizeRate (oneSiteProb q) n κ) (by omega) h.1 h.2 h2).trans ?_
      have e : -(A + Real.log A - 3) = -(A + Real.log A) + 3 := by ring
      rw [e, Real.exp_add, ← hE]
      linarith only [mul_le_mul_of_nonneg_left exp_three_le hE0.le]
    have hκ0 : 0 ≤ κ + 1 := by linarith only [hκ2]
    have t1 := mul_le_mul_of_nonneg_left hswap (by positivity : 0 ≤ 6 * (q : ℝ) ^ 2 * n)
    have t2 := mul_le_mul_of_nonneg_left hsize
      (mul_nonneg (by positivity) hκ0 : 0 ≤ 16 * (q : ℝ) * (n * √(n : ℝ)) * (κ + 1))
    have t3 := opposite_arith hq' hn0.le hrq hA2 hκA hE0.le
    rw [hEε] at t3
    refine (pairOppositeDirection hq (by omega) h0 h1 hκ2 hs1 hs2 hQ x).trans ?_
    linarith only [t1, t2, t3, h2n']

end StrongDesign

end
