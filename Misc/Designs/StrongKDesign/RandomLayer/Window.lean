import Misc.Designs.Architectures.AllToAll.CutUniform
import Misc.Designs.StrongKDesign.AllToAllStatement
import Misc.Designs.Sharpenings.BlockFreeCross

/-!
# Windows of i.i.d. uniform random pairs are `g`-sweeps

Notes: `Notes/plans/RANDOM_LAYER_SCOUT.md` §3 and §5 (T3). A window is a schedule `B : Fin τ → Edge n` of `τ`
i.i.d. ordered pairs drawn with the uniform weight `w ≡ 1/(n(n−1))`; probabilities are finite sums
`∑ B, schedWeight w B * 1[event]`. With `a = ⌈log(128 n)⌉₊`, `τ = n a` and `g = 16 a`, a window fails to be a
`g`-sweep with probability at most `1/16`. All bounds are explicit union bounds; no binomial coefficients enter the
connectivity estimate.

## Main definitions

* `a2aA n = ⌈log(128 n)⌉₊`, `a2aTau n = n * a2aA n`, `a2aG n = 16 * a2aA n` (defined in
  `Misc/Designs/StrongKDesign/AllToAllStatement.lean`).

## Main results

* `prob_not_isWindow_le`: `P(¬ IsWindow) ≤ 4 n e^{−τ/n}` when `n e^{−τ/n} ≤ 1`.
* `prob_degree_gt_le`: `P(∃ i, d ≤ #{j ≠ i | Touches (B i) (B j)}) ≤ τ (4τ/n)^d / d!`.
* `prob_not_gSweep_le`: `P(¬ IsGSweep (a2aG n) (List.ofFn B)) ≤ 1/16` for `B : Fin (a2aTau n) → Edge n`.

Helpers valid for any probability vector `w`: `sum_schedWeight_mul_prod` (the weight of a product event
factorizes over coordinates), `prob_not_isWindow_le_sum` (union bound over cuts), `prob_degree_ge_le_of`
(the degree bound from a bound `c` on the weight of the edges touching a fixed edge), and
`isGSweep_ofFn_of_degree` (a window all of whose gates touch at most `g` other gates is a `g`-sweep).
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Product events -/

/-- The weight of a product event factorizes over the coordinates. -/
theorem sum_schedWeight_mul_prod (w : Edge n → ℝ) {τ : ℕ} (f : Fin τ → Edge n → ℝ) :
    ∑ B : Fin τ → Edge n, schedWeight w B * ∏ t, f t (B t) = ∏ t, ∑ e, w e * f t e := by
  unfold schedWeight
  rw [Fintype.prod_sum (fun t e => w e * f t e)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The uniform weight on ordered pairs is a probability vector. -/
theorem sum_unif_edge (hn : 2 ≤ n) : ∑ _e : Edge n, 1 / ((n : ℝ) * (n - 1)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
  have h1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * (n - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have h2 : (0 : ℝ) < (n : ℝ) * (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [h1, mul_one_div_cancel h2.ne']

/-! ## Connectivity -/

/-- Union bound over cuts: a schedule that is not a window leaves some non-absorbed set uncrossed. -/
theorem prob_not_isWindow_le_sum (hn : 1 ≤ n) (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    (τ : ℕ) :
    ∑ B : Fin τ → Edge n, schedWeight w B * (open Classical in if IsWindow (List.ofFn B) then 0 else 1) ≤
      ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A), (1 - cutW w A) ^ τ := by
  classical
  have hind : ∀ B : Fin τ → Edge n, (if IsWindow (List.ofFn B) then (0 : ℝ) else 1) ≤
      ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A),
        ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1) := by
    intro B
    have hnn : 0 ≤ ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A),
        ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1) :=
      Finset.sum_nonneg fun A _ => Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num
    split_ifs with hW
    · exact hnn
    · have : ¬ ∀ A : Finset (Fin n), ¬ Absorbed A → ∃ e ∈ List.ofFn B, IsConflict A e :=
        fun h => hW (isWindow_of_conflicts hn h)
      push Not at this
      obtain ⟨A, hA, hno⟩ := this
      have hone : ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun t _ => ?_
        simp [hno _ (List.mem_ofFn.2 ⟨t, rfl⟩)]
      have hAm : A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ A, hA⟩
      refine (le_of_eq hone.symm).trans ?_
      exact Finset.single_le_sum (f := fun A => ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1))
        (fun A _ => Finset.prod_nonneg fun t _ => by split_ifs <;> norm_num) hAm
  calc ∑ B : Fin τ → Edge n, schedWeight w B * (if IsWindow (List.ofFn B) then 0 else 1)
      ≤ ∑ B : Fin τ → Edge n, schedWeight w B * ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A),
          ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hind B) (schedWeight_nonneg w hw0 B)
    _ = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A),
          ∑ B : Fin τ → Edge n, schedWeight w B * ∏ t, (if IsConflict A (B t) then (0 : ℝ) else 1) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A), (1 - cutW w A) ^ τ := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [sum_schedWeight_mul_prod w (fun _ e => if IsConflict A e then (0 : ℝ) else 1),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        have hs := Finset.sum_filter_add_sum_filter_not univ (fun e => IsConflict A e) w
        rw [hw1] at hs
        have h' : ∑ e, w e * (if IsConflict A e then (0 : ℝ) else 1) =
            ∑ e ∈ univ.filter (fun e => ¬ IsConflict A e), w e := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
        rw [h', cutW]
        linarith

/-- `(1 − c)^τ ≤ e^{−τ m/n}` for a cut of size `s`, `m = min(s, n − s)`. -/
theorem one_sub_cutW_pow_le (hn : 2 ≤ n) (τ : ℕ) (A : Finset (Fin n)) :
    (1 - cutW (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) A) ^ τ ≤
      Real.exp (-(τ : ℝ) / n) ^ A.card + Real.exp (-(τ : ℝ) / n) ^ (n - A.card) := by
  set x := Real.exp (-(τ : ℝ) / n) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 1 := by
    rw [hx, Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ n := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by simp) this
  have hs : A.card ≤ n := by simpa using Finset.card_le_univ A
  set s := A.card with hsdef
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set c := cutW (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) A with hc
  have hcv : c = 2 * (s * ((n : ℝ) - s)) / ((n : ℝ) * (n - 1)) := cutW_uniform A
  have hsr : (s : ℝ) ≤ n := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := by positivity
  -- `c ≤ 1`
  have hc1 : c ≤ 1 := by
    rw [hcv, div_le_one (by positivity)]
    have h1 : (s : ℝ) ≤ s * s := by
      have := Nat.le_mul_self s; exact_mod_cast this
    have h2 : (n : ℝ) - s ≤ ((n : ℝ) - s) * ((n : ℝ) - s) := by
      have := Nat.le_mul_self (n - s)
      have e : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by rw [Nat.cast_sub hs]
      rw [← e]; exact_mod_cast this
    nlinarith
  -- `m/n ≤ c` with `m = min(s, n − s)`
  have hmin : ((min s (n - s) : ℕ) : ℝ) / n ≤ c := by
    rw [hcv, div_le_div_iff₀ hn0 (by positivity)]
    rcases le_total s (n - s) with h | h
    · rw [min_eq_left h]
      have h' : (s : ℝ) ≤ (n : ℝ) - s := by
        have : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by rw [Nat.cast_sub hs]
        rw [← this]; exact_mod_cast h
      have := mul_nonneg (mul_nonneg hs0 hn0.le) (show 0 ≤ 2 * ((n : ℝ) - s) - (n - 1) by linarith)
      nlinarith
    · rw [min_eq_right h]
      have e : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by rw [Nat.cast_sub hs]
      have h' : (n : ℝ) - s ≤ s := by rw [← e]; exact_mod_cast h
      rw [e]
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 hsr) hn0.le) (show 0 ≤ 2 * (s : ℝ) - (n - 1) by linarith)
      nlinarith
  calc (1 - c) ^ τ ≤ Real.exp (-c) ^ τ := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.add_one_le_exp (-c)]
    _ = Real.exp (-(τ : ℝ) / n * ((min s (n - s) : ℕ) : ℝ)) ^ 1 *
          Real.exp (-c * τ - (-(τ : ℝ) / n * ((min s (n - s) : ℕ) : ℝ))) := by
        rw [pow_one, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(τ : ℝ) / n * ((min s (n - s) : ℕ) : ℝ)) := by
        rw [pow_one]
        apply mul_le_of_le_one_right (Real.exp_pos _).le
        rw [Real.exp_le_one_iff]
        have hτ : (0 : ℝ) ≤ τ := by positivity
        have : -c * τ - -(τ : ℝ) / n * ((min s (n - s) : ℕ) : ℝ) =
            -(τ * (c - ((min s (n - s) : ℕ) : ℝ) / n)) := by
          field_simp; ring
        rw [this, neg_nonpos]
        exact mul_nonneg hτ (by linarith)
    _ = x ^ (min s (n - s)) := by rw [hx, mul_comm, Real.exp_nat_mul]
    _ ≤ x ^ s + x ^ (n - s) := by
        rcases le_total s (n - s) with h | h
        · rw [min_eq_left h]; linarith [pow_nonneg hx0 (n - s)]
        · rw [min_eq_right h]; linarith [pow_nonneg hx0 s]

/-- `∑_{A non-absorbed} (x^{|A|} + x^{n−|A|}) ≤ 2((1 + x)^n − 1)` for `x ≥ 0` (binomial theorem). -/
theorem sum_nonAbsorbed_pow_le (x : ℝ) (hx0 : 0 ≤ x) :
    ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A), (x ^ A.card + x ^ (n - A.card)) ≤
      2 * ((1 + x) ^ n - 1) := by
  classical
  have h1 : ∑ A : Finset (Fin n), x ^ A.card = (1 + x) ^ n := by
    have := Fin.sum_pow_mul_eq_add_pow (n := n) x 1
    simpa [add_comm] using this
  have h2 : ∑ A : Finset (Fin n), x ^ (n - A.card) = (1 + x) ^ n := by
    have := Fin.sum_pow_mul_eq_add_pow (n := n) 1 x
    simpa using this
  have hsub1 : univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A) ⊆ univ.erase ∅ := by
    intro A hA
    simp only [Finset.mem_filter, Absorbed, not_or] at hA
    simp [hA.2.1]
  have hsub2 : univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A) ⊆ univ.erase univ := by
    intro A hA
    simp only [Finset.mem_filter, Absorbed, not_or] at hA
    simp [hA.2.2]
  rw [Finset.sum_add_distrib]
  have e1 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A), x ^ A.card ≤ (1 + x) ^ n - 1 := by
    calc _ ≤ ∑ A ∈ univ.erase (∅ : Finset (Fin n)), x ^ A.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun A _ _ => pow_nonneg hx0 _
      _ = (1 + x) ^ n - 1 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h1]; simp
  have e2 : ∑ A ∈ univ.filter (fun A : Finset (Fin n) => ¬ Absorbed A), x ^ (n - A.card) ≤
      (1 + x) ^ n - 1 := by
    calc _ ≤ ∑ A ∈ univ.erase (univ : Finset (Fin n)), x ^ (n - A.card) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun A _ _ => pow_nonneg hx0 _
      _ = (1 + x) ^ n - 1 := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), h2]; simp
  linarith

/-- A window of `τ` uniform random pairs is disconnected with probability at most `4 n e^{−τ/n}`, provided
`n e^{−τ/n} ≤ 1`. -/
theorem prob_not_isWindow_le (hn : 2 ≤ n) {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1)))
    (τ : ℕ) (hx : (n : ℝ) * Real.exp (-(τ : ℝ) / n) ≤ 1) :
    ∑ B : Fin τ → Edge n, schedWeight w B * (open Classical in if IsWindow (List.ofFn B) then 0 else 1) ≤
      4 * n * Real.exp (-(τ : ℝ) / n) := by
  subst hw
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : ∀ e : Edge n, 0 ≤ (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e := fun _ => by
    show 0 ≤ 1 / ((n : ℝ) * (n - 1))
    have : (0 : ℝ) < (n : ℝ) * (n - 1) := by nlinarith
    positivity
  set x := Real.exp (-(τ : ℝ) / n) with hxdef
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  refine (prob_not_isWindow_le_sum (by omega) _ hw0 (sum_unif_edge hn) τ).trans ?_
  refine (Finset.sum_le_sum fun A _ => one_sub_cutW_pow_le hn τ A).trans ?_
  refine (sum_nonAbsorbed_pow_le x hx0).trans ?_
  have hnx0 : 0 ≤ (n : ℝ) * x := by positivity
  have hp : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
  have he : Real.exp ((n : ℝ) * x) - 1 ≤ 2 * ((n : ℝ) * x) := by
    have h := Real.abs_exp_sub_one_le (x := (n : ℝ) * x) (by rw [abs_of_nonneg hnx0]; exact hx)
    rw [abs_of_nonneg hnx0] at h
    exact (le_abs_self _).trans h
  nlinarith

/-! ## Degrees -/

/-- At most `n − 1` ordered pairs have a given first site. -/
theorem card_edge_fst_le (u : Fin n) : (univ.filter fun f : Edge n => u = f.1.1).card ≤ n - 1 := by
  classical
  have h : (univ.filter fun f : Edge n => u = f.1.1).card ≤ (univ.erase u).card := by
    refine Finset.card_le_card_of_injOn (fun f => f.1.2) ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and]
      intro h'; exact f.2 (hf ▸ h'.symm ▸ rfl)
    · intro f hf g hg hfg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
      exact Subtype.ext (Prod.ext (hf.symm.trans hg) hfg)
  simpa using h

/-- At most `n − 1` ordered pairs have a given second site. -/
theorem card_edge_snd_le (u : Fin n) : (univ.filter fun f : Edge n => u = f.1.2).card ≤ n - 1 := by
  classical
  have h : (univ.filter fun f : Edge n => u = f.1.2).card ≤ (univ.erase u).card := by
    refine Finset.card_le_card_of_injOn (fun f => f.1.1) ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and]
      intro h'; exact f.2 (h'.trans hf)
    · intro f hf g hg hfg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
      exact Subtype.ext (Prod.ext hfg (hf.symm.trans hg))
  simpa using h

/-- At most `4(n − 1)` ordered pairs share a site with a given pair. -/
theorem card_touches_le (e : Edge n) : (univ.filter fun f : Edge n => Touches e f).card ≤ 4 * (n - 1) := by
  classical
  have hu : (univ.filter fun f : Edge n => Touches e f) =
      ((univ.filter fun f : Edge n => e.1.1 = f.1.1) ∪ (univ.filter fun f : Edge n => e.1.1 = f.1.2)) ∪
      ((univ.filter fun f : Edge n => e.1.2 = f.1.1) ∪ (univ.filter fun f : Edge n => e.1.2 = f.1.2)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    unfold Touches; tauto
  rw [hu]
  refine (Finset.card_union_le _ _).trans ?_
  have := (Finset.card_union_le (univ.filter fun f : Edge n => e.1.1 = f.1.1)
    (univ.filter fun f : Edge n => e.1.1 = f.1.2))
  have := (Finset.card_union_le (univ.filter fun f : Edge n => e.1.2 = f.1.1)
    (univ.filter fun f : Edge n => e.1.2 = f.1.2))
  have := card_edge_fst_le e.1.1
  have := card_edge_snd_le e.1.1
  have := card_edge_fst_le e.1.2
  have := card_edge_snd_le e.1.2
  omega

/-- Under the uniform weight, the pairs touching a given pair have weight at most `4/n`. -/
theorem sum_unif_touches_le (hn : 2 ≤ n) (e : Edge n) :
    ∑ f : Edge n, 1 / ((n : ℝ) * (n - 1)) * (if Touches e f then 1 else 0) ≤ 4 / n := by
  classical
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [← Finset.mul_sum, Finset.sum_boole]
  have hc : ((univ.filter fun f : Edge n => Touches e f).card : ℝ) ≤ 4 * ((n : ℝ) - 1) := by
    have h := card_touches_le e
    have e1 : ((4 * (n - 1) : ℕ) : ℝ) = 4 * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [← e1]; exact_mod_cast h
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The probability that the gates `B j`, `j ∈ D` all touch `B i` (`i ∉ D`) is at most `c^|D|`, when every edge is
touched with weight at most `c`. -/
theorem prob_touch_all_le (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ}
    (hc : ∀ e, ∑ f, w f * (if Touches e f then 1 else 0) ≤ c) {τ : ℕ} (i : Fin τ) (D : Finset (Fin τ))
    (hiD : i ∉ D) :
    ∑ B : Fin τ → Edge n, schedWeight w B * (if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0) ≤
      c ^ D.card := by
  classical
  let φ : Edge n → Fin τ → Edge n → ℝ := fun e t f =>
    (if t = i then (if f = e then 1 else 0) else 1) * (if t ∈ D then (if Touches e f then 1 else 0) else 1)
  have hφ0 : ∀ e t f, 0 ≤ φ e t f := fun e t f => by
    simp only [φ]; split_ifs <;> norm_num
  have hind : ∀ B : Fin τ → Edge n, (if ∀ j ∈ D, Touches (B i) (B j) then (1 : ℝ) else 0) ≤
      ∑ e, ∏ t, φ e t (B t) := by
    intro B
    split_ifs with h
    · have hone : ∏ t, φ (B i) t (B t) = 1 := by
        refine Finset.prod_eq_one fun t _ => ?_
        simp only [φ]
        by_cases hti : t = i
        · subst hti; simp [hiD]
        · by_cases htD : t ∈ D
          · simp [hti, htD, h t htD]
          · simp [hti, htD]
      rw [← hone]
      exact Finset.single_le_sum (f := fun e => ∏ t, φ e t (B t))
        (fun e _ => Finset.prod_nonneg fun t _ => hφ0 _ _ _) (Finset.mem_univ _)
    · exact Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun t _ => hφ0 _ _ _
  have hfac : ∀ e t, ∑ f, w f * φ e t f ≤ (if t = i then w e else 1) * (if t ∈ D then c else 1) := by
    intro e t
    by_cases hti : t = i
    · subst hti
      simp only [φ, ite_eq_right hiD, mul_one, mul_ite, mul_zero]
      simp
    · by_cases htD : t ∈ D
      · simp only [φ, ite_eq_right hti, ite_eq_left htD, one_mul]
        exact hc e
      · simp only [φ, ite_eq_right hti, ite_eq_right htD, mul_one]
        exact hw1.le
  calc ∑ B : Fin τ → Edge n, schedWeight w B * (if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0)
      ≤ ∑ B : Fin τ → Edge n, schedWeight w B * ∑ e, ∏ t, φ e t (B t) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hind B) (schedWeight_nonneg w hw0 B)
    _ = ∑ e, ∏ t, ∑ f, w f * φ e t f := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => sum_schedWeight_mul_prod w (φ e)
    _ ≤ ∑ e, ∏ t, ((if t = i then w e else 1) * (if t ∈ D then c else 1)) :=
        Finset.sum_le_sum fun e _ => Finset.prod_le_prod₀
          (fun t _ => Finset.sum_nonneg fun f _ => mul_nonneg (hw0 f) (hφ0 e t f)) fun t _ => hfac e t
    _ = ∑ e, w e * c ^ D.card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i (fun _ => w e), Finset.prod_ite_mem univ D]
        simp
    _ = c ^ D.card := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Degree bound for any probability vector `w` under which every pair is touched with weight at most `c`. -/
theorem prob_degree_ge_le_of (w : Edge n → ℝ) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc : ∀ e, ∑ f, w f * (if Touches e f then 1 else 0) ≤ c) (τ d : ℕ) :
    ∑ B : Fin τ → Edge n, schedWeight w B *
        (if ∃ i, d ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0) ≤
      τ * (c * τ) ^ d / d.factorial := by
  classical
  have hind : ∀ B : Fin τ → Edge n,
      (if ∃ i, d ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then (1 : ℝ) else 0) ≤
      ∑ i, ∑ D ∈ (univ.erase i).powersetCard d, (if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0) := by
    intro B
    have hnn : ∀ i, 0 ≤ ∑ D ∈ (univ.erase i).powersetCard d,
        (if ∀ j ∈ D, Touches (B i) (B j) then (1 : ℝ) else 0) :=
      fun i => Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      obtain ⟨D, hDs, hDc⟩ := Finset.exists_subset_card_eq hi
      have hD : D ∈ (univ.erase i).powersetCard d := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun j hj => ?_, hDc⟩
        have := hDs hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this.1]
      have hall : ∀ j ∈ D, Touches (B i) (B j) := fun j hj => by
        have := hDs hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.2
      calc (1 : ℝ) = if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0 := by rw [ite_eq_left hall]
        _ ≤ ∑ D ∈ (univ.erase i).powersetCard d, (if ∀ j ∈ D, Touches (B i) (B j) then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun D => if ∀ j ∈ D, Touches (B i) (B j) then (1 : ℝ) else 0)
              (fun D _ => by split_ifs <;> norm_num) hD
        _ ≤ _ := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun i _ => hnn i
  have hchoose : ((τ - 1).choose d : ℝ) ≤ (τ : ℝ) ^ d / d.factorial := by
    refine (Nat.choose_le_pow_div d (τ - 1)).trans ?_
    gcongr
    exact_mod_cast Nat.sub_le τ 1
  calc ∑ B : Fin τ → Edge n, schedWeight w B *
        (if ∃ i, d ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0)
      ≤ ∑ B : Fin τ → Edge n, schedWeight w B * ∑ i, ∑ D ∈ (univ.erase i).powersetCard d,
          (if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hind B) (schedWeight_nonneg w hw0 B)
    _ = ∑ i, ∑ D ∈ (univ.erase i).powersetCard d, ∑ B : Fin τ → Edge n,
          schedWeight w B * (if ∀ j ∈ D, Touches (B i) (B j) then 1 else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin τ, ∑ D ∈ (univ.erase i).powersetCard d, c ^ d := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun D hD => ?_
        have hDc := (Finset.mem_powersetCard.1 hD)
        have hiD : i ∉ D := fun h => by simpa using hDc.1 h
        rw [← hDc.2]
        exact prob_touch_all_le w hw0 hw1 hc i D hiD
    _ = τ * (((τ - 1).choose d : ℝ) * c ^ d) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ τ * ((τ : ℝ) ^ d / d.factorial * c ^ d) := by gcongr
    _ = τ * (c * τ) ^ d / d.factorial := by rw [mul_pow]; ring

/-- Among `τ` uniform random pairs, some gate touches at least `d` other gates with probability at most
`τ (4τ/n)^d / d!`. -/
theorem prob_degree_gt_le (hn : 2 ≤ n) {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1)))
    (τ d : ℕ) :
    ∑ B : Fin τ → Edge n, schedWeight w B *
        (if ∃ i, d ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0) ≤
      τ * (4 * τ / n : ℝ) ^ d / d.factorial := by
  subst hw
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : ∀ e : Edge n, 0 ≤ (fun _ : Edge n => 1 / ((n : ℝ) * (n - 1))) e := fun _ => by
    show 0 ≤ 1 / ((n : ℝ) * (n - 1))
    have : (0 : ℝ) < (n : ℝ) * (n - 1) := by nlinarith
    positivity
  have h := prob_degree_ge_le_of _ hw0 (sum_unif_edge hn) (c := 4 / n) (by positivity)
    (fun e => sum_unif_touches_le hn e) τ d
  convert h using 3
  ring

/-! ## Sweeps -/

/-- A window of gates each touching at most `g` other gates is a `g`-sweep. -/
theorem isGSweep_ofFn_of_degree {τ g : ℕ} (B : Fin τ → Edge n) (hW : IsWindow (List.ofFn B))
    (hd : ∀ i, (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card ≤ g) :
    IsGSweep g (List.ofFn B) := by
  classical
  refine ⟨hW, fun i => ?_⟩
  have hl : (List.ofFn B).length = τ := List.length_ofFn
  have hget : ∀ j : Fin (List.ofFn B).length, (List.ofFn B).get j = B (Fin.cast hl j) := fun j => by
    simp; rfl
  have key : ∀ (P : Fin (List.ofFn B).length → Prop) [DecidablePred P], (∀ j, P j → j ≠ i) →
      (univ.filter fun j : Fin (List.ofFn B).length => P j ∧ Touches ((List.ofFn B).get i)
        ((List.ofFn B).get j)).card ≤ g := by
    intro P _ hP
    refine le_trans ?_ (hd (Fin.cast hl i))
    refine Finset.card_le_card_of_injOn (Fin.cast hl) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      refine ⟨fun h => hP j hj.1 (Fin.cast_injective hl h), ?_⟩
      rw [← hget, ← hget]; exact hj.2
    · intro j _ k _ hjk
      exact Fin.cast_injective hl hjk
  exact ⟨key (fun j => i < j) fun j h => (ne_of_lt h).symm, key (fun j => j < i) fun j h => ne_of_lt h⟩

/-- `a ≥ log(128 n)`: `128 n e^{−a} ≤ 1`. -/
theorem a2aA_exp_le (hn : 1 ≤ n) : 128 * (n : ℝ) * Real.exp (-(a2aA n : ℝ)) ≤ 1 := by
  have hn0 : (0 : ℝ) < 128 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha : Real.log (128 * n) ≤ (a2aA n : ℝ) := Nat.le_ceil _
  have : 128 * (n : ℝ) ≤ Real.exp (a2aA n : ℝ) := by
    calc 128 * (n : ℝ) = Real.exp (Real.log (128 * n)) := (Real.exp_log hn0).symm
      _ ≤ _ := Real.exp_le_exp.2 ha
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact this

/-- `τ (4τ/n)^{g+1}/(g+1)! ≤ 1/256` for `τ = n a`, `g = 16 a`. -/
theorem a2a_degree_term_le (hn : 1 ≤ n) :
    (a2aTau n : ℝ) * (4 * (a2aTau n : ℝ) / n) ^ (a2aG n + 1) / (a2aG n + 1).factorial ≤ 1 / 256 := by
  set a := a2aA n with ha
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hexp := a2aA_exp_le hn
  rw [← ha] at hexp
  have hτ : (a2aTau n : ℝ) = n * a := by simp [a2aTau, ha]
  have hq : 4 * (a2aTau n : ℝ) / n = 4 * a := by rw [hτ]; field_simp
  have hg : a2aG n + 1 = 16 * a + 1 := by simp [a2aG, ha]
  rw [hq, hg, hτ]
  set d := 16 * a + 1 with hd
  have ha0 : (0 : ℝ) ≤ a := by positivity
  -- `(4a)^d/d! = (8a)^d/d!/2^d ≤ e^{8a}/2^d`
  have h1 : (4 * (a : ℝ)) ^ d / d.factorial ≤ Real.exp (8 * a) / 2 ^ d := by
    have h := Real.pow_div_factorial_le_exp (x := 8 * (a : ℝ)) (by positivity) d
    have e8 : (8 * (a : ℝ)) ^ d = 2 ^ d * (4 * a) ^ d := by rw [← mul_pow]; ring
    rw [e8, mul_div_assoc] at h
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h
  -- `e^{10} ≤ 2^16`
  have he10 : Real.exp 10 ≤ 2 ^ 16 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 10 ≤ 3 ^ 10 := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le; linarith
      _ ≤ 2 ^ 16 := by norm_num
  -- `a ≤ e^a`
  have hae : (a : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp (a : ℝ)]
  have h2d : (2 : ℝ) ^ d = 2 * ((2 : ℝ) ^ 16) ^ a := by
    rw [hd, ← pow_mul, pow_succ]; ring
  have hea : Real.exp (10 * (a : ℝ)) ≤ ((2 : ℝ) ^ 16) ^ a := by
    rw [show (10 : ℝ) * a = (a : ℕ) * (10 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he10 a
  have hfact : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  calc (n : ℝ) * a * (4 * a) ^ d / d.factorial = (n : ℝ) * a * ((4 * a) ^ d / d.factorial) := by ring
    _ ≤ (n : ℝ) * a * (Real.exp (8 * a) / 2 ^ d) := by gcongr
    _ ≤ (n : ℝ) * Real.exp a * (Real.exp (8 * a) / 2 ^ d) := by gcongr
    _ = (n : ℝ) * Real.exp (-(a : ℝ)) * Real.exp (10 * a) / (2 * ((2 : ℝ) ^ 16) ^ a) := by
        have hcomb : Real.exp (-(a : ℝ)) * Real.exp (10 * a) = Real.exp a * Real.exp (8 * a) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [h2d, mul_assoc (n : ℝ) (Real.exp _) (Real.exp _), hcomb]
        ring
    _ ≤ (n : ℝ) * Real.exp (-(a : ℝ)) * ((2 : ℝ) ^ 16) ^ a / (2 * ((2 : ℝ) ^ 16) ^ a) := by gcongr
    _ = (n : ℝ) * Real.exp (-(a : ℝ)) / 2 := by
        have : (0 : ℝ) < ((2 : ℝ) ^ 16) ^ a := by positivity
        field_simp
    _ ≤ 1 / 256 := by nlinarith

/-- A window of `a2aTau n` uniform random pairs is an `a2aG n`-sweep except with probability at most `1/16`. -/
theorem prob_not_gSweep_le (hn : 2 ≤ n) {w : Edge n → ℝ} (hw : w = fun _ => 1 / ((n : ℝ) * (n - 1))) :
    ∑ B : Fin (a2aTau n) → Edge n, schedWeight w B *
      (open Classical in if ¬ IsGSweep (a2aG n) (List.ofFn B) then 1 else 0) ≤ 1 / 16 := by
  classical
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hw0 : ∀ e, 0 ≤ w e := fun e => by
    subst hw
    show 0 ≤ 1 / ((n : ℝ) * (n - 1))
    have : (0 : ℝ) < (n : ℝ) * (n - 1) := by nlinarith
    positivity
  set τ := a2aTau n with hτdef
  set g := a2aG n with hgdef
  have hind : ∀ B : Fin τ → Edge n, (if ¬ IsGSweep g (List.ofFn B) then (1 : ℝ) else 0) ≤
      (if IsWindow (List.ofFn B) then 0 else 1) +
        (if ∃ i, g + 1 ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0) := by
    intro B
    by_cases hW : IsWindow (List.ofFn B)
    · by_cases hd : ∃ i, g + 1 ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card
      · rw [ite_eq_left hW, ite_eq_left hd]; split_ifs <;> norm_num
      · rw [ite_eq_left hW, ite_eq_right hd]
        push Not at hd
        rw [ite_eq_right (not_not.2 (isGSweep_ofFn_of_degree B hW fun i => Nat.lt_succ_iff.1 (hd i)))]
        norm_num
    · rw [ite_eq_right hW]; split_ifs <;> norm_num
  have hτn : (τ : ℝ) / n = a2aA n := by simp [hτdef, a2aTau]; field_simp
  have hexp := a2aA_exp_le (n := n) (by omega)
  have hx : (n : ℝ) * Real.exp (-(τ : ℝ) / n) ≤ 1 / 128 := by
    rw [neg_div, hτn]; linarith
  have hwin := prob_not_isWindow_le hn hw τ (by linarith)
  have hdeg := prob_degree_gt_le hn hw τ (g + 1)
  have hterm := a2a_degree_term_le (n := n) (by omega)
  rw [← hτdef, ← hgdef] at hterm
  calc ∑ B : Fin τ → Edge n, schedWeight w B * (if ¬ IsGSweep g (List.ofFn B) then 1 else 0)
      ≤ ∑ B : Fin τ → Edge n, schedWeight w B * ((if IsWindow (List.ofFn B) then 0 else 1) +
          (if ∃ i, g + 1 ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0)) :=
        Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hind B) (schedWeight_nonneg w hw0 B)
    _ = ∑ B : Fin τ → Edge n, schedWeight w B * (if IsWindow (List.ofFn B) then 0 else 1) +
          ∑ B : Fin τ → Edge n, schedWeight w B *
            (if ∃ i, g + 1 ≤ (univ.filter fun j => j ≠ i ∧ Touches (B i) (B j)).card then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; simp_rw [mul_add]
    _ ≤ 4 * n * Real.exp (-(τ : ℝ) / n) + 1 / 256 := by
        refine add_le_add ?_ (hdeg.trans hterm)
        convert hwin using 3
    _ ≤ 1 / 16 := by linarith

end StrongKDesign
