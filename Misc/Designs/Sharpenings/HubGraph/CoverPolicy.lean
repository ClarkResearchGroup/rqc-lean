import Misc.Designs.Sharpenings.HubGraph.PolicyTools

/-!
# Random edges of a hub graph: the law conditioned to touch every site

The covering probabilities `covW w t U` for an arbitrary law `w` of the edges, and **`coverPolicy : CoverPolicy`**.

The bound for the lists that are not good (`exists_good_massW`) follows `PairsCoverCount.lean`. There the law is uniform; here
every site is hit with probability at least `1/N`, so that `mis N = 1 - 1/N` takes the place of `1 - 2/N`.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-! ## The mean over a random edge -/

/-- The mean over an edge with law `w`. -/
private def wAvg (w : Edge N → ℝ) (F : Edge N → ℝ) : ℝ := ∑ e, w e * F e

private theorem wAvg_mono {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) {F G : Edge N → ℝ} (h : ∀ e, F e ≤ G e) :
    wAvg w F ≤ wAvg w G := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (h0 e)

private theorem wAvg_nonneg {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) {F : Edge N → ℝ} (h : ∀ e, 0 ≤ F e) :
    0 ≤ wAvg w F := sum_nonneg fun e _ => mul_nonneg (h0 e) (h e)

private theorem wAvg_add (w F G : Edge N → ℝ) : wAvg w (fun e => F e + G e) = wAvg w F + wAvg w G := by
  unfold wAvg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => mul_add _ _ _

private theorem wAvg_sub (w F G : Edge N → ℝ) : wAvg w (fun e => F e - G e) = wAvg w F - wAvg w G := by
  unfold wAvg
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun e _ => mul_sub _ _ _

private theorem wAvg_const_mul (w : Edge N → ℝ) (c : ℝ) (F : Edge N → ℝ) :
    wAvg w (fun e => c * F e) = c * wAvg w F := by
  unfold wAvg
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

private theorem wAvg_const {w : Edge N → ℝ} (h1 : ∑ e, w e = 1) (c : ℝ) : wAvg w (fun _ => c) = c := by
  unfold wAvg
  rw [← sum_mul, h1, one_mul]

private theorem wAvg_zero (w : Edge N → ℝ) : wAvg w (fun _ => (0 : ℝ)) = 0 := sum_eq_zero fun _ _ => mul_zero _

private theorem wAvg_comm (w : Edge N → ℝ) (F : Edge N → Edge N → ℝ) :
    wAvg w (fun e => wAvg w fun e' => F e e') = wAvg w fun e' => wAvg w fun e => F e e' := by
  unfold wAvg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by ring

/-- An edge has the end `u` with probability `siteRate w u`. -/
private theorem wAvg_touch (w : Edge N → ℝ) (u : Fin N) : wAvg w (fun e => touchInd u e) = siteRate w u := by
  unfold wAvg siteRate
  refine sum_congr rfl fun e _ => ?_
  by_cases h : Ends u e
  · have h2 : touchInd u e = 1 := ite_eq_left h
    beta_reduce
    rw [h2, ite_eq_left h, mul_one]
  · have h2 : touchInd u e = 0 := ite_eq_right h
    beta_reduce
    rw [h2, ite_eq_right h, mul_zero]

/-- Every edge has two ends. -/
private theorem sum_touchInd (e : Edge N) : ∑ u, touchInd u e = 2 := by
  have h : ∀ u : Fin N, touchInd u e = (if e.1.1 = u then (1 : ℝ) else 0) + if e.1.2 = u then (1 : ℝ) else 0 := by
    intro u
    by_cases h1 : e.1.1 = u
    · have h2 : ¬ e.1.2 = u := fun h2 => e.2 (h1.trans h2.symm)
      have h3 : touchInd u e = 1 := ite_eq_left (Or.inl h1)
      rw [h3, ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : e.1.2 = u
      · have h3 : touchInd u e = 1 := ite_eq_left (Or.inr h2)
        rw [h3, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have h3 : touchInd u e = 0 := ite_eq_right (fun h => h.elim h1 h2)
        rw [h3, ite_eq_right h1, ite_eq_right h2, add_zero]
  have h4 : ∀ a : Fin N, (∑ u : Fin N, if a = u then (1 : ℝ) else 0) = 1 := fun a => by
    rw [sum_ite_eq univ a, ite_eq_left (mem_univ a)]
  rw [sum_congr rfl fun u _ => h u, sum_add_distrib, h4, h4]
  norm_num

private theorem sum_siteRate {w : Edge N → ℝ} (h1 : ∑ e, w e = 1) : ∑ u, siteRate w u = 2 := by
  have h2 : ∑ u, siteRate w u = ∑ u, ∑ e, w e * touchInd u e := sum_congr rfl fun u _ => (wAvg_touch w u).symm
  have h3 : ∑ e, ∑ u, w e * touchInd u e = ∑ e, w e * 2 := by
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum, sum_touchInd]
  rw [h2, sum_comm, h3, ← sum_mul, h1, one_mul]

/-! ## The mean over the lists of random edges -/

private theorem mean_nil {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (f : List (Edge N) → ℝ) :
    (randomEdges w h0 h1 0).mean f = f [] := RandomSchedule.mean_concat_nil f

/-- The first gate of a list of random edges. -/
private theorem mean_cons {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (k : ℕ) (f : List (Edge N) → ℝ) :
    (randomEdges w h0 h1 (k + 1)).mean f = wAvg w fun e => (randomEdges w h0 h1 k).mean fun S => f (e :: S) :=
  RandomSchedule.mean_concat_cons (edgeBlock w h0 h1) (List.replicate k (edgeBlock w h0 h1)) f

/-- Only lists with `k` elements matter. -/
private theorem mean_le_of_length {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (k : ℕ) :
    ∀ f g : List (Edge N) → ℝ, (∀ S, S.length = k → f S ≤ g S) →
      (randomEdges w h0 h1 k).mean f ≤ (randomEdges w h0 h1 k).mean g := by
  induction k with
  | zero =>
    intro f g h
    rw [mean_nil, mean_nil]
    exact h [] rfl
  | succ k ih =>
    intro f g h
    rw [mean_cons, mean_cons]
    exact wAvg_mono h0 fun e => ih (fun S => f (e :: S)) (fun S => g (e :: S)) fun S hS =>
      h (e :: S) (by rw [List.length_cons, hS])

private theorem mean_eq_of_length {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (k : ℕ)
    (f g : List (Edge N) → ℝ) (h : ∀ S, S.length = k → f S = g S) :
    (randomEdges w h0 h1 k).mean f = (randomEdges w h0 h1 k).mean g :=
  le_antisymm (mean_le_of_length h0 h1 k f g fun S hS => (h S hS).le)
    (mean_le_of_length h0 h1 k g f fun S hS => (h S hS).ge)

/-! ## The recursion -/

private theorem covW_step (w : Edge N → ℝ) (t : ℕ) (U : Finset (Fin N)) :
    covW w (t + 1) U = wAvg w fun e => covW w t (del U e) := rfl

/-- The probability that `t` edges touch every site of `W` and none of them has the end `u`. -/
private def missW (w : Edge N → ℝ) (u : Fin N) : ℕ → Finset (Fin N) → ℝ
  | 0, W => covInd W
  | t + 1, W => wAvg w fun e => if Ends u e then 0 else missW w u t (del W e)

private theorem missW_step (w : Edge N → ℝ) (u : Fin N) (t : ℕ) (W : Finset (Fin N)) :
    missW w u (t + 1) W = wAvg w fun e => if Ends u e then 0 else missW w u t (del W e) := rfl

/-- The mean of `f` after one edge, on the event that the edge has the end `u`. -/
private def touchW (w : Edge N → ℝ) (u : Fin N) (f : Finset (Fin N) → ℝ) (U : Finset (Fin N)) : ℝ :=
  wAvg w fun e => if Ends u e then f (del U e) else 0

private theorem touchW_nonneg {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) {f : Finset (Fin N) → ℝ} (hf : ∀ U, 0 ≤ f U)
    (u : Fin N) (U : Finset (Fin N)) : 0 ≤ touchW w u f U := by
  refine wAvg_nonneg h0 fun e => ?_
  split_ifs
  · exact hf (del U e)
  · exact le_rfl

private theorem touchW_antitone {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) {f : Finset (Fin N) → ℝ} (hf : Antitone f)
    (u : Fin N) : Antitone (touchW w u f) := by
  intro U U' h
  refine wAvg_mono h0 fun e => ?_
  split_ifs
  · exact hf (del_mono h e)
  · exact le_rfl

/-- Edges are independent, and removing their ends commutes. -/
private theorem wAvg_touchW_del (w : Edge N → ℝ) (u : Fin N) (f : Finset (Fin N) → ℝ) (W : Finset (Fin N)) :
    wAvg w (fun e => touchW w u f (del W e)) = touchW w u (fun W' => wAvg w fun e => f (del W' e)) W := by
  refine (wAvg_comm w fun e e' => if Ends u e' then f (del (del W e) e') else 0).trans ?_
  refine congrArg (wAvg w) (funext fun e' => ?_)
  by_cases h : Ends u e'
  · have h3 : (fun e : Edge N => if Ends u e' then f (del (del W e) e') else 0) =
        fun e => f (del (del W e') e) := funext fun e => by rw [ite_eq_left h, del_comm]
    have h4 : (if Ends u e' then wAvg w (fun e => f (del (del W e') e)) else 0) =
        wAvg w fun e => f (del (del W e') e) := ite_eq_left h
    exact (congrArg (wAvg w) h3).trans h4.symm
  · have h3 : (fun e : Edge N => if Ends u e' then f (del (del W e) e') else 0) = fun _ => (0 : ℝ) :=
      funext fun e => ite_eq_right h
    have h4 : (if Ends u e' then wAvg w (fun e => f (del (del W e') e)) else 0) = 0 := ite_eq_right h
    exact (congrArg (wAvg w) h3).trans ((wAvg_zero w).trans h4.symm)

private theorem touchW_covW (w : Edge N → ℝ) (u : Fin N) (t : ℕ) (W : Finset (Fin N)) :
    wAvg w (fun e => touchW w u (covW w t) (del W e)) = touchW w u (covW w (t + 1)) W :=
  wAvg_touchW_del w u (covW w t) W

/-! ## Covering probabilities -/

section Cov

variable {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
include h0

theorem covW_nonneg (t : ℕ) (U : Finset (Fin N)) : 0 ≤ covW w t U := by
  induction t generalizing U with
  | zero => exact covInd_nonneg U
  | succ t ih =>
    rw [covW_step]
    exact wAvg_nonneg h0 fun e => ih (del U e)

theorem covW_antitone (t : ℕ) : Antitone (covW w t) := by
  induction t with
  | zero => exact fun U U' h => (covInd_antitone h : covInd U' ≤ covInd U)
  | succ t ih =>
    intro U U' h
    rw [covW_step, covW_step]
    exact wAvg_mono h0 fun e => ih (del_mono h e)

private theorem missW_nonneg (u : Fin N) (t : ℕ) (W : Finset (Fin N)) : 0 ≤ missW w u t W := by
  induction t generalizing W with
  | zero => exact covInd_nonneg W
  | succ t ih =>
    rw [missW_step]
    refine wAvg_nonneg h0 fun e => ?_
    split_ifs
    · exact le_rfl
    · exact ih (del W e)

private theorem missW_le_covW (u : Fin N) (t : ℕ) (W : Finset (Fin N)) : missW w u t W ≤ covW w t W := by
  induction t generalizing W with
  | zero => exact le_rfl
  | succ t ih =>
    rw [missW_step, covW_step]
    refine wAvg_mono h0 fun e => ?_
    split_ifs
    · exact covW_nonneg h0 t (del W e)
    · exact ih (del W e)

/-- One more site to touch: either it is touched, or all edges miss it. -/
private theorem covW_le_insert (u : Fin N) (t : ℕ) (W : Finset (Fin N)) :
    covW w t W ≤ covW w t (insert u W) + missW w u t W := by
  induction t generalizing W with
  | zero => exact le_add_of_nonneg_left (covInd_nonneg (insert u W))
  | succ t ih =>
    have key : ∀ e : Edge N, covW w t (del W e) ≤
        covW w t (del (insert u W) e) + (if Ends u e then 0 else missW w u t (del W e)) := by
      intro e
      by_cases he : Ends u e
      · exact le_of_eq (by rw [ite_eq_left he, add_zero, del_insert_of_ends he])
      · rw [ite_eq_right he, del_insert_of_not he]
        exact ih (del W e)
    rw [covW_step, covW_step, missW_step]
    exact (wAvg_mono h0 key).trans_eq (wAvg_add _ _ _)

include h1

theorem covW_le_succ (t : ℕ) (U : Finset (Fin N)) : covW w t U ≤ covW w (t + 1) U := by
  have h : wAvg w (fun _ => covW w t U) ≤ wAvg w fun e => covW w t (del U e) :=
    wAvg_mono h0 fun e => covW_antitone h0 t (del_subset U e)
  rw [wAvg_const h1] at h
  exact h

private theorem covW_le_one (t : ℕ) (U : Finset (Fin N)) : covW w t U ≤ 1 := by
  induction t generalizing U with
  | zero => exact covInd_le_one U
  | succ t ih =>
    rw [covW_step]
    exact (wAvg_mono h0 fun e => ih (del U e)).trans_eq (wAvg_const h1 1)

/-- One gate less costs at most the factor `(t + 1 - |U|)/(t + 1)`. -/
theorem covW_ratio (t : ℕ) (U : Finset (Fin N)) :
    ((t : ℝ) + 1 - U.card) * covW w (t + 1) U ≤ (t + 1) * covW w t U := by
  induction t generalizing U with
  | zero =>
    have h2 := covW_le_one h0 h1 (0 + 1) U
    have h3 := covW_nonneg h0 (0 + 1) U
    have h4 := covW_nonneg h0 0 U
    rw [Nat.cast_zero]
    by_cases hU : U = ∅
    · have h5 : covW w 0 U = 1 := ite_eq_left hU
      have h6 : ((U.card : ℕ) : ℝ) = 0 := by rw [hU, card_empty, Nat.cast_zero]
      rw [h5, h6]
      linarith only [h2]
    · have h5 : 1 ≤ U.card := card_pos.2 (nonempty_iff_ne_empty.2 hU)
      have h6 : (1 : ℝ) ≤ U.card := by exact_mod_cast h5
      have h7 := mul_nonneg (sub_nonneg.2 h6) h3
      linarith only [h4, h7]
  | succ t ih =>
    have key : ∀ e : Edge N, ((t : ℝ) + 2 - U.card) * covW w (t + 1) (del U e) ≤
        ((t : ℝ) + 1) * covW w t (del U e) + covW w (t + 1) U := by
      intro e
      have h2 := ih (del U e)
      by_cases h : del U e = U
      · rw [h] at h2 ⊢
        linarith only [h2]
      · have h3 : (del U e).card + 1 ≤ U.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨del_subset U e, h⟩)
        have h3' : ((del U e).card : ℝ) + 1 ≤ U.card := by exact_mod_cast h3
        have h4 := mul_nonneg (sub_nonneg.2 h3') (covW_nonneg h0 (t + 1) (del U e))
        have h5 := covW_nonneg h0 (t + 1) U
        linarith only [h2, h4, h5]
    have e1 : wAvg w (fun e => ((t : ℝ) + 2 - U.card) * covW w (t + 1) (del U e)) =
        ((t : ℝ) + 2 - U.card) * covW w (t + 1 + 1) U := wAvg_const_mul _ _ _
    have e2 : wAvg w (fun e => ((t : ℝ) + 1) * covW w t (del U e) + covW w (t + 1) U) =
        ((t : ℝ) + 1) * covW w (t + 1) U + covW w (t + 1) U := by
      rw [wAvg_add, wAvg_const_mul, wAvg_const h1, ← covW_step]
    have h5 := e1.symm.trans_le ((wAvg_mono h0 key).trans_eq e2)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h5]

/-- If `|U| ≤ ε (t + 1)`, one more gate changes the covering probability by a factor of at most `1/(1 - ε)`. -/
private theorem covW_ratio' {t : ℕ} {U : Finset (Fin N)} {ε : ℝ} (h : (U.card : ℝ) ≤ ε * (t + 1)) :
    (1 - ε) * covW w (t + 1) U ≤ covW w t U := by
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h2 := covW_ratio h0 h1 t U
  have h3 := mul_nonneg (sub_nonneg.2 h) (covW_nonneg h0 (t + 1) U)
  refine le_of_mul_le_mul_left ?_ hk
  linarith only [h2, h3]

omit h1 in
/-- By symmetry between the `t + 1` gates, the first gate touches `u` with probability at least `1/(t + 1)`. -/
theorem covW_hazard (t : ℕ) {U : Finset (Fin N)} {u : Fin N} (hu : u ∈ U) :
    covW w (t + 1) U ≤ (t + 1) * ∑ e, if Ends u e then w e * covW w t (del U e) else 0 := by
  have key : ∀ (t : ℕ) (U : Finset (Fin N)), u ∈ U → covW w (t + 1) U ≤ ((t : ℝ) + 1) * touchW w u (covW w t) U := by
    intro t
    induction t with
    | zero =>
      intro U hu
      rw [covW_step, Nat.cast_zero, zero_add, one_mul]
      refine wAvg_mono h0 fun e => ?_
      by_cases he : Ends u e
      · exact (ite_eq_left he).ge
      · have h2 : del U e ≠ ∅ := fun h => by
          have h3 : u ∈ del U e := mem_del.2 ⟨hu, he⟩
          rw [h] at h3
          exact notMem_empty u h3
        have h3 : covW w 0 (del U e) = 0 := ite_eq_right h2
        exact le_of_eq (by rw [h3, ite_eq_right he])
    | succ t ih =>
      intro U hu
      have hstep : ∀ e : Edge N, covW w (t + 1) (del U e) ≤ (if Ends u e then covW w (t + 1) (del U e) else 0) +
          ((t : ℝ) + 1) * touchW w u (covW w t) (del U e) := by
        intro e
        have h2 : 0 ≤ ((t : ℝ) + 1) * touchW w u (covW w t) (del U e) :=
          mul_nonneg (by positivity) (touchW_nonneg h0 (covW_nonneg h0 t) u (del U e))
        by_cases he : Ends u e
        · rw [ite_eq_left he]
          linarith only [h2]
        · rw [ite_eq_right he, zero_add]
          exact ih (del U e) (mem_del.2 ⟨hu, he⟩)
      have h3 := wAvg_mono h0 hstep
      rw [wAvg_add, wAvg_const_mul, touchW_covW] at h3
      have h4 : wAvg w (fun e => if Ends u e then covW w (t + 1) (del U e) else 0) = touchW w u (covW w (t + 1)) U :=
        rfl
      have h5 : covW w (t + 1 + 1) U = wAvg w fun e => covW w (t + 1) (del U e) := rfl
      rw [h4, ← h5] at h3
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h3]
  have h2 : touchW w u (covW w t) U = ∑ e, if Ends u e then w e * covW w t (del U e) else 0 := by
    unfold touchW wAvg
    refine sum_congr rfl fun e _ => ?_
    by_cases he : Ends u e
    · beta_reduce
      rw [ite_eq_left he, ite_eq_left he]
    · beta_reduce
      rw [ite_eq_right he, ite_eq_right he, mul_zero]
  rw [← h2]
  exact key t U hu

/-- If all edges miss `u`, a later edge can be exchanged for one that touches `u`. -/
private theorem missW_mul_le {u : Fin N} {κ : ℝ} (hκ : κ ≤ siteRate w u) (hκ0 : 0 < κ) (t : ℕ)
    (W : Finset (Fin N)) : ((t : ℝ) - W.card) * κ * missW w u t W ≤ covW w t (insert u W) := by
  induction t generalizing W with
  | zero =>
    have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) W.card) hκ0.le) (missW_nonneg h0 u 0 W)
    have h3 := covW_nonneg h0 0 (insert u W)
    rw [Nat.cast_zero]
    linarith only [h2, h3]
  | succ t ih =>
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = missW w u t W := ⟨_, rfl⟩
    have hμ0 : 0 ≤ μ := by
      rw [hμ]
      exact missW_nonneg h0 u t W
    have hκμ := mul_nonneg hκ0.le hμ0
    have key : ∀ e : Edge N, ((t : ℝ) + 1 - W.card) * κ * (if Ends u e then 0 else missW w u t (del W e)) +
        μ * touchInd u e ≤ covW w t (del (insert u W) e) + κ * μ := by
      intro e
      by_cases he : Ends u e
      · have h2 : touchInd u e = 1 := ite_eq_left he
        have h3 : μ ≤ covW w t (del W e) := by
          rw [hμ]
          exact (missW_le_covW h0 u t W).trans (covW_antitone h0 t (del_subset W e))
        rw [ite_eq_left he, h2, del_insert_of_ends he]
        linarith only [h3, hκμ]
      · have h2 : touchInd u e = 0 := ite_eq_right he
        rw [ite_eq_right he, h2, del_insert_of_not he]
        have h3 := ih (del W e)
        by_cases h : del W e = W
        · rw [h] at h3 ⊢
          rw [← hμ] at h3 ⊢
          linarith only [h3]
        · have h4 : (del W e).card + 1 ≤ W.card :=
            card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨del_subset W e, h⟩)
          have h4' : ((del W e).card : ℝ) + 1 ≤ W.card := by exact_mod_cast h4
          have h5 := mul_nonneg (sub_nonneg.2 h4') (mul_nonneg hκ0.le (missW_nonneg h0 u t (del W e)))
          linarith only [h3, h5, hκμ]
    have h2 := wAvg_mono h0 key
    rw [wAvg_add, wAvg_const_mul, wAvg_const_mul, wAvg_touch, wAvg_add, wAvg_const h1, ← missW_step, ← covW_step] at h2
    have h3 := mul_le_mul_of_nonneg_right hκ hμ0
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h2, h3]

/-- To touch one more site costs at most the factor `1 + 1/((t - |U|) κ)`, if this site is hit with probability `κ`. -/
theorem covW_erase_le (t : ℕ) {U : Finset (Fin N)} {u : Fin N} {κ : ℝ} (hκ : κ ≤ siteRate w u) (hκ0 : 0 < κ) :
    ((t : ℝ) - U.card) * κ * covW w t (U.erase u) ≤ (1 + ((t : ℝ) - U.card) * κ) * covW w t U ∨ (t : ℝ) ≤ U.card := by
  rcases le_total (t : ℝ) (U.card : ℝ) with ht | ht
  · exact Or.inr ht
  · left
    have hP := covW_nonneg h0 t U
    by_cases hu : u ∈ U
    · have h2 := covW_le_insert h0 u t (U.erase u)
      have h3 := missW_mul_le h0 h1 hκ hκ0 t (U.erase u)
      rw [insert_erase hu] at h2 h3
      have h4 : ((U.erase u).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (erase_subset u U)
      have h5 := mul_nonneg (sub_nonneg.2 h4) (mul_nonneg hκ0.le (missW_nonneg h0 u t (U.erase u)))
      have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.2 ht) hκ0.le)
      linarith only [h3, h5, h6]
    · rw [erase_eq_of_notMem hu]
      linarith only [hP]

theorem covW_pos (hr : ∀ x, 0 < siteRate w x) {t : ℕ} {U : Finset (Fin N)} (h : U.card ≤ t) : 0 < covW w t U := by
  have key : ∀ (t : ℕ) (U : Finset (Fin N)), U.card ≤ t → 0 < covW w t U := by
    intro t
    induction t with
    | zero =>
      intro U h
      have h2 : U = ∅ := card_eq_zero.1 (Nat.le_zero.1 h)
      have h3 : covW w 0 U = 1 := ite_eq_left h2
      rw [h3]
      exact one_pos
    | succ t ih =>
      intro U h
      by_cases hU : U = ∅
      · refine (ih U ?_).trans_le (covW_le_succ h0 h1 t U)
        rw [hU, card_empty]
        exact Nat.zero_le t
      · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hU
        obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
          (f := fun e : Edge N => if Ends u e then w e else 0) (hr u).ne'
        have he1 : Ends u e := by
          by_contra h2
          exact he (ite_eq_right h2)
        have he2 : w e ≠ 0 := by
          intro h2
          exact he ((ite_eq_left he1).trans h2)
        have he3 : 0 < w e := lt_of_le_of_ne (h0 e) (Ne.symm he2)
        have h2 : (del U e).card ≤ t := by
          have h3 : del U e ⊂ U := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨del_subset U e, fun h4 => ?_⟩
            have h5 : u ∈ del U e := by
              rw [h4]
              exact hu
            exact (mem_del.1 h5).2 he1
          have h4 := card_lt_card h3
          omega
        have h3 : 0 < w e * covW w t (del U e) := mul_pos he3 (ih (del U e) h2)
        refine h3.trans_le ?_
        rw [covW_step]
        exact single_le_sum (f := fun e => w e * covW w t (del U e))
          (fun e _ => mul_nonneg (h0 e) (covW_nonneg h0 t (del U e))) (mem_univ e)
  exact key t U h

/-- One site less to touch, if at least half of the gates are not needed for the other sites. -/
private theorem covW_erase_le' (hN : 1 ≤ N) (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {t : ℕ} (ht : 1 ≤ t)
    {U : Finset (Fin N)} (hU : 4 * (U.card : ℝ) ≤ t + 1) (x : Fin N) :
    covW w t (U.erase x) ≤ (1 + 2 * N / t) * covW w t U := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith only [ht']
  have hκ0 : 0 < 1 / (N : ℝ) := by positivity
  have hD : (t : ℝ) / 2 ≤ t - U.card := by linarith only [hU, ht']
  have hP := covW_nonneg h0 t U
  have hanti : covW w t U ≤ covW w t (U.erase x) := covW_antitone h0 t (erase_subset x U)
  rcases covW_erase_le h0 h1 t (U := U) (hr x) hκ0 with h | h
  · obtain ⟨d, hd⟩ : ∃ d, d = covW w t (U.erase x) - covW w t U := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by
      rw [hd]
      exact sub_nonneg.2 hanti
    have h2 : ((t : ℝ) - U.card) * (1 / N) * d ≤ covW w t U := by
      rw [hd]
      linarith only [h]
    have h3 := mul_le_mul_of_nonneg_right hD (mul_nonneg hκ0.le hd0)
    have h4 : (t : ℝ) / 2 * (1 / N * d) ≤ covW w t U := by linarith only [h2, h3]
    have h5 : (0 : ℝ) ≤ 2 * N / t := by positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    have h7 : 2 * (N : ℝ) / t * (t / 2 * (1 / N * d)) = d := by
      have h8 : 2 * (N : ℝ) / t * (t / 2 * (1 / N * d)) = N * (1 / N) * (t * (1 / t)) * d := by ring
      rw [h8, mul_one_div_cancel hN'.ne', mul_one_div_cancel ht0.ne', one_mul, one_mul]
    rw [h7] at h6
    linarith only [h6, hd]
  · exfalso
    linarith only [h, hD, ht0]

/-- The conditional law is a policy. -/
theorem isPolicy_tilt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hN : 1 ≤ N) (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) :
    IsPolicy ε w (tiltPolicy ε w) := by
  have _ := hε
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : ∀ x, 0 < siteRate w x := fun x => (by positivity : 0 < 1 / (N : ℝ)).trans_le (hr x)
  have hyes : ∀ (t : ℕ) (U : Finset (Fin N)) (e : Edge N), (U.card : ℝ) ≤ ε * (t + 1) →
      tiltPolicy ε w t U e = w e * covW w t (del U e) / covW w (t + 1) U := fun t U e h => ite_eq_left h
  have hno : ∀ (t : ℕ) (U : Finset (Fin N)) (e : Edge N), ¬ (U.card : ℝ) ≤ ε * (t + 1) →
      tiltPolicy ε w t U e = 0 := fun t U e h => ite_eq_right h
  have hfour : ∀ (t : ℕ) (U : Finset (Fin N)), (U.card : ℝ) ≤ ε * (t + 1) → 4 * (U.card : ℝ) ≤ t + 1 := by
    intro t U h
    have h2 : ε * ((t : ℝ) + 1) ≤ 1 / 4 * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_right hε1 (by positivity)
    linarith only [h, h2]
  have hpos : ∀ (t : ℕ) (U : Finset (Fin N)), (U.card : ℝ) ≤ ε * (t + 1) → 0 < covW w (t + 1) U := by
    intro t U h
    refine covW_pos h0 h1 hr0 ?_
    have h2 := hfour t U h
    have h3 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have h4 : (U.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h2, h3]
    exact_mod_cast h4
  have hle : ∀ (t : ℕ) (U : Finset (Fin N)) (e : Edge N) (a : ℝ), 0 ≤ a →
      ((U.card : ℝ) ≤ ε * (t + 1) → covW w t (del U e) ≤ a * covW w (t + 1) U) → tiltPolicy ε w t U e ≤ w e * a := by
    intro t U e a ha h
    by_cases hc : (U.card : ℝ) ≤ ε * (t + 1)
    · rw [hyes t U e hc, div_le_iff₀ (hpos t U hc)]
      have h2 := mul_le_mul_of_nonneg_left (h hc) (h0 e)
      linarith only [h2]
    · rw [hno t U e hc]
      exact mul_nonneg (h0 e) ha
  have hfac : ∀ t : ℕ, (0 : ℝ) ≤ 1 + 2 * N / t := fun t => by positivity
  -- one end is still to be touched
  have hone : ∀ (t : ℕ) (U : Finset (Fin N)) (x : Fin N), 1 ≤ t → (U.card : ℝ) ≤ ε * (t + 1) →
      covW w t (U.erase x) ≤ (1 + 2 * N / t) * covW w (t + 1) U := by
    intro t U x ht hc
    exact (covW_erase_le' h0 h1 hN hr ht (hfour t U hc) x).trans
      (mul_le_mul_of_nonneg_left (covW_le_succ h0 h1 t U) (hfac t))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t U e
    by_cases hc : (U.card : ℝ) ≤ ε * (t + 1)
    · rw [hyes t U e hc]
      exact div_nonneg (mul_nonneg (h0 e) (covW_nonneg h0 t _)) (hpos t U hc).le
    · rw [hno t U e hc]
  · intro t U
    by_cases hc : (U.card : ℝ) ≤ ε * (t + 1)
    · have h2 : ∑ e, tiltPolicy ε w t U e = covW w (t + 1) U / covW w (t + 1) U := by
        rw [sum_congr rfl fun e _ => hyes t U e hc, ← sum_div]
        rfl
      rw [h2, div_self (hpos t U hc).ne']
    · rw [sum_eq_zero fun e _ => hno t U e hc]
      exact zero_le_one
  · intro t U e hc
    exact hno t U e (not_le.2 hc)
  · intro t U e hc
    rw [hyes t U e hc, le_div_iff₀ (hpos t U hc)]
    have h2 := (covW_ratio' h0 h1 hc).trans (covW_antitone h0 t (del_subset U e))
    have h3 := mul_le_mul_of_nonneg_left h2 (h0 e)
    linarith only [h3]
  · intro t U e ha hb
    have h2 : del U e = U := by
      unfold del
      rw [erase_eq_of_notMem ha, erase_eq_of_notMem hb]
    have h3 := hle t U e 1 zero_le_one fun _ => by
      rw [h2, one_mul]
      exact covW_le_succ h0 h1 t U
    rw [mul_one] at h3
    exact h3
  · intro t U e ht hab
    refine hle t U e _ (hfac t) fun hc => ?_
    rcases hab with ha | hb
    · have h2 : del U e = U.erase e.1.2 := by
        unfold del
        rw [erase_eq_of_notMem ha]
      rw [h2]
      exact hone t U e.1.2 ht hc
    · have h2 : del U e = U.erase e.1.1 := by
        unfold del
        exact erase_eq_of_notMem fun h => hb (mem_of_mem_erase h)
      rw [h2]
      exact hone t U e.1.1 ht hc
  · intro t U e ht
    refine hle t U e _ (pow_nonneg (hfac t) 2) fun hc => ?_
    have h2 : 4 * ((U.erase e.1.1).card : ℝ) ≤ t + 1 := by
      have h3 : ((U.erase e.1.1).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (erase_subset e.1.1 U)
      have h4 := hfour t U hc
      linarith only [h3, h4]
    have h3 : covW w t (del U e) ≤ (1 + 2 * N / t) * covW w t (U.erase e.1.1) :=
      covW_erase_le' h0 h1 hN hr ht h2 e.1.2
    have h4 := mul_le_mul_of_nonneg_left (hone t U e.1.1 ht hc) (hfac t)
    refine h3.trans (h4.trans (le_of_eq ?_))
    ring
  · intro t U
    refine ⟨fun u => if (U.card : ℝ) ≤ ε * (t + 1) then covW w t (U.erase u) / covW w (t + 1) U else 0, ?_⟩
    intro u hu e he honly
    have h2 : del U e = U.erase u := by
      ext k
      rw [mem_del, mem_erase]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨fun h5 => h4 (by rw [h5]; exact he), h3⟩
      · rintro ⟨h3, h4⟩
        exact ⟨h4, fun h5 => h3 (honly k h4 h5)⟩
    by_cases hc : (U.card : ℝ) ≤ ε * (t + 1)
    · have h3 : (if (U.card : ℝ) ≤ ε * (t + 1) then covW w t (U.erase u) / covW w (t + 1) U else 0) =
          covW w t (U.erase u) / covW w (t + 1) U := ite_eq_left hc
      change tiltPolicy ε w t U e = (if (U.card : ℝ) ≤ ε * (t + 1) then _ else _) * w e
      rw [h3, hyes t U e hc, h2]
      ring
    · have h3 : (if (U.card : ℝ) ≤ ε * (t + 1) then covW w t (U.erase u) / covW w (t + 1) U else 0) = 0 :=
        ite_eq_right hc
      change tiltPolicy ε w t U e = (if (U.card : ℝ) ≤ ε * (t + 1) then _ else _) * w e
      rw [h3, hno t U e hc, zero_mul]
  · intro t U hc u hu
    have hp := hpos t U hc
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h2 : siteRate (tiltPolicy ε w t U) u =
        (∑ e, if Ends u e then w e * covW w t (del U e) else 0) / covW w (t + 1) U := by
      unfold siteRate
      rw [sum_div]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : Ends u e
      · rw [ite_eq_left he, ite_eq_left he, hyes t U e hc]
      · rw [ite_eq_right he, ite_eq_right he, zero_div]
    rw [h2, div_le_div_iff₀ ht hp, one_mul]
    have h3 := covW_hazard h0 t hu
    linarith only [h3]

/-- The mean over the good lists, in terms of the policy. -/
theorem mean_good_eq {ε : ℝ} (hr : ∀ x, 0 < siteRate w x) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (T : ℕ) (U : Finset (Fin N))
    (hU : U.card ≤ T) (f : List (Edge N) → ℝ) :
    (randomEdges w h0 h1 T).mean (fun S => good ε U S * f S) =
      covW w T U * polMean (tiltPolicy ε w) 0 T U f := by
  have _ := hε
  have key : ∀ (T : ℕ) (U : Finset (Fin N)), U.card ≤ T → ∀ f : List (Edge N) → ℝ,
      (randomEdges w h0 h1 T).mean (fun S => good ε U S * f S) =
        covW w T U * polMean (tiltPolicy ε w) 0 T U f := by
    intro T
    induction T with
    | zero =>
      intro U _ f
      rw [mean_nil]
      rfl
    | succ T ih =>
      intro U hU f
      have hpol : polMean (tiltPolicy ε w) 0 (T + 1) U f =
          ∑ e, tiltPolicy ε w (0 + T) U e * polMean (tiltPolicy ε w) 0 T (del U e) fun S => f (e :: S) := rfl
      have hmean : (randomEdges w h0 h1 (T + 1)).mean (fun S => good ε U S * f S) =
          ∑ e, w e * (randomEdges w h0 h1 T).mean fun S => good ε U (e :: S) * f (e :: S) :=
        mean_cons h0 h1 T fun S => good ε U S * f S
      rw [hmean, hpol]
      by_cases hc : (U.card : ℝ) ≤ ε * ((T : ℝ) + 1)
      · have hc4 : U.card ≤ T := by
          have h2 : ε * ((T : ℝ) + 1) ≤ 1 / 4 * ((T : ℝ) + 1) := mul_le_mul_of_nonneg_right hε1 (by positivity)
          have h3 : 4 * (U.card : ℝ) ≤ T + 1 := by linarith only [hc, h2]
          have h4 : 4 * U.card ≤ T + 1 := by exact_mod_cast h3
          omega
        have hp : 0 < covW w (T + 1) U := covW_pos h0 h1 hr hU
        have h2 : ∀ e, (randomEdges w h0 h1 T).mean (fun S => good ε U (e :: S) * f (e :: S)) =
            covW w T (del U e) * polMean (tiltPolicy ε w) 0 T (del U e) fun S => f (e :: S) := by
          intro e
          rw [← ih (del U e) ((card_le_card (del_subset U e)).trans hc4) fun S => f (e :: S)]
          refine mean_eq_of_length h0 h1 T _ _ fun S hS => ?_
          have h3 : good ε U (e :: S) = good ε (del U e) S := by
            rw [good_cons, hS]
            exact ite_eq_left hc
          rw [h3]
        have h3 : ∀ e, tiltPolicy ε w (0 + T) U e = w e * covW w T (del U e) / covW w (T + 1) U := by
          intro e
          rw [Nat.zero_add]
          exact ite_eq_left hc
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        have h4 : w e * covW w T (del U e) / covW w (T + 1) U * covW w (T + 1) U = w e * covW w T (del U e) :=
          div_mul_cancel₀ _ hp.ne'
        rw [h2 e, h3 e]
        generalize w e * covW w T (del U e) / covW w (T + 1) U = Y at h4 ⊢
        generalize polMean (tiltPolicy ε w) 0 T (del U e) (fun S => f (e :: S)) = P
        linear_combination (-P) * h4
      · have h2 : ∀ e, (randomEdges w h0 h1 T).mean (fun S => good ε U (e :: S) * f (e :: S)) = 0 := by
          intro e
          refine (mean_eq_of_length h0 h1 T _ (fun _ => 0) fun S hS => ?_).trans (RandomSchedule.mean_const _ 0)
          have h3 : good ε U (e :: S) = 0 := by
            rw [good_cons, hS]
            exact ite_eq_right hc
          rw [h3, zero_mul]
        have h3 : ∀ e, tiltPolicy ε w (0 + T) U e = 0 := by
          intro e
          rw [Nat.zero_add]
          exact ite_eq_right hc
        have h4 : ∑ e, w e * (randomEdges w h0 h1 T).mean (fun S => good ε U (e :: S) * f (e :: S)) = 0 :=
          sum_eq_zero fun e _ => by rw [h2 e, mul_zero]
        have h5 : ∑ e, tiltPolicy ε w (0 + T) U e * polMean (tiltPolicy ε w) 0 T (del U e) (fun S => f (e :: S)) = 0 :=
          sum_eq_zero fun e _ => by rw [h3 e, zero_mul]
        rw [h4, h5, mul_zero]
  exact key T U hU f

end Cov

/-! ## Missing one site -/

/-- A bound for the probability that an edge does not have a given end. -/
private def mis (N : ℕ) : ℝ := 1 - 1 / N

private theorem mis_pos (hN : 2 ≤ N) : 0 < mis N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold mis
  rw [sub_pos, div_lt_one (by linarith only [hN'])]
  linarith only [hN']

private theorem mis_le_one (N : ℕ) : mis N ≤ 1 := by
  have h : (0 : ℝ) ≤ 1 / N := by positivity
  unfold mis
  linarith only [h]

private theorem mis_pow_le (hN : 2 ≤ N) (k : ℕ) : mis N ^ k ≤ Real.exp (-(k / N)) :=
  calc mis N ^ k ≤ Real.exp (-(1 / N)) ^ k :=
        pow_le_pow_left₀ (mis_pos hN).le (Real.one_sub_le_exp_neg _) k
    _ = Real.exp (-(k / N)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

section Late

variable {w : Edge N → ℝ}

/-- **One edge that misses `v`.** The factor `mis N` is gained although the edge may remove sites of `W`. -/
private theorem step_leW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N) (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x)
    {f : Finset (Fin N) → ℝ} (hf0 : ∀ U, 0 ≤ f U) (hf : Antitone f) (v : Fin N) (W : Finset (Fin N)) :
    wAvg w (fun e => if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) ≤
      mis N * wAvg w fun e => f (del W e) := by
  have hb0 := (mis_pos hN).le
  have hb1 := mis_le_one N
  have h2 := hf0 W
  have key : ∀ e : Edge N, (if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) +
      mis N * f W * touchInd v e ≤ mis N * f (del W e) + (1 - mis N) * f W * (1 - touchInd v e) := by
    intro e
    have h3 : f W ≤ f (del W e) := hf (del_subset W e)
    by_cases he : Ends v e
    · have ht : touchInd v e = 1 := ite_eq_left he
      rw [ht, ite_eq_left he]
      have h4 := mul_le_mul_of_nonneg_left h3 hb0
      linarith only [h4]
    · have ht : touchInd v e = 0 := ite_eq_right he
      rw [ht, ite_eq_right he]
      by_cases hW : del W e = W
      · rw [hW, Nat.sub_self, pow_zero]
        exact le_of_eq (by ring)
      · have h4 : (del W e).card < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨del_subset W e, hW⟩)
        have h5 : mis N ^ (W.card - (del W e).card) ≤ mis N :=
          (pow_le_pow_of_le_one hb0 hb1 (by omega : 1 ≤ W.card - (del W e).card)).trans_eq (pow_one _)
        have h6 := mul_le_mul_of_nonneg_right h5 (hf0 (del W e))
        have h7 := mul_nonneg (sub_nonneg.2 hb1) h2
        linarith only [h6, h7]
  have e1 : wAvg w (fun e => (if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) +
      mis N * f W * touchInd v e) =
        wAvg w (fun e => if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) +
          mis N * f W * siteRate w v := by
    rw [wAvg_add, wAvg_const_mul, wAvg_touch]
  have e2 : wAvg w (fun e => mis N * f (del W e) + (1 - mis N) * f W * (1 - touchInd v e)) =
      mis N * wAvg w (fun e => f (del W e)) + (1 - mis N) * f W * (1 - siteRate w v) := by
    rw [wAvg_add, wAvg_const_mul, wAvg_const_mul, wAvg_sub, wAvg_const h1, wAvg_touch]
  have h := e1.symm.trans_le ((wAvg_mono h0 key).trans_eq e2)
  have hk : 1 - mis N ≤ siteRate w v := by
    have h3 : 1 - mis N = 1 / (N : ℝ) := by
      unfold mis
      ring
    rw [h3]
    exact hr v
  have h3 := mul_nonneg h2 (sub_nonneg.2 hk)
  linarith only [h, h3]

/-- `step_leW`, with a bound for the later edges. -/
private theorem avoid_leW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {f : Finset (Fin N) → ℝ} (hf0 : ∀ U, 0 ≤ f U) (hf : Antitone f)
    {g : Finset (Fin N) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ W, mis N ^ W.card * g W ≤ c * f W) (v : Fin N)
    (W : Finset (Fin N)) :
    mis N ^ W.card * wAvg w (fun e => if Ends v e then 0 else g (del W e)) ≤
      c * (mis N * wAvg w fun e => f (del W e)) := by
  have hb0 := (mis_pos hN).le
  have h2 : ∀ e : Edge N, mis N ^ W.card * (if Ends v e then 0 else g (del W e)) ≤
      c * (if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) := by
    intro e
    by_cases he : Ends v e
    · rw [ite_eq_left he, ite_eq_left he]
      exact le_of_eq (by rw [mul_zero, mul_zero])
    · rw [ite_eq_right he, ite_eq_right he]
      have h3 : W.card - (del W e).card + (del W e).card = W.card :=
        Nat.sub_add_cancel (card_le_card (del_subset W e))
      have h4 : mis N ^ W.card = mis N ^ (W.card - (del W e).card) * mis N ^ (del W e).card := by
        rw [← pow_add, h3]
      have h5 := mul_le_mul_of_nonneg_left (h (del W e)) (pow_nonneg hb0 (W.card - (del W e).card))
      rw [h4]
      linarith only [h5]
  calc mis N ^ W.card * wAvg w (fun e => if Ends v e then 0 else g (del W e))
      = wAvg w fun e => mis N ^ W.card * (if Ends v e then 0 else g (del W e)) := (wAvg_const_mul _ _ _).symm
    _ ≤ wAvg w fun e => c * (if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) :=
        wAvg_mono h0 h2
    _ = c * wAvg w (fun e => if Ends v e then 0 else mis N ^ (W.card - (del W e).card) * f (del W e)) :=
        wAvg_const_mul _ _ _
    _ ≤ c * (mis N * wAvg w fun e => f (del W e)) :=
        mul_le_mul_of_nonneg_left (step_leW h0 h1 hN hr hf0 hf v W) hc

/-- **The cost of missing one site** in `t` edges. -/
private theorem missW_pow_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) (v : Fin N) (t : ℕ) :
    ∀ W, mis N ^ W.card * missW w v t W ≤ mis N ^ t * covW w t W := by
  have hb0 := (mis_pos hN).le
  induction t with
  | zero =>
    intro W
    rw [pow_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 (mis_le_one N)) (covInd_nonneg W)
  | succ t ih =>
    intro W
    have h2 := avoid_leW h0 h1 hN hr (covW_nonneg h0 t) (covW_antitone h0 t) (pow_nonneg hb0 t) ih v W
    rw [missW_step, covW_step, pow_succ, mul_assoc]
    exact h2

private theorem missW_covW_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {k : ℕ} (hk : N ≤ k) (v : Fin N) (W : Finset (Fin N)) :
    missW w v k W ≤ mis N ^ (k - N) * covW w k W := by
  have hb := mis_pos hN
  have h2 := missW_pow_le h0 h1 hN hr v k W
  have h3 : mis N ^ N ≤ mis N ^ W.card := pow_le_pow_of_le_one hb.le (mis_le_one N) (card_finset_fin_le W)
  have h4 := mul_le_mul_of_nonneg_right h3 (missW_nonneg h0 v k W)
  have h5 : mis N ^ k = mis N ^ N * mis N ^ (k - N) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  refine le_of_mul_le_mul_left ?_ (pow_pos hb N)
  rw [h5] at h2
  linarith only [h2, h4]

/-- **Leaving out the two ends of one edge** costs a factor of at most two. -/
private theorem covW_two_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {k : ℕ} (hk : N ≤ k) (hb : 2 * mis N ^ (k - N) ≤ 1 / 2) (e : Edge N) :
    covW w k (del univ e) ≤ 2 * covW w (k + 1) univ := by
  have hu : insert e.1.1 (insert e.1.2 (del univ e)) = (univ : Finset (Fin N)) := by
    refine eq_univ_of_forall fun i => ?_
    rw [mem_insert, mem_insert, mem_del]
    by_cases h : Ends i e
    · exact h.elim (fun h => Or.inl h.symm) fun h => Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨mem_univ i, h⟩)
  have h2 := covW_le_insert h0 e.1.2 k (del univ e)
  have h3 := covW_le_insert h0 e.1.1 k (insert e.1.2 (del univ e))
  rw [hu] at h3
  have h4 := missW_covW_le h0 h1 hN hr hk e.1.2 (del univ e)
  have h5 := missW_covW_le h0 h1 hN hr hk e.1.1 (insert e.1.2 (del univ e))
  have h6 : covW w k (insert e.1.2 (del univ e)) ≤ covW w k (del univ e) :=
    covW_antitone h0 k (subset_insert _ _)
  have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg (mis_pos hN).le (k - N))
  have h8 := mul_le_mul_of_nonneg_right hb (covW_nonneg h0 k (del univ e))
  have h9 := covW_le_succ h0 h1 k (univ : Finset (Fin N))
  linarith only [h2, h3, h4, h5, h7, h8, h9]

/-! ## The mean number of late sites -/

/-- The mean of `lateOne J u` on the event that every site of `W` is touched. -/
private def lateW (w : Edge N → ℝ) (J : ℕ) (u : Fin N) : ℕ → Finset (Fin N) → ℝ
  | 0, _ => 0
  | k + 1, W => wAvg w fun e => if Ends u e then Cover.rate J (k + 1) * covW w k (del W e) else lateW w J u k (del W e)

private theorem lateW_nonneg (h0 : ∀ e, 0 ≤ w e) (J : ℕ) (u : Fin N) (k : ℕ) : ∀ W, 0 ≤ lateW w J u k W := by
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    refine fun W => wAvg_nonneg h0 fun e => ?_
    split_ifs
    · exact mul_nonneg (Cover.rate_nonneg _ _) (covW_nonneg h0 _ _)
    · exact ih (del W e)

/-- The probability that all sites of `U` are touched. -/
private theorem mean_restW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (k : ℕ) :
    ∀ U : Finset (Fin N), (randomEdges w h0 h1 k).mean (fun S => covInd (Cover.rest U S)) = covW w k U := by
  induction k with
  | zero => exact fun U => mean_nil h0 h1 _
  | succ k ih =>
    intro U
    rw [mean_cons, covW_step]
    exact congrArg (wAvg w) (funext fun e => ih (del U e))

private theorem mean_lateOne_leW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (J : ℕ) (u : Fin N) (k : ℕ) :
    ∀ W : Finset (Fin N), (randomEdges w h0 h1 k).mean (fun S => covInd (Cover.rest W S) * lateOne J u S) ≤
      lateW w J u k W := by
  induction k with
  | zero =>
    intro W
    rw [mean_nil]
    exact le_of_eq (mul_zero _)
  | succ k ih =>
    intro W
    rw [mean_cons]
    refine wAvg_mono h0 fun e => ?_
    by_cases he : Ends u e
    · rw [ite_eq_left he]
      have h2 : (randomEdges w h0 h1 k).mean (fun S => covInd (Cover.rest W (e :: S)) * lateOne J u (e :: S)) ≤
          (randomEdges w h0 h1 k).mean fun S => Cover.rate J (k + 1) * covInd (Cover.rest (del W e) S) := by
        refine mean_le_of_length h0 h1 k _ _ fun S hS => ?_
        rw [lateOne_cons, ite_eq_left he, hS]
        exact le_of_eq (mul_comm _ _)
      refine h2.trans (le_of_eq ?_)
      rw [RandomSchedule.mean_const_mul]
      exact congrArg (fun x => Cover.rate J (k + 1) * x) (mean_restW h0 h1 k (del W e))
    · rw [ite_eq_right he]
      have h2 : (randomEdges w h0 h1 k).mean (fun S => covInd (Cover.rest W (e :: S)) * lateOne J u (e :: S)) =
          (randomEdges w h0 h1 k).mean fun S => covInd (Cover.rest (del W e) S) * lateOne J u S := by
        refine congrArg (randomEdges w h0 h1 k).mean (funext fun S => ?_)
        have h3 : lateOne J u (e :: S) = lateOne J u S := by rw [lateOne_cons, ite_eq_right he]
        exact congrArg (fun x => covInd (Cover.rest W (e :: S)) * x) h3
      exact h2.trans_le (ih (del W e))

/-- `∑_{j ≤ min k J} (mis N)^(k - j)/j`. -/
private def harmW (N J : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Cover.rate J (k + 1) + mis N * harmW N J k

private theorem harmW_succ (N J k : ℕ) : harmW N J (k + 1) = Cover.rate J (k + 1) + mis N * harmW N J k := rfl

private theorem harmW_nonneg (hN : 2 ≤ N) (J k : ℕ) : 0 ≤ harmW N J k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (Cover.rate_nonneg _ _) (mul_nonneg (mis_pos hN).le ih)

private theorem harmW_le_sum (hN : 2 ≤ N) (J k : ℕ) : harmW N J k ≤ ∑ j ∈ Icc 1 k, 1 / (j : ℝ) := by
  induction k with
  | zero => exact sum_nonneg fun j _ => by positivity
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), harmW_succ]
    have h2 := Cover.rate_le J (k + 1)
    have h3 := mul_le_of_le_one_left (harmW_nonneg hN J k) (mis_le_one N)
    linarith only [h2, h3, ih]

private theorem harmW_add (N J i : ℕ) : harmW N J (J + i) = mis N ^ i * harmW N J J := by
  induction i with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]
  | succ i ih =>
    have h : Cover.rate J (J + i + 1) = 0 := ite_eq_right (by omega)
    have h2 : harmW N J (J + (i + 1)) = Cover.rate J (J + i + 1) + mis N * harmW N J (J + i) := rfl
    rw [h2, h, ih, pow_succ]
    ring

/-- The first edge of `lateW`. -/
private theorem lateW_succ (w : Edge N → ℝ) (J : ℕ) (u : Fin N) (k : ℕ) (W : Finset (Fin N)) :
    lateW w J u (k + 1) W = Cover.rate J (k + 1) * touchW w u (covW w k) W +
      wAvg w fun e => if Ends u e then 0 else lateW w J u k (del W e) := by
  have h : ∀ e : Edge N,
      (if Ends u e then Cover.rate J (k + 1) * covW w k (del W e) else lateW w J u k (del W e)) =
        Cover.rate J (k + 1) * (if Ends u e then covW w k (del W e) else 0) +
          (if Ends u e then 0 else lateW w J u k (del W e)) := by
    intro e
    by_cases he : Ends u e
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he, add_zero]
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, mul_zero, zero_add]
  have h2 : lateW w J u (k + 1) W = wAvg w fun e =>
      (if Ends u e then Cover.rate J (k + 1) * covW w k (del W e) else lateW w J u k (del W e)) := rfl
  have h3 : touchW w u (covW w k) W = wAvg w fun e => if Ends u e then covW w k (del W e) else 0 := rfl
  rw [h2, funext h, wAvg_add, wAvg_const_mul, h3]

/-- **The mean of `lateOne`**, compared with the event that the first edge touches `u`. -/
private theorem lateW_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N) (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x)
    (J : ℕ) (u : Fin N) (k : ℕ) : ∀ W : Finset (Fin N),
    mis N ^ W.card * lateW w J u (k + 1) W ≤ harmW N J (k + 1) * touchW w u (covW w k) W := by
  have hb0 := (mis_pos hN).le
  have hb1 := mis_le_one N
  -- the term of the first edge
  have hfirst : ∀ (k : ℕ) (W : Finset (Fin N)), mis N ^ W.card * (Cover.rate J (k + 1) * touchW w u (covW w k) W) ≤
      Cover.rate J (k + 1) * touchW w u (covW w k) W := fun k W =>
    mul_le_of_le_one_left (mul_nonneg (Cover.rate_nonneg _ _) (touchW_nonneg h0 (covW_nonneg h0 k) u W))
      (pow_le_one₀ hb0 hb1)
  induction k with
  | zero =>
    intro W
    have h2 : wAvg w (fun e => if Ends u e then 0 else lateW w J u 0 (del W e)) = 0 := by
      refine (congrArg (wAvg w) (funext fun e => ?_)).trans (wAvg_zero w)
      split_ifs
      · rfl
      · rfl
    have h3 : harmW N J 0 = 0 := rfl
    rw [lateW_succ, h2, add_zero, harmW_succ, h3, mul_zero, add_zero]
    exact hfirst 0 W
  | succ k ih =>
    intro W
    have h2 := avoid_leW h0 h1 hN hr (touchW_nonneg h0 (covW_nonneg h0 k) u)
      (touchW_antitone h0 (covW_antitone h0 k) u) (harmW_nonneg hN J (k + 1)) ih u W
    rw [touchW_covW] at h2
    have h3 := hfirst (k + 1) W
    rw [lateW_succ, harmW_succ N J (k + 1)]
    linarith only [h2, h3]

private theorem touchW_erase_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {k : ℕ} (hk : N ≤ k) (hb : 2 * mis N ^ (k - N) ≤ 1 / 2) (u : Fin N) :
    touchW w u (covW w k) (univ.erase u) ≤ 2 * covW w (k + 1) univ * siteRate w u := by
  rw [← wAvg_touch w u, ← wAvg_const_mul]
  refine wAvg_mono h0 fun e => ?_
  by_cases he : Ends u e
  · have h2 : del (univ.erase u) e = del univ e := by
      rw [← del_insert_of_ends he (univ.erase u), insert_erase (mem_univ u)]
    have h3 : touchInd u e = 1 := ite_eq_left he
    rw [ite_eq_left he, h2, h3, mul_one]
    exact covW_two_le h0 h1 hN hr hk hb e
  · have h3 : touchInd u e = 0 := ite_eq_right he
    exact le_of_eq (by rw [ite_eq_right he, h3, mul_zero])

/-- One site is late with small probability. -/
private theorem lateW_erase_le (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {k : ℕ} (hk : 2 * N ≤ k + 1) (hk' : N ≤ k)
    (hb : 2 * mis N ^ (k - N) ≤ 1 / 2) (u : Fin N) : lateW w ((k + 1) / 2) u (k + 1) (univ.erase u) ≤
      Real.exp (1 - ((k + 1 : ℕ) : ℝ) / (2 * N)) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) *
        (2 * covW w (k + 1) univ * siteRate w u) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb0 := mis_pos hN
  obtain ⟨J, hJ⟩ : ∃ J, (k + 1) / 2 = J := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, k + 1 = J + (N + i) := ⟨k + 1 - J - N, by omega⟩
  have hJ1 : 1 ≤ J := by omega
  have hJ2 : 2 * J ≤ k + 1 := by omega
  rw [hJ]
  have hsr : 0 ≤ siteRate w u := (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)).trans (hr u)
  have hc : 0 ≤ 2 * covW w (k + 1) univ * siteRate w u :=
    mul_nonneg (mul_nonneg zero_le_two (covW_nonneg h0 _ _)) hsr
  -- the harmonic sum
  have h2 : harmW N J J ≤ 1 + Real.log ((k + 1 : ℕ) : ℝ) := by
    refine (harmW_le_sum hN J J).trans ((Rqc.sum_Icc_inv_le_one_add_log J).trans ?_)
    have h3 : Real.log (J : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) (by exact_mod_cast (by omega : J ≤ k + 1))
    linarith only [h3]
  have h3 : harmW N J (k + 1) = mis N ^ N * (mis N ^ i * harmW N J J) := by
    rw [hi, harmW_add, pow_add, mul_assoc]
  have h4 : mis N ^ i ≤ Real.exp (1 - ((k + 1 : ℕ) : ℝ) / (2 * N)) := by
    refine (mis_pow_le hN i).trans (Real.exp_le_exp.2 ?_)
    have h5 : ((k + 1 : ℕ) : ℝ) = J + (N + i) := by rw [hi, Nat.cast_add, Nat.cast_add]
    have h6 : 2 * (J : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hJ2
    have h7 : ((k + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 + i / N := by
      rw [div_le_iff₀ (by positivity)]
      have h8 : (1 + (i : ℝ) / N) * (2 * N) = 2 * N + 2 * i := by
        have h9 : (1 + (i : ℝ) / N) * (2 * N) = 2 * N + 2 * i * (N * (1 / N)) := by ring
        rw [h9, mul_one_div_cancel hN0.ne', mul_one]
      rw [h8]
      linarith only [h5, h6]
    linarith only [h7]
  -- all together
  have h5 := lateW_le h0 h1 hN hr J u k (univ.erase u)
  have h6 := mul_le_mul_of_nonneg_left (touchW_erase_le h0 h1 hN hr hk' hb u) (harmW_nonneg hN J (k + 1))
  have h7 : mis N ^ N ≤ mis N ^ (univ.erase u).card :=
    pow_le_pow_of_le_one hb0.le (mis_le_one N) (card_finset_fin_le _)
  have h8 := mul_le_mul_of_nonneg_right h7 (lateW_nonneg h0 J u (k + 1) (univ.erase u))
  have h9 : lateW w J u (k + 1) (univ.erase u) ≤
      mis N ^ i * harmW N J J * (2 * covW w (k + 1) univ * siteRate w u) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hb0 N)
    rw [h3] at h5 h6
    linarith only [h5, h6, h8]
  refine h9.trans (mul_le_mul_of_nonneg_right ?_ hc)
  exact mul_le_mul h4 h2 (harmW_nonneg hN J J) (Real.exp_pos _).le

/-- **The mean number of late sites** of a covering list. -/
private theorem late_mean_leW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {k : ℕ} (hk : 2 * N ≤ k + 1) (hk' : N ≤ k)
    (hb : 2 * mis N ^ (k - N) ≤ 1 / 2) :
    (randomEdges w h0 h1 (k + 1)).mean
        (fun S => covInd (Cover.rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) ≤
      4 * Real.exp (1 - ((k + 1 : ℕ) : ℝ) / (2 * N)) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) * covW w (k + 1) univ := by
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (1 - ((k + 1 : ℕ) : ℝ) / (2 * N)) * (1 + Real.log ((k + 1 : ℕ) : ℝ)) :=
    ⟨_, rfl⟩
  have h2 : ∀ u : Fin N, (randomEdges w h0 h1 (k + 1)).mean
      (fun S => covInd (Cover.rest univ S) * lateOne ((k + 1) / 2) u S) ≤
        A * (2 * covW w (k + 1) univ) * siteRate w u := by
    intro u
    have h3 : (randomEdges w h0 h1 (k + 1)).mean (fun S => covInd (Cover.rest univ S) * lateOne ((k + 1) / 2) u S) ≤
        (randomEdges w h0 h1 (k + 1)).mean
          (fun S => covInd (Cover.rest (univ.erase u) S) * lateOne ((k + 1) / 2) u S) :=
      RandomSchedule.mean_mono _ fun S => mul_le_mul_of_nonneg_right
        (covInd_antitone (Cover.rest_mono (erase_subset u univ) S)) (lateOne_nonneg _ u S)
    have h4 := lateW_erase_le h0 h1 hN hr hk hk' hb u
    rw [← hA] at h4
    have h5 := (h3.trans (mean_lateOne_leW h0 h1 _ u (k + 1) (univ.erase u))).trans h4
    linarith only [h5]
  have h3 : (randomEdges w h0 h1 (k + 1)).mean
      (fun S => covInd (Cover.rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) =
        ∑ u : Fin N, (randomEdges w h0 h1 (k + 1)).mean
          fun S => covInd (Cover.rest univ S) * lateOne ((k + 1) / 2) u S :=
    (congrArg (randomEdges w h0 h1 (k + 1)).mean (funext fun S => mul_sum _ _ _)).trans
      (RandomSchedule.mean_sum _ univ fun u S => covInd (Cover.rest univ S) * lateOne ((k + 1) / 2) u S)
  rw [h3]
  refine (sum_le_sum fun u _ => h2 u).trans (le_of_eq ?_)
  rw [← mul_sum, sum_siteRate h1, hA]
  ring

/-- **Almost all covering lists are good**, for one number of gates. -/
private theorem good_mass_leW (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (hN : 2 ≤ N)
    (hr : ∀ x, 1 / (N : ℝ) ≤ siteRate w x) {T : ℕ} {ε ξ : ℝ} (hε : 0 < ε) (hT : 2 * N ≤ T)
    (hb : 2 * mis N ^ (T - 1 - N) ≤ 1 / 2) (hN2 : 2 * (N : ℝ) ≤ ε * T)
    (hξ : 4 * Real.exp (1 - (T : ℝ) / (2 * N)) * (1 + Real.log T) ≤ ε * ξ) :
    (1 - ξ) * covW w T univ ≤ (randomEdges w h0 h1 T).mean fun S => good ε univ S := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hb
  have hJ : (N : ℝ) ≤ ε * (((k + 1) / 2 : ℕ) + 1) := by
    have h2 : k + 1 ≤ 2 * ((k + 1) / 2 + 1) := by omega
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((((k + 1) / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    linarith only [hN2, h4]
  have h2 := RandomSchedule.mean_mono (randomEdges w h0 h1 (k + 1))
    fun S => covInd_le_good hε hJ (univ : Finset (Fin N)) S
  rw [RandomSchedule.mean_add, RandomSchedule.mean_const_mul, mean_restW h0 h1 (k + 1) univ] at h2
  have h3 := late_mean_leW h0 h1 hN hr hT (by omega) hb
  have h4 := h3.trans (mul_le_mul_of_nonneg_right hξ (covW_nonneg h0 (k + 1) univ))
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hε).le
  have h6 : ε⁻¹ * (ε * ξ * covW w (k + 1) univ) = ξ * covW w (k + 1) univ := by
    rw [mul_assoc, inv_mul_cancel_left₀ hε.ne']
  rw [h6] at h5
  have h7 : covW w (k + 1) univ ≤ (randomEdges w h0 h1 (k + 1)).mean (fun S => good ε univ S) +
      ε⁻¹ * (randomEdges w h0 h1 (k + 1)).mean
        (fun S => covInd (Cover.rest univ S) * ∑ u, lateOne ((k + 1) / 2) u S) := h2
  linarith only [h5, h7]

end Late

/-! ## Bad lists -/

/-- The covering lists that are not good have at most the fraction `δ` of the mass: `exists_good_mass` for general laws. -/
theorem exists_good_massW {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ (N T : ℕ) (w : Edge N → ℝ)
    (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1), N₀ ≤ N → (∀ x, 1 / (N : ℝ) ≤ siteRate w x) →
    1 / 4 * (N * Real.log N) ≤ T →
    (1 - δ) * covW w T univ ≤ (randomEdges w h0 h1 T).mean fun S => good ε univ S := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 80 * Real.exp 1 / (ε * δ) := ⟨_, rfl⟩
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hεδ.le
  have hε8 : 0 < 8 / ε := by positivity
  refine ⟨max 3 ⌈Real.exp (24 + 8 / ε + 16 * K)⌉₊, fun N T w h0 h1 hN hr hT => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < N := by linarith only [hN']
  have hlog : 24 + 8 / ε + 16 * K ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  -- the number of gates per site
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, (T : ℝ) / N = τ := ⟨_, rfl⟩
  have hTτ : (T : ℝ) = N * τ := ((div_eq_iff hN0.ne').1 hτ).trans (mul_comm _ _)
  have hτ1 : Real.log N / 4 ≤ τ := by
    rw [← hτ, le_div_iff₀ hN0]
    linarith only [hT]
  have hτ6 : 6 ≤ τ := by linarith only [hτ1, hlog, hε8, hK0]
  have hτ0 : 0 < τ := by linarith only [hτ6]
  have hT6 : 6 * (N : ℝ) ≤ T := by
    have h2 := mul_le_mul_of_nonneg_left hτ6 hN0.le
    linarith only [h2, hTτ]
  have hT6' : 6 * N ≤ T := by exact_mod_cast hT6
  refine good_mass_leW h0 h1 (by omega) hr hε (by omega) ?_ ?_ ?_
  · -- missing one site
    have h2 : 4 * N ≤ T - 1 - N := by omega
    have h3 : mis N ^ (T - 1 - N) ≤ Real.exp (-4) := by
      refine (mis_pow_le (by omega) _).trans (Real.exp_le_exp.2 ?_)
      have h4 : 4 * (N : ℝ) ≤ ((T - 1 - N : ℕ) : ℝ) := by exact_mod_cast h2
      have h5 : 4 ≤ ((T - 1 - N : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN0]
        exact h4
      linarith only [h5]
    have h4 : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h5 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      have h6 := Real.add_one_le_exp (4 : ℝ)
      rw [h5]
      linarith only [h6]
    linarith only [h3, h4]
  · -- the first half of the list
    have h2 : 2 / ε ≤ τ := by
      have h3 : 8 / ε = 4 * (2 / ε) := by ring
      linarith only [hτ1, hlog, h3, hK0]
    rw [div_le_iff₀ hε] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hN0.le
    rw [hTτ]
    linarith only [h3]
  · -- the late sites
    have hτ2 : (T : ℝ) / (2 * N) = τ / 2 := by
      rw [← hτ, div_div, mul_comm (N : ℝ) 2]
    rw [hτ2]
    have h2 : Real.log T ≤ 5 * τ := by
      rw [hTτ, Real.log_mul hN0.ne' hτ0.ne']
      have := Real.log_le_sub_one_of_pos hτ0
      linarith only [this, hτ1]
    have h3 : 1 + Real.log T ≤ 20 * Real.exp (τ / 4) := by
      have := Real.add_one_le_exp (τ / 4)
      linarith only [this, h2]
    have h4 : Real.exp (1 - τ / 2) = Real.exp 1 * (Real.exp (-(τ / 4)) * Real.exp (-(τ / 4))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h5 : Real.exp (-(τ / 4)) * Real.exp (τ / 4) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h6 : K * Real.exp (-(τ / 4)) ≤ 1 := by
      have h7 : K ≤ Real.exp (τ / 4) := by
        have := Real.add_one_le_exp (τ / 4)
        linarith only [this, hτ1, hlog, hε8]
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(τ / 4))).le
      linarith only [h8, h5]
    have h7 : 80 * Real.exp 1 = K * (ε * δ) := by
      rw [hK, div_mul_cancel₀ _ hεδ.ne']
    have h8 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (1 - τ / 2)).le)
    have h9 : 4 * Real.exp (1 - τ / 2) * (20 * Real.exp (τ / 4)) = 80 * Real.exp 1 * Real.exp (-(τ / 4)) := by
      rw [h4]
      linear_combination 80 * Real.exp 1 * Real.exp (-(τ / 4)) * h5
    have h10 := mul_le_mul_of_nonneg_left h6 hεδ.le
    rw [h9, h7] at h8
    linarith only [h8, h10]

/-- **The law conditioned to touch every site is a policy.** -/
theorem coverPolicy : CoverPolicy := by
  intro ε δ hε hε1 hδ
  obtain ⟨N₀, hN₀⟩ := exists_good_massW hε hδ
  refine ⟨max N₀ (max 1 ⌈Real.exp 4⌉₊), fun N T w h0 h1 hN hr hT => ?_⟩
  have hN1 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : ⌈Real.exp 4⌉₊ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog : 4 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN2)
  have hNT : N ≤ T := by
    have h2 := mul_le_mul_of_nonneg_left hlog hN0.le
    have h3 : (N : ℝ) ≤ T := by linarith only [h2, hT]
    exact_mod_cast h3
  have hr0 : ∀ x, 0 < siteRate w x := fun x => (by positivity : 0 < 1 / (N : ℝ)).trans_le (hr x)
  have hU : (univ : Finset (Fin N)).card ≤ T := (card_finset_fin_le _).trans hNT
  have hpos : 0 < covW w T univ := covW_pos h0 h1 hr0 hU
  have hgood : ∀ f : List (Edge N) → ℝ, (randomEdges w h0 h1 T).mean (fun S => good ε univ S * f S) =
      covW w T univ * polMean (tiltPolicy ε w) 0 T univ f := fun f => mean_good_eq h0 h1 hr0 hε hε1 T univ hU f
  refine ⟨isPolicy_tilt h0 h1 hε hε1 hN1 hr, ?_, hpos, hgood, ?_⟩
  · refine Eq.trans ?_ (mean_restW h0 h1 T univ)
    exact congrArg (randomEdges w h0 h1 T).mean (funext fun S => (congrArg covInd (Cover.rest_univ S)).symm)
  · have h2 := hN₀ N T w h0 h1 ((le_max_left _ _).trans hN) hr hT
    have h3 : (randomEdges w h0 h1 T).mean (fun S => good ε univ S) =
        covW w T univ * polMean (tiltPolicy ε w) 0 T univ fun _ => 1 := by
      rw [← hgood fun _ => 1]
      exact congrArg (randomEdges w h0 h1 T).mean (funext fun S => (mul_one _).symm)
    rw [h3, mul_comm] at h2
    exact le_of_mul_le_mul_left h2 hpos

end StrongDesign.HubGraph

end
