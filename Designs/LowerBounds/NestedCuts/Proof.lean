import LowerBounds.NestedCuts.Statement
import StrongKDesign.Operational.Graph
import StrongKDesign.RandomEdge.Matched.ConeLower
import StrongKDesign.RandomEdge.Matched.Convert

/-!
# Nested-cuts lower bound for random edges: proofs

The statements are in `LowerBounds/NestedCuts/Statement.lean`.

By `ConeLower.cone_error_lower`, a `(1, 1)` error at most `1/4` forces the light cone of `x` to contain `y` with
probability at least `1/4`. Let `M` be the largest level of a site in the light cone. One gate raises `M` by at most
`1`, and only if it joins the levels `M` and `M + 1`. So for a nondecreasing `F` one gate raises the expectation of
`F M` by at most `levelW w f M * (F (M + 1) - F M)` (`sum_level_step_le`).

* Uniform bound: take `F M = min (M - f x) (f y - f x)`. Its expectation grows by at most `b` per gate, and it equals
  `f y - f x` when the light cone contains `y`.
* Sum bound: take `F M = ∏_{f x ≤ i < min M (f y)} (1 + s / b i)` with `s = 8 / ∑_i (1 / b i)`. Its expectation grows
  by at most a factor `1 + s` per gate, and `F ≥ 1 + s ∑_i (1 / b i) = 9` when the light cone contains `y`.

## Main results

* `nestedCuts_uniform : NestedCutsUniform`
* `nestedCuts_sum : NestedCutsSum`
* `nestedCuts_graph_uniform : NestedCutsGraphUniform`
* `nestedCuts_graph_sum : NestedCutsGraphSum`
* `nestedCuts_design : NestedCutsDesign`
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign StrongKDesign.ConeLower

namespace NestedCutsProof

variable {n q : ℕ}

/-! ## Expectations along the light cone -/

/-- The expectation over `T + 1` gates, split into the first gate and the other `T`. -/
theorem sum_coneSites_succ (w : Edge n → ℝ) (Ψ : Finset (Fin n) → ℝ) (T : ℕ) (C : Finset (Fin n)) :
    ∑ S : Fin (T + 1) → Edge n, schedWeight w S * Ψ (coneSites S C) =
      ∑ e, w e * ∑ S : Fin T → Edge n, schedWeight w S * Ψ (coneSites S (lcStep e C)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hc : (Fin.consEquiv (fun _ : Fin (T + 1) => Edge n)) (e, S) = Fin.cons e S := rfl
  rw [hc, schedWeight_succ]
  simp only [coneSites, Fin.cons_zero, Fin.cons_succ]
  ring

/-- If one gate adds at most `c` to the expectation of `Ψ`, then `T` gates add at most `c T`. -/
theorem sum_coneSites_le_add {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1)
    {Ψ : Finset (Fin n) → ℝ} {c : ℝ} (hstep : ∀ C, ∑ e, w e * Ψ (lcStep e C) ≤ Ψ C + c) :
    ∀ (T : ℕ) (C : Finset (Fin n)), ∑ S : Fin T → Edge n, schedWeight w S * Ψ (coneSites S C) ≤ Ψ C + c * T := by
  intro T
  induction T with
  | zero =>
    intro C
    simp [schedWeight, coneSites]
  | succ T ih =>
    intro C
    rw [sum_coneSites_succ]
    calc ∑ e, w e * ∑ S : Fin T → Edge n, schedWeight w S * Ψ (coneSites S (lcStep e C))
        ≤ ∑ e, w e * (Ψ (lcStep e C) + c * T) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _) (hw0 e)
      _ = ∑ e, w e * Ψ (lcStep e C) + c * T := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
      _ ≤ Ψ C + c * (T + 1 : ℕ) := by
          have := hstep C
          push_cast
          linarith

/-- If one gate multiplies the expectation of `Ψ` by at most `a`, then `T` gates multiply it by at most `a ^ T`. -/
theorem sum_coneSites_le_mul {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {Ψ : Finset (Fin n) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ C, ∑ e, w e * Ψ (lcStep e C) ≤ a * Ψ C) :
    ∀ (T : ℕ) (C : Finset (Fin n)), ∑ S : Fin T → Edge n, schedWeight w S * Ψ (coneSites S C) ≤ a ^ T * Ψ C := by
  intro T
  induction T with
  | zero =>
    intro C
    simp [schedWeight, coneSites]
  | succ T ih =>
    intro C
    rw [sum_coneSites_succ]
    calc ∑ e, w e * ∑ S : Fin T → Edge n, schedWeight w S * Ψ (coneSites S (lcStep e C))
        ≤ ∑ e, w e * (a ^ T * Ψ (lcStep e C)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih _) (hw0 e)
      _ = a ^ T * ∑ e, w e * Ψ (lcStep e C) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ a ^ T * (a * Ψ C) := mul_le_mul_of_nonneg_left (hstep C) (pow_nonneg ha T)
      _ = a ^ (T + 1) * Ψ C := by ring

/-! ## The largest level in the light cone -/

/-- One gate keeps the largest level of `C`, or it joins that level to the next one and raises the largest level by
`1`. -/
theorem sup_lcStep {f : Fin n → ℕ} {e : Edge n} (h1 : f e.1.1 ≤ f e.1.2 + 1) (h2 : f e.1.2 ≤ f e.1.1 + 1)
    (C : Finset (Fin n)) :
    (lcStep e C).sup f = C.sup f ∨ (JoinsLevels f (C.sup f) e ∧ (lcStep e C).sup f = C.sup f + 1) := by
  by_cases h : e.1.1 ∈ C ∨ e.1.2 ∈ C
  · rw [lcStep_pos h, Finset.sup_insert, Finset.sup_insert]
    unfold JoinsLevels
    rcases h with h | h <;> have := Finset.le_sup (f := f) h <;> omega
  · rw [lcStep_neg h]
    exact Or.inl rfl

/-- **Drift of the largest level.** For nondecreasing `F`, one gate raises the expectation of `F` of the largest
level `m` in the light cone by at most `levelW w f m * (F (m + 1) - F m)`. -/
theorem sum_level_step_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {f : Fin n → ℕ}
    (hf : IsStepFn w f) {F : ℕ → ℝ} (hF : Monotone F) (C : Finset (Fin n)) :
    ∑ e, w e * F ((lcStep e C).sup f) ≤
      F (C.sup f) + levelW w f (C.sup f) * (F (C.sup f + 1) - F (C.sup f)) := by
  set m := C.sup f with hm
  have hD : 0 ≤ F (m + 1) - F m := sub_nonneg.2 (hF (Nat.le_succ m))
  have h : ∀ e, w e * F ((lcStep e C).sup f) ≤
      w e * F m + (if JoinsLevels f m e then w e else 0) * (F (m + 1) - F m) := by
    intro e
    by_cases he : w e = 0
    · simp [he]
    rcases sup_lcStep (hf e he).1 (hf e he).2 C with h | ⟨hj, h⟩
    · rw [h, ← hm]
      refine le_add_of_nonneg_right (mul_nonneg ?_ hD)
      split_ifs
      exacts [hw0 e, le_rfl]
    · rw [← hm] at h hj
      rw [h, ite_eq_left hj]
      exact le_of_eq (by ring)
  refine (Finset.sum_le_sum fun e _ => h e).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul]
  rfl

/-- If `F (f y) ≥ v` and `F ≥ 0` is nondecreasing, then `v` times the probability that the light cone of `x` contains
`y` is at most the expectation of `F` of its largest level. -/
theorem reach_mul_le {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {f : Fin n → ℕ} {F : ℕ → ℝ} (hF : Monotone F)
    (hF0 : ∀ m, 0 ≤ F m) (T : ℕ) (x y : Fin n) {v : ℝ} (hv : v ≤ F (f y)) :
    (∑ S : Fin T → Edge n, schedWeight w S * if y ∈ coneSites S {x} then 1 else 0) * v ≤
      ∑ S : Fin T → Edge n, schedWeight w S * F ((coneSites S {x}).sup f) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (schedWeight_nonneg w hw0 S)
  split_ifs with hy
  · rw [one_mul]
    exact hv.trans (hF (Finset.le_sup hy))
  · rw [zero_mul]
    exact hF0 _

/-- A `(1, 1)` error at most `1/4` forces the light cone of `x` to contain `y` with probability at least `1/4`. -/
theorem quarter_le_reach (hq : 2 ≤ q) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ} {ε : ℝ}
    (hε4 : ε ≤ 1 / 4) (hε : ParErrLe (iidLawW n q w T) 1 1 ε) (x y : Fin n) :
    1 / 4 ≤ ∑ S : Fin T → Edge n, schedWeight w S * if y ∈ coneSites S {x} then 1 else 0 := by
  have : NeZero q := ⟨by omega⟩
  have h := cone_error_lower hq hw0 hw1 hε x y
  have hq2 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  linarith

/-! ## The product potential -/

/-- `1 + ∑ a_i ≤ ∏ (1 + a_i)` for nonnegative `a_i`. -/
theorem one_add_sum_le_prod (I : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ i ∈ I, 0 ≤ a i) :
    1 + ∑ i ∈ I, a i ≤ ∏ i ∈ I, (1 + a i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self _ _)
    have haI : ∀ i ∈ I, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ I, a i := Finset.sum_nonneg haI
    have h := mul_le_mul_of_nonneg_left (ih haI) (by linarith : 0 ≤ 1 + a j)
    have := mul_nonneg haj hs
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    linarith

/-! ## Uniformly random edges of a graph -/

/-- The weight of the pairs between two levels is at most the number of edges between them divided by `E`. -/
theorem levelW_reW_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (i : ℕ) :
    levelW (reW G) f i ≤ (levelE G f i : ℝ) / reE G := by
  set A := (reEdges G).filter fun e => JoinsLevels f i e with hA
  have hsw : ∀ e : Edge n, JoinsLevels f i (edgeSwap e) ↔ JoinsLevels f i e := by
    intro e
    unfold JoinsLevels edgeSwap
    simp only
    tauto
  have hsub : (univ.filter fun e : Edge n => JoinsLevels f i e ∧ G.Adj e.1.1 e.1.2) ⊆ A ∪ A.image edgeSwap := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne e.2 with h | h
    · left
      simp only [hA, reEdges, mem_filter, mem_univ, true_and]
      exact ⟨⟨h, he.2⟩, he.1⟩
    · right
      rw [Finset.mem_image]
      refine ⟨edgeSwap e, ?_, rfl⟩
      simp only [hA, reEdges, mem_filter, mem_univ, true_and]
      exact ⟨⟨h, he.2.symm⟩, (hsw e).2 he.1⟩
  have hcard : (univ.filter fun e : Edge n => JoinsLevels f i e ∧ G.Adj e.1.1 e.1.2).card ≤ 2 * levelE G f i := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 : (A.image edgeSwap).card ≤ A.card := Finset.card_image_le
    have h2 : levelE G f i = A.card := rfl
    omega
  have h1 : ∀ e, (if JoinsLevels f i e then reW G e else 0) =
      if JoinsLevels f i e ∧ G.Adj e.1.1 e.1.2 then 1 / (2 * (reE G : ℝ)) else 0 := by
    intro e
    unfold reW
    by_cases hj : JoinsLevels f i e <;> simp [hj]
  unfold levelW
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : (levelE G f i : ℝ) / reE G = ((2 * levelE G f i : ℕ) : ℝ) * (1 / (2 * (reE G : ℝ))) := by
    rcases eq_or_ne (reE G : ℝ) 0 with h | h
    · simp [h]
    · push_cast
      field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- A level function of the graph is a step function for the uniform edge weights. -/
theorem isStepFn_reW {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {f : Fin n → ℕ}
    (hf : ∀ u v, G.Adj u v → f u ≤ f v + 1) : IsStepFn (reW G) f := by
  intro e he
  have h : G.Adj e.1.1 e.1.2 := by
    by_contra h
    exact he (by simp [reW, h])
  exact ⟨hf _ _ h, hf _ _ h.symm⟩

end NestedCutsProof

open NestedCutsProof

/-- **Nested cuts, one bound for all levels**: `T ≥ (f y - f x) / (4 b)`. -/
theorem nestedCuts_uniform : NestedCutsUniform := by
  intro n q T w f b ε x y hq hw0 hw1 hf hb hcut hε4 hε
  set D : ℕ := f y - f x with hD
  set F : ℕ → ℝ := fun m => ((min (m - f x) D : ℕ) : ℝ) with hFdef
  have hF : Monotone F := fun a c h => by
    simp only [hFdef]
    exact_mod_cast (by omega : min (a - f x) D ≤ min (c - f x) D)
  have hstep : ∀ C : Finset (Fin n), ∑ e, w e * F ((lcStep e C).sup f) ≤ F (C.sup f) + b := by
    intro C
    refine (sum_level_step_le hw0 hw1 hf hF C).trans (add_le_add le_rfl ?_)
    set m := C.sup f
    by_cases hm : m ∈ Finset.Ico (f x) (f y)
    · have h1 : F (m + 1) - F m ≤ 1 := by
        have : F (m + 1) ≤ F m + 1 := by
          simp only [hFdef]
          exact_mod_cast (by omega : min (m + 1 - f x) D ≤ min (m - f x) D + 1)
        linarith
      have h0 : 0 ≤ levelW w f m := Finset.sum_nonneg fun e _ => by
        split_ifs
        exacts [hw0 e, le_rfl]
      exact (mul_le_mul_of_nonneg_left h1 h0).trans (by rw [mul_one]; exact hcut m hm)
    · have h1 : F (m + 1) = F m := by
        rw [Finset.mem_Ico] at hm
        simp only [hFdef]
        exact_mod_cast (by omega : min (m + 1 - f x) D = min (m - f x) D)
      rw [h1, sub_self, mul_zero]
      exact hb.le
  have h1 := sum_coneSites_le_add (Ψ := fun C => F (C.sup f)) hw0 hw1 hstep T {x}
  have h0 : F (({x} : Finset (Fin n)).sup f) = 0 := by simp [hFdef]
  have h2 := reach_mul_le hw0 (f := f) hF (fun m => Nat.cast_nonneg _) T x y (v := (D : ℝ)) (by
    simp only [hFdef]
    exact_mod_cast (by omega : D ≤ min (f y - f x) D))
  have h3 := mul_le_mul_of_nonneg_right (quarter_le_reach hq hw0 hw1 hε4 hε x y) (Nat.cast_nonneg (α := ℝ) D)
  rw [h0, zero_add] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Nested cuts, sum form**: `T ≥ (1/10) ∑_{f x ≤ i < f y} 1 / b i`. -/
theorem nestedCuts_sum : NestedCutsSum := by
  intro n q T w f b ε x y hq hw0 hw1 hf hb hcut hε4 hε
  set H : ℝ := ∑ i ∈ Finset.Ico (f x) (f y), 1 / b i with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i hi => (one_div_pos.2 (hb i hi)).le
  rcases hH0.eq_or_lt with h | hHpos
  · rw [← h, mul_zero]
    exact Nat.cast_nonneg _
  set s : ℝ := 8 / H with hs
  have hs0 : 0 < s := div_pos (by norm_num) hHpos
  have hfac : ∀ i ∈ Finset.Ico (f x) (f y), 0 ≤ s / b i := fun i hi => (div_pos hs0 (hb i hi)).le
  set F : ℕ → ℝ := fun m => ∏ i ∈ Finset.Ico (f x) (min m (f y)), (1 + s / b i) with hFdef
  have hsub : ∀ m, Finset.Ico (f x) (min m (f y)) ⊆ Finset.Ico (f x) (f y) := fun m =>
    Finset.Ico_subset_Ico le_rfl (min_le_right _ _)
  have h1le : ∀ m, ∀ i ∈ Finset.Ico (f x) (min m (f y)), 1 ≤ 1 + s / b i := fun m i hi =>
    le_add_of_nonneg_right (hfac i (hsub m hi))
  have hF0 : ∀ m, 0 ≤ F m := fun m => Finset.prod_nonneg fun i hi => zero_le_one.trans (h1le m i hi)
  have hF : Monotone F := fun a c h => by
    have hac := Finset.Ico_subset_Ico (le_refl (f x)) (min_le_min_right (f y) h)
    simp only [hFdef]
    rw [← Finset.prod_sdiff hac]
    refine le_mul_of_one_le_left (hF0 a) ?_
    exact Finset.prod_induction _ (fun r : ℝ => 1 ≤ r) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i hi => h1le c i (Finset.mem_sdiff.1 hi).1
  have hstep : ∀ C : Finset (Fin n), ∑ e, w e * F ((lcStep e C).sup f) ≤ (1 + s) * F (C.sup f) := by
    intro C
    refine (sum_level_step_le hw0 hw1 hf hF C).trans ?_
    set m := C.sup f
    rw [add_mul, one_mul]
    refine add_le_add le_rfl ?_
    by_cases hm : m ∈ Finset.Ico (f x) (f y)
    · have hbm := hb m hm
      have hm' := Finset.mem_Ico.1 hm
      have h1 : F (m + 1) = F m * (1 + s / b m) := by
        simp only [hFdef]
        rw [min_eq_left (by omega : m + 1 ≤ f y), min_eq_left (by omega : m ≤ f y),
          Finset.prod_Ico_succ_top hm'.1]
      have h2 : F (m + 1) - F m = F m * (s / b m) := by rw [h1]; ring
      rw [h2]
      refine (mul_le_mul_of_nonneg_right (hcut m hm) (mul_nonneg (hF0 m) (hfac m hm))).trans (le_of_eq ?_)
      field_simp
    · have h1 : F (m + 1) = F m := by
        rw [Finset.mem_Ico] at hm
        simp only [hFdef]
        rcases lt_or_ge m (f x) with h | h
        · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
        · rw [min_eq_right (by omega : f y ≤ m + 1), min_eq_right (by omega : f y ≤ m)]
      rw [h1, sub_self, mul_zero]
      exact mul_nonneg hs0.le (hF0 m)
  have h1 := sum_coneSites_le_mul (Ψ := fun C => F (C.sup f)) hw0 (by linarith : 0 ≤ 1 + s) hstep T {x}
  have h0 : F (({x} : Finset (Fin n)).sup f) = 1 := by
    simp only [hFdef, Finset.sup_singleton]
    rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]
  have h9 : 9 ≤ F (f y) := by
    have h := one_add_sum_le_prod (Finset.Ico (f x) (f y)) hfac
    have hsum : ∑ i ∈ Finset.Ico (f x) (f y), s / b i = 8 := by
      have : ∀ i, s / b i = s * (1 / b i) := fun i => by ring
      simp only [this, ← Finset.mul_sum, ← hH]
      rw [hs, div_mul_cancel₀ _ hHpos.ne']
    rw [hsum] at h
    simp only [hFdef, min_self]
    linarith
  have h2 := reach_mul_le hw0 (f := f) hF hF0 T x y h9
  have h3 := quarter_le_reach hq hw0 hw1 hε4 hε x y
  rw [h0, mul_one] at h1
  have h4 : 9 / 4 ≤ (1 + s) ^ T := by linarith
  have h5 : (1 + s) ^ T ≤ Real.exp (s * T) := by
    have h := Real.add_one_le_exp s
    calc (1 + s) ^ T ≤ Real.exp s ^ T := pow_le_pow_left₀ (by linarith) (by linarith) T
      _ = Real.exp (s * T) := by rw [← Real.exp_nat_mul, mul_comm]
  have h6 : Real.exp (4 / 5) ≤ 9 / 4 := by
    have h := Real.exp_bound' (x := 4 / 5) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h7 : 4 / 5 ≤ s * T := Real.exp_le_exp.1 (h6.trans (h4.trans h5))
  rw [hs, div_mul_eq_mul_div, le_div_iff₀ hHpos] at h7
  linarith

/-- **Nested cuts for uniformly random edges**: `T ≥ (E / (4 B)) (f y - f x)`. -/
theorem nestedCuts_graph_uniform : NestedCutsGraphUniform := by
  intro n q T G _ f B ε x y hq hB hf hcut hε4 hε
  rcases Nat.eq_zero_or_pos (reE G) with hE | hE
  · rw [hE]
    simp
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have h := nestedCuts_uniform n q T (reW G) f ((B : ℝ) / reE G) ε x y hq (reW_nonneg G) (sum_reW hE)
    (isStepFn_reW hf) (div_pos hBr hEr) (fun i hi => (levelW_reW_le G f i).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hcut i hi) hEr.le)) hε4 hε
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- **Nested cuts for uniformly random edges, sum form**: `T ≥ (E / 10) ∑_{f x ≤ i < f y} 1 / B i`. -/
theorem nestedCuts_graph_sum : NestedCutsGraphSum := by
  intro n q T G _ f B ε x y hq hf hB hcut hε4 hε
  rcases Nat.eq_zero_or_pos (reE G) with hE | hE
  · rw [hE]
    simp
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have h := nestedCuts_sum n q T (reW G) f (fun i => B i / reE G) ε x y hq (reW_nonneg G) (sum_reW hE)
    (isStepFn_reW hf) (fun i hi => div_pos (hB i hi) hEr) (fun i hi => (levelW_reW_le G f i).trans
      (div_le_div_of_nonneg_right (hcut i hi) hEr.le)) hε4 hε
  refine le_trans (le_of_eq ?_) h
  have : ∀ i, 1 / (B i / (reE G : ℝ)) = (reE G : ℝ) * (1 / B i) := fun i => by
    rw [one_div_div]
    ring
  simp only [this, ← Finset.mul_sum]
  ring

/-- **Nested cuts for strong designs**: the `(1, 1)` error is at most the strong `k`-error for `k ≥ 2`. -/
theorem nestedCuts_design : NestedCutsDesign := by
  intro n q k T G _ f B ε x y hq hk hf hB hcut hε4 hε
  exact nestedCuts_graph_sum n q T G f B ε x y hq hf hB hcut hε4
    (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hε 1 1 (by omega))

end StrongKDesign

end
