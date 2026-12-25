import Misc.Designs.BlockEquilibration.WallCost.Chars

/-!
# Wall paths and the entries of `M_W`

Lemma 1(a) of the note `BlockEquilibration/note/wall_cost.md` in the form used by Theorems 2 and 3:
the entry `M_{W^rev}(B, A)` is a sum over live walls through `W` (processed in list order) from `A` to `B` of
`β^{#crossings}`. We do not expand the sum; we bound it by its cheapest wall.

* `wcCycFrom W A B`: the least number of crossings of a persistent wall through `W` from `A` ending at `B`
  (`⊤` if there is none). `wc_mstarFrom_le_cycFrom : m*(W; A) ≤ wcCycFrom W A B`,
  `wc_exists_cycFrom_eq : ∃ B, wcCycFrom W A B = m*(W; A)`, `wc_cycFrom_ne_top_live` (the end of a wall is live).
* (P1) `wc_M_le_cycFrom : M_{W^rev}(B, A) ≤ 2^{|W|} β^{wcCycFrom W A B}` for live `B`;
  `wc_M_le_mstarFrom : M_{W^rev}(B, A) ≤ 2^{|W|} β^{m*(W; A)}` for live `B`.
* (P2) `wc_cycFrom_le_M : β^{wcCycFrom W A B} ≤ M_{W^rev}(B, A)`;
  `wc_exists_M_ge`: if `m*(W; A) < ⊤` some live `B` has `β^{m*(W; A)} ≤ M_{W^rev}(B, A)`.
* `wc_beta_pos`, `wc_beta_le_one`, `wc_beta_le_inv` (`β ≤ 1/q`).
-/

open Finset
open scoped Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-! ## `β` -/

theorem wc_beta_pos {q : ℝ} (hq : 1 < q) : 0 < beta q :=
  div_pos (by linarith) (by positivity)

theorem wc_beta_le_inv {q : ℝ} (hq : 1 < q) : beta q ≤ q⁻¹ := by
  unfold beta
  rw [div_le_iff₀ (by positivity)]
  have hq0 : 0 < q := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ hq0]
  nlinarith

theorem wc_beta_le_one {q : ℝ} (hq : 1 < q) : beta q ≤ 1 :=
  (wc_beta_le_inv hq).trans (inv_le_one_of_one_le₀ hq.le)

/-! ## Walls with a prescribed end -/

/-- The least number of crossings of a persistent wall through `W` (processed in list order) from `A` ending at
`B`; `⊤` if there is none. -/
def wcCycFrom : List (Gate n) → Finset (Fin n) → Finset (Fin n) → ℕ∞
  | [], A, B => if B = A ∧ IsLive A then 0 else ⊤
  | e :: W, A, B =>
    if IsLive A then
      if IsCross A e then
        1 + min (wcCycFrom W (A ∪ {e.fst, e.snd}) B) (wcCycFrom W (A \ {e.fst, e.snd}) B)
      else wcCycFrom W A B
    else ⊤

theorem wc_cycFrom_nil (A B : Finset (Fin n)) :
    wcCycFrom [] A B = if B = A ∧ IsLive A then 0 else ⊤ := rfl

theorem wc_cycFrom_cons (e : Gate n) (W : List (Gate n)) (A B : Finset (Fin n)) :
    wcCycFrom (e :: W) A B =
      if IsLive A then
        if IsCross A e then
          1 + min (wcCycFrom W (A ∪ {e.fst, e.snd}) B) (wcCycFrom W (A \ {e.fst, e.snd}) B)
        else wcCycFrom W A B
      else ⊤ := rfl

theorem wc_cycFrom_of_not_live {A : Finset (Fin n)} (h : ¬ IsLive A) (W : List (Gate n))
    (B : Finset (Fin n)) : wcCycFrom W A B = ⊤ := by
  cases W with
  | nil => simp [wc_cycFrom_nil, h]
  | cons e W => simp [wc_cycFrom_cons, h]

theorem wc_cycFrom_cross {e : Gate n} {W : List (Gate n)} {A : Finset (Fin n)} (B : Finset (Fin n))
    (hA : IsLive A) (hc : IsCross A e) :
    wcCycFrom (e :: W) A B =
      1 + min (wcCycFrom W (A ∪ {e.fst, e.snd}) B) (wcCycFrom W (A \ {e.fst, e.snd}) B) := by
  simp [wc_cycFrom_cons, hA, hc]

theorem wc_cycFrom_not_cross {e : Gate n} {W : List (Gate n)} {A : Finset (Fin n)} (B : Finset (Fin n))
    (hA : IsLive A) (hc : ¬ IsCross A e) : wcCycFrom (e :: W) A B = wcCycFrom W A B := by
  simp [wc_cycFrom_cons, hA, hc]

theorem wc_mstarFrom_le_cycFrom (W : List (Gate n)) (A B : Finset (Fin n)) :
    mstarFrom W A ≤ wcCycFrom W A B := by
  induction W generalizing A with
  | nil =>
    by_cases h : B = A ∧ IsLive A
    · simp [wc_cycFrom_nil, h]
    · simp only [wc_cycFrom_nil, h, ite_false]; exact le_top
  | cons e W ih =>
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · rw [mstarFrom_cons_cross hA hc, wc_cycFrom_cross B hA hc]
        gcongr <;> exact ih _
      · rw [mstarFrom_cons_not_cross hA hc, wc_cycFrom_not_cross B hA hc]
        exact ih A
    · rw [wc_cycFrom_of_not_live hA]; exact le_top

/-- The end of a wall is live. -/
theorem wc_cycFrom_ne_top_live {W : List (Gate n)} {A B : Finset (Fin n)} (h : wcCycFrom W A B ≠ ⊤) :
    IsLive B := by
  induction W generalizing A with
  | nil =>
    rw [wc_cycFrom_nil] at h
    split_ifs at h with h1
    · exact h1.1 ▸ h1.2
    · exact absurd rfl h
  | cons e W ih =>
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · rw [wc_cycFrom_cross B hA hc] at h
        rcases le_total (wcCycFrom W (A ∪ {e.fst, e.snd}) B) (wcCycFrom W (A \ {e.fst, e.snd}) B)
          with h' | h'
        · rw [min_eq_left h'] at h
          exact ih (fun h0 => h (by rw [h0, add_top]))
        · rw [min_eq_right h'] at h
          exact ih (fun h0 => h (by rw [h0, add_top]))
      · rw [wc_cycFrom_not_cross B hA hc] at h
        exact ih h
    · exact absurd (wc_cycFrom_of_not_live hA _ _) h

theorem wc_exists_cycFrom_eq (W : List (Gate n)) (A : Finset (Fin n)) :
    ∃ B, wcCycFrom W A B = mstarFrom W A := by
  induction W generalizing A with
  | nil =>
    by_cases hA : IsLive A
    · exact ⟨A, by simp [wc_cycFrom_nil, hA]⟩
    · exact ⟨A, by simp [wc_cycFrom_nil, hA]⟩
  | cons e W ih =>
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · obtain ⟨B1, h1⟩ := ih (A ∪ {e.fst, e.snd})
        obtain ⟨B2, h2⟩ := ih (A \ {e.fst, e.snd})
        rw [mstarFrom_cons_cross hA hc]
        rcases le_total (mstarFrom W (A ∪ {e.fst, e.snd})) (mstarFrom W (A \ {e.fst, e.snd})) with h | h
        · refine ⟨B1, ?_⟩
          rw [wc_cycFrom_cross B1 hA hc, h1, min_eq_left h,
            min_eq_left (h.trans (wc_mstarFrom_le_cycFrom _ _ _))]
        · refine ⟨B2, ?_⟩
          rw [wc_cycFrom_cross B2 hA hc, h2, min_eq_right h,
            min_eq_right (h.trans (wc_mstarFrom_le_cycFrom _ _ _))]
      · obtain ⟨B, hB⟩ := ih A
        exact ⟨B, by rw [wc_cycFrom_not_cross B hA hc, mstarFrom_cons_not_cross hA hc, hB]⟩
    · exact ⟨A, by rw [wc_cycFrom_of_not_live hA, mstarFrom_of_not_live hA]⟩

/-! ## One gate at the start of the processing order -/

theorem wc_schedCharMat_rev_cons (q : ℝ) (g : Gate n) (W : List (Gate n)) (B A : Finset (Fin n)) :
    schedCharMat q (g :: W).reverse B A = ∑ V, schedCharMat q W.reverse B V * charMat q g V A := by
  rw [List.reverse_cons, schedCharMat_append, schedCharMat_singleton, Matrix.mul_apply]

theorem wc_sum_charMat_cross (q : ℝ) {g : Gate n} {A : Finset (Fin n)} (hc : IsCross A g)
    (f : Finset (Fin n) → ℝ) :
    ∑ V, f V * charMat q g V A = beta q * (f (A \ {g.fst, g.snd}) + f (A ∪ {g.fst, g.snd})) := by
  simp only [charMat, hc, ite_true, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  ring

theorem wc_sum_charMat_not_cross (q : ℝ) {g : Gate n} {A : Finset (Fin n)} (hc : ¬ IsCross A g)
    (f : Finset (Fin n) → ℝ) : ∑ V, f V * charMat q g V A = f A := by
  simp [charMat, hc]

/-! ## (P1) and (P2) -/

/-- (P1): `M_{W^rev}(B, A) ≤ 2^{|W|} β^{wcCycFrom W A B}` for live `B`. -/
theorem wc_M_le_cycFrom {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (A : Finset (Fin n))
    {B : Finset (Fin n)} (hB : IsLive B) :
    schedCharMat q W.reverse B A ≤ 2 ^ W.length * epow (beta q) (wcCycFrom W A B) := by
  have hβ0 := wc_beta_nonneg hq
  have hβ1 := wc_beta_le_one hq
  induction W generalizing A with
  | nil =>
    simp only [List.reverse_nil, schedCharMat_nil, Matrix.one_apply, List.length_nil, pow_zero,
      one_mul, wc_cycFrom_nil]
    by_cases h : B = A
    · subst h; simp [hB]
    · simp only [h, ite_false]; exact epow_nonneg hβ0 _
  | cons g W ih =>
    by_cases hA : IsLive A
    swap
    · have hne : B ≠ A := fun h => hA (h ▸ hB)
      simp only [schedCharMat_of_not_live q hA, hne, ite_false]
      exact mul_nonneg (by positivity) (epow_nonneg hβ0 _)
    rw [wc_schedCharMat_rev_cons]
    by_cases hc : IsCross A g
    · rw [wc_sum_charMat_cross q hc, wc_cycFrom_cross B hA hc, epow_one_add, List.length_cons, pow_succ]
      have i1 := ih (A \ {g.fst, g.snd})
      have i2 := ih (A ∪ {g.fst, g.snd})
      set m1 := wcCycFrom W (A \ {g.fst, g.snd}) B
      set m2 := wcCycFrom W (A ∪ {g.fst, g.snd}) B
      have e1 : epow (beta q) m1 ≤ epow (beta q) (min m2 m1) := by
        rw [epow_min hβ0 hβ1]; exact le_max_right _ _
      have e2 : epow (beta q) m2 ≤ epow (beta q) (min m2 m1) := by
        rw [epow_min hβ0 hβ1]; exact le_max_left _ _
      have hp : (0 : ℝ) ≤ 2 ^ W.length := by positivity
      have j1 := mul_le_mul_of_nonneg_left e1 hp
      have j2 := mul_le_mul_of_nonneg_left e2 hp
      have hsum : schedCharMat q W.reverse B (A \ {g.fst, g.snd}) +
          schedCharMat q W.reverse B (A ∪ {g.fst, g.snd}) ≤
          2 ^ W.length * 2 * epow (beta q) (min m2 m1) := by linarith
      calc beta q * (schedCharMat q W.reverse B (A \ {g.fst, g.snd}) +
            schedCharMat q W.reverse B (A ∪ {g.fst, g.snd}))
          ≤ beta q * (2 ^ W.length * 2 * epow (beta q) (min m2 m1)) :=
            mul_le_mul_of_nonneg_left hsum hβ0
        _ = 2 ^ W.length * 2 * (beta q * epow (beta q) (min m2 m1)) := by ring
    · rw [wc_sum_charMat_not_cross q hc, wc_cycFrom_not_cross B hA hc, List.length_cons, pow_succ]
      have h1 := ih A
      have h2 : 0 ≤ 2 ^ W.length * epow (beta q) (wcCycFrom W A B) :=
        mul_nonneg (by positivity) (epow_nonneg hβ0 _)
      linarith

/-- (P2): `β^{wcCycFrom W A B} ≤ M_{W^rev}(B, A)`. -/
theorem wc_cycFrom_le_M {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (A B : Finset (Fin n)) :
    epow (beta q) (wcCycFrom W A B) ≤ schedCharMat q W.reverse B A := by
  have hβ0 := wc_beta_nonneg hq
  have hβ1 := wc_beta_le_one hq
  induction W generalizing A with
  | nil =>
    simp only [List.reverse_nil, schedCharMat_nil, Matrix.one_apply, wc_cycFrom_nil]
    by_cases h : B = A ∧ IsLive A
    · simp only [h, and_self, ite_true, epow_zero, le_refl]
    · simp only [h, ite_false, epow_top]; split_ifs <;> norm_num
  | cons g W ih =>
    by_cases hA : IsLive A
    swap
    · rw [wc_cycFrom_of_not_live hA, epow_top]; exact schedCharMat_nonneg hq _ _ _
    rw [wc_schedCharMat_rev_cons]
    by_cases hc : IsCross A g
    · rw [wc_sum_charMat_cross q hc, wc_cycFrom_cross B hA hc, epow_one_add, epow_min hβ0 hβ1]
      apply mul_le_mul_of_nonneg_left _ hβ0
      have i1 := ih (A \ {g.fst, g.snd})
      have i2 := ih (A ∪ {g.fst, g.snd})
      have n1 := schedCharMat_nonneg hq W.reverse B (A \ {g.fst, g.snd})
      have n2 := schedCharMat_nonneg hq W.reverse B (A ∪ {g.fst, g.snd})
      exact max_le (by linarith) (by linarith)
    · rw [wc_sum_charMat_not_cross q hc, wc_cycFrom_not_cross B hA hc]
      exact ih A

/-- `M_{W^rev}(B, A) ≤ 2^{|W|} β^{m*(W; A)}` for live `B`. -/
theorem wc_M_le_mstarFrom {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (A : Finset (Fin n))
    {B : Finset (Fin n)} (hB : IsLive B) :
    schedCharMat q W.reverse B A ≤ 2 ^ W.length * epow (beta q) (mstarFrom W A) :=
  (wc_M_le_cycFrom hq W A hB).trans (mul_le_mul_of_nonneg_left
    (epow_anti (wc_beta_nonneg hq) (wc_beta_le_one hq) (wc_mstarFrom_le_cycFrom W A B)) (by positivity))

/-- If `m*(W; A) < ⊤`, some live `B` has `β^{m*(W; A)} ≤ M_{W^rev}(B, A)`. -/
theorem wc_exists_M_ge {q : ℝ} (hq : 1 < q) (W : List (Gate n)) (A : Finset (Fin n))
    (h : mstarFrom W A ≠ ⊤) :
    ∃ B, IsLive B ∧ epow (beta q) (mstarFrom W A) ≤ schedCharMat q W.reverse B A := by
  obtain ⟨B, hB⟩ := wc_exists_cycFrom_eq W A
  exact ⟨B, wc_cycFrom_ne_top_live (hB ▸ h), hB ▸ wc_cycFrom_le_M hq W A B⟩

end BlockEquilibration
