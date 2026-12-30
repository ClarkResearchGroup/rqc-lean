import Misc.Designs.Sharpenings.GridWeakAdditive.SidePeriod

/-!
# Many periods near a side of the two-dimensional grid

`side_weight_cut_first`, `side_weight_free_first`: `P + 1` periods leave at most `(2/(q² + 1)) ^ (2 P)`, from any set in
the half plane, for both orders of the blocks and both orders of the parities in each block.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne hop two_hop_le hop_pos)

/-! ## One period, then `P` more -/

/-- The set lies in the half plane. -/
private def InHalf (A : Finset (ℤ × ℤ)) : Prop := ∀ z ∈ A, 0 ≤ z.1

/-- A layer that does not leave the half plane keeps the set in it. -/
private theorem inHalf_step {g : ℤ × ℤ → ℤ × ℤ} (hg : ∀ z : ℤ × ℤ, 0 ≤ z.1 → 0 ≤ (g z).1)
    (A S : Finset (ℤ × ℤ)) (hA : InHalf A) (hS : S ⊆ TorusWeak.cf g A) :
    InHalf ((A \ TorusWeak.cf g A) ∪ S ∪ S.image g) := by
  have hSA : ∀ z ∈ S, 0 ≤ z.1 := fun z hz => hA z (TorusWeak.mem_cf.1 (hS hz)).1
  intro z hz
  rcases mem_union.1 hz with h | h
  · rcases mem_union.1 h with h | h
    · exact hA z (mem_sdiff.1 h).1
    · exact hSA z h
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
    exact hg w (hSA w hw)

private theorem cutP_half (p : Fin 2) (z : ℤ × ℤ) (hz : 0 ≤ z.1) : 0 ≤ (cutP p z).1 :=
  halfStep_nonneg p hz

private theorem freeP_half (p : Fin 2) (z : ℤ × ℤ) (hz : 0 ≤ z.1) : 0 ≤ (freeP p z).1 := hz

private theorem freeP_freeP (p : Fin 2) (z : ℤ × ℤ) : freeP p (freeP p z) = z := by
  unfold freeP
  simp only [lineStep_lineStep]

/-- A period that ends with the block along the side: compare on the sets whose rows are paired. -/
private theorem period_le {c : ℝ} (hc : 0 ≤ c) (p p' : Fin 2) {f g : Finset (ℤ × ℤ) → ℝ}
    (h : ∀ B, InHalf B → (∀ z ∈ B, freeP (p' + 1) z ∈ B) → f B ≤ g B) {A : Finset (ℤ × ℤ)} (hA : InHalf A) :
    run c (cutBlock p ++ freeBlock p') f A ≤ run c (cutBlock p ++ freeBlock p') g A := by
  have e : cutBlock p ++ freeBlock p' = [cutP p, cutP (p + 1), freeP p'] ++ [freeP (p' + 1)] := rfl
  rw [e]
  refine run_le_of_closed hc _ _ (freeP_freeP _) InHalf (fun k hk => ?_) h hA
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact inHalf_step (cutP_half _)
  · exact inHalf_step (cutP_half _)
  · exact inHalf_step (freeP_half _)
  · exact inHalf_step (freeP_half _)

/-- The same for the block along the side alone. -/
private theorem free_le {c : ℝ} (hc : 0 ≤ c) (p' : Fin 2) {f g : Finset (ℤ × ℤ) → ℝ}
    (h : ∀ B, InHalf B → (∀ z ∈ B, freeP (p' + 1) z ∈ B) → f B ≤ g B) {A : Finset (ℤ × ℤ)} (hA : InHalf A) :
    run c (freeBlock p') f A ≤ run c (freeBlock p') g A := by
  have e : freeBlock p' = [freeP p'] ++ [freeP (p' + 1)] := rfl
  rw [e]
  refine run_le_of_closed hc _ _ (freeP_freeP _) InHalf (fun k hk => ?_) h hA
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact inHalf_step (freeP_half _)
  · exact inHalf_step (freeP_half _)

private theorem flatten_succ (l : List (ℤ × ℤ → ℤ × ℤ)) (P : ℕ) :
    (List.replicate (P + 1) l).flatten = l ++ (List.replicate P l).flatten := by
  rw [List.replicate_succ, List.flatten_cons]

/-- From a set with paired rows, every period gives the factor `(2/(q² + 1))²`. -/
private theorem periods_closed {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) (P : ℕ) :
    ∀ A : Finset (ℤ × ℤ), InHalf A → (∀ z ∈ A, freeP (p' + 1) z ∈ A) →
      run (hop q) (List.replicate P (cutBlock p ++ freeBlock p')).flatten ne A ≤
        (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  induction P with
  | zero =>
    intro A _ _
    rw [Nat.mul_zero, pow_zero]
    exact TorusWeak.ne_le_one A
  | succ P ih =>
    intro A h0 hA
    set β : ℝ := (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) with hβ
    have hβ0 : 0 ≤ β := by positivity
    rw [flatten_succ, TorusWeak.run_append]
    have h1 : ∀ B, InHalf B → (∀ z ∈ B, freeP (p' + 1) z ∈ B) →
        run (hop q) (List.replicate P (cutBlock p ++ freeBlock p')).flatten ne B ≤ β * ne B := by
      intro B hB0 hB
      rcases eq_or_ne B ∅ with rfl | hne
      · have e : ne (∅ : Finset (ℤ × ℤ)) = 0 := ite_eq_left rfl
        rw [TorusWeak.run_empty, e, mul_zero]
      · have e : ne B = 1 := ite_eq_right hne
        rw [e, mul_one]
        exact ih B hB0 hB
    refine (period_le hc p p' h1 h0).trans ?_
    rw [TorusWeak.run_mul, Nat.mul_succ, pow_add]
    exact mul_le_mul_of_nonneg_left (side_period hq p p' h0 hA) hβ0

/-- A constant keeps at most its value, since the weight never grows. -/
private theorem run_const_le {q : ℕ} (hq : 2 ≤ q) (ps : List (ℤ × ℤ → ℤ × ℤ)) {β : ℝ} (hβ : 0 ≤ β)
    (A : Finset (ℤ × ℤ)) : run (hop q) ps (fun _ => β) A ≤ β := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have h2 : 2 * hop q ≤ 1 := (two_hop_le hq).trans (by norm_num)
  have e : (fun _ : Finset (ℤ × ℤ) => β) = fun _ => β * 1 := by simp only [mul_one]
  rw [e, TorusWeak.run_mul]
  exact mul_le_of_le_one_right hβ (TorusWeak.run_one_le hc h2 ps A)

/-- **The weight near a side**, the block across the side first. -/
theorem side_weight_cut_first {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) (P : ℕ) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1) :
    run (hop q) (List.replicate (P + 1) (cutBlock p ++ freeBlock p')).flatten ne A ≤
      (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have hβ : 0 ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by positivity
  rw [flatten_succ, TorusWeak.run_append]
  exact (period_le hc p p' (periods_closed hq p p' P) h0).trans (run_const_le hq _ hβ A)

/-- **The weight near a side**, the block along the side first. -/
theorem side_weight_free_first {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) (P : ℕ) {A : Finset (ℤ × ℤ)}
    (h0 : ∀ z ∈ A, 0 ≤ z.1) :
    run (hop q) (List.replicate (P + 1) (freeBlock p' ++ cutBlock p)).flatten ne A ≤
      (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have h2 : 2 * hop q ≤ 1 := (two_hop_le hq).trans (by norm_num)
  have hβ : 0 ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by positivity
  have e : ∀ n : ℕ, (List.replicate (n + 1) (freeBlock p' ++ cutBlock p)).flatten =
      (freeBlock p' ++ (List.replicate n (cutBlock p ++ freeBlock p')).flatten) ++ cutBlock p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [flatten_succ, ih, flatten_succ (cutBlock p ++ freeBlock p') n]
      simp only [List.append_assoc]
  rw [e]
  refine (TorusWeak.run_ne_append_le hc h2 _ _ A).trans ?_
  rw [TorusWeak.run_append]
  exact (free_le hc p' (periods_closed hq p p' P) h0).trans (run_const_le hq _ hβ A)

end StrongDesign.GridAdditive.Side

end
