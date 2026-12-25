import Designs.TwoCopies.VoterReduction.Coins
import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Misc.Designs.Sharpenings.Merge.Recursion

/-!
# The number of windows, with the number of blocks as potential

Let `K l P` satisfy the merge recursion with a weight `c ≥ 11/20` of the merged partition. A merge decreases the number
`m` of blocks by one and a failed merge increases it by at most one, so `m` decreases on average by at least `1/10` at
every attempt. A window contains at least `m / 2` attempts.

## Main results

* `MergeRecC.window`: if `K l P ≤ exp (b + a m)` for all partitions, with `0 ≤ a ≤ 1/20`, then a further window gives
  the additional factor `exp (-a m / 40)` for all partitions with `m ≥ 2` blocks.
* **`MergeRecC.le_of_windows`**: let `K l P ≤ exp (Λ (m - 1))` and `K l P ≤ exp β` for all words and partitions, and put
  `y = log (1 + β / (2 Λ))`. After `1600 Λ y + 800 Λ y + 40 log (n / ε)` windows `K` is at most `1 + ε` at the partition
  into single sites.

## Proof

The bound `K l P ≤ exp (x + (m - 1) / 20)` holds for the empty word with `x = β`. One window changes `x` into
`(1 - 1 / (1600 Λ)) x`: either `m ≥ x / (2 Λ)`, and the window gains enough, or the bound `exp (Λ (m - 1))` is already
better. After `1600 Λ y` windows `x ≤ β / (1 + β / (2 Λ)) ≤ 2 Λ y`. One window also decreases `x` by at least `1/400`, so
`800 Λ y` more windows give `x = 0`. From then on `K l P ≤ exp (a (m - 1))`, and each window changes `a` into `39/40 a`.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {K : List (Edge n) → List (Finset (Fin n)) → ℝ} {c : ℝ}

/-- One attempt: the average of `exp (∓ a)` with weight `c ≥ 11/20` of the minus sign. -/
theorem merge_exp_avg_le {a : ℝ} (hc : 11 / 20 ≤ c) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 20) :
    c * Real.exp (-a) + (1 - c) * Real.exp a ≤ Real.exp (-(a / 20)) := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := a) (by rw [abs_of_nonneg ha0]; linarith only [ha]))).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -a)
    (by rw [abs_neg, abs_of_nonneg ha0]; linarith only [ha]))).2
  have h3 := mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith only [ha0] : -a ≤ a)))
  have h4 := Real.add_one_le_exp (-(a / 20))
  have h5 := mul_nonneg ha0 (sub_nonneg.2 ha)
  rw [neg_sq] at h2
  linarith only [h1, h2, h3, h4, h5]

/-- If `K l P ≤ exp (b + a m)` for all partitions, where `m` is the number of blocks of `P`, then after further gates `W`
the bound improves by the factor `exp (-a / 40)` for every nonempty block of `P` that is in conflict with a gate of `W`. -/
theorem MergeRecC.gates (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 20)
    (l : List (Edge n)) (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * nBlocks P)) (W : List (Edge n)) :
    ∀ P, ValidP P → ∀ U : Finset (Finset (Fin n)), (∀ A ∈ U, A ∈ P ∧ A.Nonempty ∧ ∃ e ∈ W, IsConflict A e) →
      K (l ++ W) P ≤ Real.exp (b + a * nBlocks P - a / 40 * U.card) := by
  induction W using List.reverseRecOn with
  | nil =>
    intro P hP U hU
    have hU0 : U = ∅ := Finset.eq_empty_of_forall_notMem fun A hA => by
      obtain ⟨-, -, e, he, -⟩ := hU A hA
      exact absurd he List.not_mem_nil
    subst hU0
    simpa using hl P hP
  | append_singleton W e ih =>
    intro P hP U hU
    rw [← List.append_assoc]
    obtain ⟨A, hA, h₁⟩ := hP.2 e.1.1
    obtain ⟨B, hB, h₂⟩ := hP.2 e.1.2
    by_cases hAB : A = B
    · subst hAB
      refine (hK.inside _ P e A hP hA h₁ h₂).trans (ih P hP U fun C hC => ?_)
      obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
      refine ⟨hCP, hne, f, ?_, hcf⟩
      rcases List.mem_append.1 hf with hf | hf
      · exact hf
      · rw [List.mem_singleton.1 hf] at hcf
        exact absurd hcf (iter_not_conflict_inside hP hA h₁ h₂ hCP)
    · have hperm : P.Perm (A :: B :: (P.erase A).erase B) :=
        (List.perm_cons_erase hA).trans
          ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hAB)).2 hB)).cons A)
      generalize (P.erase A).erase B = R at hperm
      have hP' := hP.perm hperm
      have hU' : ∀ C ∈ (U.erase A).erase B, C ∈ R ∧ C.Nonempty ∧ ∃ f ∈ W, IsConflict C f := by
        intro C hC
        obtain ⟨hCB, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCA, hC⟩ := Finset.mem_erase.1 hC
        obtain ⟨hCP, hne, f, hf, hcf⟩ := hU C hC
        refine ⟨by simpa [hCA, hCB] using hperm.mem_iff.1 hCP, hne, f, ?_, hcf⟩
        rcases List.mem_append.1 hf with hf | hf
        · exact hf
        · rw [List.mem_singleton.1 hf] at hcf
          exact absurd hcf (iter_not_conflict_other hP hA hB h₁ h₂ hCP hCA hCB)
      have hx := ih _ hP'.merge ((U.erase A).erase B) fun C hC =>
        ⟨List.mem_cons_of_mem _ (hU' C hC).1, (hU' C hC).2⟩
      have hy := ih _ (hP'.keepGate h₁ h₂) ((U.erase A).erase B) fun C hC =>
        ⟨by simp only [keepGateP, List.mem_cons, (hU' C hC).1, or_true], (hU' C hC).2⟩
      have hz := hK.merge (l ++ W) e A B R hP' h₁ h₂
      have hm₁ : (nBlocks ((A ∪ B) :: R) : ℝ) + 1 = nBlocks P := by
        rw [show nBlocks P = nBlocks (A :: B :: R) from hperm.countP_eq _]
        exact_mod_cast nBlocks_merge h₁ h₂
      have hm₂ : (nBlocks (keepGateP e A B R) : ℝ) ≤ nBlocks P + 1 := by
        rw [show nBlocks P = nBlocks (A :: B :: R) from hperm.countP_eq _]
        exact_mod_cast nBlocks_keepGateP_le h₁ h₂
      have hu : (U.card : ℝ) ≤ ((U.erase A).erase B).card + 2 := by
        have h3 := Finset.pred_card_le_card_erase (s := U) (a := A)
        have h4 := Finset.pred_card_le_card_erase (s := U.erase A) (a := B)
        exact_mod_cast (by omega : U.card ≤ ((U.erase A).erase B).card + 2)
      rw [hK.perm _ _ _ hP hperm]
      generalize (((U.erase A).erase B).card : ℝ) = u' at *
      generalize (nBlocks P : ℝ) = m at *
      obtain ⟨E, hE⟩ : ∃ E, E = b + a * m - a / 40 * u' := ⟨_, rfl⟩
      have hx' : K (l ++ W) ((A ∪ B) :: R) ≤ Real.exp E * Real.exp (-a) := by
        rw [← Real.exp_add]
        exact hx.trans (Real.exp_le_exp.2 (by rw [hE, ← hm₁]; linarith only []))
      have hy' : K (l ++ W) (keepGateP e A B R) ≤ Real.exp E * Real.exp a := by
        rw [← Real.exp_add]
        exact hy.trans (Real.exp_le_exp.2 (by rw [hE]; linarith only [mul_le_mul_of_nonneg_left hm₂ ha0]))
      calc _ ≤ c * (Real.exp E * Real.exp (-a)) + (1 - c) * (Real.exp E * Real.exp a) :=
            hz.trans (add_le_add (mul_le_mul_of_nonneg_left hx' (by linarith only [hc]))
              (mul_le_mul_of_nonneg_left hy' (by linarith only [hc1])))
        _ = Real.exp E * (c * Real.exp (-a) + (1 - c) * Real.exp a) := by ring
        _ ≤ Real.exp E * Real.exp (-(a / 20)) :=
            mul_le_mul_of_nonneg_left (merge_exp_avg_le hc ha0 ha) (Real.exp_pos E).le
        _ ≤ _ := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by rw [hE]; linarith only [mul_le_mul_of_nonneg_left hu ha0])

/-- **One window** gains the factor `exp (-a m / 40)` for partitions with `m ≥ 2` blocks. -/
theorem MergeRecC.window (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 20) {l W : List (Edge n)} (hl : ∀ P, ValidP P → K l P ≤ Real.exp (b + a * (nBlocks P - 1)))
    (hW : HasWindowsL W 1 IsWindow) {P : List (Finset (Fin n))} (hP : ValidP P) (h₂ : 2 ≤ nBlocks P) :
    K (l ++ W) P ≤ Real.exp (b + a * (nBlocks P - 1) - a / 40 * nBlocks P) := by
  obtain ⟨x, B, y, hB, -, rfl⟩ := hasWindowsL_succ.1 hW
  have h := hK.gates hc hc1 (b := b - a) ha0 ha l (fun P hP => (hl P hP).trans_eq (by congr 1; ring)) (x ++ (B ++ y)) P hP
    (P.toFinset.filter fun A => A ≠ ∅) fun A hA => ?_
  · rw [hP.card_blocks] at h
    exact h.trans_eq (by congr 1; ring)
  · obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    have hA := List.mem_toFinset.1 hA
    have hne := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hB (hP.not_absorbed h₂ hA hne)
    exact ⟨hA, hne, e, by simp [he], hc⟩

/-- Induction over the windows: a property that holds with the index `0` after `M` windows, and that passes from the index
`j` to `j + 1` with every window, holds with the index `N` after `M + N` windows. -/
theorem windows_induction {Q : List (Edge n) → Prop} {G : ℕ → List (Edge n) → Prop} {M : ℕ}
    (h0 : ∀ l, HasWindowsL l M Q → G 0 l) (h : ∀ j l W, HasWindowsL W 1 Q → G j l → G (j + 1) (l ++ W)) (N : ℕ) :
    ∀ l, HasWindowsL l (M + N) Q → G N l := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    intro l hl
    obtain ⟨l₁, W, rfl, h₁, h₂⟩ := hasWindowsL_split (M + N) 1 l hl
    exact h N _ _ h₂ (ih l₁ h₁)

/-- **The number of windows.** Let `K` satisfy the merge recursion with a weight `c ≥ 11/20` of the merged partition, and
let `K l P ≤ exp (Λ (m - 1))` and `K l P ≤ exp β` for all words and all partitions, where `m` is the number of blocks and
`Λ ≥ 1`. With `y = log (1 + β / (2 Λ))`, `K` is at most `1 + ε` at the partition into single sites after
`1600 Λ y + 800 Λ y + 40 log (n / ε)` windows. -/
theorem MergeRecC.le_of_windows (hK : MergeRecC c K) (hc : 11 / 20 ≤ c) (hc1 : c ≤ 1) (hn : 1 ≤ n) {Λ β y ε : ℝ}
    (hΛ : 1 ≤ Λ) (hβ : 0 ≤ β) (hy : y = Real.log (1 + β / (2 * Λ))) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hidx : ∀ l P, ValidP P → K l P ≤ Real.exp (Λ * (nBlocks P - 1))) (htot : ∀ l P, ValidP P → K l P ≤ Real.exp β)
    {N₁ N₂ N₃ : ℕ} (h₁ : 1600 * Λ * y ≤ N₁) (h₂ : 800 * Λ * y ≤ N₂) (h₃ : 40 * Real.log (n / ε) ≤ N₃)
    {l : List (Edge n)} (hl : HasWindowsL l (N₁ + N₂ + N₃) IsWindow) : K l (singlesP n) ≤ 1 + ε := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hm : ∀ {P : List (Finset (Fin n))}, ValidP P → (1 : ℝ) ≤ nBlocks P := fun hP => by
    exact_mod_cast hP.one_le_nBlocks hn
  -- a partition with one block needs no step
  have one : ∀ l P, ValidP P → ¬ 2 ≤ nBlocks P → ∀ x : ℝ, 0 ≤ x → K l P ≤ Real.exp x := fun l P hP h x hx => by
    have h1 := hidx l P hP
    rw [show nBlocks P = 1 by have := hP.one_le_nBlocks hn; omega, Nat.cast_one, sub_self, mul_zero] at h1
    exact h1.trans (Real.exp_le_exp.2 hx)
  -- first phase: the additive term shrinks by a factor
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (1600 * Λ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsΛ : s * Λ = 1 / 1600 := by rw [hs]; field_simp
  have hs1 : s ≤ 1 / 1600 := by rw [← hsΛ]; exact le_mul_of_one_le_right hs0.le hΛ
  have p1 := windows_induction (Q := IsWindow) (M := 0)
    (G := fun j l => ∀ P, ValidP P → K l P ≤ Real.exp ((1 - s) ^ j * β + 1 / 20 * (nBlocks P - 1)))
    (fun l _ P hP => (htot l P hP).trans (Real.exp_le_exp.2 (by
      rw [pow_zero, one_mul]; linarith only [hm hP])))
    (fun j l W hW h P hP => by
      have hx : 0 ≤ (1 - s) ^ j * β := mul_nonneg (pow_nonneg (by linarith only [hs1]) _) hβ
      rw [pow_succ', mul_assoc]
      generalize (1 - s) ^ j * β = x at *
      have hx' : 0 ≤ (1 - s) * x := mul_nonneg (by linarith only [hs1]) hx
      have h1 := hm hP
      by_cases h2 : 2 ≤ nBlocks P
      · by_cases h3 : x ≤ 2 * Λ * nBlocks P
        · refine (hK.window hc hc1 (by norm_num) le_rfl h hW hP h2).trans (Real.exp_le_exp.2 ?_)
          have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
          have h5 : s * (2 * Λ * nBlocks P) = nBlocks P / 800 := by linear_combination 2 * (nBlocks P : ℝ) * hsΛ
          linarith only [h4, h5]
        · refine (hidx _ P hP).trans (Real.exp_le_exp.2 ?_)
          have h4 := mul_le_mul_of_nonneg_right hs1 hx
          linarith only [h3, h4, h1, hx, hΛ0]
      · exact one _ P hP h2 _ (by linarith only [hx', h1])) N₁
  rw [zero_add] at p1
  -- the additive term is at most `2 Λ y`
  have hz : 0 ≤ β / (2 * Λ) := by positivity
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.log_nonneg (by linarith only [hz])
  have hx₁ : (1 - s) ^ N₁ * β ≤ 2 * Λ * y := by
    have h4 := iter_pow_le (N := N₁) (L := y) hs0 (by linarith only [hs1]) (by
      rw [hs, div_div_eq_mul_div, div_one, mul_comm]; exact h₁)
    rw [hy, Real.exp_neg, Real.exp_log (by linarith only [hz])] at h4
    refine (mul_le_mul_of_nonneg_right h4 hβ).trans ?_
    have h5 := Real.one_sub_inv_le_log_of_pos (by linarith only [hz] : 0 < 1 + β / (2 * Λ))
    rw [← hy] at h5
    have h6 : (1 + β / (2 * Λ))⁻¹ * β = 2 * Λ * (1 - (1 + β / (2 * Λ))⁻¹) := by
      field_simp
      ring
    rw [h6]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  -- second phase: the additive term decreases to zero
  have p2 := windows_induction (Q := IsWindow) (M := N₁)
    (G := fun j l => ∀ x, 0 ≤ x → 2 * Λ * y - j / 400 ≤ x →
      ∀ P, ValidP P → K l P ≤ Real.exp (x + 1 / 20 * (nBlocks P - 1)))
    (fun l hl x _ hx P hP => (p1 l hl P hP).trans (Real.exp_le_exp.2 (by
      rw [Nat.cast_zero, zero_div, sub_zero] at hx
      linarith only [hx₁, hx])))
    (fun j l W hW h x hx0 hx P hP => by
      have h1 := hm hP
      by_cases h2 : 2 ≤ nBlocks P
      · refine (hK.window hc hc1 (by norm_num) le_rfl (h (x + 1 / 400) (by linarith only [hx0]) (by
          push_cast at hx; linarith only [hx])) hW hP h2).trans (Real.exp_le_exp.2 ?_)
        have h3 : (2 : ℝ) ≤ nBlocks P := by exact_mod_cast h2
        linarith only [h3]
      · exact one _ P hP h2 _ (by linarith only [hx0, h1])) N₂
  -- third phase: the weight of the number of blocks shrinks by a factor
  have p3 := windows_induction (Q := IsWindow) (M := N₁ + N₂)
    (G := fun j l => ∀ P, ValidP P → K l P ≤ Real.exp (0 + 1 / 20 * (1 - 1 / 40) ^ j * (nBlocks P - 1)))
    (fun l hl P hP => by
      rw [pow_zero, mul_one]
      exact p2 l hl 0 le_rfl (by linarith only [h₂]) P hP)
    (fun j l W hW h P hP => by
      have h1 := hm hP
      have ha0 : (0 : ℝ) ≤ 1 / 20 * (1 - 1 / 40) ^ j := by norm_num
      have ha1 : (1 / 20 : ℝ) * (1 - 1 / 40) ^ j ≤ 1 / 20 :=
        mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      rw [show (1 / 20 : ℝ) * (1 - 1 / 40) ^ (j + 1) = (1 - 1 / 40) * (1 / 20 * (1 - 1 / 40) ^ j) by ring]
      generalize (1 / 20 : ℝ) * (1 - 1 / 40) ^ j = a at *
      by_cases h2 : 2 ≤ nBlocks P
      · refine (hK.window hc hc1 ha0 ha1 h hW hP h2).trans (Real.exp_le_exp.2 ?_)
        linarith only [ha0]
      · exact one _ P hP h2 _ (by
          have := mul_nonneg ha0 (sub_nonneg.2 h1)
          linarith only [this])) N₃
  refine (p3 l hl _ (validP_singlesP n)).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := iter_pow_le (c := 1 / 40) (N := N₃) (L := Real.log (n / ε)) (by norm_num) (by norm_num) (by
    linarith only [h₃])
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h4
  have h5 : (nBlocks (singlesP n) : ℝ) - 1 ≤ n := by
    have : (nBlocks (singlesP n) : ℝ) ≤ n := by exact_mod_cast (validP_singlesP n).nBlocks_le
    linarith only [this]
  have h6 : 0 + 1 / 20 * (1 - 1 / 40) ^ N₃ * ((nBlocks (singlesP n) : ℝ) - 1) ≤ ε / 20 := by
    calc _ ≤ 1 / 20 * (ε / n) * n := by
          rw [zero_add]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h5
            (sub_nonneg.2 (hm (validP_singlesP n))) (by positivity)
      _ = ε / 20 := by field_simp
  have h7 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε / 20) (by
    rw [abs_of_nonneg (by positivity)]; linarith only [hε1]))).2
  have h8 := mul_le_mul_of_nonneg_left hε1 hε.le
  linarith only [Real.exp_le_exp.2 h6, h7, h8, hε]

end StrongKDesign

end
