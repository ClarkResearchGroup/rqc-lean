import Designs.Weak.Relative.SecondMoments.SignChain.Labels

/-!
# Signed labellings: moves and the cut count

Used in `Misc/Designs/BlockEquilibration/RandomEdge/Main.lean`: a move keeps the sector and does not increase the number of
parts (`sgn_move`, `parts_move`); the cut count `c · c_G ≤ 2 ∑_e w_e [e joins two parts]` for `c ≥ 2` parts
(`parts_mul_cut_le`), and `c_G ≤ 1` (`cut_le_one`).
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

namespace SLab

theorem g_eq_zero_of_h {q : ℝ} (hq : 1 < q) (X : SLab n) (hh : X.h q = 0) (x : Config n) :
    X.g x = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 hh
  have hq0 : 0 < q := by linarith
  have hpos : 0 < q⁻¹ ^ (X.fib k).card := pow_pos (inv_pos.2 hq0) _
  have ht : X.t k = false := by
    cases htk : X.t k
    · rfl
    · exfalso
      rw [htk] at hk; simp only [spin, ↓reduceIte] at hk; linarith
  have hc : (X.fib k).card = 0 := by
    by_contra hne
    have : q⁻¹ ^ (X.fib k).card < 1 :=
      pow_lt_one₀ (inv_nonneg.2 hq0.le) (inv_lt_one_of_one_lt₀ hq) hne
    rw [ht] at hk; simp only [spin, Bool.false_eq_true, ite_false] at hk; linarith
  have he : X.fib k = ∅ := Finset.card_eq_zero.1 hc
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [he, ht, charF, spin])

theorem sgn_move (X : SLab n) (i b : Fin n) : (X.move i b).sgn = X.sgn := rfl

theorem parts_move (X : SLab n) (i j : Fin n) : (X.move i (X.l j)).parts ≤ X.parts := by
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, move] at hk ⊢
  obtain ⟨s, rfl⟩ := hk
  by_cases h : s = i
  · subst h; exact ⟨j, by simp⟩
  · exact ⟨s, by simp [Function.update_of_ne h]⟩

/-- With one part, no gate joins two parts. -/
theorem same_of_parts_eq_one (X : SLab n) (h1 : X.parts = 1) (e : Gate n) :
    X.l e.fst = X.l e.snd :=
  Finset.card_le_one.1 h1.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- Step 5: `c · c_G ≤ 2 ∑_e w_e [e joins two parts]` when there are `c ≥ 2` parts. -/
theorem parts_mul_cut_le {w : Gate n → ℝ} {cG : ℝ} (hw : IsCutBound w cG) (X : SLab n)
    (h2 : 2 ≤ X.parts) :
    X.parts * cG ≤ 2 * ∑ e, if X.l e.fst = X.l e.snd then 0 else w e := by
  obtain ⟨hw0, -, -, hcut⟩ := hw
  set I := univ.image X.l with hI
  have hk : ∀ k ∈ I, cG ≤ cutWeight w (X.fib k) := by
    intro k hk
    apply hcut
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨s, by simp [fib]⟩
    · intro hf
      have : I ⊆ {k} := by
        intro k' hk'
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk'
        have : s ∈ X.fib k := hf ▸ Finset.mem_univ s
        simpa [fib] using this
      have := Finset.card_le_card this
      simp only [Finset.card_singleton] at this
      have h2' : 2 ≤ I.card := h2
      omega
  have h1 : X.parts * cG ≤ ∑ k ∈ I, cutWeight w (X.fib k) := by
    calc X.parts * cG = ∑ _k ∈ I, cG := by simp [parts, hI]
      _ ≤ _ := Finset.sum_le_sum hk
  refine h1.trans ?_
  unfold cutWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hsame : X.l e.fst = X.l e.snd
  · simp only [hsame, ↓reduceIte, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    simp [fib, hsame]
  · simp only [hsame, ↓reduceIte]
    have hle : ∀ k ∈ I, (if (e.fst ∈ X.fib k ↔ e.snd ∈ X.fib k) then 0 else w e) ≤
        (if X.l e.fst = k then w e else 0) + (if X.l e.snd = k then w e else 0) := by
      intro k _
      have := hw0 e
      by_cases a : X.l e.fst = k <;> by_cases b : X.l e.snd = k <;> (simp [fib, a, b]; try linarith)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    have := hw0 e
    have m1 : X.l e.fst ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have m2 : X.l e.snd ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [m1, m2, ↓reduceIte]; linarith

/-- `c_G ≤ 1`. -/
theorem cut_le_one {w : Gate n → ℝ} {cG : ℝ} (hw : IsCutBound w cG) (hn : 2 ≤ n) : cG ≤ 1 := by
  obtain ⟨hw0, hw1, -, hcut⟩ := hw
  have h := hcut {⟨0, by omega⟩} (Finset.singleton_nonempty _) (by
    intro h
    have : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ Finset.mem_univ _
    simp [Fin.ext_iff] at this)
  refine h.trans ?_
  rw [← hw1]
  unfold cutWeight
  exact Finset.sum_le_sum fun e _ => by split_ifs <;> simp [hw0 e]

end SLab

end BlockEquilibration
