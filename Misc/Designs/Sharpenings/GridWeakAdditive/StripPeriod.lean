import Misc.Designs.Sharpenings.GridWeakAdditive.Rows
import Misc.Designs.Sharpenings.GridWeakAdditive.StripBase
import Misc.Designs.Sharpenings.GridWeakAdditive.StripLevel
import Misc.Designs.Sharpenings.GridWeakAdditive.StripNumLarge
import Misc.Designs.Sharpenings.GridWeakAdditive.StripNumTwo
import Misc.Designs.Sharpenings.GridWeakAdditive.StripTwin

/-!
# Whole periods on the strip

Let `l` consist of `f ≥ 2` blocks of different directions, and let `u = 2/(q² + 1)`.

* `level`: the bounds of `Level` after `f ≥ 1` blocks, by induction over `f`.
* **`one_period`**: from a set that is closed under `across`, the nonempty sets keep at most the weight `u ^ (2 f)` over
  the blocks of `l` and the layer across the strip.
* **`periods`**: the same over `P` periods, with `(u ^ (2 f)) ^ P`. `periods_after`: after any layers that end with the
  layer across the strip.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Strip

open TorusWeak (run ne hop)

variable {D q : ℕ} {l : List (Fin D × Fin 2)}

/-- The inequalities hold for every local dimension. -/
theorem exists_numbers (hq : 2 ≤ q) : ∃ d w g : ℝ, Numbers (hop q) (2 / ((q : ℝ) ^ 2 + 1)) d w g := by
  rcases hq.eq_or_lt with rfl | h
  · refine ⟨7 / 8, 23 / 10, 41 / 50, ?_⟩
    have h1 : (2 : ℝ) / (((2 : ℕ) : ℝ) ^ 2 + 1) = 2 / 5 := by norm_num
    rw [Side.hop_two, h1]
    exact numbers_two
  · exact ⟨3 / 5, 12 / 5, 3 / 5, numbers_large (by exact_mod_cast h)⟩

/-- **The bounds after at least one block.** -/
theorem level {c u d w g : ℝ} (hN : Numbers c u d w g) : ∀ l : List (Fin D × Fin 2), l ≠ [] →
    (l.map Prod.fst).Nodup → Level c (siteSeq c (2 * c) l.length) (siteSeq c c l.length)
      (twinSeq c (2 * c) 1 l.length) (twinSeq c c 0 l.length) (d * u ^ (2 * l.length)) l
  | [], h, _ => absurd rfl h
  | [(i, p)], _, _ => level_nil hN.base i p
  | (i, p) :: b :: l, _, hl => by
    obtain ⟨hi, h2⟩ := fresh_of_nodup hl
    exact level_cons (hN.step (b :: l).length (by simp)) hi (level hN (b :: l) (List.cons_ne_nil _ _) h2) p

/-- **One period.** -/
theorem one_period (hq : 2 ≤ q) (hl : (l.map Prod.fst).Nodup) (h2 : 2 ≤ l.length) {X : Finset (Site D)}
    (hX : Closed across X) :
    run (hop q) (strip l) ne X ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * l.length) * ne X := by
  obtain ⟨d, w, g, hN⟩ := exists_numbers hq
  rcases X.eq_empty_or_nonempty with rfl | hne
  · have e : ne (∅ : Finset (Site D)) = 0 := ite_eq_left rfl
    rw [TorusWeak.run_empty, e, mul_zero]
  have e : ne X = 1 := ite_eq_right hne.ne_empty
  rw [e, mul_one, gap_eq]
  match l, hl, h2 with
  | (i, p) :: b :: l, hl, _ =>
    obtain ⟨hi, h4⟩ := fresh_of_nodup hl
    have h5 : 1 ≤ (b :: l).length := by simp
    exact period_le (hN.step _ h5) (hN.period _ h5) hi (level hN (b :: l) (List.cons_ne_nil _ _) h4) hX hne

/-- Compare two functions after layers that end with the layer across the strip. -/
theorem run_across_le {c : ℝ} (hc : 0 ≤ c) (ps : List (Site D → Site D)) {f g : Finset (Site D) → ℝ}
    (h : ∀ X, Closed across X → f X ≤ g X) (X : Finset (Site D)) :
    run c (ps ++ [across]) f X ≤ run c (ps ++ [across]) g X :=
  Side.run_le_of_closed hc ps across across_across (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun B _ hB => h B hB)
    trivial

/-- **Whole periods**, from a set that is closed under the layer across the strip. -/
theorem periods (hq : 2 ≤ q) (hl : (l.map Prod.fst).Nodup) (h2 : 2 ≤ l.length) (P : ℕ) :
    ∀ X : Finset (Site D), Closed across X → run (hop q) (List.replicate P (strip l)).flatten ne X ≤
      ((2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * l.length)) ^ P * ne X := by
  have hc : 0 ≤ hop q := (TorusWeak.hop_pos hq).le
  induction P with
  | zero =>
    intro X _
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ P ih =>
    intro X hX
    have h0 : 0 ≤ ((2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * l.length)) ^ P := by positivity
    rw [List.replicate_succ, List.flatten_cons, TorusWeak.run_append, pow_succ, mul_assoc]
    refine (run_across_le hc _ ih X).trans ?_
    rw [TorusWeak.run_mul]
    exact mul_le_mul_of_nonneg_left (one_period hq hl h2 hX) h0

/-- After any layers that end with the layer across the strip. -/
theorem periods_after (hq : 2 ≤ q) (hl : (l.map Prod.fst).Nodup) (h2 : 2 ≤ l.length) (ps : List (Site D → Site D))
    (P : ℕ) (X : Finset (Site D)) :
    run (hop q) (ps ++ across :: (List.replicate P (strip l)).flatten) ne X ≤
      ((2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * l.length)) ^ P := by
  have hc : 0 ≤ hop q := (TorusWeak.hop_pos hq).le
  have h1 : 2 * hop q ≤ 1 := (TorusWeak.two_hop_le hq).trans (by norm_num)
  have h0 : 0 ≤ ((2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * l.length)) ^ P := by positivity
  rw [List.append_cons, TorusWeak.run_append]
  refine (run_across_le hc ps (periods hq hl h2 P) X).trans ?_
  rw [TorusWeak.run_mul]
  refine mul_le_of_le_one_right h0 ((TorusWeak.run_ne_le hc h1 _ X).trans (TorusWeak.ne_le_one X))

end StrongDesign.GridAdditive.Strip

end
