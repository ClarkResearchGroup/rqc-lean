import Misc.Designs.Sharpenings.HubGraph.DiscEarly

/-!
# Opposite directions: the last gates

**`discLate : DiscLate`**: during the last `O(N)` gates the differences between two supports grow at most by a constant factor.

A site that is still untouched is hit by one of the next `t + 1` gates, so it has the rate `1/(t + 1)` or more, and a gate that
joins it to a difference is likely. The potential `latePot` pays for this: a gate on an untouched difference makes it a touched
one, which has a smaller weight, and a gate on `x` ends the period in which `x` has the larger weight.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover Disc

variable {n N m q : ℕ}

open Classical in
/-- The potential for the site `x`: the difference at `x`; the differences at touched sites (weight 1) and at untouched sites
(weight `a`), with a larger weight while `x` itself is untouched; and a term for a gate that joins `x` to an untouched site. -/
def latePot (a₁ a₂ a₃ a : ℝ) (x : Fin N) (t : ℕ) (U B B' : Finset (Fin N)) : ℝ :=
  (if x ∈ B' \ B then 1 else 0) +
    (a₁ + if x ∈ U then a₂ else 0) / N * ((((B' \ B) \ U).card : ℝ) + a * ((B' \ B) ∩ U).card) +
    (if x ∈ U then a₃ * (((B' \ B) ∩ U).card : ℝ) / (t + 1) else 0)

/-! ## One gate: the means over the outcomes -/

private theorem sum_inter_add (A U : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ y ∈ A ∩ U, f y + ∑ y ∈ A \ U, f y = ∑ y ∈ A, f y := by
  rw [disc_sum_mem (A ∩ U) f, disc_sum_mem (A \ U) f, disc_sum_mem A f, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hA : y ∈ A
  · by_cases hU : y ∈ U
    · have n1 : y ∉ A \ U := fun h => (mem_sdiff.1 h).2 hU
      rw [ite_eq_left (mem_inter.2 ⟨hA, hU⟩), ite_eq_right n1, ite_eq_left hA, add_zero]
    · have n1 : y ∉ A ∩ U := fun h => hU (mem_inter.1 h).2
      rw [ite_eq_right n1, ite_eq_left (mem_sdiff.2 ⟨hA, hU⟩), ite_eq_left hA, zero_add]
  · have n1 : y ∉ A ∩ U := fun h => hA (mem_inter.1 h).1
    have n2 : y ∉ A \ U := fun h => hA (mem_sdiff.1 h).1
    rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right hA, add_zero]

/-- The number of the sites of `A` that the gate touches. -/
private def touched (A : Finset (Fin N)) (e : Edge N) : ℝ := ∑ y ∈ A, if Ends y e then (1 : ℝ) else 0

private theorem touched_nonneg (A : Finset (Fin N)) (e : Edge N) : 0 ≤ touched A e :=
  sum_nonneg fun _ _ => disc_ind_nonneg _

private theorem one_le_touched {A : Finset (Fin N)} {e : Edge N} {y : Fin N} (hy : y ∈ A) (he : Ends y e) :
    1 ≤ touched A e := by
  have h := single_le_sum (f := fun y : Fin N => if Ends y e then (1 : ℝ) else 0) (fun y _ => disc_ind_nonneg _) hy
  refine le_trans (le_of_eq ?_) h
  exact (ite_eq_left he).symm

private theorem mul_ind (a : ℝ) (P : Prop) [Decidable P] : a * (if P then (1 : ℝ) else 0) = if P then a else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The untouched differences after a gate. -/
private theorem card_untouched_after (e : Edge N) (mk : Mark) (U B B' : Finset (Fin N)) :
    (((gateS e mk B' \ gateS e mk B) ∩ del U e).card : ℝ) = ((B' \ B) ∩ U).card - touched ((B' \ B) ∩ U) e := by
  unfold touched
  rw [disc_card_eq, disc_card_eq, disc_sum_mem ((B' \ B) ∩ U), ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : Ends y e
  · have h1 : y ∉ (gateS e mk B' \ gateS e mk B) ∩ del U e := fun h => (mem_del.1 (mem_inter.1 h).2).2 he
    rw [ite_eq_right h1]
    by_cases hy : y ∈ (B' \ B) ∩ U
    · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left he, sub_self]
    · rw [ite_eq_right hy, ite_eq_right hy, sub_zero]
  · have h1 : y ∈ (gateS e mk B' \ gateS e mk B) ∩ del U e ↔ y ∈ (B' \ B) ∩ U := by
      rw [mem_inter, mem_inter, disc_mem_gate_of_not he, mem_del]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, he⟩⟩
    rw [disc_ind_congr h1]
    by_cases hy : y ∈ (B' \ B) ∩ U
    · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right he, sub_zero]
    · rw [ite_eq_right hy, ite_eq_right hy, sub_zero]

/-- The mean number of the touched differences after a gate. -/
private theorem mean_touched_after {q : ℕ} (hq : 2 ≤ q) (e : Edge N) (U B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * (((gateS e mk B' \ gateS e mk B) \ del U e).card : ℝ) ≤
      ((B' \ B) \ U).card + touched ((B' \ B) \ U) e + 2 * touched ((B' \ B) ∩ U) e := by
  obtain ⟨p0, p1, -⟩ := disc_consts hq
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = if Opens e B B' then coefP q else 0 := ⟨_, rfl⟩
  have h1 : ∑ mk, wt q mk * (((gateS e mk B' \ gateS e mk B) \ del U e).card : ℝ) =
      ∑ y, if Ends y e then o else if y ∈ (B' \ B) \ U then 1 else 0 := by
    have h : ∀ mk : Mark, wt q mk * (((gateS e mk B' \ gateS e mk B) \ del U e).card : ℝ) =
        ∑ y, wt q mk * (if y ∈ (gateS e mk B' \ gateS e mk B) \ del U e then (1 : ℝ) else 0) := fun mk => by
      rw [disc_card_eq, mul_sum]
    rw [sum_congr rfl fun mk _ => h mk, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : Ends y e
    · have h2 : ∀ mk : Mark, wt q mk * (if y ∈ (gateS e mk B' \ gateS e mk B) \ del U e then (1 : ℝ) else 0) =
          wt q mk * (if y ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) := fun mk => by
        have h3 : y ∈ (gateS e mk B' \ gateS e mk B) \ del U e ↔ y ∈ gateS e mk B' \ gateS e mk B :=
          ⟨fun h => (mem_sdiff.1 h).1, fun h => mem_sdiff.2 ⟨h, fun h' => (mem_del.1 h').2 he⟩⟩
        rw [disc_ind_congr h3]
      rw [sum_congr rfl fun mk _ => h2 mk, disc_mean_end he, ite_eq_left he, ho]
    · have h2 : ∀ mk : Mark, wt q mk * (if y ∈ (gateS e mk B' \ gateS e mk B) \ del U e then (1 : ℝ) else 0) =
          wt q mk * (if y ∈ (B' \ B) \ U then (1 : ℝ) else 0) := fun mk => by
        have h3 : y ∈ (gateS e mk B' \ gateS e mk B) \ del U e ↔ y ∈ (B' \ B) \ U := by
          rw [mem_sdiff, disc_mem_gate_of_not he, mem_del, mem_sdiff (s := B' \ B)]
          exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', he⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩
        rw [disc_ind_congr h3]
      rw [sum_congr rfl fun mk _ => h2 mk, ← sum_mul, sum_wt, one_mul, ite_eq_right he]
  have h2 : ∀ y : Fin N, (if Ends y e then o else if y ∈ (B' \ B) \ U then (1 : ℝ) else 0) =
      (if y ∈ (B' \ B) \ U then (1 : ℝ) else 0) -
        (if y ∈ (B' \ B) \ U then (if Ends y e then (1 : ℝ) else 0) else 0) + if Ends y e then o else 0 := by
    intro y
    by_cases a : Ends y e
    · by_cases b : y ∈ (B' \ B) \ U
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left b, ite_eq_left a, ite_eq_left a, sub_self, zero_add]
      · rw [ite_eq_left a, ite_eq_right b, ite_eq_right b, ite_eq_left a, sub_self, zero_add]
    · by_cases b : y ∈ (B' \ B) \ U
      · rw [ite_eq_right a, ite_eq_left b, ite_eq_left b, ite_eq_right a, ite_eq_right a, sub_zero, add_zero]
      · rw [ite_eq_right a, ite_eq_right b, ite_eq_right b, ite_eq_right a, sub_zero, add_zero]
  have h3 : o ≤ touched ((B' \ B) \ U) e + touched ((B' \ B) ∩ U) e := by
    have t1 := touched_nonneg ((B' \ B) \ U) e
    have t0 := touched_nonneg ((B' \ B) ∩ U) e
    by_cases hO : Opens e B B'
    · rw [ho, ite_eq_left hO]
      have key : ∀ y, Ends y e → y ∈ B' \ B → coefP q ≤ touched ((B' \ B) \ U) e + touched ((B' \ B) ∩ U) e := by
        intro y he hy
        by_cases hU : y ∈ U
        · have t2 := one_le_touched (mem_inter.2 ⟨hy, hU⟩) he
          linarith only [p1, t1, t2]
        · have t2 := one_le_touched (mem_sdiff.2 ⟨hy, hU⟩) he
          linarith only [p1, t0, t2]
      obtain ⟨o1, o2, o3⟩ := hO
      rcases o3 with h | h
      · exact key e.1.1 (Or.inl rfl) (mem_sdiff.2 ⟨h, o1⟩)
      · exact key e.1.2 (Or.inr rfl) (mem_sdiff.2 ⟨h, o2⟩)
    · rw [ho, ite_eq_right hO]
      exact add_nonneg t1 t0
  have h4 : ∑ y : Fin N, (if y ∈ (B' \ B) \ U then (if Ends y e then (1 : ℝ) else 0) else 0) =
      touched ((B' \ B) \ U) e := (disc_sum_mem ((B' \ B) \ U) fun y => if Ends y e then (1 : ℝ) else 0).symm
  rw [h1, sum_congr rfl fun y _ => h2 y, sum_add_distrib, sum_sub_distrib, disc_sum_ends, h4, ← disc_card_eq]
  linarith only [h3]

/-- The probability that `x` is a difference grows only if the gate joins `x` to a difference. -/
private theorem mean_site_after {q : ℕ} (hq : 2 ≤ q) (x : Fin N) (e : Edge N) (B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) ≤ (if x ∈ B' \ B then 1 else 0) +
      if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then 1 else 0 := by
  obtain ⟨p0, p1, -⟩ := disc_consts hq
  have hJ := disc_ind_nonneg ((e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B))
  have hX := disc_ind_nonneg (x ∈ B' \ B)
  by_cases he : Ends x e
  · rw [disc_mean_end he]
    by_cases ho : Opens e B B'
    · rw [ite_eq_left ho]
      by_cases hx : x ∈ B' \ B
      · rw [ite_eq_left hx]
        linarith only [p1, hJ]
      · have ho' := ho
        obtain ⟨o1, o2, o3⟩ := ho'
        have h2 : (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) := by
          rcases (he : e.1.1 = x ∨ e.1.2 = x) with h | h
          · have h3 : e.1.1 ∉ B' := fun h3 => hx (by rw [← h]; exact mem_sdiff.2 ⟨h3, o1⟩)
            exact Or.inl ⟨h, mem_sdiff.2 ⟨o3.resolve_left h3, o2⟩⟩
          · have h3 : e.1.2 ∉ B' := fun h3 => hx (by rw [← h]; exact mem_sdiff.2 ⟨h3, o2⟩)
            exact Or.inr ⟨h, mem_sdiff.2 ⟨o3.resolve_right h3, o1⟩⟩
        rw [ite_eq_left h2]
        linarith only [p1, hX]
    · rw [ite_eq_right ho]
      exact add_nonneg hX hJ
  · rw [disc_mean_of_not he]
    linarith only [hJ]

/-- The mean of the potential over the outcomes of one gate. -/
private theorem mean_latePot (q : ℕ) (a₁ a₂ a₃ a : ℝ) (x : Fin N) (t : ℕ) (e : Edge N) (U B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * latePot a₁ a₂ a₃ a x t (del U e) (gateS e mk B) (gateS e mk B') =
      ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) +
      (a₁ + if x ∈ del U e then a₂ else 0) / N *
        (∑ mk, wt q mk * (((gateS e mk B' \ gateS e mk B) \ del U e).card : ℝ) +
          a * (((B' \ B) ∩ U).card - touched ((B' \ B) ∩ U) e)) +
      (if x ∈ del U e then a₃ / (t + 1) else 0) * (((B' \ B) ∩ U).card - touched ((B' \ B) ∩ U) e) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (a₁ + if x ∈ del U e then a₂ else 0) / N := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = if x ∈ del U e then a₃ / ((t : ℝ) + 1) else 0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((B' \ B) ∩ U).card - touched ((B' \ B) ∩ U) e := ⟨_, rfl⟩
  have hg' : (if x ∈ del U e then a₃ * R / ((t : ℝ) + 1) else 0) = g * R := by
    rw [hg]
    by_cases h : x ∈ del U e
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have h : ∀ mk : Mark, wt q mk * latePot a₁ a₂ a₃ a x t (del U e) (gateS e mk B) (gateS e mk B') =
      wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) +
        κ * (wt q mk * (((gateS e mk B' \ gateS e mk B) \ del U e).card : ℝ)) + (κ * (a * R) + g * R) * wt q mk := by
    intro mk
    unfold latePot
    rw [card_untouched_after, ← hR, ← hκ, hg']
    ring
  rw [← hκ, ← hg, ← hR, sum_congr rfl fun mk _ => h mk, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_wt]
  ring

/-! ## Sums over the gate -/

private theorem sum_mul_touched (v : Edge N → ℝ) (A : Finset (Fin N)) :
    ∑ e, v e * touched A e = ∑ y ∈ A, siteRate v y := by
  unfold touched siteRate
  have h : ∀ e, v e * ∑ y ∈ A, (if Ends y e then (1 : ℝ) else 0) = ∑ y ∈ A, if Ends y e then v e else 0 := by
    intro e
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_ind _ _
  rw [sum_congr rfl fun e _ => h e, sum_comm]

private theorem sum_mul_end (v : Edge N → ℝ) (x : Fin N) :
    ∑ e, v e * (if Ends x e then (1 : ℝ) else 0) = siteRate v x := sum_congr rfl fun _ _ => mul_ind _ _

/-- The probability that the gate misses two sites. -/
private theorem sum_miss_two (v : Edge N → ℝ) {x y : Fin N} (hxy : x ≠ y) :
    ∑ e, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends y e then (1 : ℝ) else 0)) =
      ∑ e, v e - siteRate v x - siteRate v y + linkW v x y := by
  have hl : linkW v x y = rateTo v x {y} := by rw [rateTo_eq_sum, sum_singleton]
  have h : ∀ e : Edge N, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends y e then (1 : ℝ) else 0)) =
      v e - (if Ends x e then v e else 0) - (if Ends y e then v e else 0) +
        if (e.1.1 = x ∧ e.1.2 ∈ ({y} : Finset (Fin N))) ∨ (e.1.2 = x ∧ e.1.1 ∈ ({y} : Finset (Fin N))) then v e else 0 := by
    intro e
    have hJ : ((e.1.1 = x ∧ e.1.2 ∈ ({y} : Finset (Fin N))) ∨ (e.1.2 = x ∧ e.1.1 ∈ ({y} : Finset (Fin N)))) ↔
        Ends x e ∧ Ends y e := by
      rw [mem_singleton, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, Or.inr h2⟩
        · exact ⟨Or.inr h1, Or.inl h2⟩
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.symm.trans h2) hxy
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.symm.trans h2) hxy
    by_cases a : Ends x e
    · by_cases b : Ends y e
      · rw [ite_eq_left (hJ.2 ⟨a, b⟩), ite_eq_left a, ite_eq_left b, ite_eq_left a, ite_eq_left b]
        ring
      · have c := mt hJ.1 fun h => b h.2
        rw [ite_eq_right c, ite_eq_left a, ite_eq_right b, ite_eq_left a, ite_eq_right b]
        ring
    · have c := mt hJ.1 fun h => a h.1
      rw [ite_eq_right c, ite_eq_right a, ite_eq_right a]
      by_cases b : Ends y e
      · rw [ite_eq_left b, ite_eq_left b]
        ring
      · rw [ite_eq_right b, ite_eq_right b]
        ring
  rw [hl, sum_congr rfl fun e _ => h e, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  rfl

private theorem sum_miss_one (v : Edge N → ℝ) (x : Fin N) :
    ∑ e, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends x e then (1 : ℝ) else 0)) =
      ∑ e, v e - siteRate v x := by
  have h : ∀ e : Edge N, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends x e then (1 : ℝ) else 0)) =
      v e - if Ends x e then v e else 0 := by
    intro e
    by_cases a : Ends x e
    · rw [ite_eq_left a, ite_eq_left a]
      ring
    · rw [ite_eq_right a, ite_eq_right a]
      ring
  rw [sum_congr rfl fun e _ => h e, sum_sub_distrib]
  rfl

private theorem sum_miss (v : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) :
    ∑ e, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (A.card - touched A e)) =
      ∑ y ∈ A, ∑ e, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends y e then (1 : ℝ) else 0)) := by
  have h : ∀ e : Edge N, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (A.card - touched A e)) =
      ∑ y ∈ A, v e * ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends y e then (1 : ℝ) else 0)) := by
    intro e
    have h1 : (A.card : ℝ) - touched A e = ∑ y ∈ A, (1 - if Ends y e then (1 : ℝ) else 0) := by
      unfold touched
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [h1, mul_sum, mul_sum]
  rw [sum_congr rfl fun e _ => h e, sum_comm]

private theorem sum_lin (v J S τ R : Edge N → ℝ) (X Q α β κ : ℝ) :
    ∑ e, (v e * X + v e * J e + α * (v e * Q + v e * S e) + β * ((v e - v e * τ e) * Q + v e * S e) + κ * (v e * R e)) =
      (∑ e, v e) * X + ∑ e, v e * J e + α * ((∑ e, v e) * Q + ∑ e, v e * S e) +
        β * ((∑ e, v e - ∑ e, v e * τ e) * Q + ∑ e, v e * S e) + κ * ∑ e, v e * R e := by
  simp only [mul_add, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum, sum_mul]

/-! ## The rates of a policy -/

/-- A touched site is hit at the rate `O(1/N)`. -/
private theorem siteRate_touched_le {ε M i : ℝ} {w : Edge N → ℝ} {v : Policy N} (hv : IsPolicy ε w v) (hM : 0 ≤ M)
    (hi : 0 ≤ i) (hiN : i * N = 1) (hw : ∀ e, w e ≤ M * (i * i)) (_hw0 : ∀ e, 0 ≤ w e) (hε : ε ≤ 1 / 128) {t : ℕ}
    {U : Finset (Fin N)} (hU : (U.card : ℝ) ≤ ε * (t + 1)) {y : Fin N} (hy : y ∉ U) : siteRate (v t U) y ≤ 6 * M * i := by
  have hb : 0 ≤ M * (i * i) := mul_nonneg hM (mul_nonneg hi hi)
  have hMi : 0 ≤ M * i := mul_nonneg hM hi
  have hcu : ((univ : Finset (Fin N)).card : ℝ) = N := by rw [card_univ, Fintype.card_fin]
  have hN2 : M * (i * i) * N = M * i := by linear_combination M * i * hiN
  rcases Nat.eq_zero_or_pos t with ht | ht
  · have hU0 : U = ∅ := by
      by_contra hne
      have h1 : 1 ≤ U.card := card_pos.2 (nonempty_iff_ne_empty.2 hne)
      have h2 : (1 : ℝ) ≤ U.card := by exact_mod_cast h1
      rw [ht, Nat.cast_zero, zero_add, mul_one] at hU
      linarith only [h2, hU, hε]
    have h1 : ∀ e, v t U e ≤ M * (i * i) := fun e =>
      (hv.upper_zero t U e (by rw [hU0]; exact notMem_empty _) (by rw [hU0]; exact notMem_empty _)).trans (hw e)
    have h2 := rateTo_le_card hb h1 y univ
    rw [← siteRate_eq_rateTo, hcu] at h2
    linarith only [h2, hN2, hMi]
  · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t := by linarith only [ht1]
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 2 * (N : ℝ) / t := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by
      rw [hz]
      exact div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ht0.le
    have hzt : z * t = 2 * N := by
      rw [hz]
      exact div_mul_cancel₀ _ ht0.ne'
    have hbz : 0 ≤ M * (i * i) * z := mul_nonneg hb hz0
    have h1 : ∀ x, linkW (v t U) y x ≤ 2 * (M * (i * i)) + if x ∈ U then 2 * (M * (i * i) * z) else 0 := by
      intro x
      by_cases hxy : y = x
      · rw [← hxy, linkW_self, ite_eq_right hy]
        linarith only [hb]
      · rw [linkW_of_ne _ hxy]
        by_cases hx : x ∈ U
        · rw [ite_eq_left hx]
          have a1 := hv.upper_one t U ⟨(y, x), hxy⟩ ht (Or.inl hy)
          have a2 := hv.upper_one t U ⟨(x, y), fun h => hxy h.symm⟩ ht (Or.inr hy)
          rw [← hz] at a1 a2
          have b1 := mul_le_mul_of_nonneg_right (hw ⟨(y, x), hxy⟩) (show 0 ≤ 1 + z by linarith only [hz0])
          have b2 := mul_le_mul_of_nonneg_right (hw ⟨(x, y), fun h => hxy h.symm⟩) (show 0 ≤ 1 + z by linarith only [hz0])
          linarith only [a1, a2, b1, b2]
        · rw [ite_eq_right hx, add_zero]
          have a1 := (hv.upper_zero t U ⟨(y, x), hxy⟩ hy hx).trans (hw _)
          have a2 := (hv.upper_zero t U ⟨(x, y), fun h => hxy h.symm⟩ hx hy).trans (hw _)
          linarith only [a1, a2]
    rw [siteRate_eq_sum]
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    rw [sum_add_distrib, ← disc_sum_mem U fun _ => 2 * (M * (i * i) * z), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      hcu]
    have h2 : (U.card : ℝ) ≤ t := by
      have h3 := mul_le_mul_of_nonneg_right hε (show (0 : ℝ) ≤ t + 1 by linarith only [ht0])
      linarith only [hU, h3, ht1]
    have h3 := mul_le_mul_of_nonneg_right h2 hbz
    have h4 : (t : ℝ) * (M * (i * i) * z) = 2 * (M * i) := by
      linear_combination M * (i * i) * hzt + 2 * hN2
    linarith only [h3, h4, hN2, hMi]

/-- The probability that the gate joins two untouched sites. -/
private theorem link_two_le {ε M i : ℝ} {w : Edge N → ℝ} {v : Policy N} (hv : IsPolicy ε w v) (hM : 0 ≤ M)
    (hi : 0 ≤ i) (hiN : i * N = 1) (hw : ∀ e, w e ≤ M * (i * i)) {t : ℕ} (ht : 1 ≤ t) (U : Finset (Fin N)) (x y : Fin N) :
    linkW (v t U) x y ≤ 4 * M * (i * i) + 16 * M * (1 / (t : ℝ) * (1 / (t : ℝ))) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / (t : ℝ) := ⟨_, rfl⟩
  rw [← hz]
  have hb : 0 ≤ M * (i * i) := mul_nonneg hM (mul_nonneg hi hi)
  have h1 : ∀ e, v t U e ≤ M * (i * i) * (2 + 8 * (N * z * (N * z))) := by
    intro e
    refine (hv.upper_two t U e ht).trans ?_
    have h2 : 2 * (N : ℝ) / t = 2 * (N * z) := by
      rw [hz]
      ring
    rw [h2]
    have h3 : (1 + 2 * ((N : ℝ) * z)) ^ 2 ≤ 2 + 8 * (N * z * (N * z)) := by
      have h4 := sq_nonneg (1 - 2 * ((N : ℝ) * z))
      linarith only [h4]
    exact mul_le_mul (hw e) h3 (sq_nonneg _) hb
  have h5 := mul_nonneg hb (show 0 ≤ 2 + 8 * (N * z * (N * z)) by linarith only [mul_self_nonneg ((N : ℝ) * z)])
  refine (linkW_le h5 h1 x y).trans_eq ?_
  linear_combination 16 * M * (z * z) * (i * N + 1) * hiN

/-- **A gate that joins the untouched site `x` to touched sites of `A`.** Early this is rare. Late it is likely only if the
gate is likely to touch `x`. -/
private theorem link_one_le {ε M i c C : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} {v : Policy N}
    (hg : GoodWeight c C (1 / 4) 0 blk w) (hv : IsPolicy ε w v) (hM : 1 ≤ M) (hi : i = 1 / N) (hiN : i * N = 1)
    (hw : ∀ e, w e ≤ M * (i * i)) (hε : ε * (128 * M) ≤ 1) {t : ℕ} (ht : 1 ≤ t) {U A : Finset (Fin N)}
    (hU : (U.card : ℝ) ≤ ε * (t + 1)) {x : Fin N} (hx : x ∈ U) (hA : ∀ y ∈ A, y ∉ U) :
    ∑ y ∈ A, linkW (v t U) x y ≤ (2 * M * i * siteRate (v t U) x + 6 * M * (i * i)) * A.card := by
  have hi0 : 0 ≤ i := by
    rw [hi]
    exact one_div_nonneg.2 (Nat.cast_nonneg _)
  have hi1 : 0 < i := lt_of_le_of_ne hi0 fun h => by
    rw [← h, zero_mul] at hiN
    exact zero_ne_one hiN
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hb : 0 ≤ M * (i * i) := mul_nonneg hM0 (mul_nonneg hi0 hi0)
  have hh : 0 ≤ siteRate (v t U) x := siteRate_nonneg (hv.nonneg t U) x
  have hMih : 0 ≤ 2 * M * i * siteRate (v t U) x := mul_nonneg (mul_nonneg (by linarith only [hM]) hi0) hh
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have key : ∀ y ∈ A, linkW (v t U) x y ≤ 2 * M * i * siteRate (v t U) x + 6 * M * (i * i) := by
    rcases le_or_gt N t with hNt | hNt
    · intro y hy
      have hyU := hA y hy
      have hxy : x ≠ y := fun h => hyU (by rw [← h]; exact hx)
      have hz : 2 * (N : ℝ) / t ≤ 2 := by
        rw [div_le_iff₀ ht0]
        have h1 : (N : ℝ) ≤ t := by exact_mod_cast hNt
        linarith only [h1]
      have hz0 : 0 ≤ 2 * (N : ℝ) / t := div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) ht0.le
      have h1 : ∀ e : Edge N, e.1.1 ∉ U ∨ e.1.2 ∉ U → v t U e ≤ 3 * (M * (i * i)) := by
        intro e he
        refine (hv.upper_one t U e ht he).trans ?_
        have h2 := mul_le_mul (hw e) (show 1 + 2 * (N : ℝ) / t ≤ 3 by linarith only [hz])
          (by linarith only [hz0]) hb
        linarith only [h2]
      rw [linkW_of_ne _ hxy]
      linarith only [h1 ⟨(x, y), hxy⟩ (Or.inr hyU), h1 ⟨(y, x), hxy.symm⟩ (Or.inl hyU), hMih]
    · obtain ⟨ρ, hρ⟩ := hv.ratio t U
      have h1 : ∀ y, y ∉ U → linkW (v t U) x y = ρ x * linkW w x y := by
        intro y hyU
        have hxy : x ≠ y := fun h => hyU (by rw [← h]; exact hx)
        have a1 : v t U ⟨(x, y), hxy⟩ = ρ x * w ⟨(x, y), hxy⟩ := by
          refine hρ x hx ⟨(x, y), hxy⟩ (Or.inl rfl) fun k hk hke => ?_
          rcases hke with h | h
          · exact h.symm
          · exact absurd (by rw [show y = k from h]; exact hk : y ∈ U) hyU
        have a2 : v t U ⟨(y, x), hxy.symm⟩ = ρ x * w ⟨(y, x), hxy.symm⟩ := by
          refine hρ x hx ⟨(y, x), hxy.symm⟩ (Or.inr rfl) fun k hk hke => ?_
          rcases hke with h | h
          · exact absurd (by rw [show y = k from h]; exact hk : y ∈ U) hyU
          · exact h.symm
        rw [linkW_of_ne _ hxy, linkW_of_ne _ hxy, a1, a2, mul_add]
      obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ y ∈ Uᶜ, linkW w x y := ⟨_, rfl⟩
      have h2 : ∑ y ∈ Uᶜ, linkW (v t U) x y = ρ x * σ := by
        rw [hσ, mul_sum]
        exact sum_congr rfl fun y hy => h1 y (mem_compl.1 hy)
      have h3 : ρ x * σ ≤ siteRate (v t U) x := by
        rw [← h2, siteRate_eq_sum, ← sum_add_sum_compl U fun y => linkW (v t U) x y]
        exact le_add_of_nonneg_left (sum_nonneg fun y _ => linkW_nonneg (hv.nonneg t U) x y)
      have h4 : 0 ≤ ρ x * σ := by
        rw [← h2]
        exact sum_nonneg fun y _ => linkW_nonneg (hv.nonneg t U) x y
      have h5 : i ≤ σ := by
        have a1 := hg.rate_ge x
        rw [siteRate_eq_sum, ← sum_add_sum_compl U fun y => linkW w x y, ← hσ] at a1
        have a2 := rateTo_le_card hb hw x U
        rw [rateTo_eq_sum] at a2
        have a3 : (1 - 1 / 4 : ℝ) * (2 / N) = 3 / 2 * i := by
          rw [hi]
          ring
        have a4 : (t : ℝ) + 1 ≤ N := by exact_mod_cast hNt
        have a5 : ε * (t + 1) * (128 * M) ≤ N := by
          have b1 := mul_le_mul_of_nonneg_right hε (show (0 : ℝ) ≤ t + 1 by linarith only [ht0])
          linarith only [b1, a4]
        have a6 := mul_le_mul_of_nonneg_right hU (show 0 ≤ 128 * M by linarith only [hM])
        have a7 := mul_le_mul_of_nonneg_left (a6.trans a5) (mul_nonneg hi0 hi0)
        have a8 : i * i * (N : ℝ) = i := by linear_combination i * hiN
        rw [a3] at a1
        linarith only [a1, a2, a7, a8, hi0]
      have hρ0 : 0 ≤ ρ x := by
        by_contra hneg
        have a1 := mul_neg_of_neg_of_pos (not_le.1 hneg) (lt_of_lt_of_le hi1 h5)
        linarith only [a1, h4]
      have h6 : ρ x * i ≤ siteRate (v t U) x := (mul_le_mul_of_nonneg_left h5 hρ0).trans h3
      intro y hy
      rw [h1 y (hA y hy)]
      have h7 := mul_le_mul_of_nonneg_left (linkW_le hb hw x y) hρ0
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * M * i from mul_nonneg (by linarith only [hM]) hi0)
      linarith only [h7, h8, hb]
  refine (sum_le_card_nsmul A _ _ key).trans_eq ?_
  exact (nsmul_eq_mul _ _).trans (mul_comm _ _)

/-! ## The inequalities between numbers -/

private theorem num_touched {M i k z X d₁ d₀ s G Sg₁ Sg₀ : ℝ} (hM : 1 ≤ M) (hi : 0 ≤ i) (hz2 : z ≤ 2 * k) (hX : 0 ≤ X)
    (h₁ : 0 ≤ d₁) (h₀ : 0 ≤ d₀) (hs : s ≤ 1) (hG : G ≤ 2 * M * (i * i) * d₁ + (2 * M * (i * i) + 4 * M * i * z) * d₀)
    (hSg₁ : Sg₁ ≤ 6 * M * i * d₁) (hSg₀ : k * d₀ ≤ Sg₀) :
    s * X + G + 4 * M * i * (s * (d₁ + 4 * d₀) + (Sg₁ - 2 * Sg₀)) ≤ (1 + 22 * M * i) * (X + 4 * M * i * (d₁ + 4 * d₀)) := by
  have hMi : 0 ≤ M * i := mul_nonneg (by linarith only [hM]) hi
  have a1 := mul_le_mul_of_nonneg_right hs hX
  have a2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ d₁ + 4 * d₀ by linarith only [h₁, h₀])
  have a3 : s * (d₁ + 4 * d₀) + (Sg₁ - 2 * Sg₀) ≤ d₁ + 4 * d₀ + 6 * M * i * d₁ - 2 * (k * d₀) := by
    linarith only [a2, hSg₁, hSg₀]
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 4 * M * i by linarith only [hMi])
  have a5 := mul_le_mul_of_nonneg_right hz2 (mul_nonneg hMi h₀)
  have b1 : 0 ≤ M * i * i * d₁ := mul_nonneg (mul_nonneg hMi hi) h₁
  have b0 : 0 ≤ M * i * i * d₀ := mul_nonneg (mul_nonneg hMi hi) h₀
  have c1 := mul_nonneg (sub_nonneg.2 hM) b1
  have c0 := mul_nonneg (sub_nonneg.2 hM) b0
  have c2 := mul_nonneg hMi hX
  linarith only [a1, hG, a4, a5, b1, b0, c1, c0, c2]

private theorem num_untouched {M i k z l h X d₁ d₀ e₀ s G₁ G₀ Sg₁ L Y : ℝ} (hM : 1 ≤ M) (hi : 0 ≤ i) (hi1 : i ≤ 1)
    (hk : 0 ≤ k) (hz : 0 ≤ z) (hl : 0 ≤ l) (hz2 : z ≤ 2 * k) (hkM : k * (128 * M) ≤ 1) (hkl : k * (1 - k) ≤ l)
    (hkl2 : k ≤ 2 * l) (hX : 0 ≤ X) (h₁ : 0 ≤ d₁) (he : 0 ≤ e₀) (he' : e₀ ≤ d₀) (hs : s ≤ 1)
    (hY : Y = 4 * M * (i * i) + 16 * M * (z * z)) (hG₁ : G₁ ≤ (2 * M * i * h + 6 * M * (i * i)) * d₁) (hG₀ : G₀ ≤ Y * e₀)
    (hh : 0 ≤ h) (hSg₁ : Sg₁ ≤ 6 * M * i * d₁) (hL : L ≤ (d₀ - e₀) * (1 - k) + e₀ * (1 - 2 * k + Y)) :
    s * X + (G₁ + G₀) + 4 * M * i * (s * (d₁ + 4 * d₀) + Sg₁) + 2 * M * i * ((s - h) * (d₁ + 4 * d₀) + Sg₁) +
      128 * M * k * L ≤ (1 + 22 * M * i) * (X + 6 * M * i * (d₁ + 4 * d₀) + 128 * M * d₀ * l) := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hMi : 0 ≤ M * i := mul_nonneg hM0 hi
  have h₀ : 0 ≤ d₀ := he.trans he'
  have a1 := mul_le_mul_of_nonneg_right hs hX
  have a2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ d₁ + 4 * d₀ by linarith only [h₁, h₀])
  have a3 : s * (d₁ + 4 * d₀) + Sg₁ ≤ d₁ + 4 * d₀ + 6 * M * i * d₁ := by linarith only [a2, hSg₁]
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 6 * M * i by linarith only [hMi])
  -- the weight for the untouched site `x` pays for the gates that join it to a touched difference
  have a5 : 0 ≤ M * i * h * d₀ := mul_nonneg (mul_nonneg hMi hh) h₀
  -- the last term pays for the gates that join `x` to an untouched difference
  have b1 : z * z ≤ 2 * k * (2 * k) := mul_le_mul hz2 hz2 hz (by linarith only [hk])
  have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg hM0 he)
  have b3 := mul_le_mul_of_nonneg_left hkM (mul_nonneg hk he)
  have b4 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 128 * M * k from mul_nonneg (by linarith only [hM0]) hk)
  have b5 : 16 * M * (z * z) * e₀ ≤ k * e₀ / 2 := by linarith only [b2, b3]
  have b6 := mul_le_mul_of_nonneg_left b5 (show 0 ≤ 128 * M * k from mul_nonneg (by linarith only [hM0]) hk)
  have b7 := mul_le_mul_of_nonneg_left hkl (show 0 ≤ 128 * M * d₀ from mul_nonneg (by linarith only [hM0]) h₀)
  -- the terms of order `1/N²`
  have c1 : 0 ≤ M * i * i * d₁ := mul_nonneg (mul_nonneg hMi hi) h₁
  have c0 : 0 ≤ M * i * i * d₀ := mul_nonneg (mul_nonneg hMi hi) h₀
  have c2 := mul_nonneg (sub_nonneg.2 hM) c1
  have c3 := mul_nonneg (sub_nonneg.2 hM) c0
  have c4 := mul_nonneg hMi hX
  have c5 := mul_le_mul_of_nonneg_left he' (mul_nonneg hMi hi)
  have d1 : M * M * (i * i) * k * e₀ ≤ M * M * i * (2 * l) * d₀ := by
    have t0 : 0 ≤ M * M := mul_nonneg hM0 hM0
    have t1 : i * i ≤ i := mul_le_of_le_one_right hi hi1
    have t2 : i * i * k ≤ i * (2 * l) := mul_le_mul t1 hkl2 hk hi
    have t3 : i * i * k * e₀ ≤ i * (2 * l) * d₀ := mul_le_mul t2 he' he (mul_nonneg hi (by linarith only [hl]))
    have t4 := mul_le_mul_of_nonneg_left t3 t0
    linarith only [t4]
  have d2 : 0 ≤ M * M * i * l * d₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hi) hl) h₀
  rw [hY] at b4 hG₀
  linarith only [a1, a4, a5, b2, b4, b6, b7, c1, c0, c2, c3, c4, c5, d1, d2, hG₁, hG₀]

/-! ## One gate of a policy -/

/-- **One gate.** The potential grows at most by the factor `1 + K/N`. The function is evaluated with the number of the gates
after the next one. -/
theorem latePot_step {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {c C : ℝ} (_hc : 0 < c) :
    ∃ a₁ a₂ a₃ a K ε' : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a ∧ 0 < K ∧ 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ,
      ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) 0 blk w →
      IsPolicy ε w v → ∀ (x : Fin N) (t : ℕ) (U B B' : Finset (Fin N)), B ⊆ B' →
        ∑ e, v t U e * ∑ mk, wt q mk * latePot a₁ a₂ a₃ a x t (del U e) (gateS e mk B) (gateS e mk B') ≤
          (1 + K / N) * latePot a₁ a₂ a₃ a x (t + 1) U B B' := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |C| + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by linarith only [hM, abs_nonneg C]
  have hM0 : 0 < M := by linarith only [hM1]
  refine ⟨4 * M, 2 * M, 128 * M, 4, 22 * M, 1 / (128 * M), by linarith only [hM0], by linarith only [hM0],
    by linarith only [hM0], by norm_num, by linarith only [hM0], one_div_pos.2 (by linarith only [hM0]),
    fun ε hε hε' => ⟨1, fun N blk w v hN hw hv x t U B B' _ => ?_⟩⟩
  have hεM : ε * (128 * M) ≤ 1 := (le_div_iff₀ (by linarith only [hM0])).1 hε'
  have hε1 : ε ≤ 1 / 128 := by
    have h1 := mul_le_mul_of_nonneg_left hM1 hε.le
    linarith only [h1, hεM]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN1]
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / (N : ℝ) := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by
    rw [hi]
    exact (one_div_pos.2 hN0).le
  have hiN : i * N = 1 := by
    rw [hi]
    exact one_div_mul_cancel hN0.ne'
  have i1 : i ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hN1 i0
    linarith only [h1, hiN]
  have hwM : ∀ e, w e ≤ M * (i * i) := fun e => by
    have h1 : C / (N : ℝ) ^ 2 = C * (i * i) := by
      rw [hi]
      ring
    have h2 : C * (i * i) ≤ M * (i * i) :=
      mul_le_mul_of_nonneg_right (by linarith only [hM, le_abs_self C]) (mul_nonneg i0 i0)
    exact (hw.le e).trans (h1.trans_le h2)
  -- the right-hand side
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Finset (Fin N), D₁ = (B' \ B) \ U := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Finset (Fin N), D₀ = (B' \ B) ∩ U := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = if x ∈ B' \ B then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact disc_ind_nonneg _
  have d1 : (0 : ℝ) ≤ D₁.card := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ D₀.card := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 / ((t : ℝ) + 2) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by
    rw [hk]
    exact one_div_nonneg.2 (by linarith only [hT0])
  have l0 : 0 ≤ l := by
    rw [hl]
    exact one_div_nonneg.2 (by linarith only [hT0])
  have hkT : k * ((t : ℝ) + 1) = 1 := by
    rw [hk]
    exact one_div_mul_cancel (by linarith only [hT0] : (0 : ℝ) < (t : ℝ) + 1).ne'
  have hlT : l * ((t : ℝ) + 2) = 1 := by
    rw [hl]
    exact one_div_mul_cancel (by linarith only [hT0] : (0 : ℝ) < (t : ℝ) + 2).ne'
  have hR : latePot (4 * M) (2 * M) (128 * M) 4 x (t + 1) U B B' =
      X + (4 * M + if x ∈ U then 2 * M else 0) * i * (D₁.card + 4 * D₀.card) +
        if x ∈ U then 128 * M * D₀.card * l else 0 := by
    have h1 : ((t + 1 : ℕ) : ℝ) + 1 = t + 2 := by
      push_cast
      ring
    unfold latePot
    rw [h1, ← hD₁, ← hD₀, ← hX, hi, hl, mul_one_div, mul_one_div]
  have hR0 : 0 ≤ latePot (4 * M) (2 * M) (128 * M) 4 x (t + 1) U B B' := by
    have h1 : 0 ≤ if x ∈ U then 2 * M else 0 := by
      split_ifs
      · linarith only [hM0]
      · exact le_rfl
    have h2 : 0 ≤ if x ∈ U then 128 * M * D₀.card * l else 0 := by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by linarith only [hM0]) d0) l0
      · exact le_rfl
    rw [hR]
    exact add_nonneg (add_nonneg hX0 (mul_nonneg (mul_nonneg (by linarith only [h1, hM0]) i0)
      (by linarith only [d1, d0]))) h2
  have hKi : 22 * M / (N : ℝ) = 22 * M * i := by
    rw [hi]
    ring
  by_cases hstop : ε * ((t : ℝ) + 1) < U.card
  · refine (sum_eq_zero fun e _ => ?_).le.trans ?_
    · rw [hv.stop t U e hstop, zero_mul]
    rw [hKi]
    have h1 := mul_nonneg hM0.le i0
    exact mul_nonneg (by linarith only [h1]) hR0
  have hU : (U.card : ℝ) ≤ ε * (t + 1) := not_lt.1 hstop
  have hs1 := hv.sum_le t U
  have hvn := hv.nonneg t U
  -- the sums over the gate
  have hSg₁ : ∑ e, v t U e * touched D₁ e ≤ 6 * M * i * D₁.card := by
    rw [sum_mul_touched]
    refine (sum_le_card_nsmul D₁ _ (6 * M * i) fun y hy => ?_).trans_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _))
    refine siteRate_touched_le hv hM0.le i0 hiN hwM hw.nonneg hε1 hU ?_
    rw [hD₁] at hy
    exact (mem_sdiff.1 hy).2
  have hhaz : ∀ y ∈ U, k ≤ siteRate (v t U) y := fun y hy => by
    rw [hk]
    exact hv.hazard t U hU y hy
  have hD₀U : ∀ y ∈ D₀, y ∈ U := fun y hy => by
    rw [hD₀] at hy
    exact (mem_inter.1 hy).2
  have hD₁U : ∀ y ∈ D₁, y ∉ U := fun y hy => by
    rw [hD₁] at hy
    exact (mem_sdiff.1 hy).2
  have hSg₀ : k * D₀.card ≤ ∑ e, v t U e * touched D₀ e := by
    rw [sum_mul_touched]
    have h1 := card_nsmul_le_sum D₀ (fun y => siteRate (v t U) y) k fun y hy => hhaz y (hD₀U y hy)
    rw [nsmul_eq_mul] at h1
    linarith only [h1]
  have hG : ∑ e, v t U e * (if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then (1 : ℝ) else 0) =
      ∑ y ∈ D₁, linkW (v t U) x y + ∑ y ∈ D₀, linkW (v t U) x y := by
    have h1 : ∑ e, v t U e * (if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then (1 : ℝ) else 0) =
        rateTo (v t U) x (B' \ B) := sum_congr rfl fun e _ => mul_ind _ _
    rw [h1, rateTo_eq_sum, hD₁, hD₀, add_comm]
    exact (sum_inter_add (B' \ B) U fun y => linkW (v t U) x y).symm
  -- one gate
  have hone : ∀ e, ∑ mk, wt q mk * latePot (4 * M) (2 * M) (128 * M) 4 x t (del U e) (gateS e mk B) (gateS e mk B') ≤
      X + (if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then (1 : ℝ) else 0) +
        (4 * M + if x ∈ del U e then 2 * M else 0) * i *
          (D₁.card + 4 * D₀.card + touched D₁ e - 2 * touched D₀ e) +
        (if x ∈ del U e then 128 * M * k else 0) * (D₀.card - touched D₀ e) := by
    intro e
    rw [mean_latePot]
    have h1 := mean_site_after hq x e B B'
    have h2 := mean_touched_after hq e U B B'
    rw [← hX] at h1
    rw [← hD₁, ← hD₀] at h2
    have h3 : (4 * M + if x ∈ del U e then 2 * M else 0) / (N : ℝ) = (4 * M + if x ∈ del U e then 2 * M else 0) * i := by
      rw [hi, mul_one_div]
    have h4 : 0 ≤ (4 * M + if x ∈ del U e then 2 * M else 0) * i := by
      refine mul_nonneg ?_ i0
      split_ifs
      · linarith only [hM0]
      · linarith only [hM0]
    have h5 : 128 * M / ((t : ℝ) + 1) = 128 * M * k := by rw [hk, mul_one_div]
    rw [h3, h5, ← hD₀]
    refine add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left ?_ h4)) le_rfl
    linarith only [h2]
  rw [hR, hKi]
  by_cases hx : x ∈ U
  · -- `x` is untouched
    have hU1 : (1 : ℝ) ≤ U.card := by
      have h1 : 1 ≤ U.card := card_pos.2 ⟨x, hx⟩
      exact_mod_cast h1
    have hkM : k * (128 * M) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right (hU1.trans hU) (show 0 ≤ 128 * M by linarith only [hM0])
      have h2 := mul_le_mul_of_nonneg_right hεM (show (0 : ℝ) ≤ t + 1 by linarith only [hT0])
      have h3 : 128 * M ≤ (t : ℝ) + 1 := by linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 k0
      linarith only [h4, hkT]
    have ht1' : (1 : ℝ) ≤ t := by
      have h1 := mul_le_mul_of_nonneg_right hε1 (show (0 : ℝ) ≤ t + 1 by linarith only [hT0])
      linarith only [h1, hU1, hU]
    have ht1 : 1 ≤ t := by exact_mod_cast ht1'
    have ht0 : (0 : ℝ) < t := by linarith only [ht1']
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / (t : ℝ) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by
      rw [hz]
      exact (one_div_pos.2 ht0).le
    have hzT : z * (t : ℝ) = 1 := by
      rw [hz]
      exact one_div_mul_cancel ht0.ne'
    have hz2 : z ≤ 2 * k := by
      have h1 : 2 * k - z = z * k * ((t : ℝ) - 1) := by linear_combination (-(2 * k)) * hzT + z * hkT
      have h2 := mul_nonneg (mul_nonneg z0 k0) (sub_nonneg.2 ht1')
      linarith only [h1, h2]
    have hkl : k * (1 - k) ≤ l := by
      have h1 : l - k * (1 - k) = l * (k * k) := by
        linear_combination (k - k * k) * hlT + (k * l - l) * hkT
      have h2 := mul_nonneg l0 (mul_nonneg k0 k0)
      linarith only [h1, h2]
    have hkl2 : k ≤ 2 * l := by
      have h1 : 2 * l - k = l * k * t := by linear_combination (-(2 * l)) * hkT + k * hlT
      have h2 := mul_nonneg (mul_nonneg l0 k0) hT0
      linarith only [h1, h2]
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 4 * M * (i * i) + 16 * M * (z * z) := ⟨_, rfl⟩
    have hYl : ∀ y, linkW (v t U) x y ≤ Y := fun y => by
      rw [hY, hz]
      exact link_two_le hv hM0.le i0 hiN hwM ht1 U x y
    have hG₁ := link_one_le hw hv hM1 hi hiN hwM hεM ht1 hU hx hD₁U
    have hG₀ : ∑ y ∈ D₀, linkW (v t U) x y ≤ Y * (D₀.erase x).card := by
      rw [← sum_erase D₀ (f := fun y => linkW (v t U) x y) (linkW_self (v t U) x)]
      exact (sum_le_card_nsmul _ _ Y fun y _ => hYl y).trans_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _))
    have hEc : ((D₀.erase x).card : ℝ) ≤ D₀.card := by exact_mod_cast card_le_card (erase_subset x D₀)
    have hxh := hhaz x hx
    have hL : ∑ e, v t U e * ((1 - if Ends x e then (1 : ℝ) else 0) * (D₀.card - touched D₀ e)) ≤
        (D₀.card - (D₀.erase x).card) * (1 - k) + (D₀.erase x).card * (1 - 2 * k + Y) := by
      rw [sum_miss]
      have h1 : ∑ y ∈ D₀.erase x, ∑ e, v t U e *
          ((1 - if Ends x e then (1 : ℝ) else 0) * (1 - if Ends y e then (1 : ℝ) else 0)) ≤
          (D₀.erase x).card * (1 - 2 * k + Y) := by
        refine (sum_le_card_nsmul _ _ (1 - 2 * k + Y) fun y hy => ?_).trans_eq (nsmul_eq_mul _ _)
        obtain ⟨hyx, hyD⟩ := mem_erase.1 hy
        rw [sum_miss_two (v t U) hyx.symm]
        linarith only [hs1, hxh, hhaz y (hD₀U y hyD), hYl y]
      by_cases hxD : x ∈ D₀
      · have h2 := card_erase_add_one hxD
        have h2' : ((D₀.erase x).card : ℝ) + 1 = D₀.card := by exact_mod_cast h2
        rw [← sum_erase_add D₀ _ hxD, sum_miss_one, ← h2']
        linarith only [h1, hs1, hxh]
      · rw [erase_eq_of_notMem hxD] at h1 ⊢
        rw [sub_self, zero_mul, zero_add]
        exact h1
    have hterm : ∀ e, v t U e * ∑ mk, wt q mk *
        latePot (4 * M) (2 * M) (128 * M) 4 x t (del U e) (gateS e mk B) (gateS e mk B') ≤
        v t U e * X + v t U e * (if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then (1 : ℝ) else 0) +
          4 * M * i * (v t U e * (D₁.card + 4 * D₀.card) + v t U e * touched D₁ e) +
          2 * M * i * ((v t U e - v t U e * (if Ends x e then (1 : ℝ) else 0)) * (D₁.card + 4 * D₀.card) +
            v t U e * touched D₁ e) +
          128 * M * k * (v t U e * ((1 - if Ends x e then (1 : ℝ) else 0) * (D₀.card - touched D₀ e))) := by
      intro e
      refine (mul_le_mul_of_nonneg_left (hone e) (hvn e)).trans ?_
      have hMi := mul_nonneg hM0.le i0
      have t1 := mul_nonneg hMi (mul_nonneg (hvn e) (touched_nonneg D₁ e))
      have t0 := mul_nonneg hMi (mul_nonneg (hvn e) (touched_nonneg D₀ e))
      by_cases he : Ends x e
      · have h1 : x ∉ del U e := fun h => (mem_del.1 h).2 he
        rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left he]
        linarith only [t1, t0]
      · have h1 : x ∈ del U e := mem_del.2 ⟨hx, he⟩
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right he]
        linarith only [t1, t0]
    refine (sum_le_sum fun e _ => hterm e).trans ?_
    rw [sum_lin (v t U), sum_mul_end, hG, ite_eq_left hx, ite_eq_left hx]
    have hfin := num_untouched hM1 i0 i1 k0 z0 l0 hz2 hkM hkl hkl2 hX0 d1 (Nat.cast_nonneg (D₀.erase x).card) hEc hs1 hY hG₁
      hG₀ (siteRate_nonneg hvn x) hSg₁ hL
    refine hfin.trans (le_of_eq ?_)
    ring
  · -- `x` is touched
    have hxd : ∀ e, x ∉ del U e := fun e h => hx (mem_del.1 h).1
    have hz : ∃ z : ℝ, z ≤ 2 * k ∧ ∀ y ∈ D₀, linkW (v t U) x y ≤ 2 * M * (i * i) + 4 * M * i * z := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · refine ⟨0, by linarith only [k0], fun y hy => ?_⟩
        have h1 : 1 ≤ U.card := card_pos.2 ⟨y, hD₀U y hy⟩
        have h2 : (1 : ℝ) ≤ U.card := by exact_mod_cast h1
        rw [ht, Nat.cast_zero, zero_add, mul_one] at hU
        linarith only [h2, hU, hε1]
      · have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht
        have ht0 : (0 : ℝ) < t := by linarith only [ht1']
        have hzT : 1 / (t : ℝ) * t = 1 := one_div_mul_cancel ht0.ne'
        refine ⟨1 / (t : ℝ), ?_, fun y _ => ?_⟩
        · have h1 : 2 * k - 1 / (t : ℝ) = 1 / (t : ℝ) * k * ((t : ℝ) - 1) := by
            linear_combination (-(2 * k)) * hzT + 1 / (t : ℝ) * hkT
          have h2 := mul_nonneg (mul_nonneg (one_div_pos.2 ht0).le k0) (sub_nonneg.2 ht1')
          linarith only [h1, h2]
        · have h2 : 0 ≤ 1 + 2 * (N : ℝ) / t := by
            have h3 : 0 ≤ 2 * (N : ℝ) / t := div_nonneg (by linarith only [hN0]) ht0.le
            linarith only [h3]
          have h1 : ∀ e : Edge N, e.1.1 ∉ U ∨ e.1.2 ∉ U → v t U e ≤ M * (i * i) * (1 + 2 * N / t) := fun e he =>
            (hv.upper_one t U e ht he).trans (mul_le_mul_of_nonneg_right (hwM e) h2)
          have h4 : 2 * (M * (i * i) * (1 + 2 * (N : ℝ) / t)) = 2 * M * (i * i) + 4 * M * i * (1 / (t : ℝ)) := by
            linear_combination 4 * M * i * (1 / (t : ℝ)) * hiN
          rw [← h4]
          by_cases hxy : x = y
          · rw [← hxy, linkW_self]
            exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hM0.le (mul_nonneg i0 i0)) h2)
          · rw [linkW_of_ne _ hxy]
            linarith only [h1 ⟨(x, y), hxy⟩ (Or.inl hx), h1 ⟨(y, x), fun h => hxy h.symm⟩ (Or.inr hx)]
    obtain ⟨z, hz2, hzl⟩ := hz
    have hG₁ : ∑ y ∈ D₁, linkW (v t U) x y ≤ 2 * M * (i * i) * D₁.card := by
      refine (sum_le_card_nsmul D₁ _ (2 * M * (i * i)) fun y hy => ?_).trans_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _))
      by_cases hxy : x = y
      · rw [← hxy, linkW_self]
        exact mul_nonneg (by linarith only [hM0]) (mul_nonneg i0 i0)
      · have hyU := hD₁U y hy
        have a1 := (hv.upper_zero t U ⟨(x, y), hxy⟩ hx hyU).trans (hwM _)
        have a2 := (hv.upper_zero t U ⟨(y, x), fun h => hxy h.symm⟩ hyU hx).trans (hwM _)
        rw [linkW_of_ne _ hxy]
        linarith only [a1, a2]
    have hG₀ : ∑ y ∈ D₀, linkW (v t U) x y ≤ (2 * M * (i * i) + 4 * M * i * z) * D₀.card :=
      (sum_le_card_nsmul D₀ _ _ hzl).trans_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _))
    have hterm : ∀ e, v t U e * ∑ mk, wt q mk *
        latePot (4 * M) (2 * M) (128 * M) 4 x t (del U e) (gateS e mk B) (gateS e mk B') ≤
        v t U e * X + v t U e * (if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then (1 : ℝ) else 0) +
          4 * M * i * (v t U e * (D₁.card + 4 * D₀.card) + v t U e * (touched D₁ e - 2 * touched D₀ e)) +
          0 * ((v t U e - v t U e * 0) * (D₁.card + 4 * D₀.card) + v t U e * (touched D₁ e - 2 * touched D₀ e)) +
          0 * (v t U e * 0) := by
      intro e
      refine (mul_le_mul_of_nonneg_left (hone e) (hvn e)).trans (le_of_eq ?_)
      rw [ite_eq_right (hxd e), ite_eq_right (hxd e)]
      ring
    have hS : ∑ e, v t U e * (touched D₁ e - 2 * touched D₀ e) =
        ∑ e, v t U e * touched D₁ e - 2 * ∑ e, v t U e * touched D₀ e := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    refine (sum_le_sum fun e _ => hterm e).trans ?_
    rw [sum_lin (v t U) _ (fun e => touched D₁ e - 2 * touched D₀ e) (fun _ => 0) (fun _ => 0), hG, hS, ite_eq_right hx,
      ite_eq_right hx, zero_mul, zero_mul]
    have hfin := num_touched hM1 i0 hz2 hX0 d1 d0 hs1 (add_le_add hG₁ hG₀) hSg₁ hSg₀
    linarith only [hfin]

/-! ## All gates -/

private theorem gate_const_mul (q : ℕ) (v : Edge N → ℝ) (a : ℝ) (f : Edge N → Mark → ℝ) :
    ∑ e, v e * ∑ mk, wt q mk * (a * f e mk) = a * ∑ e, v e * ∑ mk, wt q mk * f e mk := by
  simp only [mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun mk _ => by ring

/-- **The last gates.** -/
theorem discLate : DiscLate := by
  intro q m c C s₀ hq hc hs₀
  have hq1 : 1 ≤ q := by omega
  obtain ⟨a₁, a₂, a₃, a, K, ε', h₁, h₂, h₃, ha, hK, hε', hstep⟩ := latePot_step hq m (C := C) hc
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + (a₁ + a₂) * (1 + a) + a₃ / s₀ := ⟨_, rfl⟩
  have h3s : 0 ≤ a₃ / s₀ := (div_pos h₃ hs₀).le
  have h12 : 0 ≤ (a₁ + a₂) * (1 + a) := mul_nonneg (by linarith only [h₁, h₂]) (by linarith only [ha])
  refine ⟨Real.exp (K * (s₀ + 1)) * κ, ε', hε', fun ε hε hεε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hstep ε hε hεε
  refine ⟨max N₀ 1, fun N blk w v hN hw hv k hk1 hk2 U B B' hBB x => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hKN : 0 ≤ K / (N : ℝ) := (div_pos hK hN0).le
  have hb0 : 0 ≤ 1 + K / (N : ℝ) := by linarith only [hKN]
  -- the potential is at least the difference at `x`
  have hlow : ∀ (t : ℕ) (U B B' : Finset (Fin N)),
      (if x ∈ B' \ B then (1 : ℝ) else 0) ≤ latePot a₁ a₂ a₃ a x t U B B' := by
    intro t U B B'
    have t1 : 0 ≤ (a₁ + if x ∈ U then a₂ else 0) / (N : ℝ) := by
      refine div_nonneg ?_ hN0.le
      split_ifs
      · linarith only [h₁, h₂]
      · linarith only [h₁]
    have t2 : 0 ≤ (((B' \ B) \ U).card : ℝ) + a * ((B' \ B) ∩ U).card :=
      add_nonneg (Nat.cast_nonneg _) (mul_nonneg ha.le (Nat.cast_nonneg _))
    have t3 : 0 ≤ if x ∈ U then a₃ * (((B' \ B) ∩ U).card : ℝ) / ((t : ℝ) + 1) else 0 := by
      split_ifs
      · exact div_nonneg (mul_nonneg h₃.le (Nat.cast_nonneg _)) (Nat.cast_add_one_pos t).le
      · exact le_rfl
    have t4 := mul_nonneg t1 t2
    unfold latePot
    linarith only [t3, t4]
  have hmain := polMean_state_le hv.nonneg hq1 (fun B B' => B ⊆ B') (fun e mk _ _ h => gateS_mono e mk h)
    (fun t U B B' => (1 + K / (N : ℝ)) ^ t * latePot a₁ a₂ a₃ a x t U B B') 0 k
    (fun t _ _ U B B' h => by
      have h1 := mul_le_mul_of_nonneg_left (hN₀ N blk w v ((le_max_left N₀ 1).trans hN) hw hv x t U B B' h)
        (pow_nonneg hb0 t)
      have h2 := gate_const_mul q (v t U) ((1 + K / (N : ℝ)) ^ t) fun e mk =>
        latePot a₁ a₂ a₃ a x t (del U e) (gateS e mk B) (gateS e mk B')
      refine h2.trans_le (h1.trans_eq ?_)
      rw [pow_succ, mul_assoc])
    U B B' hBB
  have h1 : polMean v 0 k U (fun S => suppEx q S.reverse fun φ => if x ∈ φ B' \ φ B then (1 : ℝ) else 0) ≤
      polMean v 0 k U fun S => suppEx q S.reverse fun φ =>
        (1 + K / (N : ℝ)) ^ 0 * latePot a₁ a₂ a₃ a x 0 (Cover.rest U S) (φ B) (φ B') := by
    refine polMean_mono hv.nonneg 0 k U fun S _ => suppEx_mono_nested hq1 _ fun φ _ _ => ?_
    rw [pow_zero, one_mul]
    exact hlow 0 _ _ _
  refine h1.trans (hmain.trans ?_)
  rw [Nat.zero_add]
  -- the potential at the start
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((B' \ B).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = if x ∈ B' \ B then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact disc_ind_nonneg _
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact Nat.cast_nonneg _
  have hdN : 0 ≤ d / N := div_nonneg hd0 hN0.le
  have hc1 : (((B' \ B) \ U).card : ℝ) ≤ d := by
    rw [hd]
    exact_mod_cast card_le_card sdiff_subset
  have hc0 : (((B' \ B) ∩ U).card : ℝ) ≤ d := by
    rw [hd]
    exact_mod_cast card_le_card inter_subset_left
  have hP : latePot a₁ a₂ a₃ a x k U B B' ≤ κ * (X + d / N) := by
    have t1 : (a₁ + if x ∈ U then a₂ else 0) / (N : ℝ) * ((((B' \ B) \ U).card : ℝ) + a * ((B' \ B) ∩ U).card) ≤
        (a₁ + a₂) * (1 + a) * (d / N) := by
      have s1 : (a₁ + if x ∈ U then a₂ else 0) / (N : ℝ) ≤ (a₁ + a₂) / N := by
        refine div_le_div_of_nonneg_right ?_ hN0.le
        split_ifs
        · exact le_rfl
        · linarith only [h₂]
      have s2 : (((B' \ B) \ U).card : ℝ) + a * ((B' \ B) ∩ U).card ≤ (1 + a) * d := by
        have s3 := mul_le_mul_of_nonneg_left hc0 ha.le
        linarith only [hc1, s3]
      refine (mul_le_mul s1 s2 (add_nonneg (Nat.cast_nonneg _) (mul_nonneg ha.le (Nat.cast_nonneg _)))
        (div_nonneg (by linarith only [h₁, h₂]) hN0.le)).trans_eq ?_
      ring
    have t2 : (if x ∈ U then a₃ * (((B' \ B) ∩ U).card : ℝ) / ((k : ℝ) + 1) else 0) ≤ a₃ / s₀ * (d / N) := by
      split_ifs
      · have hsN : 0 < s₀ * (N : ℝ) := mul_pos hs₀ hN0
        have s1 : a₃ * (((B' \ B) ∩ U).card : ℝ) / ((k : ℝ) + 1) ≤ a₃ * d / (s₀ * N) :=
          div_le_div₀ (mul_nonneg h₃.le hd0) (mul_le_mul_of_nonneg_left hc0 h₃.le) hsN (by linarith only [hk1])
        refine s1.trans_eq ?_
        rw [mul_div_mul_comm]
      · exact mul_nonneg h3s hdN
    have t3 := mul_nonneg h12 hX0
    have t4 := mul_nonneg h3s hX0
    unfold latePot
    rw [← hX, hκ]
    linarith only [t1, t2, t3, t4, hdN]
  have hexp : (1 + K / (N : ℝ)) ^ k ≤ Real.exp (K * (s₀ + 1)) := by
    have t1 : 1 + K / (N : ℝ) ≤ Real.exp (K / N) := by linarith only [Real.add_one_le_exp (K / (N : ℝ))]
    refine (pow_le_pow_left₀ hb0 t1 k).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have t2 := mul_le_mul_of_nonneg_right hk2 hKN
    refine t2.trans_eq ?_
    have t3 : K / (N : ℝ) * N = K := div_mul_cancel₀ _ hN0.ne'
    linear_combination (s₀ + 1) * t3
  have hκ0 : 0 ≤ κ * (X + d / N) :=
    mul_nonneg (by linarith only [hκ, h12, h3s]) (add_nonneg hX0 hdN)
  have hL0 : 0 ≤ latePot a₁ a₂ a₃ a x k U B B' := (disc_ind_nonneg _).trans (hlow k U B B')
  rw [← hX, ← hd]
  refine (mul_le_mul hexp hP hL0 (Real.exp_pos _).le).trans_eq ?_
  ring

end StrongDesign.HubGraph

end
