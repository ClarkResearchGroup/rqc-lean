import Misc.Designs.Sharpenings.HubGraph.PolicyTools

/-!
# Opposite directions: two supports approach each other

**`discEarly : WindowKeep → DiscEarly`**: the sharp rate.

Run the support chain from `B ⊆ B'` with the same outcomes. A gate keeps or creates differences only if both of its sites are
outside `B` and one of them is in `B'` (`Opens`). Then each of its two sites is a difference with probability `coefP q`. In the
window few partners are outside `B`, so differences disappear at the rate `2γ/N` (`disc_card_step`, `disc_site_step`).
Steps outside the window are paid for by the probability to be there (`disc_state_le`).

## Tools for the other files (namespace `Disc`)

* `disc_mean_end`, `disc_mean_of_not`, `disc_mean_card`: one gate, one site, all sites.
* `linkW`, `rateTo_eq_sum`, `siteRate_eq_sum`, `rateTo_le_card`: the probability that an edge joins two given sites.
* `disc_polMean_succ`: the first gate of a list drawn from a policy.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

namespace Disc

/-! ## Constants -/

/-- `p = q²/(q² + 1)` and `r = 1/(q² + 1)`. -/
theorem disc_consts {q : ℕ} (hq : 2 ≤ q) : 0 ≤ coefP q ∧ coefP q ≤ 1 ∧ coefP q = 1 - 1 / ((q : ℝ) ^ 2 + 1) ∧
    coefP q * (1 / (q : ℝ) ^ 2) = 1 / ((q : ℝ) ^ 2 + 1) ∧ 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) ∧ 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 / 5 ∧
    1 / (q : ℝ) ^ 2 ≤ 1 / 4 ∧ ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) = 1 - 2 * (1 / ((q : ℝ) ^ 2 + 1)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have hp : coefP q = (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := rfl
  rw [hp]
  obtain ⟨Q, hQe⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hQe] at hQ ⊢
  have h1 : (0 : ℝ) < Q + 1 := by linarith only [hQ]
  have h0 : (0 : ℝ) < Q := by linarith only [hQ]
  have hr : 1 / (Q + 1) * (Q + 1) = 1 := one_div_mul_cancel h1.ne'
  have hs : 1 / Q * Q = 1 := one_div_mul_cancel h0.ne'
  have e1 : Q / (Q + 1) = 1 - 1 / (Q + 1) := by
    rw [div_eq_iff h1.ne']
    linear_combination hr
  have r0 : 0 ≤ 1 / (Q + 1) := (one_div_pos.2 h1).le
  have r1 : 1 / (Q + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hQ])
  refine ⟨(div_pos h0 h1).le, ?_, e1, ?_, r0, r1, one_div_le_one_div_of_le (by norm_num) hQ, ?_⟩
  · rw [e1]
    linarith only [r0]
  · rw [e1]
    linear_combination (-(1 / Q)) * hr + 1 / (Q + 1) * hs
  · rw [div_eq_iff h1.ne']
    linear_combination 2 * hr

/-! ## One gate on two nested supports -/

/-- Both sites of the gate are outside `B` and one of them is in `B'`. -/
def Opens (e : Edge N) (B B' : Finset (Fin N)) : Prop := e.1.1 ∉ B ∧ e.1.2 ∉ B ∧ (e.1.1 ∈ B' ∨ e.1.2 ∈ B')

instance decidableOpens (e : Edge N) (B B' : Finset (Fin N)) : Decidable (Opens e B B') :=
  inferInstanceAs (Decidable (e.1.1 ∉ B ∧ e.1.2 ∉ B ∧ (e.1.1 ∈ B' ∨ e.1.2 ∈ B')))

theorem disc_ind_congr {a b : Prop} [Decidable a] [Decidable b] (h : a ↔ b) :
    (if a then (1 : ℝ) else 0) = if b then 1 else 0 := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left (h.2 hb)]
  · rw [ite_eq_right hb, ite_eq_right fun ha => hb (h.1 ha)]

theorem disc_ind_nonneg (a : Prop) [Decidable a] : (0 : ℝ) ≤ if a then 1 else 0 := by
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem disc_ind_le_one (a : Prop) [Decidable a] : (if a then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- A site of the gate is a difference after the gate with probability `p` if the gate `Opens`, and never if not. -/
theorem disc_mean_end {e : Edge N} {x : Fin N} (hx : Ends x e) (B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) =
      if Opens e B B' then coefP q else 0 := by
  have hp := coefP_eq q
  rw [Fin.sum_univ_three]
  rcases (hx : e.1.1 = x ∨ e.1.2 = x) with h | h
  · subst h
    by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> by_cases h3 : e.1.1 ∈ B' <;> by_cases h4 : e.1.2 ∈ B' <;>
      simp [Opens, gateS, mem_setPair_fst, bits, suppOut, wt, h1, h2, h3, h4, hp]
  · subst h
    by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> by_cases h3 : e.1.1 ∈ B' <;> by_cases h4 : e.1.2 ∈ B' <;>
      simp [Opens, gateS, mem_setPair_snd, bits, suppOut, wt, h1, h2, h3, h4, hp]

theorem disc_mem_gate_of_not {e : Edge N} {x : Fin N} (hx : ¬ Ends x e) (mk : Mark) (B B' : Finset (Fin N)) :
    x ∈ gateS e mk B' \ gateS e mk B ↔ x ∈ B' \ B := by
  have h1 : x ≠ e.1.1 := fun h => hx (Or.inl h.symm)
  have h2 : x ≠ e.1.2 := fun h => hx (Or.inr h.symm)
  have h3 : ∀ A : Finset (Fin N), x ∈ gateS e mk A ↔ x ∈ A := fun A => mem_setPair_of_ne _ _ _ _ h1 h2
  rw [mem_sdiff, mem_sdiff, h3, h3]

/-- Sites away from the gate do not change. -/
theorem disc_mean_of_not {e : Edge N} {x : Fin N} (hx : ¬ Ends x e) (B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) = if x ∈ B' \ B then 1 else 0 := by
  have h : ∀ mk : Mark, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) =
      wt q mk * (if x ∈ B' \ B then (1 : ℝ) else 0) := fun mk =>
    congrArg (wt q mk * ·) (disc_ind_congr (disc_mem_gate_of_not hx mk B B'))
  rw [sum_congr rfl fun mk _ => h mk, ← sum_mul, sum_wt, one_mul]

theorem disc_sum_mem (A : Finset (Fin N)) (g : Fin N → ℝ) : ∑ x ∈ A, g x = ∑ x, if x ∈ A then g x else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext x; simp) fun _ _ => rfl

theorem disc_card_eq (A : Finset (Fin N)) : (A.card : ℝ) = ∑ x, if x ∈ A then (1 : ℝ) else 0 := by
  rw [← disc_sum_mem A fun _ => 1, sum_const, nsmul_eq_mul, mul_one]

/-- The mean number of differences after a gate, as a sum over the sites. -/
theorem disc_mean_card (e : Edge N) (B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) =
      ∑ x, if Ends x e then (if Opens e B B' then coefP q else 0) else if x ∈ B' \ B then 1 else 0 := by
  have h : ∀ mk : Mark, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) =
      ∑ x, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) := fun mk => by
    rw [disc_card_eq, mul_sum]
  rw [sum_congr rfl fun mk _ => h mk, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Ends x e
  · rw [ite_eq_left hx]
    exact disc_mean_end hx B B'
  · rw [ite_eq_right hx]
    exact disc_mean_of_not hx B B'

/-- A sum over the two sites of a gate. -/
theorem disc_sum_ends (e : Edge N) (o : ℝ) : (∑ x : Fin N, if Ends x e then o else 0) = 2 * o := by
  have h : ∀ x : Fin N, (if Ends x e then o else 0) = (if e.1.1 = x then o else 0) + if e.1.2 = x then o else 0 := by
    intro x
    by_cases h1 : e.1.1 = x
    · have h2 : ¬ e.1.2 = x := fun h2 => e.2 (h1.trans h2.symm)
      have h3 : Ends x e := Or.inl h1
      rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : e.1.2 = x
      · have h3 : Ends x e := Or.inr h2
        rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, zero_add]
      · have h3 : ¬ Ends x e := fun h3 => Or.elim h3 h1 h2
        rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]
  ring

/-! ## The probability that an edge joins two given sites -/

/-- The probability that the edge joins `x` and `y`. -/
def linkW (w : Edge N → ℝ) (x y : Fin N) : ℝ := if h : x ≠ y then w ⟨(x, y), h⟩ + w ⟨(y, x), h.symm⟩ else 0

theorem linkW_self (w : Edge N → ℝ) (x : Fin N) : linkW w x x = 0 := dite_eq_right fun h => h rfl

theorem linkW_of_ne (w : Edge N → ℝ) {x y : Fin N} (h : x ≠ y) :
    linkW w x y = w ⟨(x, y), h⟩ + w ⟨(y, x), h.symm⟩ := dite_eq_left h

theorem linkW_nonneg {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (x y : Fin N) : 0 ≤ linkW w x y := by
  by_cases h : x = y
  · rw [h, linkW_self]
  · rw [linkW_of_ne w h]
    exact add_nonneg (h0 _) (h0 _)

theorem linkW_le {w : Edge N → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ e, w e ≤ K) (x y : Fin N) : linkW w x y ≤ 2 * K := by
  by_cases hxy : x = y
  · rw [hxy, linkW_self]
    linarith only [hK]
  · rw [linkW_of_ne w hxy]
    linarith only [h ⟨(x, y), hxy⟩, h ⟨(y, x), fun h => hxy h.symm⟩]

theorem rateTo_eq_sum (w : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) : rateTo w x A = ∑ y ∈ A, linkW w x y := by
  obtain ⟨W, hW⟩ : ∃ W : Fin N → Fin N → ℝ, W = fun i j => if h : i ≠ j then w ⟨(i, j), h⟩ else 0 := ⟨_, rfl⟩
  have hWe : ∀ e : Edge N, W e.1.1 e.1.2 = w e := fun e => by
    rw [hW]
    exact dite_eq_left e.2
  have hW0 : ∀ i, W i i = 0 := fun i => by
    rw [hW]
    exact dite_eq_right fun h => h rfl
  have hWn : ∀ i j (h : i ≠ j), W i j = w ⟨(i, j), h⟩ := fun i j h => by
    rw [hW]
    exact dite_eq_left h
  obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i j, F i j = (if i = x ∧ j ∈ A then W i j else 0) +
      if j = x ∧ i ∈ A then W i j else 0 := ⟨_, fun _ _ => rfl⟩
  have hF0 : ∀ i, F i i = 0 := fun i => by
    simp only [hF, hW0, ite_self, add_zero]
  have h1 : rateTo w x A = ∑ e : Edge N, F e.1.1 e.1.2 := by
    unfold rateTo
    refine sum_congr rfl fun e _ => ?_
    rw [hF]
    rw [hWe e]
    by_cases a : e.1.1 = x ∧ e.1.2 ∈ A
    · have b : ¬ (e.1.2 = x ∧ e.1.1 ∈ A) := fun b => e.2 (a.1.trans b.1.symm)
      rw [ite_eq_left (Or.inl a), ite_eq_left a, ite_eq_right b, add_zero]
    · by_cases b : e.1.2 = x ∧ e.1.1 ∈ A
      · rw [ite_eq_left (Or.inr b), ite_eq_right a, ite_eq_left b, zero_add]
      · have c : ¬ ((e.1.1 = x ∧ e.1.2 ∈ A) ∨ (e.1.2 = x ∧ e.1.1 ∈ A)) := fun h => h.elim a b
        rw [ite_eq_right c, ite_eq_right a, ite_eq_right b, add_zero]
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i = x ∧ j ∈ A then W i j else 0) = ∑ j ∈ A, W x j := by
    refine (sum_eq_single x (fun i _ hi => ?_) fun h => absurd (mem_univ x) h).trans ?_
    · exact sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1
    · rw [disc_sum_mem A (W x)]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A
      · rw [ite_eq_left hj]
        exact ite_eq_left ⟨rfl, hj⟩
      · rw [ite_eq_right hj]
        exact ite_eq_right fun h => hj h.2
  have h3 : ∑ i : Fin N, ∑ j : Fin N, (if j = x ∧ i ∈ A then W i j else 0) = ∑ i ∈ A, W i x := by
    rw [disc_sum_mem A fun i => W i x]
    refine sum_congr rfl fun i _ => ?_
    refine (sum_eq_single x (fun j _ hj => ?_) fun h => absurd (mem_univ x) h).trans ?_
    · exact ite_eq_right fun h => hj h.1
    · by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        exact ite_eq_left ⟨rfl, hi⟩
      · rw [ite_eq_right hi]
        exact ite_eq_right fun h => hi h.2
  rw [h1, StrongDesign.sum_edge F hF0]
  simp only [hF, sum_add_distrib]
  rw [h2, h3, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · rw [← hxy, hW0, linkW_self, add_zero]
  · rw [linkW_of_ne w hxy, hWn x y hxy, hWn y x fun h => hxy h.symm]

theorem siteRate_eq_rateTo (w : Edge N → ℝ) (x : Fin N) : siteRate w x = rateTo w x univ := by
  unfold siteRate rateTo
  refine sum_congr rfl fun e _ => ?_
  by_cases h : Ends x e
  · have h' : (e.1.1 = x ∧ e.1.2 ∈ (univ : Finset (Fin N))) ∨ (e.1.2 = x ∧ e.1.1 ∈ (univ : Finset (Fin N))) :=
      Or.elim h (fun h => Or.inl ⟨h, mem_univ _⟩) fun h => Or.inr ⟨h, mem_univ _⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ ((e.1.1 = x ∧ e.1.2 ∈ (univ : Finset (Fin N))) ∨ (e.1.2 = x ∧ e.1.1 ∈ (univ : Finset (Fin N)))) :=
      fun h' => h (h'.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)
    rw [ite_eq_right h, ite_eq_right h']

theorem siteRate_eq_sum (w : Edge N → ℝ) (x : Fin N) : siteRate w x = ∑ y, linkW w x y := by
  rw [siteRate_eq_rateTo, rateTo_eq_sum]

theorem rateTo_nonneg {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Fin N) (A : Finset (Fin N)) : 0 ≤ rateTo w x A := by
  rw [rateTo_eq_sum]
  exact sum_nonneg fun y _ => linkW_nonneg h0 x y

theorem rateTo_le_card {w : Edge N → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ e, w e ≤ K) (x : Fin N) (A : Finset (Fin N)) :
    rateTo w x A ≤ 2 * K * A.card := by
  rw [rateTo_eq_sum]
  refine (sum_le_card_nsmul A _ (2 * K) fun y _ => linkW_le hK h x y).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm]

theorem rateTo_mono {v w : Edge N → ℝ} (h : ∀ e, v e ≤ w e) (x : Fin N) (A : Finset (Fin N)) :
    rateTo v x A ≤ rateTo w x A := by
  unfold rateTo
  refine sum_le_sum fun e _ => ?_
  split_ifs
  · exact h e
  · exact le_rfl

theorem rateTo_const_mul (a : ℝ) (w : Edge N → ℝ) (x : Fin N) (A : Finset (Fin N)) :
    rateTo (fun e => a * w e) x A = a * rateTo w x A := by
  unfold rateTo
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · rw [mul_zero]

theorem siteRate_nonneg {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Fin N) : 0 ≤ siteRate w x := by
  rw [siteRate_eq_rateTo]
  exact rateTo_nonneg h0 x univ

theorem siteRate_le_sum {w : Edge N → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Fin N) : siteRate w x ≤ ∑ e, w e := by
  unfold siteRate
  refine sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact h0 e

theorem disc_bound_nonneg {c C ε₀ L : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hw : GoodWeight c C ε₀ L blk w) :
    0 ≤ C / (N : ℝ) ^ 2 := by
  by_contra hn
  have h1 : ∀ e, w e = 0 := fun e => absurd ((hw.nonneg e).trans (hw.le e)) hn
  have h2 := hw.sum_one
  rw [sum_eq_zero fun e _ => h1 e] at h2
  exact zero_ne_one h2

/-! ## In the window few partners are outside the support -/

private theorem sum_sdiff_le {S B : Finset (Fin N)} {g : Fin N → ℝ} {x : Fin N} {f : ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hgx : g x = 0) (hg : ∀ y ∈ S, ∀ y' ∈ S, y ≠ x → y' ≠ x → g y = g y') (hx : x ∉ B)
    (hf : ((S \ B).card : ℝ) ≤ f * S.card) (hf1 : f ≤ 1) : ∑ y ∈ S \ B, g y ≤ f * ∑ y ∈ S, g y := by
  rcases (S.erase x).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · have h1 : ∀ y ∈ S, g y = 0 := by
      intro y hy
      by_cases hyx : y = x
      · rw [hyx]
        exact hgx
      · have h2 : y ∈ S.erase x := mem_erase.2 ⟨hyx, hy⟩
        rw [h] at h2
        exact absurd h2 (notMem_empty y)
    have h3 : ∑ y ∈ S \ B, g y = 0 := sum_eq_zero fun y hy => h1 y (mem_sdiff.1 hy).1
    have h4 : ∑ y ∈ S, g y = 0 := sum_eq_zero h1
    rw [h3, h4, mul_zero]
  · obtain ⟨hzx, hzS⟩ := mem_erase.1 hz
    have key : ∀ A : Finset (Fin N), A ⊆ S → ∑ y ∈ A, g y = ((A.erase x).card : ℝ) * g z := by
      intro A hA
      calc ∑ y ∈ A, g y = ∑ y ∈ A.erase x, g y := (sum_erase A hgx).symm
        _ = ∑ y ∈ A.erase x, g z := sum_congr rfl fun y hy =>
            hg y (hA (mem_erase.1 hy).2) z hzS (mem_erase.1 hy).1 hzx
        _ = ((A.erase x).card : ℝ) * g z := by rw [sum_const, nsmul_eq_mul]
    have hc : (((S \ B).erase x).card : ℝ) ≤ f * (S.erase x).card := by
      by_cases hxS : x ∈ S
      · have c1 := card_erase_add_one (mem_sdiff.2 ⟨hxS, hx⟩)
        have c2 := card_erase_add_one hxS
        have c1' : (((S \ B).erase x).card : ℝ) + 1 = (S \ B).card := by exact_mod_cast c1
        have c2' : ((S.erase x).card : ℝ) + 1 = S.card := by exact_mod_cast c2
        rw [← c1', ← c2', mul_add, mul_one] at hf
        linarith only [hf, hf1]
      · rw [erase_eq_of_notMem hxS, erase_eq_of_notMem fun h => hxS (mem_sdiff.1 h).1]
        exact hf
    rw [key (S \ B) sdiff_subset, key S (fun _ h => h), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (hg0 z)

/-- If in every block at most the fraction `f` of the sites is outside `B`, then a site outside `B` that is hit has a partner
outside `B` with probability at most `f`. -/
theorem rateTo_compl_le {c C ε₀ L f : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (hw : GoodWeight c C ε₀ L blk w)
    {B : Finset (Fin N)} (hf : ∀ b, ((cell blk b \ B).card : ℝ) ≤ f * (cell blk b).card) (hf1 : f ≤ 1) {x : Fin N}
    (hx : x ∉ B) : rateTo w x Bᶜ ≤ f * siteRate w x := by
  have e1 : ∑ y ∈ Bᶜ, linkW w x y = ∑ b, ∑ y ∈ cell blk b \ B, linkW w x y := by
    rw [← sum_fiberwise Bᶜ blk fun y => linkW w x y]
    refine sum_congr rfl fun b _ => sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_compl, cell, mem_sdiff, mem_univ, true_and]
    exact and_comm
  have e2 : ∑ y, linkW w x y = ∑ b, ∑ y ∈ cell blk b, linkW w x y :=
    (sum_fiberwise univ blk fun y => linkW w x y).symm
  rw [rateTo_eq_sum, siteRate_eq_sum, e1, e2, mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine sum_sdiff_le (x := x) (fun y => linkW_nonneg hw.nonneg x y) (linkW_self w x) (fun y hy y' hy' h h' => ?_) hx
    (hf b) hf1
  have hb : blk y = blk y' := (mem_filter.1 hy).2.trans (mem_filter.1 hy').2.symm
  rw [linkW_of_ne w (Ne.symm h), linkW_of_ne w (Ne.symm h'), hw.blocks ⟨(x, y), Ne.symm h⟩ ⟨(x, y'), Ne.symm h'⟩ rfl hb,
    hw.blocks ⟨(y, x), h⟩ ⟨(y', x), h'⟩ hb rfl]

theorem window_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) {blk : Fin N → Fin m} {B : Finset (Fin N)} (hB : Window q ε₁ blk B) :
    Window q ε₂ blk B := fun b =>
  (hB b).trans (mul_le_mul_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _))

/-- For `t ≥ 5N` gates to come a policy at most doubles the probability of an edge. -/
theorem le_two_mul {ε : ℝ} {w : Edge N → ℝ} {v : Policy N} (hv : IsPolicy ε w v) (hw : ∀ e, 0 ≤ w e) (hN : 1 ≤ N)
    {t : ℕ} (ht : 5 * (N : ℝ) ≤ t) (U : Finset (Fin N)) (e : Edge N) : v t U e ≤ 2 * w e := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1 : (1 : ℝ) ≤ t := by linarith only [hN', ht]
  have ht0 : (0 : ℝ) < t := by linarith only [ht1]
  have h1 := hv.upper_two t U e (by exact_mod_cast ht1)
  have h2 : 2 * (N : ℝ) / t ≤ 2 / 5 := by
    rw [div_le_iff₀ ht0]
    linarith only [ht]
  have h3 : 0 ≤ 2 * (N : ℝ) / t := div_nonneg (by linarith only [hN']) ht0.le
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (N : ℝ) / t := ⟨_, rfl⟩
  rw [← hy] at h1 h2 h3
  have h4 : (1 + y) ^ 2 ≤ 2 := by nlinarith only [h2, h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (hw e)
  linarith only [h1, h5]

/-! ## The first gate of a list drawn from a policy -/

theorem disc_polMean_succ (q : ℕ) (v : Policy N) (s k : ℕ) (U : Finset (Fin N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    polMean v s (k + 1) U (fun S => suppEx q S.reverse (F S)) = ∑ e, v (s + k) U e * ∑ mk, wt q mk *
      polMean v s k (del U e) fun S => suppEx q S.reverse fun φ => F (e :: S) (φ ∘ gateS e mk) := by
  change ∑ e, v (s + k) U e * polMean v s k (del U e) (fun S => suppEx q (e :: S).reverse (F (e :: S))) = _
  refine sum_congr rfl fun e _ => congrArg (v (s + k) U e * ·) ?_
  have h : (fun S : List (Edge N) => suppEx q (e :: S).reverse (F (e :: S))) =
      fun S => ∑ mk, wt q mk * suppEx q S.reverse fun φ => F (e :: S) (φ ∘ gateS e mk) := by
    funext S
    rw [List.reverse_cons, suppEx_append, suppEx_cons]
    simp only [suppEx_nil, Function.comp_id]
  rw [h]
  refine (polMean_sum (univ : Finset Mark) v s k (del U e) fun mk S =>
    wt q mk * suppEx q S.reverse fun φ => F (e :: S) (φ ∘ gateS e mk)).trans ?_
  exact sum_congr rfl fun mk _ => polMean_const_mul v s k (del U e) (wt q mk) _

theorem disc_polMean_zero (q : ℕ) (v : Policy N) (s : ℕ) (U : Finset (Fin N))
    (F : List (Edge N) → (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    polMean v s 0 U (fun S => suppEx q S.reverse (F S)) = F [] id := by
  change suppEx q ([] : List (Edge N)) (F []) = _
  rw [suppEx_nil]

/-- The mean of `bad` at the support after `j` gates, when `s` gates follow. -/
def meanAt (q : ℕ) (v : Policy N) (bad : Finset (Fin N) → ℝ) (s j : ℕ) (U B : Finset (Fin N)) : ℝ :=
  polMean v s j U fun S => suppEx q S.reverse fun φ => bad (φ B)

theorem meanAt_zero (q : ℕ) (v : Policy N) (bad : Finset (Fin N) → ℝ) (s : ℕ) (U B : Finset (Fin N)) :
    meanAt q v bad s 0 U B = bad B :=
  disc_polMean_zero q v s U fun _ φ => bad (φ B)

theorem meanAt_succ (q : ℕ) (v : Policy N) (bad : Finset (Fin N) → ℝ) (s j : ℕ) (U B : Finset (Fin N)) :
    meanAt q v bad s (j + 1) U B =
      ∑ e, v (s + j) U e * ∑ mk, wt q mk * meanAt q v bad s j (del U e) (gateS e mk B) :=
  disc_polMean_succ q v s j U fun _ φ => bad (φ B)

private theorem sum_split {q : ℕ} (v : Edge N → ℝ) (K₁ : ℝ) (k : ℕ) (f : Edge N → Mark → ℝ)
    (g : ℕ → Edge N → Mark → ℝ) :
    ∑ e, v e * ∑ mk, wt q mk * (f e mk + K₁ * ∑ j ∈ range k, g j e mk) =
      ∑ e, v e * ∑ mk, wt q mk * f e mk + K₁ * ∑ j ∈ range k, ∑ e, v e * ∑ mk, wt q mk * g j e mk := by
  have h1 : ∀ e, v e * ∑ mk, wt q mk * (f e mk + K₁ * ∑ j ∈ range k, g j e mk) =
      v e * ∑ mk, wt q mk * f e mk + ∑ j ∈ range k, K₁ * (v e * ∑ mk, wt q mk * g j e mk) := by
    intro e
    have h2 : ∑ mk, wt q mk * (f e mk + K₁ * ∑ j ∈ range k, g j e mk) =
        ∑ mk, wt q mk * f e mk + ∑ j ∈ range k, K₁ * ∑ mk, wt q mk * g j e mk := by
      have h3 : ∀ mk : Mark, wt q mk * (f e mk + K₁ * ∑ j ∈ range k, g j e mk) =
          wt q mk * f e mk + ∑ j ∈ range k, K₁ * (wt q mk * g j e mk) := by
        intro mk
        rw [mul_add, mul_sum, mul_sum]
        refine congrArg (wt q mk * f e mk + ·) (sum_congr rfl fun j _ => ?_)
        ring
      rw [sum_congr rfl fun mk _ => h3 mk, sum_add_distrib, sum_comm]
      refine congrArg (∑ mk, wt q mk * f e mk + ·) (sum_congr rfl fun j _ => ?_)
      rw [mul_sum]
    rw [h2, mul_add, mul_sum (range k)]
    refine congrArg (v e * ∑ mk, wt q mk * f e mk + ·) (sum_congr rfl fun j _ => ?_)
    ring
  rw [sum_congr rfl fun e _ => h1 e, sum_add_distrib, sum_comm, mul_sum]
  refine congrArg (∑ e, v e * ∑ mk, wt q mk * f e mk + ·) (sum_congr rfl fun j _ => ?_)
  rw [mul_sum]

/-- **A function of the state that decreases on average except at bad supports.** Every step at a bad support costs `K₁`. -/
theorem disc_state_le {q : ℕ} (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e)
    (P : ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → ℝ) (bad : Finset (Fin N) → ℝ) (K₁ : ℝ) (s : ℕ) :
    ∀ k : ℕ, (∀ t, s ≤ t → t < s + k → ∀ U B B' : Finset (Fin N), B ⊆ B' →
      ∑ e, v t U e * ∑ mk, wt q mk * P t (del U e) (gateS e mk B) (gateS e mk B') ≤ P (t + 1) U B B' + K₁ * bad B) →
    ∀ U B B' : Finset (Fin N), B ⊆ B' →
      polMean v s k U (fun S => suppEx q S.reverse fun φ => P s (Cover.rest U S) (φ B) (φ B')) ≤
        P (s + k) U B B' + K₁ * ∑ j ∈ range k, meanAt q v bad (s + k - j) j U B := by
  intro k
  induction k with
  | zero =>
    intro _ U B B' _
    have h := disc_polMean_zero q v s U fun S φ => P s (Cover.rest U S) (φ B) (φ B')
    rw [h, range_zero, sum_empty, mul_zero]
    exact (add_zero _).symm.le
  | succ k ih =>
    intro hstep U B B' hBB
    have ih' := ih fun t h1 h2 => hstep t h1 (by omega)
    have h := disc_polMean_succ q v s k U fun S φ => P s (Cover.rest U S) (φ B) (φ B')
    rw [h]
    have h1 : ∑ e, v (s + k) U e * ∑ mk, wt q mk * polMean v s k (del U e) (fun S => suppEx q S.reverse fun φ =>
        P s (Cover.rest U (e :: S)) ((φ ∘ gateS e mk) B) ((φ ∘ gateS e mk) B')) ≤
        ∑ e, v (s + k) U e * ∑ mk, wt q mk * (P (s + k) (del U e) (gateS e mk B) (gateS e mk B') +
          K₁ * ∑ j ∈ range k, meanAt q v bad (s + k - j) j (del U e) (gateS e mk B)) := by
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun mk _ => ?_) (hv _ _ _)
      exact mul_le_mul_of_nonneg_left (ih' (del U e) (gateS e mk B) (gateS e mk B') (gateS_mono e mk hBB))
        (wt_nonneg hq mk)
    refine h1.trans ?_
    rw [sum_split (q := q) (v (s + k) U) K₁ k (fun e mk => P (s + k) (del U e) (gateS e mk B) (gateS e mk B'))
      fun j e mk => meanAt q v bad (s + k - j) j (del U e) (gateS e mk B)]
    have h2 := hstep (s + k) (Nat.le_add_right s k) (by omega) U B B' hBB
    have h3 : ∑ j ∈ range k, ∑ e, v (s + k) U e * ∑ mk, wt q mk *
        meanAt q v bad (s + k - j) j (del U e) (gateS e mk B) =
        ∑ j ∈ range k, meanAt q v bad (s + (k + 1) - (j + 1)) (j + 1) U B := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have e1 : s + (k + 1) - (j + 1) = s + k - j := by omega
      have e2 : s + k - j + j = s + k := by omega
      rw [e1, meanAt_succ, e2]
    rw [h3, sum_range_succ', meanAt_zero, mul_add]
    change _ ≤ P (s + k + 1) U B B' + _
    linarith only [h2]

theorem disc_state_le_of_rare {q : ℕ} (hq : 1 ≤ q) {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e)
    (P : ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → ℝ) (bad : Finset (Fin N) → ℝ) {K₁ β : ℝ} (hK : 0 ≤ K₁)
    (s k : ℕ) (hstep : ∀ t, s ≤ t → t < s + k → ∀ U B B' : Finset (Fin N), B ⊆ B' →
      ∑ e, v t U e * ∑ mk, wt q mk * P t (del U e) (gateS e mk B) (gateS e mk B') ≤ P (t + 1) U B B' + K₁ * bad B)
    (U B B' : Finset (Fin N)) (hBB : B ⊆ B') (hβ : ∀ s' j : ℕ, j ≤ k → meanAt q v bad s' j U B ≤ β) :
    polMean v s k U (fun S => suppEx q S.reverse fun φ => P s (Cover.rest U S) (φ B) (φ B')) ≤
      P (s + k) U B B' + K₁ * (k * β) := by
  refine (disc_state_le hq hv P bad K₁ s k hstep U B B' hBB).trans ?_
  have h := sum_le_card_nsmul (range k) (fun j => meanAt q v bad (s + k - j) j U B) β fun j hj =>
    hβ _ _ (mem_range.1 hj).le
  rw [card_range, nsmul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h hK]

/-- The mean over a gate of a function that is at most `a` for every outcome. -/
theorem disc_gate_le_const {q : ℕ} (hq : 1 ≤ q) {v : Edge N → ℝ} (hv : ∀ e, 0 ≤ v e) (h1 : ∑ e, v e ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) {f : Edge N → Mark → ℝ} (h : ∀ e mk, f e mk ≤ a) : ∑ e, v e * ∑ mk, wt q mk * f e mk ≤ a := by
  have h2 : ∀ e, ∑ mk, wt q mk * f e mk ≤ a := fun e => by
    refine (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left (h e mk) (wt_nonneg hq mk)).trans_eq ?_
    rw [← sum_mul, sum_wt, one_mul]
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h2 e) (hv e)).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left ha h1

end Disc

open Disc

/-! ## One gate -/

/-- **One gate, one site.** If the support `B` is in the window, the probability that the site `x` is in `B'` but not in `B` is
multiplied by at most `1 - (1 - 1/(q² + 1) - ξ) siteRate w x`, and grows by the differences at the other sites. -/
theorem disc_site_step {q : ℕ} (hq : 2 ≤ q) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c → ∃ ε' s₀ : ℝ, 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' → ∃ N₀ : ℕ, ∀ (N : ℕ)
      (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C (1 / 4) 0 blk w → IsPolicy ε w v →
      ∀ (t : ℕ) (U B B' : Finset (Fin N)), s₀ * N ≤ t → B ⊆ B' → Window q (2 * ε₁) blk B → ∀ x,
        ∑ e, v t U e * ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then 1 else 0) ≤
          (1 - (1 - 1 / ((q : ℝ) ^ 2 + 1) - ξ) * siteRate w x) * (if x ∈ B' \ B then 1 else 0) +
            4 * C / (N : ℝ) ^ 2 * (B' \ B).card := by
  obtain ⟨p0, p1, -, p3, r0, r1, s1, -⟩ := disc_consts hq
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = min (ξ / 8) (1 / 8) := ⟨_, rfl⟩
  have e1 : e₁ ≤ ξ / 8 := he₁.trans_le (min_le_left _ _)
  have e2 : e₁ ≤ 1 / 8 := he₁.trans_le (min_le_right _ _)
  have e0 : 0 < e₁ := by
    rw [he₁]
    exact lt_min (by linarith only [hξ]) (by norm_num)
  refine ⟨e₁, e0, fun m c C _ => ⟨min (ξ / 2) 1, 5, lt_min (by linarith only [hξ]) one_pos, fun ε hε hε' =>
    ⟨1, fun N blk w v hN hw hv t U B B' ht _ hW x => ?_⟩⟩⟩
  have hε1 : ε ≤ ξ / 2 := hε'.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 := hε'.trans (min_le_right _ _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = coefP q := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C / (N : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact disc_bound_nonneg hw
  rw [← hp] at p0 p1 p3
  rw [← hr] at p3 r0 r1 ⊢
  rw [← hu] at p3 s1
  have hW' : ∀ b, ((cell blk b \ B).card : ℝ) ≤ (u + 2 * e₁) * (cell blk b).card := fun b => by
    rw [hu]
    exact hW b
  have eC : 4 * C / (N : ℝ) ^ 2 * ((B' \ B).card : ℝ) = 4 * D * (B' \ B).card := by
    rw [hD]
    ring
  rw [eC]
  have hR0 : 0 ≤ 4 * D * ((B' \ B).card : ℝ) := mul_nonneg (by linarith only [hD0]) (Nat.cast_nonneg _)
  have hS0 : 0 ≤ siteRate w x := siteRate_nonneg hw.nonneg x
  have hS1 : siteRate w x ≤ 1 := (siteRate_le_sum hw.nonneg x).trans_eq hw.sum_one
  have hfac : 0 ≤ 1 - (1 - r - ξ) * siteRate w x := by
    have h := mul_le_mul_of_nonneg_right (show 1 - r - ξ ≤ 1 by linarith only [r0, hξ]) hS0
    linarith only [h, hS1]
  by_cases hU : ε * ((t : ℝ) + 1) < U.card
  · refine (sum_eq_zero fun e _ => ?_).le.trans ?_
    · rw [hv.stop t U e hU, zero_mul]
    exact add_nonneg (mul_nonneg hfac (disc_ind_nonneg _)) hR0
  have hU' : (U.card : ℝ) ≤ ε * (t + 1) := not_lt.1 hU
  by_cases hx : x ∈ B' \ B
  · obtain ⟨hxB', hxB⟩ := mem_sdiff.1 hx
    have h1 : ∀ e, v t U e * ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) ≤
        v t U e - (1 - ε) * ((if Ends x e then w e else 0) -
          p * (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then w e else 0)) := by
      intro e
      have a0 := hv.nonneg t U e
      have a1 := hv.lower t U e hU'
      by_cases he : Ends x e
      · have hO : Opens e B B' ↔ (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) := by
          rcases (he : e.1.1 = x ∨ e.1.2 = x) with h | h
          · refine ⟨fun h' => Or.inl ⟨h, mem_compl.2 h'.2.1⟩, fun h' => ?_⟩
            have h2 : e.1.2 ∉ B := h'.elim (fun h' => mem_compl.1 h'.2) fun h' => absurd (h.trans h'.1.symm) e.2
            exact ⟨by rw [h]; exact hxB, h2, Or.inl (by rw [h]; exact hxB')⟩
          · refine ⟨fun h' => Or.inr ⟨h, mem_compl.2 h'.1⟩, fun h' => ?_⟩
            have h2 : e.1.1 ∉ B := h'.elim (fun h' => absurd (h'.1.trans h.symm) e.2) fun h' => mem_compl.1 h'.2
            exact ⟨h2, by rw [h]; exact hxB, Or.inr (by rw [h]; exact hxB')⟩
        rw [disc_mean_end he, ite_eq_left he, ← hp]
        by_cases ho : Opens e B B'
        · rw [ite_eq_left ho, ite_eq_left (hO.1 ho)]
          have h2 := mul_nonneg (sub_nonneg.2 p1) (sub_nonneg.2 a1)
          linarith only [h2]
        · rw [ite_eq_right ho, ite_eq_right fun h => ho (hO.2 h)]
          linarith only [a1]
      · have hn : ¬ ((e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ)) :=
          fun h => he (h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)
        rw [disc_mean_of_not he, ite_eq_left hx, ite_eq_right he, ite_eq_right hn]
        exact le_of_eq (by ring)
    have h2 := sum_le_sum fun e (_ : e ∈ (univ : Finset (Edge N))) => h1 e
    have h3 : ∑ e, (v t U e - (1 - ε) * ((if Ends x e then w e else 0) -
        p * (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then w e else 0))) =
        ∑ e, v t U e - (1 - ε) * (siteRate w x - p * rateTo w x Bᶜ) := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
      rfl
    rw [h3] at h2
    have h4 : rateTo w x Bᶜ ≤ (u + 2 * e₁) * siteRate w x :=
      rateTo_compl_le hw hW' (by linarith only [s1, e2]) hxB
    have h5 : p * rateTo w x Bᶜ ≤ (r + 2 * e₁) * siteRate w x := by
      have t0 := mul_le_mul_of_nonneg_left h4 p0
      have t1 : p * ((u + 2 * e₁) * siteRate w x) = (r + 2 * (e₁ * p)) * siteRate w x := by
        linear_combination siteRate w x * p3
      have t2 : e₁ * p ≤ e₁ := mul_le_of_le_one_right e0.le p1
      have t3 : (r + 2 * (e₁ * p)) * siteRate w x ≤ (r + 2 * e₁) * siteRate w x :=
        mul_le_mul_of_nonneg_right (by linarith only [t2]) hS0
      linarith only [t0, t1, t3]
    have h6 : (1 - r - ξ) * siteRate w x ≤ (1 - ε) * (siteRate w x - p * rateTo w x Bᶜ) := by
      have t0 : (1 - r - 2 * e₁) * siteRate w x ≤ siteRate w x - p * rateTo w x Bᶜ := by linarith only [h5]
      have t1 := mul_le_mul_of_nonneg_left t0 (sub_nonneg.2 hε2)
      have t2 : 1 - r - ξ ≤ (1 - ε) * (1 - r - 2 * e₁) := by
        have t3 : ε * (1 - r - 2 * e₁) ≤ ε := mul_le_of_le_one_right hε.le (by linarith only [r0, e0])
        linarith only [t3, hε1, e1, hξ]
      have t4 := mul_le_mul_of_nonneg_right t2 hS0
      linarith only [t1, t4]
    rw [ite_eq_left hx, mul_one]
    linarith only [h2, h6, hv.sum_le t U, hR0]
  · have h1 : ∀ e, v t U e * ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) ≤
        if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then v t U e else 0 := by
      intro e
      have a0 := hv.nonneg t U e
      have a2 : 0 ≤ if (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) then v t U e else 0 := by
        split_ifs
        · exact a0
        · exact le_rfl
      by_cases he : Ends x e
      · rw [disc_mean_end he, ← hp]
        by_cases ho : Opens e B B'
        · have ho' := ho
          obtain ⟨o1, o2, o3⟩ := ho'
          have h2 : (e.1.1 = x ∧ e.1.2 ∈ B' \ B) ∨ (e.1.2 = x ∧ e.1.1 ∈ B' \ B) := by
            rcases (he : e.1.1 = x ∨ e.1.2 = x) with h | h
            · have h3 : e.1.1 ∉ B' := fun h3 => hx (by rw [← h]; exact mem_sdiff.2 ⟨h3, o1⟩)
              exact Or.inl ⟨h, mem_sdiff.2 ⟨o3.resolve_left h3, o2⟩⟩
            · have h3 : e.1.2 ∉ B' := fun h3 => hx (by rw [← h]; exact mem_sdiff.2 ⟨h3, o2⟩)
              exact Or.inr ⟨h, mem_sdiff.2 ⟨o3.resolve_right h3, o1⟩⟩
          rw [ite_eq_left ho, ite_eq_left h2]
          exact mul_le_of_le_one_right a0 p1
        · rw [ite_eq_right ho, mul_zero]
          exact a2
      · rw [disc_mean_of_not he, ite_eq_right hx, mul_zero]
        exact a2
    have h2 : ∑ e, v t U e * ∑ mk, wt q mk * (if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) ≤
        rateTo (v t U) x (B' \ B) := sum_le_sum fun e _ => h1 e
    have h3 : ∀ e, v t U e ≤ 2 * D := fun e => by
      have t0 := le_two_mul hv hw.nonneg hN ht U e
      have t1 := hw.le e
      rw [← hD] at t1
      linarith only [t0, t1]
    have h4 := rateTo_le_card (by linarith only [hD0]) h3 x (B' \ B)
    rw [ite_eq_right hx, mul_zero, zero_add]
    linarith only [h2, h4]

/-- The mean number of differences after one gate on the edge `e`, site by site. -/
private theorem mean_card_le {q : ℕ} (hq : 2 ≤ q) (e : Edge N) (B B' : Finset (Fin N)) :
    ∑ mk, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) ≤
      ∑ x ∈ B' \ B, (1 - (if Ends x e then 1 else 0) +
        2 * coefP q * (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then 1 else 0)) := by
  obtain ⟨p0, -⟩ := disc_consts hq
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = if Opens e B B' then coefP q else 0 := ⟨_, rfl⟩
  have h1 : ∀ x : Fin N, (if Ends x e then (if Opens e B B' then coefP q else 0) else if x ∈ B' \ B then 1 else 0) =
      (if x ∈ B' \ B then (1 - (if Ends x e then (1 : ℝ) else 0)) else 0) + if Ends x e then o else 0 := by
    intro x
    rw [← ho]
    by_cases a : Ends x e <;> by_cases b : x ∈ B' \ B
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_left a, ite_eq_left a, sub_self, zero_add]
    · rw [ite_eq_left a, ite_eq_right b, ite_eq_left a, zero_add]
    · rw [ite_eq_right a, ite_eq_left b, ite_eq_left b, ite_eq_right a, ite_eq_right a, sub_zero, add_zero]
    · rw [ite_eq_right a, ite_eq_right b, ite_eq_right b, ite_eq_right a, add_zero]
  have hnn : ∀ x : Fin N, 0 ≤ 2 * coefP q *
      (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then (1 : ℝ) else 0) := fun x =>
    mul_nonneg (by linarith only [p0]) (disc_ind_nonneg _)
  have h2 : 2 * o ≤ ∑ x ∈ B' \ B, 2 * coefP q *
      (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then (1 : ℝ) else 0) := by
    by_cases hO : Opens e B B'
    · rw [ho, ite_eq_left hO]
      obtain ⟨o1, o2, o3⟩ := hO
      have key : ∀ x ∈ B' \ B, ((e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ)) →
          2 * coefP q ≤ ∑ x ∈ B' \ B, 2 * coefP q *
            (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then (1 : ℝ) else 0) := by
        intro x hx hR
        have h3 := single_le_sum (f := fun x : Fin N => 2 * coefP q *
          (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then (1 : ℝ) else 0)) (fun y _ => hnn y) hx
        refine le_trans (le_of_eq ?_) h3
        rw [ite_eq_left hR, mul_one]
      rcases o3 with h | h
      · exact key e.1.1 (mem_sdiff.2 ⟨h, o1⟩) (Or.inl ⟨rfl, mem_compl.2 o2⟩)
      · exact key e.1.2 (mem_sdiff.2 ⟨h, o2⟩) (Or.inr ⟨rfl, mem_compl.2 o1⟩)
    · rw [ho, ite_eq_right hO, mul_zero]
      exact sum_nonneg fun x _ => hnn x
  rw [disc_mean_card, sum_congr rfl fun x _ => h1 x, sum_add_distrib, disc_sum_ends, sum_add_distrib,
    ← disc_sum_mem (B' \ B) fun x => 1 - if Ends x e then (1 : ℝ) else 0]
  exact add_le_add le_rfl h2

/-- **One gate, all sites.** The number of the differences is multiplied by at most `1 - (1 - ξ) 2γ/N`. -/
theorem disc_card_step {q : ℕ} (hq : 2 ≤ q) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ε₀ ε₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ 0 < ε₁ ∧ ∀ (m : ℕ) (c C : ℝ), 0 < c → ∃ ε' s₀ : ℝ, 0 < ε' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε' →
      ∃ N₀ : ℕ, ∀ (N : ℕ) (blk : Fin N → Fin m) (w : Edge N → ℝ) (v : Policy N), N₀ ≤ N → GoodWeight c C ε₀ 0 blk w →
      IsPolicy ε w v → ∀ (t : ℕ) (U B B' : Finset (Fin N)), s₀ * N ≤ t → B ⊆ B' → Window q (2 * ε₁) blk B →
        ∑ e, v t U e * ∑ mk, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) ≤
          (1 - (1 - ξ) * (2 * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1))) / N) * (B' \ B).card := by
  obtain ⟨p0, p1, -, p3, r0, r1, s1, g1⟩ := disc_consts hq
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = min ξ 1 := ⟨_, rfl⟩
  have x1 : x₁ ≤ ξ := hx₁.trans_le (min_le_left _ _)
  have x2 : x₁ ≤ 1 := hx₁.trans_le (min_le_right _ _)
  have x0 : 0 < x₁ := by
    rw [hx₁]
    exact lt_min hξ one_pos
  refine ⟨x₁ / 4, x₁ / 40, by linarith only [x0], by linarith only [x2], by linarith only [x0], fun m c C _ =>
    ⟨x₁ / 20, 120 / x₁, by linarith only [x0], fun ε hε hε' => ⟨2, fun N blk w v hN hw hv t U B B' ht _ hW => ?_⟩⟩⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = coefP q := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * r := ⟨_, rfl⟩
  rw [← hp] at p0 p1 p3
  rw [← hr] at p3 r0 r1 g1
  rw [← hu] at p3 s1
  rw [g1, ← hg]
  have g0 : 3 / 5 ≤ g := by linarith only [hg, r1]
  have g2 : g ≤ 1 := by linarith only [hg, r0]
  have hW' : ∀ b, ((cell blk b \ B).card : ℝ) ≤ (u + 2 * (x₁ / 40)) * (cell blk b).card := fun b => by
    rw [hu]
    exact hW b
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith only [hN2]
  by_cases hU : ε * ((t : ℝ) + 1) < U.card
  · refine (sum_eq_zero fun e _ => ?_).le.trans ?_
    · rw [hv.stop t U e hU, zero_mul]
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    rw [sub_nonneg, div_le_one hN0]
    have h1 : 0 ≤ ξ * g := mul_nonneg hξ.le (by linarith only [g0])
    linarith only [h1, g2, hN2]
  have hU' : (U.card : ℝ) ≤ ε * (t + 1) := not_lt.1 hU
  have ht' : 6 * (N : ℝ) ≤ x₁ / 20 * t := by
    have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ x₁ / 20 by linarith only [x0])
    have h2 : x₁ / 20 * (120 / x₁ * (N : ℝ)) = 6 * N := by
      have h3 : x₁ * (1 / x₁) = 1 := mul_one_div_cancel x0.ne'
      linear_combination 6 * (N : ℝ) * h3
    linarith only [h1, h2]
  have hup : ∀ e, v t U e ≤ (1 + x₁ / 20) * w e := fun e =>
    hv.le_of_large hw.nonneg (by linarith only [x0]) (by linarith only [x2]) (by omega) ht' U e
  -- the sum over the sites
  have h1 : ∑ e, v t U e * ∑ mk, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) ≤
      ∑ x ∈ B' \ B, (∑ e, v t U e - siteRate (v t U) x + 2 * p * rateTo (v t U) x Bᶜ) := by
    have h2 : ∀ e, v t U e * ∑ mk, wt q mk * ((gateS e mk B' \ gateS e mk B).card : ℝ) ≤
        ∑ x ∈ B' \ B, (v t U e - (if Ends x e then v t U e else 0) +
          2 * p * (if (e.1.1 = x ∧ e.1.2 ∈ Bᶜ) ∨ (e.1.2 = x ∧ e.1.1 ∈ Bᶜ) then v t U e else 0)) := by
      intro e
      refine (mul_le_mul_of_nonneg_left (mean_card_le hq e B B') (hv.nonneg t U e)).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← hp]
      split_ifs <;> ring
    refine (sum_le_sum fun e _ => h2 e).trans_eq ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  -- one site
  have h2 : ∀ x ∈ B' \ B, ∑ e, v t U e - siteRate (v t U) x + 2 * p * rateTo (v t U) x Bᶜ ≤
      1 - (1 - ξ) * (2 * g) / N := by
    intro x hx
    have hxB := (mem_sdiff.1 hx).2
    have hS0 : 0 ≤ siteRate w x := siteRate_nonneg hw.nonneg x
    have a1 : (1 - ε) * siteRate w x ≤ siteRate (v t U) x := by
      rw [siteRate_eq_rateTo, siteRate_eq_rateTo, ← rateTo_const_mul]
      exact rateTo_mono (fun e => hv.lower t U e hU') x univ
    have a2 : rateTo (v t U) x Bᶜ ≤ (1 + x₁ / 20) * rateTo w x Bᶜ := by
      rw [← rateTo_const_mul]
      exact rateTo_mono hup x Bᶜ
    have a3 : rateTo w x Bᶜ ≤ (u + 2 * (x₁ / 40)) * siteRate w x :=
      rateTo_compl_le hw hW' (by linarith only [s1, x2]) hxB
    have a4 : p * rateTo w x Bᶜ ≤ (r + x₁ / 20) * siteRate w x := by
      have t0 := mul_le_mul_of_nonneg_left a3 p0
      have t1 : p * ((u + 2 * (x₁ / 40)) * siteRate w x) = (r + x₁ / 20 * p) * siteRate w x := by
        linear_combination siteRate w x * p3
      have t2 : x₁ / 20 * p ≤ x₁ / 20 := mul_le_of_le_one_right (by linarith only [x0]) p1
      have t3 := mul_le_mul_of_nonneg_right (show r + x₁ / 20 * p ≤ r + x₁ / 20 by linarith only [t2]) hS0
      linarith only [t0, t1, t3]
    have a5 : p * rateTo (v t U) x Bᶜ ≤ (r + x₁ / 10) * siteRate w x := by
      have t0 := mul_le_mul_of_nonneg_left a2 p0
      have t1 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 1 + x₁ / 20 by linarith only [x0])
      have t2 : (1 + x₁ / 20) * (r + x₁ / 20) ≤ r + x₁ / 10 := by
        have t3 := mul_le_mul_of_nonneg_left (show r + x₁ / 20 ≤ 1 by linarith only [r1, x2])
          (show 0 ≤ x₁ / 20 by linarith only [x0])
        linarith only [t3]
      have t4 := mul_le_mul_of_nonneg_right t2 hS0
      linarith only [t0, t1, t4]
    have a6 : (g - x₁ / 4) * siteRate w x ≤ siteRate (v t U) x - 2 * p * rateTo (v t U) x Bᶜ := by
      have t0 := mul_le_mul_of_nonneg_right hε' hS0
      have t1 : g * siteRate w x = siteRate w x - 2 * (r * siteRate w x) := by
        rw [hg]
        ring
      linarith only [a1, a5, t0, t1]
    have a7 := mul_le_mul_of_nonneg_left (hw.rate_ge x) (show 0 ≤ g - x₁ / 4 by linarith only [g0, x2])
    have a8 : (1 - ξ) * (2 * g) / N ≤ (g - x₁ / 4) * ((1 - x₁ / 4) * (2 / N)) := by
      have t0 : (1 - ξ) * g ≤ (g - x₁ / 4) * (1 - x₁ / 4) := by
        have t1 := mul_le_mul_of_nonneg_right x1 (show 0 ≤ g by linarith only [g0])
        have t2 := mul_le_mul_of_nonneg_left g0 x0.le
        have t3 := mul_self_nonneg x₁
        linarith only [t1, t2, t3, x0]
      have t4 : 0 ≤ 2 / (N : ℝ) := div_nonneg zero_le_two hN0.le
      have t5 := mul_le_mul_of_nonneg_right t0 t4
      have t6 : (1 - ξ) * (2 * g) / N = (1 - ξ) * g * (2 / N) := by ring
      linarith only [t5, t6]
    linarith only [hv.sum_le t U, a6, a7, a8]
  refine h1.trans ((sum_le_card_nsmul _ _ _ h2).trans_eq ?_)
  exact (nsmul_eq_mul _ _).trans (mul_comm _ _)

/-! ## All gates -/

private theorem gate_lin {q : ℕ} (v : Edge N → ℝ) (a b : ℝ) (f g : Edge N → Mark → ℝ) :
    ∑ e, v e * ∑ mk, wt q mk * (a * (f e mk + b * g e mk)) =
      a * (∑ e, v e * ∑ mk, wt q mk * f e mk + b * ∑ e, v e * ∑ mk, wt q mk * g e mk) := by
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun e _ => sum_congr rfl fun mk _ => by ring
  · exact sum_congr rfl fun e _ => sum_congr rfl fun mk _ => by ring

namespace Disc

/-- `x² ≤ exp (c x/2)` for `x ≥ (6/c)³`. -/
theorem sq_le_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (h : (6 / c) ^ 3 ≤ x) : x ^ 2 ≤ Real.exp (c / 2 * x) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = c / 6 * x := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (by linarith only [hc]) hx
  have h1 : Real.exp (c / 2 * x) = Real.exp y ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hy]
    push_cast
    ring
  have h2 : y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have h3 : y ^ 3 ≤ Real.exp y ^ 3 := pow_le_pow_left₀ hy0 h2 3
  have hc6 : 0 < (c / 6) ^ 3 := pow_pos (by linarith only [hc]) 3
  have h4 : 1 ≤ (c / 6) ^ 3 * x := by
    have h5 := mul_le_mul_of_nonneg_left h hc6.le
    have h6 : (c / 6) ^ 3 * (6 / c) ^ 3 = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm c 6, div_self (mul_ne_zero (by norm_num) hc.ne'), one_pow]
    linarith only [h5, h6]
  have h7 : y ^ 3 = (c / 6) ^ 3 * x * x ^ 2 := by
    rw [hy]
    ring
  have h8 := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
  rw [h1]
  linarith only [h3, h7, h8]

end Disc

open Classical in
/-- **Two supports approach each other at the sharp rate.** -/
theorem discEarly (hK : WindowKeep) : DiscEarly := by
  intro q ζ hq hζ
  have hq1 : 1 ≤ q := by omega
  obtain ⟨-, -, -, -, r0, r1, -, g1⟩ := disc_consts hq
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = min ζ 1 := ⟨_, rfl⟩
  have z1 : z ≤ ζ := hz.trans_le (min_le_left _ _)
  have z2 : z ≤ 1 := hz.trans_le (min_le_right _ _)
  have z0 : 0 < z := by
    rw [hz]
    exact lt_min hζ one_pos
  obtain ⟨a₁, ha₁, hs⟩ := disc_site_step hq (show 0 < z / 8 by linarith only [z0])
  obtain ⟨e₀, b₁, he₀, he₀', hb₁, hcd⟩ := disc_card_step hq (show 0 < z / 4 by linarith only [z0])
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min (min a₁ b₁) (1 / 10) := ⟨_, rfl⟩
  have e1 : ε₁ ≤ a₁ := hε₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε₁ ≤ b₁ := hε₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε₁ ≤ 1 / 10 := hε₁.trans_le (min_le_right _ _)
  have e0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min (lt_min ha₁ hb₁) (by norm_num)
  refine ⟨min e₀ (z / 4), ε₁, lt_min he₀ (by linarith only [z0]), (min_le_left _ _).trans he₀', e0,
    fun m c C hc => ?_⟩
  obtain ⟨εs, ss, hεs, hs1⟩ := hs m c C hc
  obtain ⟨εc, sc, hεc, hc1⟩ := hcd m c C hc
  obtain ⟨c₂, εk, hc₂, hεk, hk1⟩ := hK q m c C ε₁ hq hc e0 e3
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 * (|C| + 1) / z := ⟨_, rfl⟩
  have hC0 := abs_nonneg C
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (by linarith only [hC0]) z0.le
  have hAz : A * z = 8 * (|C| + 1) := by
    rw [hA]
    exact div_mul_cancel₀ _ z0.ne'
  refine ⟨1 + A, c₂ / 2, min (min εs εc) εk, max ss sc, by linarith only [hc₂], lt_min (lt_min hεs hεc) hεk,
    fun ε hε hε' => ?_⟩
  obtain ⟨Ns, hs2⟩ := hs1 ε hε (hε'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Nc, hc2⟩ := hc1 ε hε (hε'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨Nk, hk2⟩ := hk1 ε hε (hε'.trans (min_le_right _ _))
  refine ⟨max (max Ns Nc) (max Nk (max 2 ⌈(6 / c₂) ^ 3⌉₊)), fun N blk w v hN hw hv s k hs0 hkN U B B' hBB hWin x => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, n3, n4, n5⟩ := hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast n4
  have hN0 : (0 : ℝ) < N := by linarith only [hN2]
  have hNc : (6 / c₂) ^ 3 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast n5)
  have hwc : GoodWeight c C e₀ 0 blk w := hw.mono (min_le_left _ _) le_rfl
  have hw4 : GoodWeight c C (1 / 4) 0 blk w := hwc.mono he₀' le_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / ((q : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 - 2 * r := ⟨_, rfl⟩
  rw [← hr] at r0 r1 g1
  rw [← hg] at g1
  have g0 : 3 / 5 ≤ g := by linarith only [hg, r1]
  have g2 : g ≤ 1 := by linarith only [hg, r0]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 - z) * (2 * g) := ⟨_, rfl⟩
  have hzg := mul_le_mul_of_nonneg_left g0 z0.le
  have hzg1 := mul_le_mul_of_nonneg_left g2 z0.le
  have ρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact mul_nonneg (by linarith only [z2]) (by linarith only [g0])
  have ρ2 : ρ ≤ 2 := by
    rw [hρ]
    linarith only [hzg, g2, z0]
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / (N : ℝ) := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by
    rw [hi]
    exact (one_div_pos.2 hN0).le
  have hiN : i * N = 1 := by
    rw [hi]
    exact one_div_mul_cancel hN0.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - ρ * i := ⟨_, rfl⟩
  have a1 : a ≤ 1 := by linarith only [ha, mul_nonneg ρ0 i0]
  have a0 : 0 ≤ a := by
    have h1 := mul_le_mul_of_nonneg_right (ρ2.trans hN2) i0
    linarith only [ha, h1, hiN]
  -- the potential
  have hD : ∀ A' : Finset (Fin N), i * (A'.card : ℝ) ≤ 1 := fun A' => by
    have h1 : (A'.card : ℝ) ≤ N := by exact_mod_cast card_finset_fin_le A'
    linarith only [mul_le_mul_of_nonneg_left h1 i0, hiN]
  have hΦ0 : ∀ B B' : Finset (Fin N), 0 ≤ A * i * ((B' \ B).card : ℝ) := fun B B' =>
    mul_nonneg (mul_nonneg hA0 i0) (Nat.cast_nonneg _)
  have hΦ1 : ∀ B B' : Finset (Fin N), (if x ∈ B' \ B then (1 : ℝ) else 0) + A * i * ((B' \ B).card : ℝ) ≤ 1 + A := by
    intro B B'
    have h1 := mul_le_mul_of_nonneg_left (hD (B' \ B)) hA0
    linarith only [disc_ind_le_one (x ∈ B' \ B), h1]
  have hstep : ∀ t, s ≤ t → t < s + k → ∀ U B B' : Finset (Fin N), B ⊆ B' →
      ∑ e, v t U e * ∑ mk, wt q mk * (a ^ (t - s) * ((if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) +
        A * i * ((gateS e mk B' \ gateS e mk B).card : ℝ))) ≤
      a ^ (t + 1 - s) * ((if x ∈ B' \ B then (1 : ℝ) else 0) + A * i * ((B' \ B).card : ℝ)) +
        (1 + A) * (if Window q (2 * ε₁) blk B then 0 else 1) := by
    intro t hst _ U B B' hBB
    have hp0 : 0 ≤ a ^ (t - s) := pow_nonneg a0 _
    have hts : a ^ (t + 1 - s) = a ^ (t - s) * a := by
      rw [← pow_succ]
      congr 1
      omega
    have hX0 := disc_ind_nonneg (x ∈ B' \ B)
    by_cases hW : Window q (2 * ε₁) blk B
    · have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      have hsN : max ss sc * (N : ℝ) ≤ t := hs0.trans hst'
      have E1 := hs2 N blk w v n1 hw4 hv t U B B'
        ((mul_le_mul_of_nonneg_right (le_max_left ss sc) hN0.le).trans hsN) hBB
        (window_mono (by linarith only [e1]) hW) x
      have E2 := hc2 N blk w v n2 hwc hv t U B B'
        ((mul_le_mul_of_nonneg_right (le_max_right ss sc) hN0.le).trans hsN) hBB
        (window_mono (by linarith only [e2]) hW)
      rw [gate_lin (q := q) (v t U) (a ^ (t - s)) (A * i)
        (fun e mk => if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0)
        fun e mk => ((gateS e mk B' \ gateS e mk B).card : ℝ), ite_eq_left hW, mul_zero, add_zero, hts, mul_assoc (a ^ (t - s)) a]
      refine mul_le_mul_of_nonneg_left ?_ hp0
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = if x ∈ B' \ B then (1 : ℝ) else 0 := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((B' \ B).card : ℝ) := ⟨_, rfl⟩
      have hd0 : 0 ≤ d := by
        rw [hd]
        exact Nat.cast_nonneg _
      rw [← hX, ← hd, ← hr] at E1
      rw [← hd, g1] at E2
      rw [← hX] at hX0
      rw [← hX, ← hd]
      -- the site `x`
      have c1 : ρ * i ≤ (1 - r - z / 8) * siteRate w x := by
        have t0 : (1 - z / 4) * (2 / (N : ℝ)) ≤ siteRate w x := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_two hN0.le)) (hw.rate_ge x)
          linarith only [min_le_right e₀ (z / 4)]
        have t1 := mul_le_mul_of_nonneg_left t0 (show 0 ≤ 1 - r - z / 8 by linarith only [r1, z2])
        have t2 : ρ ≤ (1 - r - z / 8) * (1 - z / 4) * 2 := by
          have t3 := mul_nonneg z0.le r0
          rw [hρ]
          have t4 : z * g = z - 2 * (z * r) := by
            rw [hg]
            ring
          linarith only [hzg, t3, t4, hg, r0, mul_self_nonneg z, z0]
        have t5 := mul_le_mul_of_nonneg_right t2 i0
        have t6 : (1 - r - z / 8) * ((1 - z / 4) * (2 / (N : ℝ))) = (1 - r - z / 8) * (1 - z / 4) * 2 * i := by
          rw [hi]
          ring
        linarith only [t1, t5, t6]
      have c2 := mul_le_mul_of_nonneg_right c1 hX0
      -- the sum over the sites
      have c3 : 4 * C ≤ A * (3 / 2 * (z * g)) := by
        have t0 : A * (3 / 2 * (z * g)) = 12 * ((|C| + 1) * g) := by linear_combination 3 / 2 * g * hAz
        have t1 := mul_le_mul_of_nonneg_left g0 (show 0 ≤ |C| + 1 by linarith only [hC0])
        linarith only [t0, t1, le_abs_self C, hC0]
      have c4 := mul_le_mul_of_nonneg_right c3 (mul_nonneg (mul_nonneg i0 i0) hd0)
      have c5 : 4 * C / (N : ℝ) ^ 2 * d = 4 * C * (i * i * d) := by
        rw [hi]
        ring
      have c6 := mul_le_mul_of_nonneg_left E2 (mul_nonneg hA0 i0)
      have c7 : A * i * ((1 - (1 - z / 4) * (2 * g) / (N : ℝ)) * d) =
          A * i * d - A * (2 * g - z * g / 2) * (i * i * d) := by
        rw [hi]
        ring
      have c8 : a * (X + A * i * d) = X - ρ * i * X + A * i * d - A * (2 * g - 2 * (z * g)) * (i * i * d) := by
        rw [ha, hρ]
        ring
      rw [c5] at E1
      rw [c7] at c6
      rw [c8]
      linarith only [E1, c2, c4, c6]
    · rw [ite_eq_right hW, mul_one]
      have h1 : 0 ≤ a ^ (t + 1 - s) * ((if x ∈ B' \ B then (1 : ℝ) else 0) + A * i * ((B' \ B).card : ℝ)) :=
        mul_nonneg (pow_nonneg a0 _) (add_nonneg hX0 (hΦ0 B B'))
      have h2 := disc_gate_le_const hq1 (hv.nonneg t U) (hv.sum_le t U) (show 0 ≤ 1 + A by linarith only [hA0])
        (f := fun e mk => a ^ (t - s) * ((if x ∈ gateS e mk B' \ gateS e mk B then (1 : ℝ) else 0) +
          A * i * ((gateS e mk B' \ gateS e mk B).card : ℝ))) fun e mk =>
        (mul_le_of_le_one_left (add_nonneg (disc_ind_nonneg _) (hΦ0 _ _)) (pow_le_one₀ a0 a1)).trans (hΦ1 _ _)
      linarith only [h1, h2]
  -- the mean at the end
  have h1 := disc_state_le_of_rare hq1 hv.nonneg
    (fun t _ B B' => a ^ (t - s) * ((if x ∈ B' \ B then (1 : ℝ) else 0) + A * i * ((B' \ B).card : ℝ)))
    (fun B => if Window q (2 * ε₁) blk B then 0 else 1) (show 0 ≤ 1 + A by linarith only [hA0]) s k hstep U B B' hBB
    (β := Real.exp (-(c₂ * N))) fun s' j hj => hk2 N blk w v n3 hw4 hv s' j (hj.trans hkN) U B hWin
  have h2 : polMean v s k U (fun S => suppEx q S.reverse fun φ => if x ∈ φ B' \ φ B then (1 : ℝ) else 0) ≤
      polMean v s k U fun S => suppEx q S.reverse fun φ => a ^ (s - s) *
        ((if x ∈ φ B' \ φ B then (1 : ℝ) else 0) + A * i * ((φ B' \ φ B).card : ℝ)) := by
    refine polMean_mono hv.nonneg s k U fun S _ => suppEx_mono_nested hq1 _ fun φ _ _ => ?_
    rw [Nat.sub_self, pow_zero, one_mul]
    exact le_add_of_nonneg_right (hΦ0 _ _)
  have h3 : a ^ (s + k - s) * ((if x ∈ B' \ B then (1 : ℝ) else 0) + A * i * ((B' \ B).card : ℝ)) ≤
      Real.exp (-((1 - ζ) * (2 * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1))) * k / N)) * (1 + A) := by
    rw [Nat.add_sub_cancel_left]
    have t1 : a ^ k ≤ Real.exp (-((1 - ζ) * (2 * (((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1))) * k / N)) := by
      have t2 : a ≤ Real.exp (-(ρ * i)) := by
        rw [ha]
        exact Real.one_sub_le_exp_neg _
      refine (pow_le_pow_left₀ a0 t2 k).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [g1]
      have t3 : (1 - ζ) * (2 * g) * k / N = (1 - ζ) * (2 * g) * (k * i) := by
        rw [hi]
        ring
      have t4 : (1 - ζ) * (2 * g) ≤ ρ := by
        rw [hρ]
        exact mul_le_mul_of_nonneg_right (by linarith only [z1]) (by linarith only [g0])
      have t5 := mul_le_mul_of_nonneg_right t4 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) i0)
      rw [t3]
      linarith only [t5]
    exact mul_le_mul t1 (hΦ1 B B') (add_nonneg (disc_ind_nonneg _) (hΦ0 B B')) (Real.exp_pos _).le
  have h4 : (k : ℝ) * Real.exp (-(c₂ * N)) ≤ Real.exp (-(c₂ / 2 * N)) := by
    have t1 : (k : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hkN
    have t2 := t1.trans (sq_le_exp hc₂ hN0.le hNc)
    refine (mul_le_mul_of_nonneg_right t2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + A by linarith only [hA0])
  refine h2.trans (h1.trans ?_)
  refine (add_le_add h3 h5).trans_eq ?_
  ring

end StrongDesign.HubGraph

end
