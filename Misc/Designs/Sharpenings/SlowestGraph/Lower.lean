import Designs.CutBounds.LightCone
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.Criteria.CriteriaProof
import Misc.Designs.Sharpenings.SlowestGraph.Boundary

/-!
# The lower bound for lollipops

The voter chain starts at the free end of the path. Only one edge can move its largest site further along the path, so
the largest site moves with speed at most `wallSpeed q` per `E` gates. Before it reaches the complete graph, no site of
the complete graph is active, and by the influence criterion the circuit is not a strong 2-design.

## Main results

* `clique_active_le`: the probability that a site of the complete graph is active after `T` gates. The proof follows
  the expectation of `exp (r m)`, where `m` is the largest index of an active site, cut off at `L` (`topExp`).
* `not_isStrongDesign_lollipop`: fewer than about `(2/27) n³ / wallSpeed q` gates on the lollipop with `⌊n/3⌋` path
  sites do not give a strong design.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-! ## The largest active site -/

private theorem exists_max_site {n : ℕ} {D : Finset (Fin n)} (hD : D.Nonempty) : ∃ y ∈ D, ∀ z ∈ D, z.1 ≤ y.1 := by
  obtain ⟨y, hy, h⟩ := Finset.exists_max_image D (fun z : Fin n => z.1) hD
  exact ⟨y, hy, h⟩

/-- `exp (r m)`, where `m` is the largest index of a site of `D`, cut off at `L`; `0` for the empty set. -/
private def topExp {n : ℕ} (r : ℝ) (L : ℕ) (D : Finset (Fin n)) : ℝ :=
  if D = ∅ then 0 else Real.exp (r * ((min (D.sup fun z : Fin n => z.1) L : ℕ) : ℝ))

private theorem topExp_empty {n : ℕ} (r : ℝ) (L : ℕ) {D : Finset (Fin n)} (hD : D = ∅) : topExp r L D = 0 := by
  unfold topExp
  exact ite_eq_left hD

private theorem topExp_eq {n : ℕ} (r : ℝ) (L : ℕ) {D : Finset (Fin n)} {y : Fin n} (hy : y ∈ D)
    (hmax : ∀ z ∈ D, z.1 ≤ y.1) : topExp r L D = Real.exp (r * ((min y.1 L : ℕ) : ℝ)) := by
  have h1 : D ≠ ∅ := Finset.ne_empty_of_mem hy
  have h2 : (D.sup fun z : Fin n => z.1) = y.1 :=
    le_antisymm (Finset.sup_le fun z hz => hmax z hz) (Finset.le_sup (f := fun z : Fin n => z.1) hy)
  unfold topExp
  rw [ite_eq_right h1, h2]

private theorem topExp_nonneg {n : ℕ} (r : ℝ) (L : ℕ) (D : Finset (Fin n)) : 0 ≤ topExp r L D := by
  unfold topExp
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private theorem topExp_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {L : ℕ} {D : Finset (Fin n)} {c : ℝ}
    (h : ∀ z ∈ D, (z.1 : ℝ) ≤ c) : topExp r L D ≤ Real.exp (r * c) := by
  rcases D.eq_empty_or_nonempty with h0 | h0
  · rw [topExp_empty r L h0]
    exact (Real.exp_pos _).le
  · obtain ⟨y, hy, hmax⟩ := exists_max_site h0
    have h1 : ((min y.1 L : ℕ) : ℝ) ≤ (y.1 : ℝ) := Nat.cast_le.2 (min_le_left y.1 L)
    rw [topExp_eq r L hy hmax]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h1.trans (h y hy)) hr)

private theorem topExp_le_max {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (L : ℕ) (D : Finset (Fin n)) :
    topExp r L D ≤ Real.exp (r * (L : ℝ)) := by
  rcases D.eq_empty_or_nonempty with h0 | h0
  · rw [topExp_empty r L h0]
    exact (Real.exp_pos _).le
  · obtain ⟨y, hy, hmax⟩ := exists_max_site h0
    have h1 : ((min y.1 L : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 (min_le_right y.1 L)
    rw [topExp_eq r L hy hmax]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hr)

private theorem topExp_of_reached {n : ℕ} (r : ℝ) {L : ℕ} {D : Finset (Fin n)} (h : ∃ y ∈ D, L ≤ y.1) :
    topExp r L D = Real.exp (r * (L : ℝ)) := by
  obtain ⟨y, hy, hyL⟩ := h
  obtain ⟨t, ht, hmax⟩ := exists_max_site (D := D) ⟨y, hy⟩
  rw [topExp_eq r L ht hmax, min_eq_right (hyL.trans (hmax y hy))]

/-! ## The drift of one gate -/

private theorem three_fifths_le {q : ℕ} (hq : 2 ≤ q) : 3 / 5 ≤ wallSpeed q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold wallSpeed
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [hq']

private theorem two_mul_coefP_sub_one (q : ℕ) : 2 * coefP q - 1 = wallSpeed q := by
  have h : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h1 : coefP q * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := by
    unfold coefP
    exact div_mul_cancel₀ _ h
  unfold wallSpeed
  rw [eq_div_iff h]
  linear_combination 2 * h1

private theorem drift_le (q : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    coefP q * Real.exp r + (1 - coefP q) * Real.exp (-r) ≤ 1 + r * (wallSpeed q + r) := by
  have h1 : Real.exp r - 1 - r ≤ r ^ 2 :=
    (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := r) (by rw [abs_of_nonneg hr0]; exact hr1))).2
  have h2 : Real.exp (-r) - 1 - -r ≤ (-r) ^ 2 :=
    (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -r) (by rw [abs_neg, abs_of_nonneg hr0]; exact hr1))).2
  have h3 := mul_le_mul_of_nonneg_left h1 (Coins.coefP_nonneg q)
  have h4 := mul_le_mul_of_nonneg_left h2 (Coins.one_sub_coefP_nonneg q)
  rw [← two_mul_coefP_sub_one q]
  linarith only [h3, h4]

private theorem mix_le {p A B P : ℝ} (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) (hA : A ≤ P) (hB : B ≤ P) :
    p * A + (1 - p) * B ≤ P := by
  have h1 := mul_le_mul_of_nonneg_left hA hp0
  have h2 := mul_le_mul_of_nonneg_left hB hp1
  linarith only [h1, h2]

private theorem reW_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Edge n) :
    reW G e ≤ 1 / (2 * (reE G : ℝ)) := by
  unfold reW
  split_ifs
  · exact le_rfl
  · positivity

/-- The pair of the sites `m` and `m + 1` has total weight at most `1 / E`. -/
private theorem pair_weight_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (hm : m + 1 < n) :
    ∑ e : Edge n, (if (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m) then reW G e else 0) ≤
      1 / (reE G : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.1 = m := ⟨⟨m, Nat.lt_of_succ_lt hm⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.1 = m + 1 := ⟨⟨m + 1, hm⟩, rfl⟩
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    omega
  have hne : (⟨(a, b), hab⟩ : Edge n) ≠ ⟨(b, a), hab.symm⟩ := by
    intro h
    have h1 := congrArg (fun f : Edge n => f.1.1) h
    exact hab h1
  have hsub : (univ.filter fun e : Edge n =>
      (e.1.1.1 = m ∧ e.1.2.1 = m + 1) ∨ (e.1.1.1 = m + 1 ∧ e.1.2.1 = m)) ⊆
        {(⟨(a, b), hab⟩ : Edge n), ⟨(b, a), hab.symm⟩} := by
    intro e he
    rw [mem_insert, mem_singleton]
    rcases (mem_filter.1 he).2 with h | h
    · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext (h.1.trans ha.symm)) (Fin.ext (h.2.trans hb.symm))))
    · exact Or.inr (Subtype.ext (Prod.ext (Fin.ext (h.1.trans hb.symm)) (Fin.ext (h.2.trans ha.symm))))
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => StrongKDesign.reW_nonneg G f).trans ?_
  rw [Finset.sum_pair hne]
  refine (add_le_add (reW_le G _) (reW_le G _)).trans (le_of_eq ?_)
  ring

/-- **Drift of the largest active site.** One gate raises the expectation of `topExp` by at most the factor
`1 + r (wallSpeed q + r) / E`. -/
private theorem topExp_step {q n L : ℕ} (hq : 2 ≤ q) (hLn : L + 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hE : 0 < reE (lollipop n L)) (C : Finset (Fin n)) :
    ∑ D, annVoter q (reW (lollipop n L)) C D * topExp r L D ≤
      (1 + r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ)) * topExp r L C := by
  have hw0 : ∀ e, 0 ≤ reW (lollipop n L) e := StrongKDesign.reW_nonneg (lollipop n L)
  have hw1 : ∑ e, reW (lollipop n L) e = 1 := StrongKDesign.sum_reW hE
  have hE0 : (0 : ℝ) ≤ (reE (lollipop n L) : ℝ) := Nat.cast_nonneg _
  have hv := three_fifths_le hq
  have hκ : 0 ≤ r * (wallSpeed q + r) := mul_nonneg hr0 (by linarith only [hv, hr0])
  have hp0 := Coins.coefP_nonneg q
  have hp1 := Coins.one_sub_coefP_nonneg q
  have hP0 : 0 ≤ topExp r L C := topExp_nonneg r L C
  rcases C.eq_empty_or_nonempty with hC | hC
  · -- the empty set stays empty
    have hA : Absorbed C := Or.inl hC
    have h0 : topExp r L C = 0 := topExp_empty r L hC
    rw [annVoter_apply_sum_step, h0, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun e _ => ?_)
    rw [Coins.step_of_absorbed hA e true, Coins.step_of_absorbed hA e false, h0]
    ring
  obtain ⟨y, hy, hmax⟩ := exists_max_site hC
  have hP : topExp r L C = Real.exp (r * ((min y.1 L : ℕ) : ℝ)) := topExp_eq r L hy hmax
  rcases le_or_gt L y.1 with hyL | hyL
  · -- the potential is at its maximum
    rw [min_eq_right hyL] at hP
    have hterm : ∀ e : Edge n, reW (lollipop n L) e *
        (coefP q * topExp r L (Coins.step C e true) + (1 - coefP q) * topExp r L (Coins.step C e false)) ≤
          reW (lollipop n L) e * topExp r L C := by
      intro e
      refine mul_le_mul_of_nonneg_left (mix_le hp0 hp1 ?_ ?_) (hw0 e)
      · rw [hP]
        exact topExp_le_max hr0 L _
      · rw [hP]
        exact topExp_le_max hr0 L _
    rw [annVoter_apply_sum_step]
    refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
    rw [← Finset.sum_mul, hw1, one_mul]
    exact le_mul_of_one_le_left hP0 (le_add_of_nonneg_right (div_nonneg hκ hE0))
  · -- only the edge between `y` and the next site moves the largest site
    rw [min_eq_left hyL.le] at hP
    have hX : 0 ≤ r * (wallSpeed q + r) * topExp r L C := mul_nonneg hκ hP0
    have hterm : ∀ e : Edge n, reW (lollipop n L) e *
        (coefP q * topExp r L (Coins.step C e true) + (1 - coefP q) * topExp r L (Coins.step C e false)) ≤
          reW (lollipop n L) e * topExp r L C +
            (if (e.1.1.1 = y.1 ∧ e.1.2.1 = y.1 + 1) ∨ (e.1.1.1 = y.1 + 1 ∧ e.1.2.1 = y.1)
              then reW (lollipop n L) e else 0) * (r * (wallSpeed q + r) * topExp r L C) := by
      intro e
      have hif : 0 ≤ (if (e.1.1.1 = y.1 ∧ e.1.2.1 = y.1 + 1) ∨ (e.1.1.1 = y.1 + 1 ∧ e.1.2.1 = y.1)
          then reW (lollipop n L) e else 0) := by
        split_ifs
        · exact hw0 e
        · exact le_rfl
      have hmono : ∀ A : ℝ, A ≤ topExp r L C → reW (lollipop n L) e * A ≤
          reW (lollipop n L) e * topExp r L C +
            (if (e.1.1.1 = y.1 ∧ e.1.2.1 = y.1 + 1) ∨ (e.1.1.1 = y.1 + 1 ∧ e.1.2.1 = y.1)
              then reW (lollipop n L) e else 0) * (r * (wallSpeed q + r) * topExp r L C) := fun A hA =>
        (mul_le_mul_of_nonneg_left hA (hw0 e)).trans (le_add_of_nonneg_right (mul_nonneg hif hX))
      by_cases hc : IsConflict C e
      swap
      · refine hmono _ ?_
        rw [Coins.step_of_not_conflict hc true, Coins.step_of_not_conflict hc false]
        exact mix_le hp0 hp1 le_rfl le_rfl
      by_cases he : (lollipop n L).Adj e.1.1 e.1.2
      swap
      · have h0 : reW (lollipop n L) e = 0 := by
          unfold reW
          exact ite_eq_right he
        rw [h0]
        simp
      have hadj : (e.1.1.1 + 1 = e.1.2.1 ∨ (L ≤ e.1.1.1 ∧ L ≤ e.1.2.1)) ∨
          (e.1.2.1 + 1 = e.1.1.1 ∨ (L ≤ e.1.2.1 ∧ L ≤ e.1.1.1)) :=
        ((SimpleGraph.fromRel_adj (fun i j : Fin n => i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) e.1.1 e.1.2).1 he).2
      by_cases hcr : (e.1.1.1 = y.1 ∧ e.1.2.1 = y.1 + 1) ∨ (e.1.1.1 = y.1 + 1 ∧ e.1.2.1 = y.1)
      · rw [ite_eq_left hcr]
        have hA : topExp r L (Coins.step C e true) ≤ topExp r L C * Real.exp r := by
          have hz : ∀ z ∈ Coins.step C e true, (z.1 : ℝ) ≤ (y.1 : ℝ) + 1 := by
            intro z hz
            rw [Coins.step_true hc, Finset.mem_insert, Finset.mem_insert] at hz
            have h1 : z.1 ≤ y.1 + 1 := by
              rcases hz with hz | hz | hz
              · have h2 : z.1 = e.1.1.1 := congrArg Fin.val hz
                omega
              · have h2 : z.1 = e.1.2.1 := congrArg Fin.val hz
                omega
              · exact (hmax z hz).trans (Nat.le_succ _)
            exact_mod_cast h1
          refine (topExp_le hr0 hz).trans (le_of_eq ?_)
          rw [hP, ← Real.exp_add]
          congr 1
          ring
        have hB : topExp r L (Coins.step C e false) ≤ topExp r L C * Real.exp (-r) := by
          have hz : ∀ z ∈ Coins.step C e false, (z.1 : ℝ) ≤ (y.1 : ℝ) - 1 := by
            intro z hz
            rw [Coins.step_false hc, Finset.mem_erase, Finset.mem_erase] at hz
            obtain ⟨hz2, hz1, hzC⟩ := hz
            have h1 : z.1 ≠ e.1.1.1 := fun h => hz1 (Fin.ext h)
            have h2 : z.1 ≠ e.1.2.1 := fun h => hz2 (Fin.ext h)
            have h3 : z.1 ≤ y.1 := hmax z hzC
            have h4 : z.1 + 1 ≤ y.1 := by omega
            have h5 : (z.1 : ℝ) + 1 ≤ (y.1 : ℝ) := by exact_mod_cast h4
            linarith only [h5]
          refine (topExp_le hr0 hz).trans (le_of_eq ?_)
          rw [hP, ← Real.exp_add]
          congr 1
          ring
        have h1 := mul_le_mul_of_nonneg_left hA hp0
        have h2 := mul_le_mul_of_nonneg_left hB hp1
        have h3 := mul_le_mul_of_nonneg_left (drift_le q hr0 hr1) hP0
        have h4 : coefP q * topExp r L (Coins.step C e true) + (1 - coefP q) * topExp r L (Coins.step C e false) ≤
            topExp r L C + r * (wallSpeed q + r) * topExp r L C := by
          linarith only [h1, h2, h3]
        exact (mul_le_mul_of_nonneg_left h4 (hw0 e)).trans (le_of_eq (mul_add _ _ _))
      · refine hmono _ (mix_le hp0 hp1 ?_ ?_)
        · rw [hP]
          refine topExp_le hr0 fun z hz => ?_
          rw [Coins.step_true hc, Finset.mem_insert, Finset.mem_insert] at hz
          have hin : e.1.1.1 ≤ y.1 ∨ e.1.2.1 ≤ y.1 := by
            rcases hc with ⟨h3, -⟩ | ⟨-, h3⟩
            · exact Or.inl (hmax _ h3)
            · exact Or.inr (hmax _ h3)
          have h1 : z.1 ≤ y.1 := by
            rcases hz with hz | hz | hz
            · have h2 : z.1 = e.1.1.1 := congrArg Fin.val hz
              omega
            · have h2 : z.1 = e.1.2.1 := congrArg Fin.val hz
              omega
            · exact hmax z hz
          exact Nat.cast_le.2 h1
        · rw [hP]
          refine topExp_le hr0 fun z hz => ?_
          rw [Coins.step_false hc, Finset.mem_erase, Finset.mem_erase] at hz
          exact Nat.cast_le.2 (hmax z hz.2.2)
    have hpair := pair_weight_le (lollipop n L) y.1 (by omega)
    rw [annVoter_apply_sum_step]
    refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, one_mul]
    refine (add_le_add (le_refl (topExp r L C)) (mul_le_mul_of_nonneg_right hpair hX)).trans (le_of_eq ?_)
    ring

/-- The probability that a site of the complete graph is active after `T` gates. -/
theorem clique_active_le {q n L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLn : L + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (T : ℕ) (x : Fin n) (hx : x.1 = 0) :
    ∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1), (annVoter q (reW (lollipop n L)) ^ T) {x} D ≤
      Real.exp (r * (wallSpeed q + r) * T / reE (lollipop n L) - r * L) := by
  have hn : 1 + 2 ≤ n := (Nat.add_le_add_right hL 2).trans hLn
  have hE : 0 < reE (lollipop n L) := StrongKDesign.reE_pos (by omega) (lollipop_connected (by omega))
  have hw0 : ∀ e, 0 ≤ reW (lollipop n L) e := StrongKDesign.reW_nonneg (lollipop n L)
  have hE0 : (0 : ℝ) ≤ (reE (lollipop n L) : ℝ) := Nat.cast_nonneg _
  have hv := three_fifths_le hq
  have hκ : 0 ≤ r * (wallSpeed q + r) := mul_nonneg hr0.le (by linarith only [hv, hr0])
  have hρ : 0 ≤ r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ) := div_nonneg hκ hE0
  have hρ0 : 0 ≤ 1 + r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ) := by linarith only [hρ]
  have h1 := annVoter_pow_apply_le_mul (q := q) (F := topExp r L) hρ0 hw0
    (topExp_step hq hLn hr0.le hr1 hE) T {x}
  have hx1 : topExp r L ({x} : Finset (Fin n)) = 1 := by
    have h2 : ∀ z ∈ ({x} : Finset (Fin n)), z.1 ≤ x.1 := fun z hz =>
      (congrArg Fin.val (Finset.mem_singleton.1 hz)).le
    rw [topExp_eq r L (Finset.mem_singleton_self x) h2, hx, min_eq_left (Nat.zero_le L), Nat.cast_zero, mul_zero,
      Real.exp_zero]
  have h2 : (1 + r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ)) ^ T ≤
      Real.exp (r * (wallSpeed q + r) * T / reE (lollipop n L)) := by
    have h3 : 1 + r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ) ≤
        Real.exp (r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ)) := by
      linarith only [Real.add_one_le_exp (r * (wallSpeed q + r) / (reE (lollipop n L) : ℝ))]
    refine (pow_le_pow_left₀ hρ0 h3 T).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : (∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1),
      (annVoter q (reW (lollipop n L)) ^ T) {x} D) * Real.exp (r * L) ≤
        ∑ D, (annVoter q (reW (lollipop n L)) ^ T) {x} D * topExp r L D := by
    rw [Finset.sum_mul]
    calc ∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1),
          (annVoter q (reW (lollipop n L)) ^ T) {x} D * Real.exp (r * L)
        = ∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1),
          (annVoter q (reW (lollipop n L)) ^ T) {x} D * topExp r L D :=
          Finset.sum_congr rfl fun D hD => by rw [topExp_of_reached r (Finset.mem_filter.1 hD).2]
      _ ≤ ∑ D, (annVoter q (reW (lollipop n L)) ^ T) {x} D * topExp r L D :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun D _ _ =>
            mul_nonneg (annVoter_pow_nonneg hw0 T {x} D) (topExp_nonneg r L D)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  refine h3.trans (h1.trans ?_)
  rw [hx1, mul_one]
  exact h2

/-! ## The influence criterion -/

/-- In a strong design the voter chain from `u` meets every set `V` of targets. This is the influence criterion
`influenceLowerSet` for independent random edges. -/
private theorem sum_hit_ge {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {T k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hdes : IsStrongDesign (randomEdgeLaw q w T) k ε) (u : Fin n)
    (V : Finset (Fin n)) :
    1 - 1 / (q : ℝ) ^ (2 * V.card) - ε ≤
      ∑ v ∈ V, ∑ D, (annVoter q w ^ T) {u} D * (if v ∈ D then (1 : ℝ) else 0) := by
  have : NeZero q := ⟨by omega⟩
  have hS : StrongKDesign.SErrLe (StrongKDesign.iidLawW n q w T) 2 ε :=
    (ApproxDesign.isStrongDesign_randomEdgeLaw_iff h0 h1 T 2 ε).1 (ApproxDesign.IsStrongDesign.of_le hk hdes)
  rw [← StrongKDesign.randLaw_iidSchedule w h0 h1 T] at hS
  obtain ⟨a, ha⟩ := exists_notScalar hq
  obtain ⟨x, hx⟩ := influenceLowerSet n q hq hn (StrongKDesign.iidSchedule w h0 h1 T) a ha Query.adj Query.fwd
    (by decide) u V
  have h2 := hx.trans (StrongKDesign.sErrLe_randLaw_two_iff.1 hS Query.adj Query.fwd _ x)
  have h3 : ∀ v ∈ V, (StrongKDesign.iidSchedule w h0 h1 T).influenceFor Query.fwd a u v =
      ∑ D, (annVoter q w ^ T) {u} D * (if v ∈ D then (1 : ℝ) else 0) := by
    intro v _
    refine ((StrongKDesign.iidSchedule w h0 h1 T).influence_eq_voterInfluence hq ha v u).trans ?_
    change ∑ S : Fin T → Edge n, schedWeight w S *
      Coins.ex q (List.ofFn S) {u} (fun D => if v ∈ D then (1 : ℝ) else 0) = _
    rw [← sum_schedWeight_voterKernel q w T]
    simp only [Coins.ex_ofFn_eq, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl h3] at h2
  linarith only [h2]

private theorem hit_le_active {q n L : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (T : ℕ) (u : Fin n) {v : Fin n}
    (hv : L ≤ v.1) :
    ∑ D, (annVoter q w ^ T) {u} D * (if v ∈ D then (1 : ℝ) else 0) ≤
      ∑ D ∈ univ.filter (fun D : Finset (Fin n) => ∃ y ∈ D, L ≤ y.1), (annVoter q w ^ T) {u} D := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun D _ => ?_
  have hM : 0 ≤ (annVoter q w ^ T) {u} D := annVoter_pow_nonneg hw0 T {u} D
  by_cases hvD : v ∈ D
  · have hex : ∃ y ∈ D, L ≤ y.1 := ⟨v, hvD, hv⟩
    exact le_of_eq (by rw [ite_eq_left hvD, ite_eq_left hex, mul_one])
  · rw [ite_eq_right hvD, mul_zero]
    split_ifs
    · exact hM
    · exact le_rfl

/-! ## The choice of the parameters -/

/-- The exponent of `clique_active_le` for `r = d / 2` and `L` close to `n / 3`. -/
private theorem exponent_le {v d n L E T : ℝ} (hv : 3 / 5 ≤ v) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) (hn0 : 0 < n)
    (hn : 3 ≤ n * (2 * d)) (hL1 : n ≤ 3 * L + 2) (hL2 : 3 * L ≤ n) (hE : (n - L) * (n - L - 1) ≤ 2 * E) (hT0 : 0 ≤ T)
    (hT : T * v ≤ (1 - 2 * d) * (2 / 27) * n ^ 3) :
    d / 2 * (v + d / 2) * T / E - d / 2 * L ≤ 1 - d ^ 3 / 6 * n := by
  have h1d : 0 < 1 - d := by linarith only [hd1]
  have hn3 : 3 ≤ n := by
    have h := mul_nonneg hn0.le (by linarith only [hd1] : 0 ≤ 1 - 2 * d)
    linarith only [h, hn]
  -- the number of edges
  have hE1 : 2 / 9 * n ^ 2 * (1 - d) ≤ E := by
    have h1 : 0 ≤ (n - L - 2 * n / 3) * (n - L + 2 * n / 3 - 1) :=
      mul_nonneg (by linarith only [hL2]) (by linarith only [hL2, hn3])
    have h2 : 0 ≤ n * (n * (2 * d) - 3) := mul_nonneg hn0.le (by linarith only [hn])
    linarith only [hE, h1, h2]
  have hE0 : 0 < E := lt_of_lt_of_le (mul_pos (by positivity) h1d) hE1
  -- the distance `v T / E` covered by the largest active site
  have hτ0 : 0 ≤ T / E := div_nonneg hT0 hE0.le
  have hτ : v * (T / E) ≤ (1 - d) * n / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hE0]
    have h1 : 0 ≤ d ^ 2 * n ^ 3 := by positivity
    have h2 : (1 - d) * n / 3 * (2 / 9 * n ^ 2 * (1 - d)) ≤ (1 - d) * n / 3 * E :=
      mul_le_mul_of_nonneg_left hE1 (div_nonneg (mul_nonneg h1d.le hn0.le) (by norm_num))
    linarith only [hT, h1, h2]
  have hE2 : d / 2 * (v + d / 2) * T / E = d / 2 * (v + d / 2) * (T / E) := mul_div_assoc _ _ _
  rw [hE2]
  obtain ⟨τ, hτE⟩ : ∃ τ : ℝ, τ = T / E := ⟨_, rfl⟩
  rw [← hτE] at hτ0 hτ ⊢
  have a1 : 0 ≤ d * (d * τ * (v - 1 / 2)) :=
    mul_nonneg hd0.le (mul_nonneg (mul_nonneg hd0.le hτ0) (by linarith only [hv]))
  have a2 : d / 2 * (v + d / 2) * τ ≤ d / 2 * (1 + d) * (v * τ) := by linarith only [a1]
  have a3 : d / 2 * (1 + d) * (v * τ) ≤ d / 2 * (1 + d) * ((1 - d) * n / 3) :=
    mul_le_mul_of_nonneg_left hτ (by positivity)
  have a4 : d / 2 * (1 + d) * ((1 - d) * n / 3) = d * n / 6 - d ^ 3 / 6 * n := by ring
  have a5 : d * n ≤ d * (3 * L + 2) := mul_le_mul_of_nonneg_left hL1 hd0.le
  linarith only [a2, a3, a4, a5, hd1]

/-- `J` events of probability at most `exp (1 - c n)` are unlikely for large `n`. -/
private theorem mul_exp_le {J c n ε : ℝ} (hcn : 4 * J ≤ n * (c * ε)) (hε : 0 < ε) :
    J * Real.exp (1 - c * n) ≤ ε / 4 := by
  have hX : 0 < Real.exp (1 - c * n) := Real.exp_pos _
  have h5 : c * n ≤ Real.exp (c * n - 1) := by linarith only [Real.add_one_le_exp (c * n - 1)]
  have h6 : Real.exp (1 - c * n) * Real.exp (c * n - 1) = 1 := by
    rw [← Real.exp_add, show 1 - c * n + (c * n - 1) = 0 by ring, Real.exp_zero]
  have h7 : Real.exp (1 - c * n) * (c * n) ≤ 1 := (mul_le_mul_of_nonneg_left h5 hX.le).trans_eq h6
  have h8 := mul_le_mul_of_nonneg_right hcn hX.le
  have h9 := mul_le_mul_of_nonneg_left h7 hε.le
  linarith only [h8, h9]

theorem not_isStrongDesign_lollipop {q : ℕ} (hq : 2 ≤ q) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T : ℕ, (T : ℝ) ≤ (1 - δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q →
      ∀ k : ℕ, 2 ≤ k → ¬ IsStrongDesign (randomEdgeLaw q (reW (lollipop n (n / 3))) T) k (1 - ε) := by
  have hv := three_fifths_le hq
  have hv0 : 0 < wallSpeed q := by linarith only [hv]
  -- `J` targets, so many that a Haar random unitary rarely misses all of them
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith only [hε])
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hJ' : 1 / (q : ℝ) ^ (2 * J) < ε / 4 := by
    refine lt_of_le_of_lt ?_ hJ
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (2 : ℝ) ^ J ≤ (q : ℝ) ^ (2 * J) :=
      (pow_le_pow_left₀ (by norm_num) hq' J).trans
        (pow_le_pow_right₀ (by linarith only [hq']) (by omega))
    rw [_root_.one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min δ 1 / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact half_pos (lt_min hδ one_pos)
  have hd1 : d ≤ 1 / 2 := by
    rw [hd]
    linarith only [min_le_right δ 1]
  have hdδ : 1 - δ ≤ 1 - 2 * d := by
    rw [hd]
    linarith only [min_le_left δ 1]
  have hc0 : 0 < d ^ 3 / 6 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (3 / (2 * d))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (4 * (J : ℝ) / (d ^ 3 / 6 * ε))
  refine ⟨max (max N₁ N₂) (2 * J + 3), fun n hn T hT k hk hdes => ?_⟩
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : 2 * J + 3 ≤ n := (le_max_right _ _).trans hn
  have hn1' : 3 ≤ (n : ℝ) * (2 * d) :=
    (div_le_iff₀ (by linarith only [hd0])).1 (hN₁.trans (Nat.cast_le.2 hn1))
  have hn2' : 4 * (J : ℝ) ≤ (n : ℝ) * (d ^ 3 / 6 * ε) :=
    (div_le_iff₀ (mul_pos hc0 hε)).1 (hN₂.trans (Nat.cast_le.2 hn2))
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = n / 3 := ⟨_, rfl⟩
  rw [← hL] at hdes
  have hL1 : 1 ≤ L := by omega
  have hL2 : L + 2 ≤ n := by omega
  have hLJ : L + J ≤ n := by omega
  have hL3 : (n : ℝ) ≤ 3 * (L : ℝ) + 2 := by
    have h : n ≤ 3 * L + 2 := by omega
    exact_mod_cast h
  have hL4 : 3 * (L : ℝ) ≤ (n : ℝ) := by
    have h : 3 * L ≤ n := by omega
    exact_mod_cast h
  have hE : 0 < reE (lollipop n L) := StrongKDesign.reE_pos (by omega) (lollipop_connected (by omega))
  -- the exponent
  have hT' : (T : ℝ) * wallSpeed q ≤ (1 - 2 * d) * (2 / 27) * (n : ℝ) ^ 3 :=
    ((le_div_iff₀ hv0).1 hT).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdδ (by norm_num)) (by positivity))
  have hexp : d / 2 * (wallSpeed q + d / 2) * (T : ℝ) / (reE (lollipop n L) : ℝ) - d / 2 * (L : ℝ) ≤
      1 - d ^ 3 / 6 * (n : ℝ) :=
    exponent_le hv hd0 hd1 hn0 hn1' hL3 hL4 (le_two_mul_reE_lollipop (by omega)) (Nat.cast_nonneg T) hT'
  -- the source is the free end of the path, the targets are `J` sites of the complete graph
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin J → Fin n, ∀ j, (p j).1 = L + j.1 :=
    ⟨fun j => ⟨L + j.1, by have h := j.2; omega⟩, fun _ => rfl⟩
  have hinj : Function.Injective p := fun j j' h => by
    have h1 := hp j
    have h2 := hp j'
    rw [h, h2] at h1
    exact Fin.ext (by omega)
  have hcard : (univ.image p).card = J := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have h1 := sum_hit_ge hq (by omega) (StrongKDesign.reW_nonneg (lollipop n L)) (StrongKDesign.sum_reW hE) hk hdes u
    (univ.image p)
  have h2 : ∀ v ∈ univ.image p, ∑ D, (annVoter q (reW (lollipop n L)) ^ T) {u} D * (if v ∈ D then (1 : ℝ) else 0) ≤
      Real.exp (1 - d ^ 3 / 6 * (n : ℝ)) := by
    intro v hv
    obtain ⟨j, -, hj⟩ := mem_image.1 hv
    have hvL : L ≤ v.1 := by
      rw [← hj, hp]
      exact Nat.le_add_right _ _
    refine (hit_le_active (StrongKDesign.reW_nonneg (lollipop n L)) T u hvL).trans ?_
    exact (clique_active_le hq hL1 hL2 (half_pos hd0) (by linarith only [hd1]) T u hu).trans
      (Real.exp_le_exp.2 hexp)
  have h3 := h1.trans (sum_le_card_nsmul _ _ _ h2)
  rw [hcard, nsmul_eq_mul] at h3
  have h4 := mul_exp_le hn2' hε
  linarith only [h3, h4, hJ', hε]

end StrongDesign.SlowestGraph

end
