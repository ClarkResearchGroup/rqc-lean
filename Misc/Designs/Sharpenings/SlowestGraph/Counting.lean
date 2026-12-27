import Misc.Designs.Sharpenings.SlowestGraph.Boundary

/-!
# Counting the times at which the boundary is small

Nothing here is random: `A 0, A 1, …, A T` is any sequence of sets of sites.

* `exists_scale`: for one of `R` scales `B ^ j`, the times at which the boundary has more than `B ^ j` edges are few.
* `small_count`: if the number of active sites grows at the rate of the boundary and no large set is lost quickly, the
  number of times at which the boundary is small is controlled by the number of sites of low degree.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign.SetChain (bd nbr deg)

/-- The terms with `b i > B ^ j` are those in the band `B ^ j < b i ≤ B ^ (j + 1)` and those above it. -/
private theorem scale_le_band (b : ℕ → ℕ) (I : Finset ℕ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ) :
    (B : ℝ) ^ j * ((I.filter fun i => B ^ j < b i).card : ℝ) ≤
      ∑ i ∈ I, (if B ^ j < b i ∧ b i ≤ B ^ (j + 1) then (b i : ℝ) else 0) + 1 / (B : ℝ) * ∑ i ∈ I, (b i : ℝ) := by
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have e1 : ((I.filter fun i => B ^ j < b i).card : ℝ) = ∑ i ∈ I, if B ^ j < b i then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb1 : 0 ≤ 1 / (B : ℝ) * (b i : ℝ) := by positivity
  by_cases h1 : B ^ j < b i
  · by_cases h2 : b i ≤ B ^ (j + 1)
    · have h12 : B ^ j < b i ∧ b i ≤ B ^ (j + 1) := ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h12, mul_one]
      have h3 : (B : ℝ) ^ j ≤ b i := by exact_mod_cast h1.le
      exact h3.trans (le_add_of_nonneg_right hb1)
    · have h12 : ¬ (B ^ j < b i ∧ b i ≤ B ^ (j + 1)) := fun h => h2 h.2
      rw [ite_eq_left h1, ite_eq_right h12, mul_one, zero_add]
      have h3 : (B : ℝ) ^ (j + 1) ≤ b i := by exact_mod_cast (not_le.1 h2).le
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hB0, ← pow_succ]
      exact h3
  · have h12 : ¬ (B ^ j < b i ∧ b i ≤ B ^ (j + 1)) := fun h => h1 h.1
    rw [ite_eq_right h1, ite_eq_right h12, mul_zero, zero_add]
    exact hb1

/-- A number lies in at most one band. -/
private theorem sum_band_le {B : ℕ} (hB : 1 ≤ B) (R m : ℕ) :
    ∑ j ∈ Icc 1 R, (if B ^ j < m ∧ m ≤ B ^ (j + 1) then (m : ℝ) else 0) ≤ m := by
  by_cases h : ∃ j₀ ∈ Icc 1 R, B ^ j₀ < m ∧ m ≤ B ^ (j₀ + 1)
  · obtain ⟨j₀, hj₀, h1, h2⟩ := h
    have hz : ∀ j ∈ Icc 1 R, j ≠ j₀ → (if B ^ j < m ∧ m ≤ B ^ (j + 1) then (m : ℝ) else 0) = 0 := by
      intro j _ hne
      refine ite_eq_right ?_
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h5 : B ^ (j + 1) ≤ B ^ j₀ := Nat.pow_le_pow_right hB hlt
        exact absurd (h1.trans_le (h4.trans h5)) (lt_irrefl _)
      · have h5 : B ^ (j₀ + 1) ≤ B ^ j := Nat.pow_le_pow_right hB hlt
        exact absurd (h3.trans_le (h2.trans h5)) (lt_irrefl _)
    rw [Finset.sum_eq_single_of_mem j₀ hj₀ hz]
    exact le_of_eq (ite_eq_left ⟨h1, h2⟩)
  · have hz : ∑ j ∈ Icc 1 R, (if B ^ j < m ∧ m ≤ B ^ (j + 1) then (m : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right fun h' => h ⟨j, hj, h'⟩
    rw [hz]
    exact Nat.cast_nonneg _

theorem exists_scale (b : ℕ → ℕ) (I : Finset ℕ) {B R : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) :
    ∃ j ∈ Icc 1 R, (B : ℝ) ^ j * ((I.filter fun i => B ^ j < b i).card : ℝ) ≤
      (1 / (R : ℝ) + 1 / (B : ℝ)) * ∑ i ∈ I, (b i : ℝ) := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ∑ _j ∈ Icc 1 R, 1 / (R : ℝ) * ∑ i ∈ I, (b i : ℝ) = ∑ i ∈ I, (b i : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hR0,
      one_mul]
  have hsum : ∑ j ∈ Icc 1 R, ∑ i ∈ I, (if B ^ j < b i ∧ b i ≤ B ^ (j + 1) then (b i : ℝ) else 0) ≤
      ∑ _j ∈ Icc 1 R, 1 / (R : ℝ) * ∑ i ∈ I, (b i : ℝ) := by
    rw [e, Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => sum_band_le hB R (b i)
  have hne : (Icc 1 R).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hR⟩⟩
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  have hle' : ∑ i ∈ I, (if B ^ j < b i ∧ b i ≤ B ^ (j + 1) then (b i : ℝ) else 0) ≤
      1 / (R : ℝ) * ∑ i ∈ I, (b i : ℝ) := hle
  refine ⟨j, hj, ?_⟩
  rw [add_mul]
  exact (scale_le_band b I hB j).trans (add_le_add hle' le_rfl)

private theorem cast_le_add {a b c : ℕ} (h : a ≤ b + c) : (a : ℝ) ≤ b + c := by exact_mod_cast h

private theorem cast_le_add_one {a b : ℕ} (h : a ≤ b + 1) : (a : ℝ) ≤ b + 1 := by exact_mod_cast h

private theorem cast_le_add_two_mul {a b K : ℕ} (h : a ≤ b + 2 * K) : (a : ℝ) ≤ b + 2 * K := by exact_mod_cast h

private theorem cast_card_split {n : ℕ} (A H : Finset (Fin n)) :
    (A.card : ℝ) = ((A \ H).card : ℝ) + ((A ∩ H).card : ℝ) := by
  rw [← Nat.cast_add, Finset.card_sdiff_add_card_inter]

/-- The last time before `t` at which `b` is at most `K`. -/
private theorem exists_last_small (b : ℕ → ℕ) {K t : ℕ} (h : ∃ i < t, b i ≤ K) :
    ∃ s < t, b s ≤ K ∧ ∀ i, i < t → b i ≤ K → i ≤ s := by
  obtain ⟨i₀, h0, h1⟩ := h
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image ((range t).filter fun i => b i ≤ K) (fun i => i)
    ⟨i₀, mem_filter.2 ⟨mem_range.2 h0, h1⟩⟩
  have hs' := mem_filter.1 hs
  exact ⟨s, mem_range.1 hs'.1, hs'.2, fun i hi hbi => hmax i (mem_filter.2 ⟨mem_range.2 hi, hbi⟩)⟩

/-- If `s` is the last time before `t` with `b s ≤ K`, there is at most one more such time before `t` than
before `s`. -/
private theorem card_small_le (b : ℕ → ℕ) {K s t : ℕ} (hmax : ∀ i, i < t → b i ≤ K → i ≤ s) :
    ((range t).filter fun i => b i ≤ K).card ≤ ((range s).filter fun i => b i ≤ K).card + 1 := by
  have hsub : ((range t).filter fun i => b i ≤ K) ⊆ insert s ((range s).filter fun i => b i ≤ K) := by
    intro i hi
    have hi' := mem_filter.1 hi
    have his : i ≤ s := hmax i (mem_range.1 hi'.1) hi'.2
    rcases his.lt_or_eq with h | h
    · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨mem_range.2 h, hi'.2⟩))
    · exact mem_insert.2 (Or.inl h)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- If `A r` and `A s` agree on `H`, the growth between the times `r` and `s` takes place outside `H`, and it
bounds the number of times with a small boundary between `r` and `s`. -/
private theorem count_le_of_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (A : ℕ → Finset (Fin n)) {T K : ℕ} {u X z : ℝ} (hu0 : 0 ≤ u) (hb : ∀ i ≤ T, 1 ≤ (bd G (A i)).card)
    (hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
      u * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ) ≤ (A b).card - (A a).card + X)
    {r s : ℕ} (hrs : r ≤ s) (hsT : s ≤ T) (hrH : A r ∩ H = A s ∩ H)
    (hr : u * (((range r).filter fun i => (bd G (A i)).card ≤ K).card : ℝ) ≤ ((A r \ H).card : ℝ) + z) :
    u * (((range s).filter fun i => (bd G (A i)).card ≤ K).card : ℝ) ≤ ((A s \ H).card : ℝ) + z + X := by
  have hsub : ((range s).filter fun i => (bd G (A i)).card ≤ K) ⊆
      ((range r).filter fun i => (bd G (A i)).card ≤ K) ∪ Ico r s := by
    intro i hi
    have hi' := mem_filter.1 hi
    have his : i < s := mem_range.1 hi'.1
    by_cases h : i < r
    · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 h, hi'.2⟩)
    · exact mem_union_right _ (mem_Ico.2 ⟨not_lt.1 h, his⟩)
  have hIco : (Ico r s).card ≤ ∑ i ∈ Ico r s, (bd G (A i)).card := by
    rw [Finset.card_eq_sum_ones (Ico r s)]
    exact Finset.sum_le_sum fun i hi => hb i ((mem_Ico.1 hi).2.le.trans hsT)
  have h1 : ((range s).filter fun i => (bd G (A i)).card ≤ K).card ≤
      ((range r).filter fun i => (bd G (A i)).card ≤ K).card + ∑ i ∈ Ico r s, (bd G (A i)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hIco _))
  have h2 := cast_le_add h1
  rw [Nat.cast_sum] at h2
  have h3 := hgrow r s hrs hsT
  have h4 := cast_card_split (A r) H
  have h5 := cast_card_split (A s) H
  rw [hrH] at h4
  have h6 := mul_le_mul_of_nonneg_left h2 hu0
  rw [mul_add] at h6
  linarith only [h6, h3, h4, h5, hr]

/-- For every time `t` with a small boundary there are an earlier time `r`, at which `A` has the same part in `H`, and a
number `c`, such that `A r` has at least `c γ` sites and the number of times with a small boundary before `r` is bounded
in terms of `c` and the part of `A r` outside `H`. -/
private theorem exists_reference {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (A : ℕ → Finset (Fin n)) {T K τ : ℕ} {u X Y d γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : 0 ≤ X)
    (hγ : 0 < γ) (hd : γ + X + Y + 2 * K ≤ d) (hH : ∀ x ∈ H, d ≤ deg G x)
    (hb : ∀ i ≤ T, 1 ≤ (bd G (A i)).card)
    (hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
      u * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ) ≤ (A b).card - (A a).card + X)
    (hloss : ∀ D : Finset (Fin n), Y ≤ D.card → (bd G D).card ≤ 2 * K → ∀ a b : ℕ, a ≤ b → b ≤ T → b ≤ a + τ →
      D ⊆ A a → ¬ Disjoint D (A b))
    (hlarge : ((range (T + 1)).filter fun i => K < (bd G (A i)).card).card + 1 ≤ τ) :
    ∀ t : ℕ, t ≤ T → (bd G (A t)).card ≤ K → ∃ r c : ℕ, r ≤ t ∧ A r ∩ H = A t ∩ H ∧
      u * (((range r).filter fun i => (bd G (A i)).card ≤ K).card : ℝ) ≤
        ((A r \ H).card : ℝ) + (c : ℝ) * (X + Y + 1) ∧
      (c : ℝ) * γ ≤ ((A r).card : ℝ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htT ht
    by_cases hex : ∃ i < t, (bd G (A i)).card ≤ K
    · obtain ⟨s, hst, hs, hmax⟩ := exists_last_small (fun i => (bd G (A i)).card) hex
      have hs' : (bd G (A s)).card ≤ K := hs
      have hmax' : ∀ i, i < t → (bd G (A i)).card ≤ K → i ≤ s := hmax
      have hsT : s ≤ T := hst.le.trans htT
      obtain ⟨r, c, hrs, hrH, hr, hc⟩ := ih s hst hsT hs'
      by_cases hsH : A s ∩ H = A t ∩ H
      · exact ⟨r, c, hrs.trans hst.le, hrH.trans hsH, hr, hc⟩
      have h1 := count_le_of_eq G H A hu0 hb hgrow hrs hsT hrH hr
      have h2 : ((range t).filter fun i => (bd G (A i)).card ≤ K).card ≤
          ((range s).filter fun i => (bd G (A i)).card ≤ K).card + 1 :=
        card_small_le (fun i => (bd G (A i)).card) hmax'
      have h3 := mul_le_mul_of_nonneg_left (cast_le_add_one h2) hu0
      rw [mul_add, mul_one] at h3
      -- a site of `H` at which the two sets differ
      have hdiff : ∃ x ∈ H, ¬ (x ∈ A s ↔ x ∈ A t) := by
        by_contra hcon
        refine hsH (Finset.ext fun x => ?_)
        rw [mem_inter, mem_inter]
        by_cases hxH : x ∈ H
        · have h : x ∈ A s ↔ x ∈ A t := not_not.1 fun h' => hcon ⟨x, hxH, h'⟩
          exact ⟨fun k => ⟨h.1 k.1, k.2⟩, fun k => ⟨h.2 k.1, k.2⟩⟩
        · exact ⟨fun k => absurd k.2 hxH, fun k => absurd k.2 hxH⟩
      obtain ⟨x, hxH, hx⟩ := hdiff
      -- all times strictly between `s` and `t` have a large boundary
      have hsub : Ico (s + 1) t ⊆ (range (T + 1)).filter fun i => K < (bd G (A i)).card := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
        have hiT : i < T + 1 := by omega
        have hiK : K < (bd G (A i)).card := by
          refine not_le.1 fun hcon => ?_
          have := hmax' i hi2 hcon
          omega
        exact mem_filter.2 ⟨mem_range.2 hiT, hiK⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      have htτ : t ≤ s + τ := by omega
      -- fewer than `Y` sites are lost between `s` and `t`
      have hDbd : (bd G (A s \ A t)).card ≤ 2 * K := by
        have := card_bd_sdiff_le G (A s) (A t)
        omega
      have hDlt : ((A s \ A t).card : ℝ) < Y := by
        refine not_le.1 fun hcon => ?_
        exact hloss (A s \ A t) hcon hDbd s t hst.le htT htτ Finset.sdiff_subset Finset.sdiff_disjoint
      -- at least `γ + X + Y` sites are gained
      have hdx : d ≤ (deg G x : ℝ) := hH x hxH
      have hgain : γ + X + Y ≤ ((A t \ A s).card : ℝ) := by
        rcases card_sdiff_of_deg G hs' ht hx with h | h
        · have h' := cast_le_add_two_mul h
          exfalso
          linarith only [h', hdx, hd, hDlt, hγ, hX]
        · have h' := cast_le_add_two_mul h
          linarith only [h', hdx, hd]
      have ht2 := cast_card_split (A t) (A s)
      have hs2 := cast_card_split (A s) (A t)
      rw [Finset.inter_comm (A s) (A t)] at hs2
      have hrs2 := hgrow r s hrs hsT
      have hnn : 0 ≤ u * ∑ i ∈ Ico r s, ((bd G (A i)).card : ℝ) :=
        mul_nonneg hu0 (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
      have hout : (A s \ H).card ≤ (A t \ H).card + (A s \ A t).card := by
        have hsub2 : A s \ H ⊆ (A t \ H) ∪ (A s \ A t) := by
          intro y hy
          have hy' := mem_sdiff.1 hy
          by_cases h : y ∈ A t
          · exact mem_union_left _ (mem_sdiff.2 ⟨h, hy'.2⟩)
          · exact mem_union_right _ (mem_sdiff.2 ⟨hy'.1, h⟩)
        exact (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
      have hout' := cast_le_add hout
      have e1 : ((c + 1 : ℕ) : ℝ) * (X + Y + 1) = (c : ℝ) * (X + Y + 1) + (X + Y + 1) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have e2 : ((c + 1 : ℕ) : ℝ) * γ = (c : ℝ) * γ + γ := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine ⟨t, c + 1, le_rfl, rfl, ?_, ?_⟩
      · rw [e1]
        linarith only [h3, h1, hout', hDlt, hu1]
      · rw [e2]
        linarith only [hc, hrs2, hnn, ht2, hs2, hDlt, hgain]
    · have h0 : ((range t).filter fun i => (bd G (A i)).card ≤ K).card = 0 :=
        Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi =>
          hex ⟨i, mem_range.1 (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩)
      refine ⟨t, 0, le_rfl, rfl, ?_, ?_⟩
      · rw [h0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact Nat.cast_nonneg _
      · rw [Nat.cast_zero, zero_mul]
        exact Nat.cast_nonneg _

/-- Let every site of `H` have degree at least `d`. Suppose that between any two times the number of sites in `A` grows
by at least `u` times the accumulated boundary, up to `X` (`hgrow`), and that no set with at least `Y` sites and at most
`2 K` boundary edges is lost within `τ` steps (`hloss`), where `τ` exceeds the number of times with more than `K`
boundary edges. Then the number `N` of times with at most `K` boundary edges satisfies
`u N ≤ |Hᶜ| + (n / γ + 1) (X + Y + 1)`. Between two such times the part of `A` in `H` either is the same, and the growth
comes from sites outside `H`, or `A` gains at least `γ` sites net. -/
theorem small_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n))
    (A : ℕ → Finset (Fin n)) {T K τ : ℕ} {u X Y d γ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hγ : 0 < γ) (hd : γ + X + Y + 2 * K ≤ d) (hH : ∀ x ∈ H, d ≤ deg G x)
    (hb : ∀ i ≤ T, 1 ≤ (bd G (A i)).card)
    (hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
      u * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ) ≤ (A b).card - (A a).card + X)
    (hloss : ∀ D : Finset (Fin n), Y ≤ D.card → (bd G D).card ≤ 2 * K → ∀ a b : ℕ, a ≤ b → b ≤ T → b ≤ a + τ →
      D ⊆ A a → ¬ Disjoint D (A b))
    (hlarge : ((range (T + 1)).filter fun i => K < (bd G (A i)).card).card + 1 ≤ τ) :
    u * (((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K).card : ℝ) ≤
      (Hᶜ.card : ℝ) + (n / γ + 1) * (X + Y + 1) := by
  have hβ : 0 ≤ X + Y + 1 := by linarith only [hX, hY]
  have hnγ : 0 ≤ (n : ℝ) / γ := div_nonneg (Nat.cast_nonneg _) hγ.le
  have e : ((n : ℝ) / γ + 1) * (X + Y + 1) = (n : ℝ) / γ * (X + Y + 1) + (X + Y + 1) := by rw [add_mul, one_mul]
  have hHc : (0 : ℝ) ≤ (Hᶜ.card : ℝ) := Nat.cast_nonneg _
  have hpos : 0 ≤ (n : ℝ) / γ * (X + Y + 1) := mul_nonneg hnγ hβ
  rw [e]
  by_cases hex : ∃ i < T + 1, (bd G (A i)).card ≤ K
  · obtain ⟨t, htT, ht, hmax⟩ := exists_last_small (fun i => (bd G (A i)).card) hex
    have ht' : (bd G (A t)).card ≤ K := ht
    have htT' : t ≤ T := Nat.le_of_lt_succ htT
    obtain ⟨r, c, hrt, hrH, hr, hc⟩ :=
      exists_reference G H A hu0 hu1 hX hγ hd hH hb hgrow hloss hlarge t htT' ht'
    have h1 := count_le_of_eq G H A hu0 hb hgrow hrt htT' hrH hr
    have h2 : ((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K).card ≤
        ((range t).filter fun i => (bd G (A i)).card ≤ K).card + 1 :=
      card_small_le (fun i => (bd G (A i)).card) hmax
    have h3 := mul_le_mul_of_nonneg_left (cast_le_add_one h2) hu0
    rw [mul_add, mul_one] at h3
    have h4 : ((A t \ H).card : ℝ) ≤ (Hᶜ.card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card fun y hy => mem_compl.2 (mem_sdiff.1 hy).2)
    have h5 : ((A r).card : ℝ) ≤ n := Nat.cast_le.2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have h6 : (c : ℝ) ≤ (n : ℝ) / γ := (le_div_iff₀ hγ).2 (hc.trans h5)
    have h7 := mul_le_mul_of_nonneg_right h6 hβ
    linarith only [h1, h3, h4, h7, hY, hu1]
  · have h0 : ((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K).card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun i hi =>
        hex ⟨i, mem_range.1 (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩)
    rw [h0, Nat.cast_zero, mul_zero]
    linarith only [hHc, hpos, hβ]

end StrongDesign.SlowestGraph

end
