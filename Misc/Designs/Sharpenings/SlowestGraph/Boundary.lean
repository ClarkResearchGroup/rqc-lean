import Designs.Graphs.EdgeWeight
import Misc.Designs.Sharpenings.SlowestGraph.Statement
import RqcLean.Graph.EdgeBoundary

/-!
# Sets with a small edge boundary, and the number of edges

* `card_bd_sdiff_le`, `card_sdiff_of_deg`: if two sets with at most `K` boundary edges differ at a site of degree `d`,
  one of the two differences has at least `d - 2 K` sites.
* `card_small_boundary_le`: a connected graph has at most `2 (n² + 1)^m` sets with at most `m` boundary edges.
* `two_mul_reE_le`: the number of edges in terms of the number of sites of low degree.
* `lollipop_connected`, `le_two_mul_reE_lollipop`.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open StrongKDesign.SetChain (bd nbr deg mem_bd mem_nbr bd_nonempty)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem card_bd_sdiff_le (A A' : Finset (Fin n)) : (bd G (A \ A')).card ≤ (bd G A).card + (bd G A').card := by
  have hsub : bd G (A \ A') ⊆ bd G A ∪ (bd G A').image Prod.swap := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_bd.1 hp
    obtain ⟨h1A, h1A'⟩ := mem_sdiff.1 h1
    by_cases hy : p.2 ∈ A
    · have hy' : p.2 ∈ A' := by
        by_contra h
        exact h2 (mem_sdiff.2 ⟨hy, h⟩)
      exact mem_union_right _ (mem_image.2 ⟨(p.2, p.1), mem_bd.2 ⟨hy', h1A', h3.symm⟩, rfl⟩)
    · exact mem_union_left _ (mem_bd.2 ⟨h1A, hy, h3⟩)
  calc (bd G (A \ A')).card ≤ (bd G A ∪ (bd G A').image Prod.swap).card := card_le_card hsub
    _ ≤ (bd G A).card + ((bd G A').image Prod.swap).card := card_union_le _ _
    _ ≤ (bd G A).card + (bd G A').card := Nat.add_le_add_left card_image_le _

/-- A neighbour of a site of `A \ A'` lies in `A \ A'`, or it is reached by a boundary edge of `A` or of `A'`. -/
private theorem deg_le_card_sdiff {A A' : Finset (Fin n)} {x : Fin n} (hx : x ∈ A) (hx' : x ∉ A') :
    deg G x ≤ (A \ A').card + ((bd G A).card + (bd G A').card) := by
  have hsub : nbr G x ⊆ (A \ A') ∪ ((bd G A).image Prod.snd ∪ (bd G A').image Prod.fst) := by
    intro y hy
    have hxy : G.Adj x y := mem_nbr.1 hy
    by_cases hyA : y ∈ A
    · by_cases hyA' : y ∈ A'
      · exact mem_union_right _ (mem_union_right _
          (mem_image.2 ⟨(y, x), mem_bd.2 ⟨hyA', hx', hxy.symm⟩, rfl⟩))
      · exact mem_union_left _ (mem_sdiff.2 ⟨hyA, hyA'⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(x, y), mem_bd.2 ⟨hx, hyA, hxy⟩, rfl⟩))
  calc deg G x ≤ ((A \ A') ∪ ((bd G A).image Prod.snd ∪ (bd G A').image Prod.fst)).card := card_le_card hsub
    _ ≤ (A \ A').card + ((bd G A).image Prod.snd ∪ (bd G A').image Prod.fst).card := card_union_le _ _
    _ ≤ (A \ A').card + (((bd G A).image Prod.snd).card + ((bd G A').image Prod.fst).card) :=
      Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ (A \ A').card + ((bd G A).card + (bd G A').card) :=
      Nat.add_le_add_left (Nat.add_le_add card_image_le card_image_le) _

/-- Two sets with a small boundary that differ at a site of large degree differ at many sites. -/
theorem card_sdiff_of_deg {A A' : Finset (Fin n)} {K : ℕ} (hA : (bd G A).card ≤ K) (hA' : (bd G A').card ≤ K)
    {x : Fin n} (hx : ¬ (x ∈ A ↔ x ∈ A')) :
    deg G x ≤ (A \ A').card + 2 * K ∨ deg G x ≤ (A' \ A).card + 2 * K := by
  by_cases h1 : x ∈ A
  · have h2 : x ∉ A' := fun h => hx ⟨fun _ => h, fun _ => h1⟩
    have h3 := deg_le_card_sdiff G h1 h2
    left
    omega
  · have h2 : x ∈ A' := by
      by_contra h
      exact hx ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
    have h3 := deg_le_card_sdiff G h2 h1
    right
    omega

/-- The number of subsets with at most `m` elements. -/
theorem card_filter_card_le {β : Type*} [Fintype β] [DecidableEq β] (m : ℕ) :
    ((univ : Finset (Finset β)).filter fun s => s.card ≤ m).card ≤ (Fintype.card β + 1) ^ m := by
  induction m with
  | zero =>
    have h : ((univ : Finset (Finset β)).filter fun s => s.card ≤ 0) ⊆ {∅} := by
      intro s hs
      have hs' : s.card ≤ 0 := (mem_filter.1 hs).2
      exact mem_singleton.2 (Finset.card_eq_zero.1 (Nat.le_zero.1 hs'))
    calc ((univ : Finset (Finset β)).filter fun s => s.card ≤ 0).card
        ≤ ({∅} : Finset (Finset β)).card := card_le_card h
      _ = (Fintype.card β + 1) ^ 0 := by rw [card_singleton, pow_zero]
  | succ m ih =>
    have h : ((univ : Finset (Finset β)).filter fun s => s.card ≤ m + 1) ⊆
        (((univ : Finset (Finset β)).filter fun s => s.card ≤ m) ×ˢ (univ : Finset (Option β))).image
          fun p : Finset β × Option β => p.2.elim p.1 fun b => insert b p.1 := by
      intro s hs
      have hc : s.card ≤ m + 1 := (mem_filter.1 hs).2
      refine mem_image.2 ?_
      rcases s.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · have h1 : s.card ≤ m := (Finset.card_eq_zero.2 h0).le.trans (Nat.zero_le m)
        exact ⟨(s, none), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩, rfl⟩
      · have h1 : (s.erase b).card ≤ m := by
          rw [Finset.card_erase_of_mem hb]
          omega
        exact ⟨(s.erase b, some b), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩,
          Finset.insert_erase hb⟩
    calc ((univ : Finset (Finset β)).filter fun s => s.card ≤ m + 1).card
        ≤ _ := card_le_card h
      _ ≤ (((univ : Finset (Finset β)).filter fun s => s.card ≤ m) ×ˢ (univ : Finset (Option β))).card :=
          card_image_le
      _ = ((univ : Finset (Finset β)).filter fun s => s.card ≤ m).card * (Fintype.card β + 1) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_option]
      _ ≤ (Fintype.card β + 1) ^ m * (Fintype.card β + 1) := Nat.mul_le_mul_right _ ih
      _ = (Fintype.card β + 1) ^ (m + 1) := (pow_succ _ _).symm

/-- On a connected graph the boundary and the state of one site determine the set. -/
private theorem eq_of_bd_eq (hG : G.Connected) {D D' : Finset (Fin n)} (h : bd G D = bd G D') {z : Fin n}
    (hz : z ∈ D ↔ z ∈ D') : D = D' := by
  have key : ∀ r, r ∈ bd G D ↔ r ∈ bd G D' := fun r => by rw [h]
  ext x
  by_contra hx
  obtain ⟨p, hp⟩ := bd_nonempty G hG (A := univ.filter fun u => ¬ (u ∈ D ↔ u ∈ D')) (x := x) (y := z)
    (mem_filter.2 ⟨mem_univ _, hx⟩) fun h' => (mem_filter.1 h').2 hz
  obtain ⟨h1, h2, h3⟩ := mem_bd.1 hp
  have h1' : ¬ (p.1 ∈ D ↔ p.1 ∈ D') := (mem_filter.1 h1).2
  have h2' : p.2 ∈ D ↔ p.2 ∈ D' := by
    by_contra hc
    exact h2 (mem_filter.2 ⟨mem_univ _, hc⟩)
  have e1 : (p.1 ∈ D ∧ p.2 ∉ D ∧ G.Adj p.1 p.2) ↔ (p.1 ∈ D' ∧ p.2 ∉ D' ∧ G.Adj p.1 p.2) :=
    (mem_bd (G := G) (A := D) (p := (p.1, p.2))).symm.trans
      ((key (p.1, p.2)).trans (mem_bd (G := G) (A := D') (p := (p.1, p.2))))
  have e2 : (p.2 ∈ D ∧ p.1 ∉ D ∧ G.Adj p.2 p.1) ↔ (p.2 ∈ D' ∧ p.1 ∉ D' ∧ G.Adj p.2 p.1) :=
    (mem_bd (G := G) (A := D) (p := (p.2, p.1))).symm.trans
      ((key (p.2, p.1)).trans (mem_bd (G := G) (A := D') (p := (p.2, p.1))))
  by_cases ha : p.1 ∈ D
  · have ha' : p.1 ∉ D' := fun h' => h1' ⟨fun _ => h', fun _ => ha⟩
    by_cases hb : p.2 ∈ D
    · exact (e2.2 ⟨h2'.1 hb, ha', h3.symm⟩).2.1 ha
    · exact ha' (e1.1 ⟨ha, hb, h3⟩).1
  · have ha' : p.1 ∈ D' := by
      by_contra h'
      exact h1' ⟨fun h4 => absurd h4 ha, fun h4 => absurd h4 h'⟩
    by_cases hb : p.2 ∈ D
    · exact (e2.1 ⟨hb, ha, h3.symm⟩).2.1 ha'
    · exact ha (e1.2 ⟨ha', fun h' => hb (h2'.2 h'), h3⟩).1

theorem card_small_boundary_le (hG : G.Connected) (m : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ m).card ≤ 2 * (n ^ 2 + 1) ^ m := by
  obtain ⟨z⟩ := hG.nonempty
  obtain ⟨f, hf⟩ : ∃ f : Finset (Fin n) → Finset (Fin n × Fin n) × Bool, ∀ D, f D = (bd G D, decide (z ∈ D)) :=
    ⟨fun D => (bd G D, decide (z ∈ D)), fun _ => rfl⟩
  have hinj : Function.Injective f := by
    intro D D' h
    rw [hf, hf] at h
    have h1 : bd G D = bd G D' := congrArg Prod.fst h
    have h2 : decide (z ∈ D) = decide (z ∈ D') := congrArg Prod.snd h
    exact eq_of_bd_eq G hG h1 (decide_eq_decide.1 h2)
  have hsub : ((univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ m).image f ⊆
      ((univ : Finset (Finset (Fin n × Fin n))).filter fun s => s.card ≤ m) ×ˢ (univ : Finset Bool) := by
    intro r hr
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hr
    have hD' : (bd G D).card ≤ m := (mem_filter.1 hD).2
    rw [hf]
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hD'⟩, mem_univ _⟩
  have hc : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_two]
  have h0 := card_filter_card_le (β := Fin n × Fin n) m
  rw [hc] at h0
  calc ((univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ m).card
      = (((univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ m).image f).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ (((univ : Finset (Finset (Fin n × Fin n))).filter fun s => s.card ≤ m) ×ˢ (univ : Finset Bool)).card :=
        card_le_card hsub
    _ = ((univ : Finset (Finset (Fin n × Fin n))).filter fun s => s.card ≤ m).card * 2 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    _ ≤ (n ^ 2 + 1) ^ m * 2 := Nat.mul_le_mul_right 2 h0
    _ = 2 * (n ^ 2 + 1) ^ m := Nat.mul_comm _ _

/-- `2 E` is the number of ordered adjacent pairs. -/
private theorem two_mul_reE_eq :
    2 * reE G = ((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2).card := by
  refine (StrongKDesign.reCard_filter_adj G).symm.trans ?_
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro p hp
    have h : G.Adj p.1 p.2 := (mem_filter.1 hp).2
    exact ⟨⟨p, h.ne⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

/-- The ordered adjacent pairs, split by whether both ends are outside `L`. -/
private theorem two_mul_reE_le_sum (L : Finset (Fin n)) :
    2 * reE G ≤ Lᶜ.card * Lᶜ.card + 2 * ∑ x ∈ L, (univ.filter (G.Adj x)).card := by
  have hQ : ((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).card =
      ∑ x ∈ L, (univ.filter (G.Adj x)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have hsub : ((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2) ⊆
      (Lᶜ ×ˢ Lᶜ) ∪ (((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2) ∪
        ((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).image Prod.swap) := by
    intro p hp
    have h : G.Adj p.1 p.2 := (mem_filter.1 hp).2
    by_cases h1 : p.1 ∈ L
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨h1, mem_univ _⟩, h⟩))
    · by_cases h2 : p.2 ∈ L
      · exact mem_union_right _ (mem_union_right _
          (mem_image.2 ⟨(p.2, p.1), mem_filter.2 ⟨mem_product.2 ⟨h2, mem_univ _⟩, h.symm⟩, rfl⟩))
      · exact mem_union_left _ (mem_product.2 ⟨mem_compl.2 h1, mem_compl.2 h2⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (Lᶜ ×ˢ Lᶜ) (((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2) ∪
    ((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).image Prod.swap)
  have h3 := card_union_le ((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2)
    (((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).image Prod.swap)
  have h4 : (((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).image Prod.swap).card ≤
      ((L ×ˢ (univ : Finset (Fin n))).filter fun p => G.Adj p.1 p.2).card := card_image_le
  rw [← two_mul_reE_eq G] at h1
  rw [Finset.card_product] at h2
  rw [hQ] at h3 h4
  refine (h1.trans (h2.trans (Nat.add_le_add_left (h3.trans (Nat.add_le_add_left h4 _)) _))).trans (le_of_eq ?_)
  rw [two_mul]

/-- If `ℓ` sites have degree less than `d`, then `2 E ≤ (n - ℓ)² + 2 ℓ d`. -/
theorem two_mul_reE_le {d : ℝ} (hd : 0 ≤ d) :
    2 * (reE G : ℝ) ≤ ((n : ℝ) - (lowDegree G d).card) ^ 2 + 2 * (lowDegree G d).card * d := by
  have hdeg : ∀ x ∈ lowDegree G d, ((univ.filter (G.Adj x)).card : ℝ) ≤ d := by
    intro x hx
    unfold lowDegree at hx
    exact (mem_filter.1 hx).2.le
  have h1 := two_mul_reE_le_sum G (lowDegree G d)
  have h2 : ((∑ x ∈ lowDegree G d, (univ.filter (G.Adj x)).card : ℕ) : ℝ) ≤ (lowDegree G d).card * d := by
    rw [Nat.cast_sum]
    calc ∑ x ∈ lowDegree G d, ((univ.filter (G.Adj x)).card : ℝ)
        ≤ ∑ _x ∈ lowDegree G d, d := Finset.sum_le_sum hdeg
      _ = (lowDegree G d).card * d := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (lowDegree G d).card + (lowDegree G d)ᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hc' : ((lowDegree G d).card : ℝ) + ((lowDegree G d)ᶜ.card : ℝ) = n := by exact_mod_cast hc
  have hc'' : ((lowDegree G d)ᶜ.card : ℝ) = n - (lowDegree G d).card := by linarith only [hc']
  have h3 : 2 * (reE G : ℝ) ≤ ((lowDegree G d)ᶜ.card : ℝ) * ((lowDegree G d)ᶜ.card : ℝ) +
      2 * ((∑ x ∈ lowDegree G d, (univ.filter (G.Adj x)).card : ℕ) : ℝ) := by exact_mod_cast h1
  calc 2 * (reE G : ℝ) ≤ ((lowDegree G d)ᶜ.card : ℝ) * ((lowDegree G d)ᶜ.card : ℝ) +
        2 * ((∑ x ∈ lowDegree G d, (univ.filter (G.Adj x)).card : ℕ) : ℝ) := h3
    _ ≤ ((lowDegree G d)ᶜ.card : ℝ) * ((lowDegree G d)ᶜ.card : ℝ) + 2 * ((lowDegree G d).card * d) := by
        linarith only [h2, hd]
    _ = ((n : ℝ) - (lowDegree G d).card) ^ 2 + 2 * (lowDegree G d).card * d := by
        rw [hc'']
        ring

theorem two_mul_reE_le_sq : 2 * (reE G : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : 2 * reE G ≤ n ^ 2 := by
    rw [two_mul_reE_eq G]
    refine (Finset.card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fin, pow_two]
  exact_mod_cast h

theorem sq_mul_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : (y - x) ^ 2 * x ≤ 4 / 27 * y ^ 3 := by
  have h1 : 0 ≤ 4 * y - 3 * x := by linarith only [hx, hxy]
  have h2 : 0 ≤ (y - 3 * x) ^ 2 * (4 * y - 3 * x) / 27 :=
    div_nonneg (mul_nonneg (sq_nonneg _) h1) (by norm_num)
  have h3 : 4 / 27 * y ^ 3 - (y - x) ^ 2 * x = (y - 3 * x) ^ 2 * (4 * y - 3 * x) / 27 := by ring
  rw [← h3] at h2
  exact sub_nonneg.1 h2

private theorem lollipop_adj {n L : ℕ} (i j : Fin n) : (lollipop n L).Adj i j ↔
    i ≠ j ∧ ((i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) ∨ (j.1 + 1 = i.1 ∨ (L ≤ j.1 ∧ L ≤ i.1))) :=
  SimpleGraph.fromRel_adj (fun i j : Fin n => i.1 + 1 = j.1 ∨ (L ≤ i.1 ∧ L ≤ j.1)) i j

theorem lollipop_connected {n L : ℕ} (hn : 1 ≤ n) : (lollipop n L).Connected := by
  have h0 : 0 < n := hn
  have key : ∀ (m : ℕ) (hm : m < n), (lollipop n L).Reachable ⟨0, h0⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (lollipop n L).Adj ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ := by
        refine (lollipop_adj _ _).2 ⟨fun h => ?_, Or.inl (Or.inl rfl)⟩
        have h' : m = m + 1 := congrArg Fin.val h
        omega
      exact (ih (Nat.lt_of_succ_lt hm)).trans hadj.reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, h0⟩, fun x => key x.1 x.2⟩

theorem le_two_mul_reE_lollipop {n L : ℕ} (hL : L ≤ n) :
    ((n : ℝ) - L) * ((n : ℝ) - L - 1) ≤ 2 * (reE (lollipop n L) : ℝ) := by
  have hlt : ∀ i : Fin (n - L), L + i.1 < n := fun i => by
    have := i.2
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin (n - L) → Fin n, ∀ i, (g i).1 = L + i.1 := ⟨fun i => ⟨L + i.1, hlt i⟩, fun _ => rfl⟩
  have hinj : Function.Injective g := by
    intro i j h
    have h1 : (g i).1 = (g j).1 := congrArg Fin.val h
    rw [hg, hg] at h1
    exact Fin.ext (Nat.add_left_cancel h1)
  have hcard : ((univ : Finset (Fin (n - L))).image g).card = n - L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ x ∈ (univ : Finset (Fin (n - L))).image g, L ≤ x.1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [hg]
    exact Nat.le_add_right _ _
  have hsub : ((univ : Finset (Fin (n - L))).image g).offDiag ⊆
      (univ : Finset (Fin n × Fin n)).filter fun p => (lollipop n L).Adj p.1 p.2 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact mem_filter.2 ⟨mem_univ _, (lollipop_adj _ _).2 ⟨h3, Or.inl (Or.inr ⟨hmem _ h1, hmem _ h2⟩)⟩⟩
  have h := card_le_card hsub
  rw [← two_mul_reE_eq (lollipop n L), Finset.offDiag_card, hcard] at h
  have h' : (n - L) * (n - L) ≤ 2 * reE (lollipop n L) + (n - L) := tsub_le_iff_right.1 h
  have hr : ((n - L : ℕ) : ℝ) * ((n - L : ℕ) : ℝ) ≤ 2 * (reE (lollipop n L) : ℝ) + ((n - L : ℕ) : ℝ) := by
    exact_mod_cast h'
  rw [Nat.cast_sub hL] at hr
  calc ((n : ℝ) - L) * ((n : ℝ) - L - 1) = ((n : ℝ) - L) * ((n : ℝ) - L) - ((n : ℝ) - L) := by ring
    _ ≤ 2 * (reE (lollipop n L) : ℝ) := by linarith only [hr]

end StrongDesign.SlowestGraph

end
