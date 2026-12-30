import Misc.Designs.Sharpenings.GridWeakThird.Words

/-!
# Clusters of bad cells are rare

* `cluster_sum_le`: for independent random sets `B`, the exponential moment of the number of points with at least `h`
  elements of `B` nearby.
* `le_card_of_wild`: a site that is not tame for `2 h` rings has at least `h` bad centres nearby.
* `sum_wild_le`: the two together.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

theorem cellWeight_nonneg {ι : Type*} [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Z B : Finset ι) :
    0 ≤ cellWeight p Z B := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

/-- All elements of `S` are bad with probability at most `p ^ |S|`. -/
private theorem sum_superset_le {ι : Type*} [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Z S : Finset ι) :
    ∑ B ∈ Z.powerset with S ⊆ B, cellWeight p Z B ≤ p ^ S.card := by
  by_cases hS : S ⊆ Z
  · have h1 : ∏ i ∈ Z, (p + if i ∈ S then (0 : ℝ) else 1 - p) = p ^ S.card := by
      calc ∏ i ∈ Z, (p + if i ∈ S then (0 : ℝ) else 1 - p)
          = ∏ i ∈ S, (p + if i ∈ S then (0 : ℝ) else 1 - p) := by
            refine (Finset.prod_subset hS fun i _ hi => ?_).symm
            change p + (if i ∈ S then (0 : ℝ) else 1 - p) = 1
            rw [ite_eq_right hi]
            ring
        _ = ∏ _i ∈ S, p := Finset.prod_congr rfl fun i hi => by
            rw [ite_eq_left hi, add_zero]
        _ = p ^ S.card := Finset.prod_const p
    have h2 : ∀ B ∈ Z.powerset.filter (fun B => S ⊆ B), cellWeight p Z B =
        (∏ _i ∈ B, p) * ∏ i ∈ Z \ B, (if i ∈ S then (0 : ℝ) else 1 - p) := fun B hB => by
      have h3 : ∏ i ∈ Z \ B, (if i ∈ S then (0 : ℝ) else 1 - p) = (1 - p) ^ (Z \ B).card := by
        calc ∏ i ∈ Z \ B, (if i ∈ S then (0 : ℝ) else 1 - p)
            = ∏ _i ∈ Z \ B, (1 - p) := Finset.prod_congr rfl fun i hi =>
              ite_eq_right fun h => (Finset.mem_sdiff.1 hi).2 ((Finset.mem_filter.1 hB).2 h)
          _ = (1 - p) ^ (Z \ B).card := Finset.prod_const (1 - p)
      rw [h3, Finset.prod_const]
      rfl
    have h0 : ∀ i, 0 ≤ if i ∈ S then (0 : ℝ) else 1 - p := fun i => by
      split_ifs
      exacts [le_rfl, sub_nonneg.2 hp1]
    calc ∑ B ∈ Z.powerset with S ⊆ B, cellWeight p Z B
        = ∑ B ∈ Z.powerset with S ⊆ B, (∏ _i ∈ B, p) * ∏ i ∈ Z \ B, (if i ∈ S then (0 : ℝ) else 1 - p) :=
          Finset.sum_congr rfl h2
      _ ≤ ∑ B ∈ Z.powerset, (∏ _i ∈ B, p) * ∏ i ∈ Z \ B, (if i ∈ S then (0 : ℝ) else 1 - p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun B _ _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => hp0) (Finset.prod_nonneg fun i _ => h0 i)
      _ = ∏ i ∈ Z, (p + if i ∈ S then (0 : ℝ) else 1 - p) :=
          (Finset.prod_add (fun _ => p) (fun i => if i ∈ S then (0 : ℝ) else 1 - p) Z).symm
      _ = p ^ S.card := h1
  · have h1 : ∑ B ∈ Z.powerset with S ⊆ B, cellWeight p Z B = 0 := Finset.sum_eq_zero fun B hB =>
      absurd ((Finset.mem_filter.1 hB).2.trans (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1)) hS
    rw [h1]
    exact pow_nonneg hp0 _

/-- If the sets `nr x`, `x ∈ T`, are disjoint, then the events that `h` elements of `nr x` are bad are independent. Here
the elements of a further disjoint set `S` are bad as well. -/
private theorem sum_family_le {ι X : Type*} [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Z : Finset ι)
    (nr : X → Finset ι) {M h : ℕ} (hM : ∀ x, (nr x).card ≤ M) (T : Finset X) :
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (nr x) (nr y)) → ∀ S : Finset ι, (∀ x ∈ T, Disjoint S (nr x)) →
      ∑ B ∈ Z.powerset with S ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card, cellWeight p Z B ≤
        p ^ S.card * ((M * p) ^ h) ^ T.card := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro _ S _
    rw [Finset.card_empty, pow_zero, mul_one]
    refine le_trans ?_ (sum_superset_le hp0 hp1 Z S)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ => cellWeight_nonneg hp0 hp1 Z B
    intro B hB
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2.1⟩
  | insert a T ha ih =>
    intro hT S hS
    have hTT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (nr x) (nr y) := fun x hx y hy =>
      hT x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hI0 : ∀ (B S' : Finset ι),
        0 ≤ if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0 := fun B S' => by
      split_ifs
      exacts [cellWeight_nonneg hp0 hp1 Z B, le_rfl]
    -- choose `h` bad elements of `nr a`
    have h1 : ∑ B ∈ Z.powerset with S ⊆ B ∧ ∀ x ∈ insert a T, h ≤ (B ∩ nr x).card, cellWeight p Z B ≤
        ∑ B ∈ Z.powerset, ∑ S' ∈ (nr a).powersetCard h,
          if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun B _ => ?_
      by_cases hB : S ⊆ B ∧ ∀ x ∈ insert a T, h ≤ (B ∩ nr x).card
      · rw [ite_eq_left hB]
        obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq (hB.2 a (Finset.mem_insert_self a T))
        have hmem : S' ∈ (nr a).powersetCard h :=
          Finset.mem_powersetCard.2 ⟨hS'.trans Finset.inter_subset_right, hc⟩
        have hcond : S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card :=
          ⟨Finset.union_subset hB.1 (hS'.trans Finset.inter_subset_left),
            fun x hx => hB.2 x (Finset.mem_insert_of_mem hx)⟩
        calc cellWeight p Z B
            = if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0 := (ite_eq_left hcond).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun S' => if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0)
              (fun S' _ => hI0 B S') hmem
      · rw [ite_eq_right hB]
        exact Finset.sum_nonneg fun S' _ => hI0 B S'
    have h2 : ∀ S' ∈ (nr a).powersetCard h,
        ∑ B ∈ Z.powerset, (if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0) ≤
          p ^ (S.card + h) * ((M * p) ^ h) ^ T.card := fun S' hS' => by
      obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 hS'
      have h5 : Disjoint S S' := (hS a (Finset.mem_insert_self a T)).mono_right h3
      have h6 := ih hTT (S ∪ S') fun x hx => by
        have hax : a ≠ x := fun he => ha (by rw [he]; exact hx)
        exact Finset.disjoint_union_left.2 ⟨hS x (Finset.mem_insert_of_mem hx),
          (hT a (Finset.mem_insert_self a T) x (Finset.mem_insert_of_mem hx) hax).mono_left h3⟩
      rw [Finset.card_union_of_disjoint h5, h4] at h6
      rw [← Finset.sum_filter]
      exact h6
    have h3 : (((nr a).card.choose h : ℕ) : ℝ) ≤ (M : ℝ) ^ h := by
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hM a) h)
    have hMp : 0 ≤ ((M : ℝ) * p) ^ h := pow_nonneg (mul_nonneg (Nat.cast_nonneg M) hp0) h
    calc _ ≤ _ := h1
      _ = ∑ S' ∈ (nr a).powersetCard h, ∑ B ∈ Z.powerset,
          (if S ∪ S' ⊆ B ∧ ∀ x ∈ T, h ≤ (B ∩ nr x).card then cellWeight p Z B else 0) := Finset.sum_comm
      _ ≤ ∑ _S' ∈ (nr a).powersetCard h, p ^ (S.card + h) * ((M * p) ^ h) ^ T.card := Finset.sum_le_sum h2
      _ = ((nr a).card.choose h : ℕ) * (p ^ (S.card + h) * ((M * p) ^ h) ^ T.card) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ h * (p ^ (S.card + h) * ((M * p) ^ h) ^ T.card) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hMp _))
      _ = p ^ S.card * ((M * p) ^ h) ^ (insert a T).card := by
          rw [Finset.card_insert_of_notMem ha, pow_succ, pow_add, mul_pow]
          ring

/-- The probability that at least `h` elements of `A` are bad. -/
theorem sum_cellWeight_le {ι : Type*} [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Z : Finset ι)
    {A : Finset ι} {M h : ℕ} (hA : A.card ≤ M) :
    ∑ B ∈ Z.powerset with h ≤ (B ∩ A).card, cellWeight p Z B ≤ (M * p) ^ h := by
  have h1 := sum_family_le hp0 hp1 Z (fun _ : Unit => A) (h := h) (fun _ => hA) {()}
    (fun x _ y _ hxy => absurd (Subsingleton.elim x y) hxy) ∅ fun _ _ => Finset.disjoint_empty_left _
  rw [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one] at h1
  refine le_trans ?_ h1
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ => cellWeight_nonneg hp0 hp1 Z B
  intro B hB
  exact (@Finset.mem_filter _ _ (_) _ _).2
    ⟨(Finset.mem_filter.1 hB).1, Finset.empty_subset _, fun _ _ => (Finset.mem_filter.1 hB).2⟩

/-- A maximal part `T` of `V` whose sets `nr x` are disjoint. -/
private theorem exists_family {ι X : Type*} [DecidableEq ι] (nr : X → Finset ι) (V : Finset X)
    (hV : ∀ x ∈ V, (nr x).Nonempty) :
    ∃ T : Finset X, T ⊆ V ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (nr x) (nr y)) ∧
      ∀ x ∈ V, ∃ y ∈ T, ¬ Disjoint (nr x) (nr y) := by
  classical
  induction V using Finset.induction with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a V _ ih =>
    obtain ⟨T, hTV, hT, hm⟩ := ih fun x hx => hV x (Finset.mem_insert_of_mem hx)
    by_cases h : ∃ y ∈ T, ¬ Disjoint (nr a) (nr y)
    · refine ⟨T, hTV.trans (Finset.subset_insert a V), hT, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with hx | hx
      · rw [hx]
        exact h
      · exact hm x hx
    · have h' : ∀ y ∈ T, Disjoint (nr a) (nr y) := fun y hy => by
        by_contra hd
        exact h ⟨y, hy, hd⟩
      refine ⟨insert a T, Finset.insert_subset_insert a hTV, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hx with hx | hx
        · rcases Finset.mem_insert.1 hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]
            exact h' y hy
        · rcases Finset.mem_insert.1 hy with hy | hy
          · rw [hy]
            exact (h' x hx).symm
          · exact hT x hx y hy hxy
      · rcases Finset.mem_insert.1 hx with hx | hx
        · obtain ⟨z, hz⟩ := hV a (Finset.mem_insert_self a V)
          refine ⟨a, Finset.mem_insert_self a T, fun hd => ?_⟩
          rw [hx] at hd
          exact Finset.disjoint_left.1 hd hz hz
        · obtain ⟨y, hy, hd⟩ := hm x hx
          exact ⟨y, Finset.mem_insert_of_mem hy, hd⟩

/-- Every point of `V` shares an element with a point of `T`. -/
private theorem card_le_of_family {ι X : Type*} [DecidableEq ι] [Fintype X] {nr : X → Finset ι} {M : ℕ}
    (hM : ∀ x, (nr x).card ≤ M) (hM' : ∀ z, (univ.filter fun x => z ∈ nr x).card ≤ M) {V T : Finset X}
    (hm : ∀ x ∈ V, ∃ y ∈ T, ¬ Disjoint (nr x) (nr y)) : V.card ≤ T.card * (M * M) := by
  classical
  have hsub : V ⊆ T.biUnion fun y => (nr y).biUnion fun z => univ.filter fun x => z ∈ nr x := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := hm x hx
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.1 hd
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_biUnion.2 ⟨z, hz', Finset.mem_filter.2 ⟨Finset.mem_univ x, hz⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_)
  exact (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hM' z).trans (Nat.mul_le_mul_right M (hM y))

/-- **The exponential moment.** `nr x` is the set of the elements near `x`; it has at most `M` elements, and every element is
near at most `M` points. Choose a maximal family of points with many bad elements nearby whose sets `nr x` are disjoint.
Every other such point shares an element with one of them, and disjoint sets are independent. -/
theorem cluster_sum_le {ι X : Type*} [DecidableEq ι] [Fintype X] {p y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Z : Finset ι) (nr : X → Finset ι) {M h : ℕ} (hh : 1 ≤ h) (hM : ∀ x, (nr x).card ≤ M)
    (hM' : ∀ z, (univ.filter fun x => z ∈ nr x).card ≤ M) (hy0 : 0 ≤ y) (hy : y * ((M : ℝ) * M) ≤ 1) :
    ∑ B ∈ Z.powerset, cellWeight p Z B * Real.exp (y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card) ≤
      Real.exp (3 * Fintype.card X * (M * p) ^ h) := by
  classical
  obtain ⟨Fam, hFam⟩ : ∃ F : Finset (Finset X), ∀ T, T ∈ F ↔
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (nr x) (nr y) :=
    ⟨(univ : Finset X).powerset.filter fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (nr x) (nr y), fun T => by
      rw [Finset.mem_filter]
      exact ⟨fun hT => hT.2, fun hT => ⟨Finset.mem_powerset.2 (Finset.subset_univ T), hT⟩⟩⟩
  have hMp : 0 ≤ ((M : ℝ) * p) ^ h := pow_nonneg (mul_nonneg (Nat.cast_nonneg M) hp0) h
  have hMp3 : 0 ≤ 3 * ((M : ℝ) * p) ^ h := mul_nonneg (by norm_num) hMp
  have hI0 : ∀ (B : Finset ι) (T : Finset X),
      0 ≤ if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0 := fun B T => by
    split_ifs
    exacts [pow_nonneg (by norm_num) _, le_rfl]
  -- one set `B`: sum over the families
  have h1 : ∀ B : Finset ι, Real.exp (y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card) ≤
      ∑ T ∈ Fam, if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0 := fun B => by
    obtain ⟨T, hTV, hT, hm⟩ := exists_family nr (univ.filter fun x => h ≤ (B ∩ nr x).card) fun x hx => by
      have h2 : 0 < (B ∩ nr x).card := lt_of_lt_of_le hh (Finset.mem_filter.1 hx).2
      exact (Finset.card_pos.1 h2).mono Finset.inter_subset_right
    have hcard := card_le_of_family hM hM' hm
    have hcard' : ((univ.filter fun x => h ≤ (B ∩ nr x).card).card : ℝ) ≤ T.card * ((M : ℝ) * M) := by
      exact_mod_cast hcard
    have h2 : y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card ≤ T.card := by
      calc y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card ≤ y * (T.card * ((M : ℝ) * M)) :=
            mul_le_mul_of_nonneg_left hcard' hy0
        _ = T.card * (y * ((M : ℝ) * M)) := by ring
        _ ≤ T.card * 1 := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
        _ = T.card := mul_one _
    have h3 : Real.exp (T.card : ℝ) = Real.exp 1 ^ T.card := by
      rw [← Real.exp_nat_mul, mul_one]
    have h4 : ∀ x ∈ T, h ≤ (B ∩ nr x).card := fun x hx => (Finset.mem_filter.1 (hTV hx)).2
    have h5 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    calc Real.exp (y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card)
        ≤ Real.exp (T.card : ℝ) := Real.exp_le_exp.2 h2
      _ = Real.exp 1 ^ T.card := h3
      _ ≤ (3 : ℝ) ^ T.card := pow_le_pow_left₀ (Real.exp_pos 1).le h5 _
      _ = if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0 := (ite_eq_left h4).symm
      _ ≤ _ := Finset.single_le_sum
          (f := fun T : Finset X => if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0)
          (fun T _ => hI0 B T) ((hFam T).2 hT)
  -- one family: the mean over `B`
  have h2 : ∀ T ∈ Fam, ∑ B ∈ Z.powerset, cellWeight p Z B *
      (if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0) ≤ (3 * ((M : ℝ) * p) ^ h) ^ T.card :=
    fun T hT => by
    have h3 := sum_family_le hp0 hp1 Z nr (h := h) hM T ((hFam T).1 hT) ∅ fun _ _ => Finset.disjoint_empty_left _
    rw [Finset.card_empty, pow_zero, one_mul] at h3
    have h4 : ∑ B ∈ Z.powerset with ∀ x ∈ T, h ≤ (B ∩ nr x).card, cellWeight p Z B ≤
        (((M : ℝ) * p) ^ h) ^ T.card := by
      refine le_trans ?_ h3
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ => cellWeight_nonneg hp0 hp1 Z B
      intro B hB
      have hB' := (@Finset.mem_filter _ _ (_) _ _).1 hB
      exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨hB'.1, Finset.empty_subset _, hB'.2⟩
    have h5 : ∑ B ∈ Z.powerset, cellWeight p Z B *
        (if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0) =
          3 ^ T.card * ∑ B ∈ Z.powerset with ∀ x ∈ T, h ≤ (B ∩ nr x).card, cellWeight p Z B := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : ∀ x ∈ T, h ≤ (B ∩ nr x).card
      · rw [ite_eq_left hB, ite_eq_left hB, mul_comm]
      · rw [ite_eq_right hB, ite_eq_right hB, mul_zero, mul_zero]
    rw [h5, mul_pow]
    exact mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num) _)
  have h3 : ∑ T ∈ (univ : Finset X).powerset, (3 * ((M : ℝ) * p) ^ h) ^ T.card =
      (3 * ((M : ℝ) * p) ^ h + 1) ^ Fintype.card X := by
    have h4 := Finset.sum_pow_mul_eq_add_pow (3 * ((M : ℝ) * p) ^ h) 1 (univ : Finset X)
    simp only [one_pow, mul_one, Finset.card_univ] at h4
    exact h4
  calc ∑ B ∈ Z.powerset, cellWeight p Z B * Real.exp (y * (univ.filter fun x => h ≤ (B ∩ nr x).card).card)
      ≤ ∑ B ∈ Z.powerset, ∑ T ∈ Fam, cellWeight p Z B *
          (if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0) := Finset.sum_le_sum fun B _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h1 B) (cellWeight_nonneg hp0 hp1 Z B)
    _ = ∑ T ∈ Fam, ∑ B ∈ Z.powerset, cellWeight p Z B *
          (if ∀ x ∈ T, h ≤ (B ∩ nr x).card then (3 : ℝ) ^ T.card else 0) := Finset.sum_comm
    _ ≤ ∑ T ∈ Fam, (3 * ((M : ℝ) * p) ^ h) ^ T.card := Finset.sum_le_sum h2
    _ ≤ ∑ T ∈ (univ : Finset X).powerset, (3 * ((M : ℝ) * p) ^ h) ^ T.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun T _ => Finset.mem_powerset.2 (Finset.subset_univ T))
          fun T _ _ => pow_nonneg hMp3 _
    _ = (3 * ((M : ℝ) * p) ^ h + 1) ^ Fintype.card X := h3
    _ ≤ Real.exp (3 * ((M : ℝ) * p) ^ h) ^ Fintype.card X :=
        pow_le_pow_left₀ (by linarith only [hMp3]) (Real.add_one_le_exp _) _
    _ = Real.exp (3 * Fintype.card X * (M * p) ^ h) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

variable {L D : ℕ}

private theorem box_symm {x z : Fin (L ^ D)} {a : ℕ} (h : x ∈ box z a) : z ∈ box x a :=
  GridWeak.mem_box.2 fun i => (GridWeak.mem_box.1 h i).symm

private theorem box_trans {x y z : Fin (L ^ D)} {a b c : ℕ} (hy : y ∈ box x a) (hz : z ∈ box y b) (h : a + b ≤ c) :
    z ∈ box x c := by
  refine GridWeak.mem_box.2 fun i => ?_
  have h1 := GridWeak.mem_box.1 hy i
  have h2 := GridWeak.mem_box.1 hz i
  omega

/-- The box of one centre meets at most two of the rings around `x`. -/
theorem le_card_of_wild {ℓ w h : ℕ} (hw : 2 * ℓ + 1 ≤ w) {B : Finset (Fin (L ^ D))} {x : Fin (L ^ D)}
    (hx : x ∈ wild (thick B ℓ) (2 * h) w) : h ≤ (B ∩ box x (2 * h * w + ℓ)).card := by
  classical
  rw [wild, Finset.mem_filter] at hx
  have ht : ¬ Tame (thick B ℓ) (2 * h) w x := hx.2
  -- each second ring contains a site near a centre
  have key : ∀ j : ℕ, ∃ z : Fin (L ^ D), j < h → z ∈ B ∧ ∃ u ∈ ann x w (2 * j), u ∈ box z ℓ := fun j => by
    by_cases hj : j < h
    · have h1 : ¬ Disjoint (ann x w (2 * j)) (thick B ℓ) := fun hd => ht ⟨2 * j, by omega, hd⟩
      obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.1 h1
      obtain ⟨z, hz, huz⟩ := mem_thick.1 hu'
      exact ⟨z, fun _ => ⟨hz, u, hu, huz⟩⟩
    · exact ⟨x, fun h' => absurd h' hj⟩
  choose f hf using key
  -- different rings have different centres
  have hne : ∀ j j' : ℕ, j < j' → j' < h → f j ≠ f j' := fun j j' hjj hj' he => by
    obtain ⟨-, u, hu, huz⟩ := hf j (hjj.trans hj')
    obtain ⟨-, u', hu', huz'⟩ := hf j' hj'
    have h1 : u ∈ box x ((2 * j + 1) * w) := (Finset.mem_sdiff.1 hu).1
    have h2 : u' ∉ box x (2 * j' * w) := (Finset.mem_sdiff.1 hu').2
    have h3 : (2 * j + 1) * w + 2 * ℓ ≤ 2 * j' * w := by
      calc (2 * j + 1) * w + 2 * ℓ ≤ (2 * j + 1) * w + w := Nat.add_le_add_left (by omega) _
        _ = (2 * j + 2) * w := by ring
        _ ≤ 2 * j' * w := Nat.mul_le_mul_right w (by omega)
    rw [← he] at huz'
    have h4 : u' ∈ box u (2 * ℓ) := box_trans (box_symm huz) huz' (by omega)
    exact h2 (box_trans h1 h4 h3)
  have hmem : ∀ j < h, f j ∈ B ∩ box x (2 * h * w + ℓ) := fun j hj => by
    obtain ⟨hB, u, hu, huz⟩ := hf j hj
    have h1 : u ∈ box x ((2 * j + 1) * w) := (Finset.mem_sdiff.1 hu).1
    have h2 : (2 * j + 1) * w ≤ 2 * h * w := Nat.mul_le_mul_right w (by omega)
    exact Finset.mem_inter.2 ⟨hB, box_trans h1 (box_symm huz) (Nat.add_le_add_right h2 ℓ)⟩
  have hcard : (Finset.range h).card ≤ (B ∩ box x (2 * h * w + ℓ)).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) fun j hj j' hj' he => ?_
    · exact Finset.mem_coe.2 (hmem j (Finset.mem_range.1 (Finset.mem_coe.1 hj)))
    · have h1 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have h2 := Finset.mem_range.1 (Finset.mem_coe.1 hj')
      rcases lt_trichotomy j j' with h3 | h3 | h3
      · exact absurd he (hne j j' h3 h2)
      · exact h3
      · exact absurd he.symm (hne j' j h3 h1)
  rwa [Finset.card_range] at hcard

/-- **The sites that are not tame.** -/
theorem sum_wild_le {p y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy0 : 0 ≤ y) (Z : Finset (Fin (L ^ D))) {ℓ w h : ℕ}
    (hh : 1 ≤ h) (hw : 2 * ℓ + 1 ≤ w)
    (hy : y * (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) * ((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ)) ≤ 1) :
    ∑ B ∈ Z.powerset, cellWeight p Z B * Real.exp (y * (wild (thick B ℓ) (2 * h) w).card) ≤
      Real.exp (3 * (L : ℝ) ^ D * (((2 * (2 * h * w + ℓ) + 1) ^ D : ℕ) * p) ^ h) := by
  have h1 := cluster_sum_le hp0 hp1 Z (fun x : Fin (L ^ D) => box x (2 * h * w + ℓ))
    (M := (2 * (2 * h * w + ℓ) + 1) ^ D) hh (fun x => GridWeak.card_box_le x _)
    (fun z => by
      refine (card_le_card (t := box z (2 * h * w + ℓ)) fun x hx => ?_).trans (GridWeak.card_box_le z _)
      exact GridWeak.mem_box.2 fun i => (GridWeak.mem_box.1 (mem_filter.1 hx).2 i).symm) hy0 hy
  rw [Fintype.card_fin, Nat.cast_pow L D] at h1
  refine (sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (cellWeight_nonneg hp0 hp1 Z B)).trans h1
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun x hx => ?_)) hy0
  exact mem_filter.2 ⟨mem_univ x, le_card_of_wild hw hx⟩

end StrongKDesign.GridK

end
