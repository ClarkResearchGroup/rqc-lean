import Designs.Graphs.FamilyWeights
import Designs.Strong.Additive.SecondMoments.Sweeps.Chosen.Block

/-!
# Consensus of the biased voter model in rounds of family updates

The sites carry a rooted tree with at most `Δ` children per site. The family of a site is the site with its children
(`Designs/Graphs/FamilyWeights.lean`). One update of a family fills it with active sites, except with probability
`q^{-2r} + δ` if it starts with `r ≥ 1` active sites, and does nothing if the family has no active site or no inactive
site. One round updates the families of the sites of even depth, which are pairwise disjoint, and then those of the
sites of odd depth.

Let `ina o D` be the weight of the inactive sites seen from the centre `o`, and `X` the weight of the inactive sites in
the families that have active and inactive sites, summed over the families.

* The update of one family lowers `ina o` in expectation by at least `1/8` of the inactive weight of this family, if the
  family has active and inactive sites (`fam_loss`, `block_drop`).
* One round lowers `ina o` in expectation by at least `X/16` (`round_drop`). An inactive site of a family of odd depth
  whose family of even depth has no active site is still inactive when the second half of the round starts, and an
  active site is still active with probability at least `1/2` (`group_keep`).
* For the centre with the smallest relative inactive weight, `ina o ≤ 2 X` (`ina_le`).

So one round multiplies the smallest relative inactive weight `Phi` by at most `31/32` in expectation.

## Main result

* `families_tail`: from one site, `t` rounds fail to reach consensus with probability at most
  `3 (2Δ)^{2h} (31/32)^t`, `h` a bound on the depth of the tree.
-/

open Finset
open Rqc (RootedTree)

noncomputable section

namespace StrongKDesign.Families

open StrongDesign StrongDesign.Coins StrongKDesign.Chosen

variable {n q : ℕ}

/-! ## The inactive weight -/

/-- The weight of the inactive sites. -/
def ina (w : Fin n → ℝ) (D : Finset (Fin n)) : ℝ := ∑ x ∈ Dᶜ, w x

/-- The weight of the inactive sites of `B` if `B` has active and inactive sites, and `0` otherwise. -/
def mix (w : Fin n → ℝ) (B D : Finset (Fin n)) : ℝ := if Disjoint D B ∨ B ⊆ D then 0 else ∑ x ∈ B \ D, w x

variable {w : Fin n → ℝ}

theorem ina_nonneg (hw : ∀ x, 0 ≤ w x) (D : Finset (Fin n)) : 0 ≤ ina w D := sum_nonneg fun x _ => hw x

theorem mix_nonneg (hw : ∀ x, 0 ≤ w x) (B D : Finset (Fin n)) : 0 ≤ mix w B D := by
  unfold mix
  split_ifs
  exacts [le_rfl, sum_nonneg fun x _ => hw x]

theorem settled_congr {B D E : Finset (Fin n)} (h : ∀ x ∈ B, (x ∈ E ↔ x ∈ D)) :
    (Disjoint E B ∨ B ⊆ E) ↔ (Disjoint D B ∨ B ⊆ D) := by
  refine or_congr ⟨fun H => ?_, fun H => ?_⟩
    ⟨fun H x hx => (h x hx).1 (H hx), fun H x hx => (h x hx).2 (H hx)⟩
  · exact disjoint_left.2 fun x hx hB => disjoint_left.1 H ((h x hB).2 hx) hB
  · exact disjoint_left.2 fun x hx hB => disjoint_left.1 H ((h x hB).1 hx) hB

theorem mix_congr {B D E : Finset (Fin n)} (h : ∀ x ∈ B, (x ∈ E ↔ x ∈ D)) : mix w B E = mix w B D := by
  have h1 : B \ E = B \ D := by
    ext x
    rw [mem_sdiff, mem_sdiff]
    exact and_congr_right fun hx => not_congr (h x hx)
  unfold mix
  by_cases hs : Disjoint D B ∨ B ⊆ D
  · rw [ite_eq_left hs, ite_eq_left ((settled_congr h).2 hs)]
  · rw [ite_eq_right hs, ite_eq_right (mt (settled_congr h).1 hs), h1]

theorem ina_split (w : Fin n → ℝ) (B E : Finset (Fin n)) :
    ina w E = ∑ x ∈ B \ E, w x + ∑ x ∈ Bᶜ \ E, w x := by
  have h : Eᶜ = (B \ E) ∪ (Bᶜ \ E) := by
    ext x
    simp only [mem_compl, mem_union, mem_sdiff]
    tauto
  have hd : Disjoint (B \ E) (Bᶜ \ E) :=
    disjoint_left.2 fun x h1 h2 => mem_compl.1 (mem_sdiff.1 h2).1 (mem_sdiff.1 h1).1
  unfold ina
  rw [h, sum_union hd]

/-! ## One block -/

/-- One block lowers the inactive weight in expectation by at least `1/8` of the inactive weight in the block. -/
theorem block_drop {B : Finset (Fin n)} {W : List (Edge n)} (hW : InB B W) (hw : ∀ x, 0 ≤ w x) (D : Finset (Fin n))
    (hloss : ¬ (Disjoint D B ∨ B ⊆ D) →
      (1 - ex q W D (fun D' => if B ⊆ D' then 1 else 0)) * ∑ x ∈ B, w x ≤ 7 / 8 * ∑ x ∈ B \ D, w x) :
    ex q W D (ina w) ≤ ina w D + -(1 / 8) * mix w B D := by
  by_cases hs : Disjoint D B ∨ B ⊆ D
  · rw [ex_of_settled hW hs, mix, ite_eq_left hs]
    linarith
  have key := ex_le_of_outside (q := q) hW D (F := ina w)
    (G := fun D' => (∑ x ∈ Bᶜ \ D, w x + ∑ x ∈ B, w x) + (-∑ x ∈ B, w x) * (if B ⊆ D' then 1 else 0))
    fun D' hD' => by
      have h1 : Bᶜ \ D' = Bᶜ \ D := by
        ext x
        rw [mem_sdiff, mem_sdiff]
        exact and_congr_right fun hx => not_congr (hD' x (mem_compl.1 hx))
      show ina w D' ≤ (∑ x ∈ Bᶜ \ D, w x + ∑ x ∈ B, w x) + (-∑ x ∈ B, w x) * (if B ⊆ D' then 1 else 0)
      rw [ina_split w B D', h1]
      by_cases h : B ⊆ D'
      · rw [ite_eq_left h, sdiff_eq_empty_iff_subset.2 h, sum_empty]
        linarith
      · rw [ite_eq_right h]
        have h2 : ∑ x ∈ B \ D', w x ≤ ∑ x ∈ B, w x :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => hw x
        linarith
  rw [ex_add, ex_const, ex_smul] at key
  rw [ina_split w B D, mix, ite_eq_right hs]
  have h := hloss hs
  linarith

theorem quarter (hq : 2 ≤ q) : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem mg_le (hq : 2 ≤ q) (B D : Finset (Fin n)) : mg q B D ≤ (1 / 4) ^ (D ∩ B).card := by
  unfold mg
  exact pow_le_pow_left₀ (by positivity) (quarter hq) _

theorem pow_mul_le {i k : ℕ} (hk : 1 ≤ k) : (1 / 4 : ℝ) ^ (i + 1) * ((i : ℝ) + k) ≤ k / 4 := by
  have a0 : i + 1 ≤ 4 ^ i := Nat.lt_pow_self (by norm_num)
  have a1 : (i : ℝ) + 1 ≤ 4 ^ i := by exact_mod_cast a0
  have a2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have a3 : (1 / 4 : ℝ) ^ i * 4 ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  have a4 : (i : ℝ) + k ≤ k * 4 ^ i := by
    have h1 := mul_le_mul_of_nonneg_left a1 (zero_le_one.trans a2)
    have h2 := mul_nonneg (sub_nonneg.2 a2) (Nat.cast_nonneg (α := ℝ) i)
    linarith
  calc (1 / 4 : ℝ) ^ (i + 1) * ((i : ℝ) + k) ≤ (1 / 4 : ℝ) ^ (i + 1) * (k * 4 ^ i) :=
        mul_le_mul_of_nonneg_left a4 (by positivity)
    _ = (1 / 4 : ℝ) ^ i * 4 ^ i * (k / 4) := by
        rw [pow_succ]
        ring
    _ = k / 4 := by rw [a3, one_mul]

section Tree

variable {r : Fin n} {par : Fin n → Fin n} {dep : Fin n → ℕ}

/-- If a family has active and inactive sites, the chance that its update fails times the weight of the family is at
most `7/8` of the weight of its inactive sites. -/
theorem fam_loss (ht : RootedTree r par dep) (hq : 2 ≤ q) {Δ : ℕ} (hdeg : ∀ u, (daryChildren r par u).card ≤ Δ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 24 * Δ * δ ≤ 1) (o u : Fin n) {D : Finset (Fin n)}
    (hs : ¬ (Disjoint D (fam r par u) ∨ fam r par u ⊆ D)) :
    (mg q (fam r par u) D + δ) * ∑ x ∈ fam r par u, famWt r par o x ≤
      7 / 8 * ∑ x ∈ fam r par u \ D, famWt r par o x := by
  rw [not_or] at hs
  obtain ⟨x, hxD, hxB⟩ := not_disjoint_iff.1 hs.1
  obtain ⟨z, hzB, hzD⟩ := not_subset.1 hs.2
  have hw := famWt_nonneg (r := r) (par := par) o
  have hT0 : 0 ≤ ∑ x ∈ fam r par u, famWt r par o x := sum_nonneg fun x _ => hw x
  have hT : ∑ x ∈ fam r par u, famWt r par o x ≤ 3 / 2 * famWt r par o (entry r par u o) := by
    have h2 := sum_fam_le ht o u
    have h3 := add_sum_erase (fam r par u) (famWt r par o) (entry_mem u o)
    linarith
  -- numbers of active and inactive members
  have hj : 1 ≤ (D ∩ fam r par u).card := card_pos.2 ⟨x, mem_inter.2 ⟨hxD, hxB⟩⟩
  have hk : 1 ≤ (fam r par u \ D).card := card_pos.2 ⟨z, mem_sdiff.2 ⟨hzB, hzD⟩⟩
  have hjk := card_sdiff_add_card_inter (fam r par u) D
  rw [inter_comm, card_fam ht] at hjk
  have hc : 1 ≤ (daryChildren r par u).card := by omega
  have hc' : (1 : ℝ) ≤ (daryChildren r par u).card := by exact_mod_cast hc
  have hcΔ : ((daryChildren r par u).card : ℝ) ≤ Δ := by exact_mod_cast hdeg u
  have hcδ := mul_le_mul_of_nonneg_right hcΔ hδ0
  have hm := mg_le hq (fam r par u) D
  by_cases he : entry r par u o ∈ D
  · -- the entry is active: all inactive members have the same weight `v`
    obtain ⟨i, hi⟩ : ∃ i, (D ∩ fam r par u).card = i + 1 := ⟨(D ∩ fam r par u).card - 1, by omega⟩
    set k := (fam r par u \ D).card with hkdef
    set c := (daryChildren r par u).card with hcdef
    set v := 1 / (2 * (c : ℝ)) * famWt r par o (entry r par u o) with hv
    have hv0 : 0 ≤ v := mul_nonneg (by positivity) (hw _)
    have hve : famWt r par o (entry r par u o) = 2 * c * v := by
      have hc0 : 2 * (c : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (zero_lt_one.trans_le hc').ne'
      rw [hv, ← mul_assoc, mul_one_div_cancel hc0, one_mul]
    have h1 : ∀ x ∈ fam r par u \ D, famWt r par o x = v := fun x hx =>
      famWt_of_ne ht o (mem_sdiff.1 hx).1 fun h => (mem_sdiff.1 hx).2 (by rw [h]; exact he)
    have hJ : ∑ x ∈ fam r par u \ D, famWt r par o x = k * v := by
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    have hcik : (c : ℝ) = (i : ℝ) + k := by
      have : c = i + k := by omega
      rw [this, Nat.cast_add]
    have h2 := pow_mul_le (i := i) hk
    rw [← hcik] at h2
    rw [hi] at hm
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : ((1 / 4 : ℝ) ^ (i + 1) + δ) * c ≤ 7 / 24 * k := by
      rw [add_mul]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg zero_le_three hv0)
    rw [hve] at hT
    rw [hJ]
    calc (mg q (fam r par u) D + δ) * ∑ x ∈ fam r par u, famWt r par o x
        ≤ ((1 / 4 : ℝ) ^ (i + 1) + δ) * ∑ x ∈ fam r par u, famWt r par o x :=
          mul_le_mul_of_nonneg_right (by linarith) hT0
      _ ≤ ((1 / 4 : ℝ) ^ (i + 1) + δ) * (3 / 2 * (2 * c * v)) :=
          mul_le_mul_of_nonneg_left hT (add_nonneg (by positivity) hδ0)
      _ = ((1 / 4 : ℝ) ^ (i + 1) + δ) * c * (3 * v) := by ring
      _ ≤ 7 / 24 * k * (3 * v) := h4
      _ = 7 / 8 * (k * v) := by ring
  · -- the entry is inactive
    have h1 : famWt r par o (entry r par u o) ≤ ∑ x ∈ fam r par u \ D, famWt r par o x :=
      single_le_sum (f := famWt r par o) (fun x _ => hw x) (mem_sdiff.2 ⟨entry_mem u o, he⟩)
    have h2 : (1 / 4 : ℝ) ^ (D ∩ fam r par u).card ≤ 1 / 4 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hj
      rwa [pow_one] at h
    have h3 := mul_le_mul_of_nonneg_right hc' hδ0
    have h4 : mg q (fam r par u) D + δ ≤ 7 / 24 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hT0
    linarith

end Tree

/-! ## Updates of disjoint blocks -/

section Group

variable {S : Fin n → Finset (Fin n)} {W : Fin n → List (Edge n)}

theorem group_drop (hin : ∀ u, InB (S u) (W u))
    (hdrop : ∀ u D, ex q (W u) D (ina w) ≤ ina w D + -(1 / 8) * mix w (S u) D) (us : List (Fin n)) (hnd : us.Nodup)
    (hd : ∀ u ∈ us, ∀ v ∈ us, u ≠ v → Disjoint (S u) (S v)) (D : Finset (Fin n)) :
    ex q (us.flatMap W) D (ina w) ≤ ina w D + -(1 / 8) * ∑ u ∈ us.toFinset, mix w (S u) D := by
  induction us generalizing D with
  | nil =>
    rw [List.flatMap_nil, ex_nil, List.toFinset_nil, sum_empty]
    linarith
  | cons u us ih =>
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    have hd' : ∀ a ∈ us, ∀ b ∈ us, a ≠ b → Disjoint (S a) (S b) := fun a ha b hb =>
      hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hdu : ∀ v ∈ us, Disjoint (S u) (S v) := fun v hv =>
      hd u (by simp) v (List.mem_cons_of_mem _ hv) fun h => hu (by rw [h]; exact hv)
    rw [List.flatMap_cons, ex_append, List.toFinset_cons, sum_insert fun h => hu (List.mem_toFinset.1 h)]
    have h1 := ex_le_of_outside (q := q) (hin u) D (F := fun E => ex q (us.flatMap W) E (ina w))
      (G := fun E => ina w E + -(1 / 8) * ∑ v ∈ us.toFinset, mix w (S v) D) fun E hE => by
        have e : ∑ v ∈ us.toFinset, mix w (S v) E = ∑ v ∈ us.toFinset, mix w (S v) D :=
          sum_congr rfl fun v hv => mix_congr fun x hx =>
            hE x fun hxu => disjoint_left.1 (hdu v (List.mem_toFinset.1 hv)) hxu hx
        have h2 := ih hnd' hd' E
        rw [e] at h2
        exact h2
    rw [ex_add, ex_const] at h1
    have h2 := hdrop u D
    linarith

/-- Let `y` be active at the start, and let `Y` be a set of sites that no block changes because every block that meets
`Y` has no active or no inactive site. After the updates of all blocks, with probability at least `1/2` the site `y` is
active and `Y` is unchanged. Stated for a function `F ≥ 0` that is at least `c` in this case; `p = 1` is allowed if no
block contains `y`. -/
theorem group_keep (hin : ∀ u, InB (S u) (W u))
    (hfill : ∀ u D, ¬ Disjoint D (S u) → 1 / 2 ≤ ex q (W u) D (fun D' => if S u ⊆ D' then 1 else 0))
    {Y : Finset (Fin n)} {y : Fin n} {c : ℝ} (hc : 0 ≤ c) {F : Finset (Fin n) → ℝ} (hF : ∀ E, 0 ≤ F E)
    (us : List (Fin n)) (hnd : us.Nodup) (hd : ∀ u ∈ us, ∀ v ∈ us, u ≠ v → Disjoint (S u) (S v))
    (D : Finset (Fin n)) (p : ℝ) (hy : y ∈ D) (hY : ∀ u ∈ us, ¬ Disjoint Y (S u) → Disjoint D (S u) ∨ S u ⊆ D)
    (hp : p ≤ 1) (hpu : ∀ u ∈ us, y ∈ S u → p ≤ 1 / 2)
    (hFc : ∀ E, y ∈ E → (∀ x ∈ Y, (x ∈ E ↔ x ∈ D)) → c ≤ F E) : p * c ≤ ex q (us.flatMap W) D F := by
  induction us generalizing D p with
  | nil =>
    rw [List.flatMap_nil, ex_nil]
    exact (mul_le_of_le_one_left hc hp).trans (hFc D hy fun _ _ => Iff.rfl)
  | cons u us ih =>
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    have hd' : ∀ a ∈ us, ∀ b ∈ us, a ≠ b → Disjoint (S a) (S b) := fun a ha b hb =>
      hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hdu : ∀ v ∈ us, Disjoint (S u) (S v) := fun v hv =>
      hd u (by simp) v (List.mem_cons_of_mem _ hv) fun h => hu (by rw [h]; exact hv)
    have hY' : ∀ v ∈ us, ¬ Disjoint Y (S v) → Disjoint D (S v) ∨ S v ⊆ D := fun v hv =>
      hY v (List.mem_cons_of_mem _ hv)
    have hpu' : ∀ v ∈ us, y ∈ S v → p ≤ 1 / 2 := fun v hv => hpu v (List.mem_cons_of_mem _ hv)
    rw [List.flatMap_cons, ex_append]
    by_cases hs : Disjoint D (S u) ∨ S u ⊆ D
    · rw [ex_of_settled (hin u) hs]
      exact ih hnd' hd' D p hy hY' hp hpu' hFc
    have hYu : Disjoint Y (S u) := by_contra fun h => hs (hY u (by simp) h)
    -- after the update of `u` the assumptions still hold for the remaining blocks
    have hnext : ∀ E, (∀ x ∉ S u, (x ∈ E ↔ x ∈ D)) → y ∈ E → ∀ p' : ℝ, p' ≤ 1 → (∀ v ∈ us, y ∈ S v → p' ≤ 1 / 2) →
        p' * c ≤ ex q (us.flatMap W) E F := fun E hE hyE p' hp' hpu'' =>
      ih hnd' hd' E p' hyE
        (fun v hv hYv => (settled_congr fun x hx =>
          hE x fun hxu => disjoint_left.1 (hdu v hv) hxu hx).2 (hY' v hv hYv))
        hp' hpu'' fun E' hy' hE' => hFc E' hy' fun x hx => (hE' x hx).trans (hE x (disjoint_left.1 hYu hx))
    by_cases hyu : y ∈ S u
    · have h1 := ex_le_of_outside (q := q) (hin u) D (F := fun E => c * (if S u ⊆ E then 1 else 0))
        (G := fun E => ex q (us.flatMap W) E F) fun E hE => by
          show c * (if S u ⊆ E then 1 else 0) ≤ ex q (us.flatMap W) E F
          by_cases h : S u ⊆ E
          · have h2 := hnext E hE (h hyu) 1 le_rfl fun v hv hyv => absurd hyv (disjoint_left.1 (hdu v hv) hyu)
            rw [ite_eq_left h]
            linarith
          · rw [ite_eq_right h, mul_zero]
            exact ex_nonneg _ _ _ hF
      rw [ex_smul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hfill u D fun h => hs (Or.inl h)) hc
      have h3 := mul_le_mul_of_nonneg_right (hpu u (by simp) hyu) hc
      linarith
    · have h1 := ex_le_of_outside (q := q) (hin u) D (F := fun _ => p * c)
        (G := fun E => ex q (us.flatMap W) E F) fun E hE => hnext E hE ((hE y hyu).2 hy) p hp hpu'
      rwa [ex_const] at h1

/-- The inactive sites `Y` of `B` that no update changes still count, with probability at least `1/2`, as inactive sites
of a set with active and inactive sites. -/
theorem group_keep_mix (hin : ∀ u, InB (S u) (W u))
    (hfill : ∀ u D, ¬ Disjoint D (S u) → 1 / 2 ≤ ex q (W u) D (fun D' => if S u ⊆ D' then 1 else 0))
    (hw : ∀ x, 0 ≤ w x) (us : List (Fin n)) (hnd : us.Nodup)
    (hd : ∀ u ∈ us, ∀ v ∈ us, u ≠ v → Disjoint (S u) (S v)) {B D Y : Finset (Fin n)} (hB : ¬ Disjoint D B)
    (hYB : Y ⊆ B \ D) (hY : ∀ x ∈ Y, ∀ u ∈ us, x ∈ S u → Disjoint D (S u) ∨ S u ⊆ D) :
    1 / 2 * ∑ x ∈ Y, w x ≤ ex q (us.flatMap W) D (mix w B) := by
  obtain ⟨y, hyD, hyB⟩ := not_disjoint_iff.1 hB
  refine group_keep (Y := Y) hin hfill (sum_nonneg fun x _ => hw x) (mix_nonneg hw B) us hnd hd D (1 / 2) hyD
    (fun u hu h => ?_) (by norm_num) (fun _ _ _ => le_rfl) fun E hyE hE => ?_
  · obtain ⟨x, hxY, hxS⟩ := not_disjoint_iff.1 h
    exact hY x hxY u hu hxS
  · rcases Y.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, sum_empty]
      exact mix_nonneg hw B E
    · have hYE : Y ⊆ B \ E := fun z hz => mem_sdiff.2
        ⟨(mem_sdiff.1 (hYB hz)).1, fun h => (mem_sdiff.1 (hYB hz)).2 ((hE z hz).1 h)⟩
      have hs : ¬ (Disjoint E B ∨ B ⊆ E) := not_or.2 ⟨not_disjoint_iff.2 ⟨y, hyE, hyB⟩,
        fun h => (mem_sdiff.1 (hYE hx)).2 (h (mem_sdiff.1 (hYE hx)).1)⟩
      rw [mix, ite_eq_right hs]
      exact sum_le_sum_of_subset_of_nonneg hYE fun x _ _ => hw x

/-- **Two groups of disjoint blocks**, one after the other. The inactive weight decreases in expectation by at least
`1/16` of the inactive weight in the blocks with active and inactive sites. -/
theorem two_groups_drop (hin : ∀ u, InB (S u) (W u))
    (hfill : ∀ u D, ¬ Disjoint D (S u) → 1 / 2 ≤ ex q (W u) D (fun D' => if S u ⊆ D' then 1 else 0))
    (hw : ∀ x, 0 ≤ w x) (hdrop : ∀ u D, ex q (W u) D (ina w) ≤ ina w D + -(1 / 8) * mix w (S u) D)
    {us vs : List (Fin n)} (hu : us.Nodup) (hv : vs.Nodup) (hdu : ∀ u ∈ us, ∀ v ∈ us, u ≠ v → Disjoint (S u) (S v))
    (hdv : ∀ u ∈ vs, ∀ v ∈ vs, u ≠ v → Disjoint (S u) (S v)) (D : Finset (Fin n)) :
    ex q (us.flatMap W ++ vs.flatMap W) D (ina w) ≤
      ina w D + -(1 / 16) * (∑ u ∈ us.toFinset, mix w (S u) D + ∑ v ∈ vs.toFinset, mix w (S v) D) := by
  classical
  have h1 := ex_mono q (us.flatMap W) D (group_drop hin hdrop vs hv hdv)
  rw [ex_add, ex_smul, ex_finset_sum] at h1
  have h2 := group_drop hin hdrop us hu hdu D
  -- `Y v`: the inactive sites of `S v` that the first group does not change, `Z v`: the others
  let P : Fin n → Prop := fun x => ∀ u ∈ us, x ∈ S u → Disjoint D (S u) ∨ S u ⊆ D
  let T : Finset (Fin n) := vs.toFinset.filter fun v => ¬ (Disjoint D (S v) ∨ S v ⊆ D)
  let T' : Finset (Fin n) := us.toFinset.filter fun u => ¬ (Disjoint D (S u) ∨ S u ⊆ D)
  have hT : ∀ l : List (Fin n), ∑ v ∈ l.toFinset, mix w (S v) D =
      ∑ v ∈ l.toFinset.filter (fun v => ¬ (Disjoint D (S v) ∨ S v ⊆ D)), ∑ x ∈ S v \ D, w x := fun l => by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    unfold mix
    by_cases h : Disjoint D (S v) ∨ S v ⊆ D
    · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
    · rw [ite_eq_right h, ite_eq_left h]
  have hY : ∀ v ∈ T, 1 / 2 * ∑ x ∈ (S v \ D).filter P, w x ≤ ex q (us.flatMap W) D (mix w (S v)) := fun v hvT =>
    group_keep_mix hin hfill hw us hu hdu (fun h => (mem_filter.1 hvT).2 (Or.inl h)) (filter_subset _ _)
      fun x hx => (mem_filter.1 hx).2
  have hM : ∑ v ∈ T, 1 / 2 * ∑ x ∈ (S v \ D).filter P, w x ≤
      ∑ v ∈ vs.toFinset, ex q (us.flatMap W) D (mix w (S v)) :=
    (sum_le_sum hY).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
      ex_nonneg _ _ _ (mix_nonneg hw (S v)))
  rw [← mul_sum] at hM
  have hmem : ∀ v ∈ T, v ∈ vs := fun v h => List.mem_toFinset.1 (mem_filter.1 h).1
  have hmem' : ∀ u ∈ T', u ∈ us := fun u h => List.mem_toFinset.1 (mem_filter.1 h).1
  have hdT : (T : Set (Fin n)).PairwiseDisjoint fun v => (S v \ D).filter fun x => ¬ P x := by
    intro i hi j hj hij
    exact disjoint_left.2 fun x h3 h4 => disjoint_left.1 (hdv i (hmem i (mem_coe.1 hi)) j (hmem j (mem_coe.1 hj)) hij)
      (mem_sdiff.1 (mem_filter.1 h3).1).1 (mem_sdiff.1 (mem_filter.1 h4).1).1
  have hdT' : (T' : Set (Fin n)).PairwiseDisjoint fun u => S u \ D := by
    intro i hi j hj hij
    exact disjoint_left.2 fun x h3 h4 => disjoint_left.1 (hdu i (hmem' i (mem_coe.1 hi)) j (hmem' j (mem_coe.1 hj)) hij)
      (mem_sdiff.1 h3).1 (mem_sdiff.1 h4).1
  have hZ : ∑ v ∈ T, ∑ x ∈ (S v \ D).filter (fun x => ¬ P x), w x ≤ ∑ u ∈ T', ∑ x ∈ S u \ D, w x := by
    rw [← sum_biUnion hdT, ← sum_biUnion hdT']
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw x
    obtain ⟨v, -, hxv⟩ := mem_biUnion.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hxv
    obtain ⟨u, h5⟩ := not_forall.1 h4
    obtain ⟨huu, h6⟩ := Classical.not_imp.1 h5
    obtain ⟨hxu, h7⟩ := Classical.not_imp.1 h6
    exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨List.mem_toFinset.2 huu, h7⟩, mem_sdiff.2 ⟨hxu, (mem_sdiff.1 h3).2⟩⟩
  have hsum : ∑ v ∈ T, ∑ x ∈ S v \ D, w x = ∑ v ∈ T, ∑ x ∈ (S v \ D).filter P, w x +
      ∑ v ∈ T, ∑ x ∈ (S v \ D).filter (fun x => ¬ P x), w x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (sum_filter_add_sum_filter_not _ _ _).symm
  have h3 : ∑ u ∈ us.toFinset, mix w (S u) D = ∑ u ∈ T', ∑ x ∈ S u \ D, w x := hT us
  have h4 : ∑ v ∈ vs.toFinset, mix w (S v) D = ∑ v ∈ T, ∑ x ∈ S v \ D, w x := hT vs
  rw [ex_append]
  linarith

end Group

/-! ## The best centre -/

section Tree

variable {r : Fin n} {par : Fin n → Fin n} {dep : Fin n → ℕ}

theorem one_le_sum (o : Fin n) : 1 ≤ ∑ x, famWt r par o x := by
  have h := single_le_sum (f := famWt r par o) (fun x _ => famWt_nonneg o x) (mem_univ o)
  rwa [famWt_self] at h

/-- For a centre whose relative inactive weight is at most the one of an active site, the inactive weight is at most
twice the inactive weight in the families with active and inactive sites. -/
theorem ina_le (ht : RootedTree r par dep) {D : Finset (Fin n)} {o b : Fin n} (hb : b ∈ D)
    (hmin : ina (famWt r par o) D / ∑ x, famWt r par o x ≤ ina (famWt r par b) D / ∑ x, famWt r par b x) :
    ina (famWt r par o) D ≤ 2 * ∑ u, mix (famWt r par o) (fam r par u) D := by
  have hw := famWt_nonneg (r := r) (par := par) o
  have hmix := fun u => mix_nonneg hw (fam r par u) D
  by_cases ho : o ∈ D
  · have h1 : ∀ u ∈ univ.filter (fun u => entry r par u o ∉ Dᶜ),
        ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ Dᶜ, famWt r par o x ≤
          mix (famWt r par o) (fam r par u) D := fun u hu => by
      have he : entry r par u o ∈ D := by
        by_contra h
        exact (mem_filter.1 hu).2 (mem_compl.2 h)
      have hsub : (fam r par u).erase (entry r par u o) ∩ Dᶜ ⊆ fam r par u \ D := fun x hx =>
        mem_sdiff.2 ⟨mem_of_mem_erase (mem_inter.1 hx).1, mem_compl.1 (mem_inter.1 hx).2⟩
      by_cases hf : fam r par u ⊆ D
      · rw [sdiff_eq_empty_iff_subset.2 hf] at hsub
        rw [subset_empty.1 hsub, sum_empty]
        exact hmix u
      · rw [mix, ite_eq_right (not_or.2 ⟨not_disjoint_iff.2 ⟨_, he, entry_mem u o⟩, hf⟩)]
        exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x
    have h2 := sum_le_two_mul ht o (I := Dᶜ) fun h => mem_compl.1 h ho
    have h3 := (sum_le_sum h1).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hmix u)
    unfold ina
    linarith
  -- the centre is inactive: compare the active weight with the inactive weight of the entries
  have h1 : ∀ u ∈ univ.filter (fun u => entry r par u o ∉ D),
      ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ D, famWt r par o x ≤
        1 / 2 * mix (famWt r par o) (fam r par u) D := fun u hu => by
    have he := (mem_filter.1 hu).2
    rcases ((fam r par u).erase (entry r par u o) ∩ D).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, sum_empty]
      exact mul_nonneg (by norm_num) (hmix u)
    · obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      rw [mix, ite_eq_right (not_or.2 ⟨not_disjoint_iff.2 ⟨x, hx2, mem_of_mem_erase hx1⟩,
        fun h => he (h (entry_mem u o))⟩)]
      have h3 : ∑ x ∈ (fam r par u).erase (entry r par u o) ∩ D, famWt r par o x ≤
          ∑ x ∈ (fam r par u).erase (entry r par u o), famWt r par o x :=
        sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => hw x
      have h4 := sum_fam_le ht o u
      have h5 : famWt r par o (entry r par u o) ≤ ∑ x ∈ fam r par u \ D, famWt r par o x :=
        single_le_sum (f := famWt r par o) (fun x _ => hw x) (mem_sdiff.2 ⟨entry_mem u o, he⟩)
      linarith
  have h2 := sum_le_two_mul ht o ho
  have h3 := sum_le_sum h1
  rw [← mul_sum] at h3
  have h4 : ∑ u ∈ univ.filter (fun u => entry r par u o ∉ D), mix (famWt r par o) (fam r par u) D ≤
      ∑ u, mix (famWt r par o) (fam r par u) D :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hmix u
  -- the relative inactive weight is at most `2/3`, by comparison with the active centre `b`
  have h5 : ina (famWt r par b) D / ∑ x, famWt r par b x ≤ 2 / 3 := by
    have h6 := sum_add_sum_compl D (famWt r par b)
    have h7 := single_le_sum (f := famWt r par b) (fun x _ => famWt_nonneg b x) hb
    rw [famWt_self] at h7
    have h8 := sum_famWt_le ht b
    have h9 := one_le_sum (r := r) (par := par) b
    rw [div_le_iff₀ (by linarith)]
    unfold ina
    linarith
  have h6 := one_le_sum (r := r) (par := par) o
  have h7 := (div_le_iff₀ (by linarith)).1 (hmin.trans h5)
  have h8 := sum_add_sum_compl D (famWt r par o)
  unfold ina at h7 ⊢
  linarith

/-! ## The potential -/

/-- The smallest relative weight of the inactive sites, over all centres; `0` at the empty set. -/
def Phi (r : Fin n) (par : Fin n → Fin n) (D : Finset (Fin n)) : ℝ :=
  if D = ∅ then 0 else ⨅ o, ina (famWt r par o) D / ∑ x, famWt r par o x

theorem Phi_empty : Phi r par ∅ = 0 := by simp [Phi]

theorem Phi_le (o : Fin n) (D : Finset (Fin n)) :
    Phi r par D ≤ (∑ x, famWt r par o x)⁻¹ * ina (famWt r par o) D := by
  have h1 := one_le_sum (r := r) (par := par) o
  rw [← div_eq_inv_mul]
  unfold Phi
  split_ifs
  exacts [div_nonneg (ina_nonneg (famWt_nonneg o) D) (by linarith), ciInf_le (Finite.bddBelow_range _) o]

theorem Phi_le_one (o : Fin n) (D : Finset (Fin n)) : Phi r par D ≤ 1 := by
  have h1 := one_le_sum (r := r) (par := par) o
  refine (Phi_le o D).trans ?_
  rw [← div_eq_inv_mul, div_le_one (by linarith)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => famWt_nonneg o x

theorem Phi_nonneg (D : Finset (Fin n)) : 0 ≤ Phi r par D := by
  unfold Phi
  split_ifs
  · exact le_rfl
  · exact Real.iInf_nonneg fun o => div_nonneg (ina_nonneg (famWt_nonneg o) D)
      (zero_le_one.trans (one_le_sum o))

/-- A gate list that lowers the inactive weight of every centre as in `two_groups_drop` contracts the potential. -/
theorem Phi_contract (ht : RootedTree r par dep) {R : List (Edge n)}
    (hR : ∀ o D, ex q R D (ina (famWt r par o)) ≤
      ina (famWt r par o) D + -(1 / 16) * ∑ u, mix (famWt r par o) (fam r par u) D) (D : Finset (Fin n)) :
    ex q R D (Phi r par) ≤ 31 / 32 * Phi r par D := by
  by_cases hD : D = ∅
  · rw [ex_of_absorbed q _ (Or.inl hD), hD, Phi_empty]
    norm_num
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hD
  have : Nonempty (Fin n) := ⟨b⟩
  obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite
    (f := fun o : Fin n => ina (famWt r par o) D / ∑ x, famWt r par o x)
  have hP : Phi r par D = (∑ x, famWt r par o x)⁻¹ * ina (famWt r par o) D := by
    rw [Phi, ite_eq_right hD, ← div_eq_inv_mul]
    exact ho.symm
  have hmin : ina (famWt r par o) D / ∑ x, famWt r par o x ≤ ina (famWt r par b) D / ∑ x, famWt r par b x :=
    ho.le.trans (ciInf_le (Finite.bddBelow_range _) b)
  have h1 := ina_le ht hb hmin
  have h2 : ex q R D (ina (famWt r par o)) ≤ 31 / 32 * ina (famWt r par o) D := by linarith [hR o D]
  have h3 : 0 ≤ (∑ x, famWt r par o x)⁻¹ := inv_nonneg.2 (zero_le_one.trans (one_le_sum o))
  refine (ex_mono q R D fun E => Phi_le o E).trans ?_
  rw [ex_smul, hP, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h2 h3

theorem notAbs_le (ht : RootedTree r par dep) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ u, (daryChildren r par u).card ≤ Δ)
    {h : ℕ} (hh : ∀ x, dep x ≤ h) (D : Finset (Fin n)) :
    notAbs D ≤ 3 * ((2 * (Δ : ℝ)) ^ 2) ^ h * Phi r par D := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  by_cases hA : Absorbed D
  · rw [notAbs, ite_eq_left hA]
    exact mul_nonneg (by positivity) (Phi_nonneg D)
  have hD : D ≠ ∅ := fun h => hA (Or.inl h)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
    by_contra h
    push Not at h
    exact hA (Or.inr (eq_univ_iff_forall.2 h))
  have : Nonempty (Fin n) := ⟨x⟩
  have h0 : 0 ≤ 1 / (2 * (Δ : ℝ)) := by positivity
  have h1 : (1 / (2 * (Δ : ℝ))) ^ (h + h) / 3 ≤ Phi r par D := by
    rw [Phi, ite_eq_right hD]
    refine le_ciInf fun o => ?_
    have h2 := one_le_sum (r := r) (par := par) o
    have h3 : (1 / (2 * (Δ : ℝ))) ^ (h + h) ≤ ina (famWt r par o) D := by
      have h4 : 1 / (2 * (Δ : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      refine (pow_le_pow_of_le_one h0 h4 (Nat.add_le_add (hh x) (hh o))).trans
        ((famWt_ge ht o hΔ hdeg x).trans ?_)
      exact single_le_sum (f := famWt r par o) (fun x _ => famWt_nonneg o x) (mem_compl.2 hx)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    exact mul_le_mul h3 (sum_famWt_le ht o) (by linarith) (ina_nonneg (famWt_nonneg o) D)
  have e : ((2 * (Δ : ℝ)) ^ 2) ^ h * (1 / (2 * (Δ : ℝ))) ^ (h + h) = 1 := by
    have h5 : 2 * (Δ : ℝ) ≠ 0 := by positivity
    rw [← two_mul, pow_mul, ← mul_pow, ← mul_pow, mul_one_div_cancel h5, one_pow, one_pow]
  rw [notAbs, ite_eq_right hA]
  calc (1 : ℝ) = ((2 * (Δ : ℝ)) ^ 2) ^ h * (1 / (2 * (Δ : ℝ))) ^ (h + h) := e.symm
    _ = 3 * ((2 * (Δ : ℝ)) ^ 2) ^ h * ((1 / (2 * (Δ : ℝ))) ^ (h + h) / 3) := by ring
    _ ≤ 3 * ((2 * (Δ : ℝ)) ^ 2) ^ h * Phi r par D := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ## Consensus -/

/-- The sites whose depth has the parity `b`. -/
def ofParity (dep : Fin n → ℕ) (b : ℕ) : List (Fin n) := (univ.filter fun u => dep u % 2 = b).toList

theorem mem_ofParity {b : ℕ} {u : Fin n} : u ∈ ofParity dep b ↔ dep u % 2 = b := by simp [ofParity]

theorem nodup_ofParity (b : ℕ) : (ofParity dep b).Nodup := nodup_toList _

theorem disjoint_ofParity (ht : RootedTree r par dep) (b : ℕ) :
    ∀ u ∈ ofParity dep b, ∀ v ∈ ofParity dep b, u ≠ v → Disjoint (fam r par u) (fam r par v) := fun _ hu _ hv =>
  fam_disjoint ht ((mem_ofParity.1 hu).trans (mem_ofParity.1 hv).symm)

/-- **Consensus in `t` rounds**, from one site. `W u` is the gate list of the family of `u`. -/
theorem families_tail (ht : RootedTree r par dep) (hq : 2 ≤ q) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ u, (daryChildren r par u).card ≤ Δ) {W : Fin n → List (Edge n)} (hin : ∀ u, InB (fam r par u) (W u))
    (hfill : ∀ u D, 1 - mg q (fam r par u) D - 1 / (24 * Δ) ≤
      ex q (W u) D (fun D' => if fam r par u ⊆ D' then 1 else 0))
    {h : ℕ} (hh : ∀ x, dep x ≤ h) (t : ℕ) (y : Fin n) :
    ex q (List.replicate t ((ofParity dep 0).flatMap W ++ (ofParity dep 1).flatMap W)).flatten {y} notAbs ≤
      3 * ((2 * (Δ : ℝ)) ^ 2) ^ h * (31 / 32) ^ t := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hδ : 24 * (Δ : ℝ) * (1 / (24 * Δ)) = 1 := mul_one_div_cancel (by positivity)
  have hδ0 : 0 ≤ 1 / (24 * (Δ : ℝ)) := by positivity
  have hhalf : ∀ u D, ¬ Disjoint D (fam r par u) →
      1 / 2 ≤ ex q (W u) D (fun D' => if fam r par u ⊆ D' then 1 else 0) := fun u D hD => by
    obtain ⟨x, hxD, hxB⟩ := not_disjoint_iff.1 hD
    have h1 : 1 ≤ (D ∩ fam r par u).card := card_pos.2 ⟨x, mem_inter.2 ⟨hxD, hxB⟩⟩
    have h2 : (1 / 4 : ℝ) ^ (D ∩ fam r par u).card ≤ 1 / 4 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) h1
      rwa [pow_one] at h
    have h3 := mul_le_mul_of_nonneg_right hΔ' hδ0
    linarith [hfill u D, mg_le hq (fam r par u) D]
  have hdrop : ∀ o u D, ex q (W u) D (ina (famWt r par o)) ≤
      ina (famWt r par o) D + -(1 / 8) * mix (famWt r par o) (fam r par u) D := fun o u D => by
    have h : 1 - ex q (W u) D (fun D' => if fam r par u ⊆ D' then 1 else 0) ≤
        mg q (fam r par u) D + 1 / (24 * Δ) := by linarith [hfill u D]
    exact block_drop (hin u) (famWt_nonneg o) D fun hs =>
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun x _ => famWt_nonneg o x)).trans
        (fam_loss ht hq hdeg hδ0 hδ.le o u hs)
  have hcontr := Phi_contract (q := q) ht (R := (ofParity dep 0).flatMap W ++ (ofParity dep 1).flatMap W)
    fun o D => by
      have h1 := two_groups_drop hin hhalf (famWt_nonneg o) (hdrop o) (nodup_ofParity 0) (nodup_ofParity 1)
        (disjoint_ofParity ht 0) (disjoint_ofParity ht 1) D
      have h2 : (ofParity dep 0).toFinset = univ.filter fun u => dep u % 2 = 0 := by
        ext u
        simp [mem_ofParity]
      have h3 : (ofParity dep 1).toFinset = univ.filter fun u => ¬ dep u % 2 = 0 := by
        ext u
        rw [List.mem_toFinset, mem_ofParity, mem_filter]
        exact ⟨fun h => ⟨mem_univ _, by omega⟩, fun h => by have := h.2; omega⟩
      rw [h2, h3, sum_filter_add_sum_filter_not] at h1
      exact h1
  have hiter : ∀ t D, ex q (List.replicate t ((ofParity dep 0).flatMap W ++ (ofParity dep 1).flatMap W)).flatten D
      (Phi r par) ≤ (31 / 32) ^ t * Phi r par D := by
    intro t
    induction t with
    | zero => intro D; simp
    | succ t ih =>
      intro D
      rw [List.replicate_succ, List.flatten_cons, ex_append]
      refine (ex_mono _ _ _ ih).trans ?_
      rw [ex_smul, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcontr D) (by positivity)
  have h1 := ex_mono q (List.replicate t ((ofParity dep 0).flatMap W ++ (ofParity dep 1).flatMap W)).flatten {y}
    (notAbs_le ht hΔ hdeg hh)
  rw [ex_smul] at h1
  have h2 := (hiter t {y}).trans (mul_le_of_le_one_right (by positivity) (Phi_le_one y {y}))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end Tree

end StrongKDesign.Families

end
