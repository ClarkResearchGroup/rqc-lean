import Misc.Designs.Sharpenings.HubGraph.HideSame
import Misc.Designs.Sharpenings.HubGraph.Restrict
import RqcLean.Haar.Index

/-!
# The untouched sites are hidden from queries in opposite directions

**`hideMany : HideOne → HideMany`**: the sites of the set are removed one at a time. A uniformly random set with `k b + 1` sites
in the block `b` is a uniformly random set with `k b` sites there and one more site, uniform in the rest of the block
(`sum_ofType_succ`). Given the first set, the last site is hidden by `HideOne`, applied to the experiment on the other sites
(`abs_sum_insert_sub_le`). The errors add up over the sites (`abs_sum_ofType_le`).
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

-- The equality test on the enlarged memory of `restrictExp`.
attribute [local instance] WeakPairs.instDecidableEqMemory

section Range

/-- The sites of `siteOf Z` are those outside `Z`. -/
theorem map_siteOf (Z : Finset (Fin n)) : univ.map (siteOf Z) = Zᶜ := by
  ext k
  rw [Finset.mem_map, Finset.mem_compl, ← exists_siteOf]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Finset.mem_univ j, h⟩⟩

/-- An operator on a part of a part of the sites. -/
theorem embedBlock_trans {M : ℕ} (s : Fin N ↪ Fin n) (t : Fin M ↪ Fin N) (U : Matrix (Reg M q) (Reg M q) ℂ) :
    embedBlock s (embedBlock t U) = embedBlock (t.trans s) U := by
  ext x y
  rw [embedBlock_apply', embedBlock_apply', embedBlock_apply', mul_assoc]
  refine congrArg (fun z : ℂ => U (fun i => x (s (t i))) (fun i => y (s (t i))) * z) ?_
  have h3 : (∀ o : OutSite (t.trans s), x o.1 = y o.1) ↔
      (∀ o : OutSite t, x (s o.1) = y (s o.1)) ∧ ∀ o : OutSite s, x o.1 = y o.1 := by
    constructor
    · intro h
      refine ⟨fun o => h ⟨s o.1, fun i hi =>
        o.2 i (s.injective (show s (t i) = s o.1 from hi))⟩, fun o => h ⟨o.1, fun i => o.2 (t i)⟩⟩
    · rintro ⟨h1, h2⟩ o
      by_cases ho : ∃ j, s j = o.1
      · obtain ⟨j, hj⟩ := ho
        have h4 := h1 ⟨j, fun i hi => o.2 i ((congrArg s hi).trans hj)⟩
        rw [← hj]
        exact h4
      · exact h2 ⟨o.1, fun j hj => ho ⟨j, hj⟩⟩
  by_cases h1 : ∀ o : OutSite t, x (s o.1) = y (s o.1)
  · by_cases h2 : ∀ o : OutSite s, x o.1 = y o.1
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h3.2 ⟨h1, h2⟩), one_mul]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 (h3.1 h).2, one_mul]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (h3.1 h).1, zero_mul]

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The acceptance probability depends only on the set of the sites on which the unitary is Haar. -/
theorem embAccQ_congr (Q₁ Q₂ : Query) (x : Experiment n q α) (s s' : Fin N ↪ Fin n) (h : univ.map s = univ.map s') :
    embAccQ Q₁ Q₂ x s = embAccQ Q₁ Q₂ x s' := by
  -- the permutation between the two embeddings
  have hex : ∀ j, ∃ i, s i = s' j := fun j => by
    have h1 : s' j ∈ univ.map s := by
      rw [h]
      exact Finset.mem_map_of_mem s' (Finset.mem_univ j)
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 h1
    exact ⟨i, hi⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun a b hab => s'.injective (by rw [← hf a, ← hf b, hab])
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin N ≃ Fin N, ∀ j, s (τ j) = s' j :=
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩
  let e : Reg N q ≃ Reg N q :=
    { toFun := fun a j => a (τ.symm j)
      invFun := fun a j => a (τ j)
      left_inv := fun a => funext fun j => congrArg a (τ.symm_apply_apply j)
      right_inv := fun a => funext fun j => congrArg a (τ.apply_symm_apply j) }
  have hout : ∀ k, (∀ j, s j ≠ k) ↔ ∀ j, s' j ≠ k := fun k => by
    constructor
    · intro h1 j
      rw [← hτ j]
      exact h1 (τ j)
    · intro h1 j hj
      exact h1 (τ.symm j) ((hτ (τ.symm j)).symm.trans ((congrArg s (τ.apply_symm_apply j)).trans hj))
  have hemb : ∀ U : Matrix (Reg N q) (Reg N q) ℂ, embedBlock s (Matrix.reindex e e U) = embedBlock s' U := fun U => by
    ext a b
    rw [embedBlock_apply', embedBlock_apply']
    have h1 : ∀ z : Reg n q, (fun j => z (s (τ j))) = fun j => z (s' j) := fun z => funext fun j => congrArg z (hτ j)
    have h2 : Matrix.reindex e e U (fun j => a (s j)) (fun j => b (s j)) =
        U (fun j => a (s (τ j))) (fun j => b (s (τ j))) := rfl
    have h3 : (∀ o : OutSite s, a o.1 = b o.1) ↔ ∀ o : OutSite s', a o.1 = b o.1 :=
      ⟨fun h4 o => h4 ⟨o.1, (hout o.1).2 o.2⟩, fun h4 o => h4 ⟨o.1, (hout o.1).1 o.2⟩⟩
    rw [h2, h1 a, h1 b]
    exact congrArg (fun z : ℂ => U (fun j => a (s' j)) (fun j => b (s' j)) * z) (if_congr h3 rfl rfl)
  have h1 := Rqc.integral_reindexUG e fun V : UG (Reg N q) =>
    accept Q₁ Q₂ x (embedBlock s (V : Matrix (Reg N q) (Reg N q) ℂ))
  unfold embAccQ
  refine Eq.trans h1.symm ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    congrArg (accept Q₁ Q₂ x) (hemb (U : Matrix (Reg N q) (Reg N q) ℂ)))

/-- `embAccQ_congr` for two embeddings whose domains are not known to be the same. -/
theorem embAccQ_congr' {N' : ℕ} (Q₁ Q₂ : Query) (x : Experiment n q α) (s : Fin N ↪ Fin n) (s' : Fin N' ↪ Fin n)
    (h : univ.map s = univ.map s') : embAccQ Q₁ Q₂ x s = embAccQ Q₁ Q₂ x s' := by
  have hN : N = N' := by
    have h1 := congrArg Finset.card h
    rwa [Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  subst hN
  exact embAccQ_congr Q₁ Q₂ x s s' h

theorem offAccQ_empty (Q₁ Q₂ : Query) (x : Experiment n q α) : offAccQ Q₁ Q₂ x ∅ = haarAccQ Q₁ Q₂ x := by
  rw [haarAccQ_eq_embAccQ]
  refine embAccQ_congr' Q₁ Q₂ x (siteOf ∅) (Function.Embedding.refl (Fin n)) ?_
  rw [map_siteOf, Finset.map_refl, Finset.compl_empty]

/-- One more site, seen from the experiment on the sites outside `Z`. -/
theorem offAccQ_insert (Q₁ Q₂ : Query) (x : Experiment n q α) (Z : Finset (Fin n)) (j : Fin (Zᶜ.card)) :
    offAccQ Q₁ Q₂ x (insert (siteOf Z j) Z) = offAccQ Q₁ Q₂ (restrictExp x (siteOf Z)) {j} := by
  have h1 : offAccQ Q₁ Q₂ (restrictExp x (siteOf Z)) {j} =
      embAccQ Q₁ Q₂ x ((siteOf ({j} : Finset (Fin Zᶜ.card))).trans (siteOf Z)) := by
    unfold offAccQ embAccQ
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have h2 := accept_restrictExpQ Q₁ Q₂ x (siteOf Z) (embedBlock (siteOf ({j} : Finset (Fin Zᶜ.card)))
      (U : Matrix (Reg ({j} : Finset (Fin Zᶜ.card))ᶜ.card q) (Reg ({j} : Finset (Fin Zᶜ.card))ᶜ.card q) ℂ))
    rw [embedBlock_trans] at h2
    exact h2.symm
  rw [h1]
  refine embAccQ_congr' Q₁ Q₂ x (siteOf (insert (siteOf Z j) Z)) _ ?_
  rw [map_siteOf]
  ext k
  rw [Finset.mem_compl, Finset.mem_map]
  constructor
  · intro hk
    obtain ⟨a, ha⟩ := exists_siteOf.2 fun h => hk (Finset.mem_insert_of_mem h)
    have h2 : a ∉ ({j} : Finset (Fin Zᶜ.card)) := fun h => hk (by
      rw [← ha, Finset.mem_singleton.1 h]
      exact Finset.mem_insert_self _ _)
    obtain ⟨i, hi⟩ := exists_siteOf.2 h2
    exact ⟨i, Finset.mem_univ i, (congrArg (siteOf Z) hi).trans ha⟩
  · rintro ⟨i, _, hi⟩ hk
    have hi' : siteOf Z (siteOf ({j} : Finset (Fin Zᶜ.card)) i) = k := hi
    rcases Finset.mem_insert.1 hk with h | h
    · have h2 : siteOf ({j} : Finset (Fin Zᶜ.card)) i = j := (siteOf Z).injective (hi'.trans h)
      exact exists_siteOf.1 ⟨i, rfl⟩ (Finset.mem_singleton.2 h2)
    · exact exists_siteOf.1 ⟨_, hi'⟩ h

end Range

open Classical in
/-- The sets with `k b` sites in the block `b`. -/
def ofType (blk : Fin n → Fin m) (k : Fin m → ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun Z => ∀ b, (Z ∩ cell blk b).card = k b

theorem mem_ofType {blk : Fin n → Fin m} {k : Fin m → ℕ} {Z : Finset (Fin n)} :
    Z ∈ ofType blk k ↔ ∀ b, (Z ∩ cell blk b).card = k b := by
  unfold ofType
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ Z, h⟩⟩

theorem mem_cell_iff {blk : Fin n → Fin m} {b : Fin m} {y : Fin n} : y ∈ cell blk b ↔ blk y = b := by
  unfold cell
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ y, h⟩⟩

theorem sum_card_inter_cell (blk : Fin n → Fin m) (Z : Finset (Fin n)) : ∑ b, (Z ∩ cell blk b).card = Z.card := by
  have h1 : ∀ b, (Z ∩ cell blk b).card = ∑ i ∈ Z.filter (fun i => blk i = b), 1 := fun b => by
    rw [← Finset.card_eq_sum_ones]
    refine congrArg Finset.card ?_
    ext y
    rw [Finset.mem_inter, Finset.mem_filter, mem_cell_iff]
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.card_eq_sum_ones Z]
  exact Finset.sum_fiberwise Z blk fun _ => 1

/-- One more site of the block `b`. -/
theorem insert_mem_ofType {blk : Fin n → Fin m} {k : Fin m → ℕ} {b : Fin m} {y : Fin n} {Z : Finset (Fin n)}
    (hy : blk y = b) (hyZ : y ∉ Z) :
    insert y Z ∈ ofType blk (Function.update k b (k b + 1)) ↔ Z ∈ ofType blk k := by
  have h1 : ∀ a, (insert y Z ∩ cell blk a).card = (Z ∩ cell blk a).card + if a = b then 1 else 0 := fun a => by
    by_cases h : a = b
    · have hm : y ∈ cell blk a := mem_cell_iff.2 (hy.trans h.symm)
      rw [ite_eq_left h, Finset.insert_inter_of_mem hm,
        Finset.card_insert_of_notMem fun h2 => hyZ (Finset.mem_inter.1 h2).1]
    · have hm : y ∉ cell blk a := fun h2 => h ((mem_cell_iff.1 h2).symm.trans hy)
      rw [ite_eq_right h, Finset.insert_inter_of_notMem hm, add_zero]
  have h2 : ∀ a, Function.update k b (k b + 1) a = k a + if a = b then 1 else 0 := fun a => by
    by_cases h : a = b
    · rw [ite_eq_left h, h, Function.update_self]
    · rw [ite_eq_right h, Function.update_of_ne h, add_zero]
  rw [mem_ofType, mem_ofType]
  refine forall_congr' fun a => ?_
  rw [h1, h2]
  exact add_left_inj _

/-- **Double counting**: a set of the type `k + 1_b` is a set of the type `k` and one more site of the block `b`. -/
theorem sum_ofType_succ (blk : Fin n → Fin m) (k : Fin m → ℕ) (b : Fin m) (F : Finset (Fin n) → ℝ) :
    ((k b : ℝ) + 1) * ∑ Z ∈ ofType blk (Function.update k b (k b + 1)), F Z =
      ∑ Z ∈ ofType blk k, ∑ y ∈ cell blk b \ Z, F (insert y Z) := by
  have h1 : ∀ Z ∈ ofType blk (Function.update k b (k b + 1)), ((k b : ℝ) + 1) * F Z = ∑ _y ∈ Z ∩ cell blk b, F Z :=
    fun Z hZ => by
      have h2 := mem_ofType.1 hZ b
      rw [Function.update_self] at h2
      rw [Finset.sum_const, nsmul_eq_mul, h2, Nat.cast_add, Nat.cast_one]
  have h3 : ∀ y ∈ cell blk b, ∑ Z ∈ (ofType blk (Function.update k b (k b + 1))).filter (fun Z => y ∈ Z), F Z =
      ∑ Z ∈ (ofType blk k).filter (fun Z => y ∉ Z), F (insert y Z) := fun y hy => by
    have hb : blk y = b := mem_cell_iff.1 hy
    refine Finset.sum_nbij' (fun Z => Z.erase y) (fun Z => insert y Z) (fun Z hZ => ?_) (fun Z hZ => ?_) (fun Z hZ => ?_)
      (fun Z hZ => ?_) fun Z hZ => ?_
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hZ
      have h6 : y ∉ Z.erase y := Finset.notMem_erase y Z
      refine Finset.mem_filter.2 ⟨(insert_mem_ofType hb h6).1 ?_, h6⟩
      rw [Finset.insert_erase h5]
      exact h4
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hZ
      exact Finset.mem_filter.2 ⟨(insert_mem_ofType hb h5).2 h4, Finset.mem_insert_self y Z⟩
    · exact Finset.insert_erase (Finset.mem_filter.1 hZ).2
    · exact Finset.erase_insert (Finset.mem_filter.1 hZ).2
    · exact congrArg F (Finset.insert_erase (Finset.mem_filter.1 hZ).2).symm
  calc ((k b : ℝ) + 1) * ∑ Z ∈ ofType blk (Function.update k b (k b + 1)), F Z
      = ∑ Z ∈ ofType blk (Function.update k b (k b + 1)), ∑ _y ∈ Z ∩ cell blk b, F Z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl h1
    _ = ∑ y ∈ cell blk b, ∑ Z ∈ (ofType blk (Function.update k b (k b + 1))).filter (fun Z => y ∈ Z), F Z := by
        refine Finset.sum_comm' fun Z y => ?_
        rw [Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    _ = ∑ y ∈ cell blk b, ∑ Z ∈ (ofType blk k).filter (fun Z => y ∉ Z), F (insert y Z) := Finset.sum_congr rfl h3
    _ = ∑ Z ∈ ofType blk k, ∑ y ∈ cell blk b \ Z, F (insert y Z) := by
        refine (Finset.sum_comm' fun Z y => ?_).symm
        rw [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- **The errors add up**: if one more site in the rest of a block changes `D` by at most `ε` on average, then the mean of `D`
over the sets with `t` sites, in given numbers from the blocks, is at most `t ε`. -/
theorem abs_sum_ofType_le (blk : Fin n → Fin m) (D : Finset (Fin n) → ℝ) {ε L : ℝ} (hD : D ∅ = 0)
    (hstep : ∀ (Z : Finset (Fin n)) (b : Fin m), (Z.card : ℝ) ≤ L →
      |∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z)| ≤ ((cell blk b \ Z).card : ℝ) * ε) :
    ∀ (t : ℕ) (k : Fin m → ℕ), ∑ b, k b = t → (t : ℝ) ≤ L →
      |∑ Z ∈ ofType blk k, D Z| ≤ t * ε * ((ofType blk k).card : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro k hk _
    have h1 : ∑ Z ∈ ofType blk k, D Z = 0 := Finset.sum_eq_zero fun Z hZ => by
      have h2 : Z.card = 0 := by
        rw [← sum_card_inter_cell blk Z, Finset.sum_congr rfl fun b _ => mem_ofType.1 hZ b, hk]
      rw [Finset.card_eq_zero.1 h2, hD]
    rw [h1, abs_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ t ih =>
    intro k hk hL
    have hL' : (t : ℝ) ≤ L := by
      rw [Nat.cast_add, Nat.cast_one] at hL
      linarith only [hL]
    -- take one site out of a block that is not empty
    obtain ⟨b, _, hb⟩ : ∃ b ∈ (Finset.univ : Finset (Fin m)), k b ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hk]; exact Nat.succ_ne_zero t)
    obtain ⟨k', hk'⟩ : ∃ k' : Fin m → ℕ, ∀ a, k a = k' a + if a = b then 1 else 0 := by
      refine ⟨fun a => k a - if a = b then 1 else 0, fun a => ?_⟩
      change k a = (k a - if a = b then 1 else 0) + if a = b then 1 else 0
      by_cases h : a = b
      · have h1 : k a ≠ 0 := by
          rw [h]
          exact hb
        have h2 : (if a = b then 1 else 0 : ℕ) = 1 := ite_eq_left h
        omega
      · have h2 : (if a = b then 1 else 0 : ℕ) = 0 := ite_eq_right h
        omega
    have hup : Function.update k' b (k' b + 1) = k := by
      funext a
      by_cases h : a = b
      · rw [h, Function.update_self, hk' b, ite_eq_left (rfl : b = b)]
      · rw [Function.update_of_ne h, hk' a, ite_eq_right h, add_zero]
    have hsum : ∑ a, k' a = t := by
      have h1 : ∑ a, k a = ∑ a, k' a + 1 := by
        rw [Finset.sum_congr rfl fun a _ => hk' a, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ b fun _ => 1, ite_eq_left (Finset.mem_univ b)]
      omega
    -- the number of free sites in the block is the same for all sets
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ Z ∈ ofType blk k', ((cell blk b \ Z).card : ℝ) = M := by
      refine ⟨(((cell blk b).card - k' b : ℕ) : ℝ), Nat.cast_nonneg _, fun Z hZ => ?_⟩
      have h1 := Finset.card_sdiff_add_card_inter (cell blk b) Z
      have h2 := mem_ofType.1 hZ b
      rw [Finset.inter_comm] at h2
      have h3 : (cell blk b \ Z).card = (cell blk b).card - k' b := by omega
      rw [h3]
    have hr : (0 : ℝ) < (k' b : ℝ) + 1 := by
      have h1 : (0 : ℝ) ≤ (k' b : ℝ) := Nat.cast_nonneg _
      linarith only [h1]
    have e1 := sum_ofType_succ blk k' b D
    have e2 := sum_ofType_succ blk k' b fun _ => 1
    rw [hup] at e1 e2
    have h1 : ∑ Z ∈ ofType blk k', ∑ _y ∈ cell blk b \ Z, (1 : ℝ) = ((ofType blk k').card : ℝ) * M := by
      have h2 : ∀ Z ∈ ofType blk k', ∑ _y ∈ cell blk b \ Z, (1 : ℝ) = M := fun Z hZ => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hM Z hZ]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one] at e2
    have h3 : ∀ Z ∈ ofType blk k', ∑ y ∈ cell blk b \ Z, D (insert y Z) =
        ∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z) + M * D Z := fun Z hZ => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hM Z hZ]
      ring
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
    have h4 : |∑ Z ∈ ofType blk k', ∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z)| ≤ ((ofType blk k').card : ℝ) * (M * ε) := by
      have h5 : ∀ Z ∈ ofType blk k', |∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z)| ≤ M * ε := fun Z hZ => by
        have h6 : Z.card = t := by
          rw [← sum_card_inter_cell blk Z, Finset.sum_congr rfl fun a _ => mem_ofType.1 hZ a, hsum]
        have h7 := hstep Z b (by rw [h6]; exact hL')
        rwa [hM Z hZ] at h7
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h5).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul]
    have h5 := mul_le_mul_of_nonneg_left (ih k' hsum hL') hM0
    have h6 : ((k' b : ℝ) + 1) * |∑ Z ∈ ofType blk k, D Z| ≤
        ((ofType blk k').card : ℝ) * (M * ε) + M * |∑ Z ∈ ofType blk k', D Z| := by
      have h7 : ((k' b : ℝ) + 1) * |∑ Z ∈ ofType blk k, D Z| = |((k' b : ℝ) + 1) * ∑ Z ∈ ofType blk k, D Z| := by
        rw [abs_mul, abs_of_pos hr]
      rw [h7, e1]
      refine (abs_add_le _ _).trans (add_le_add h4 (le_of_eq ?_))
      rw [abs_mul, abs_of_nonneg hM0]
    refine le_of_mul_le_mul_left ?_ hr
    refine h6.trans ((add_le_add le_rfl h5).trans (le_of_eq ?_))
    rw [Nat.cast_add, Nat.cast_one]
    calc ((ofType blk k').card : ℝ) * (M * ε) + M * (t * ε * ((ofType blk k').card : ℝ))
        = ((t : ℝ) + 1) * ε * (((ofType blk k').card : ℝ) * M) := by ring
      _ = ((t : ℝ) + 1) * ε * (((k' b : ℝ) + 1) * ((ofType blk k).card : ℝ)) := by rw [← e2]
      _ = ((k' b : ℝ) + 1) * (((t : ℝ) + 1) * ε * ((ofType blk k).card : ℝ)) := by ring

section OneMore

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **One more site**: `HideOne` for the experiment on the sites outside `Z`. -/
theorem abs_sum_insert_sub_le {K : ℝ}
    (hone : ∀ (n : ℕ) (Q₁ Q₂ : Query), Q₁.forward ≠ Q₂.forward → ∀ β : Finset (Fin n), β.Nonempty →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        |(∑ y ∈ β, offAccQ Q₁ Q₂ x {y}) / β.card - haarAccQ Q₁ Q₂ x| ≤ K / √(β.card : ℝ))
    {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) (x : Experiment n q α) (Z B : Finset (Fin n)) (hB : (B \ Z).Nonempty) :
    |∑ y ∈ B \ Z, (offAccQ Q₁ Q₂ x (insert y Z) - offAccQ Q₁ Q₂ x Z)| ≤
      ((B \ Z).card : ℝ) * (K / √((B \ Z).card : ℝ)) := by
  obtain ⟨β, hβ⟩ : ∃ β : Finset (Fin Zᶜ.card), β.map (siteOf Z) = B \ Z := by
    refine ⟨Finset.univ.filter fun j => siteOf Z j ∈ B, ?_⟩
    ext y
    rw [Finset.mem_map, Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Finset.mem_filter.1 hj).2, exists_siteOf.1 ⟨j, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := exists_siteOf.2 h2
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, h1⟩, rfl⟩
  have hc : β.card = (B \ Z).card := by rw [← hβ, Finset.card_map]
  have hne : β.Nonempty := Finset.card_pos.1 (by rw [hc]; exact hB.card_pos)
  have h1 := hone Zᶜ.card Q₁ Q₂ hQ β hne _ (restrictExp x (siteOf Z))
  have h2 : ∑ j ∈ β, offAccQ Q₁ Q₂ (restrictExp x (siteOf Z)) {j} = ∑ y ∈ B \ Z, offAccQ Q₁ Q₂ x (insert y Z) := by
    rw [← hβ, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => (offAccQ_insert Q₁ Q₂ x Z j).symm
  have h3 : haarAccQ Q₁ Q₂ (restrictExp x (siteOf Z)) = offAccQ Q₁ Q₂ x Z := (embAccQ_eq Q₁ Q₂ x (siteOf Z)).symm
  rw [h2, h3, hc] at h1
  have hM : (0 : ℝ) < ((B \ Z).card : ℝ) := Nat.cast_pos.2 hB.card_pos
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  generalize ∑ y ∈ B \ Z, offAccQ Q₁ Q₂ x (insert y Z) = S at h1 ⊢
  generalize offAccQ Q₁ Q₂ x Z = a at h1 ⊢
  generalize ((B \ Z).card : ℝ) = M at h1 hM ⊢
  have h4 : S - M * a = M * (S / M - a) := by
    rw [mul_sub, mul_comm M (S / M), div_mul_cancel₀ _ hM.ne']
  rw [h4, abs_mul, abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left h1 hM.le

end OneMore

/-- **The identity on a random set is hidden.** -/
theorem hideMany (h : HideOne) : HideMany := by
  intro q m c δ hq hc hδ
  obtain ⟨K, hK, hone⟩ := h q hq
  have ha : 0 < √(c / 2) := Real.sqrt_pos.2 (half_pos hc)
  obtain ⟨ν, hν0, hν1, hν2⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ c / 2 ∧ ν * K ≤ δ * √(c / 2) := by
    refine ⟨min (c / 2) (δ * √(c / 2) / K), lt_min (half_pos hc) (div_pos (mul_pos hδ ha) hK), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le).trans (le_of_eq ?_)
    rw [div_mul_cancel₀ _ hK.ne']
  refine ⟨ν, hν0, 1, ?_⟩
  intro n blk Q₁ Q₂ p hn hcell hQ hp hp1 hconst hsmall α _ _ x
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hr0 : (0 : ℝ) < √(n : ℝ) := by linarith only [hr1]
  have hrr : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hcn : 0 < c / 2 * n := mul_pos (half_pos hc) (by linarith only [hn1])
  have hs : √(c / 2 * n) = √(c / 2) * √(n : ℝ) := Real.sqrt_mul (half_pos hc).le _
  have hs0 : 0 < √(c / 2 * n) := Real.sqrt_pos.2 hcn
  have hsmall_n : ν * √(n : ℝ) ≤ c / 2 * n := by
    have h1 : √(n : ℝ) ≤ n := by
      have h2 := mul_le_mul_of_nonneg_left hr1 hr0.le
      rwa [mul_one, hrr] at h2
    exact (mul_le_mul_of_nonneg_right hν1 hr0.le).trans (mul_le_mul_of_nonneg_left h1 (half_pos hc).le)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = K / √(c / 2 * n) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact div_nonneg hK.le hs0.le
  -- the total error
  have hC : ν * √(n : ℝ) * ε ≤ δ := by
    have h1 : ε * (√(c / 2) * √(n : ℝ)) = K := by
      rw [hε, ← hs, div_mul_cancel₀ _ hs0.ne']
    refine le_of_mul_le_mul_left ?_ ha
    calc √(c / 2) * (ν * √(n : ℝ) * ε) = ν * (ε * (√(c / 2) * √(n : ℝ))) := by ring
      _ = ν * K := by rw [h1]
      _ ≤ δ * √(c / 2) := hν2
      _ = √(c / 2) * δ := mul_comm _ _
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n) → ℝ, ∀ Z, D Z = offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x := ⟨_, fun _ => rfl⟩
  have hD0 : D ∅ = 0 := by rw [hD, offAccQ_empty, sub_self]
  -- one more site
  have hstep : ∀ (Z : Finset (Fin n)) (b : Fin m), (Z.card : ℝ) ≤ ν * √(n : ℝ) →
      |∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z)| ≤ ((cell blk b \ Z).card : ℝ) * ε := by
    intro Z b hZ
    have h1 : c / 2 * n ≤ ((cell blk b \ Z).card : ℝ) := by
      have h2 := Finset.le_card_sdiff Z (cell blk b)
      have h3 : (cell blk b).card ≤ (cell blk b \ Z).card + Z.card := by omega
      have h4 : ((cell blk b).card : ℝ) ≤ ((cell blk b \ Z).card : ℝ) + (Z.card : ℝ) := by exact_mod_cast h3
      linarith only [h4, hcell b, hZ, hsmall_n]
    have h2 : (0 : ℝ) < ((cell blk b \ Z).card : ℝ) := lt_of_lt_of_le hcn h1
    have h3 : (cell blk b \ Z).Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 h2)
    have h4 := abs_sum_insert_sub_le hone hQ x Z (cell blk b) h3
    have h5 : ∑ y ∈ cell blk b \ Z, (D (insert y Z) - D Z) =
        ∑ y ∈ cell blk b \ Z, (offAccQ Q₁ Q₂ x (insert y Z) - offAccQ Q₁ Q₂ x Z) :=
      Finset.sum_congr rfl fun y _ => by rw [hD, hD, sub_sub_sub_cancel_right]
    rw [h5]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ h2.le)
    rw [hε]
    exact div_le_div_of_nonneg_left hK.le hs0 (Real.sqrt_le_sqrt h1)
  -- the sets with given numbers of sites in the blocks
  obtain ⟨ty, hty⟩ : ∃ ty : Finset (Fin n) → Fin m → ℕ, ∀ Z b, ty Z b = (Z ∩ cell blk b).card := ⟨_, fun _ _ => rfl⟩
  have hfib : ∀ k ∈ Finset.univ.image ty, |∑ Z ∈ Finset.univ.filter (fun Z => ty Z = k), p Z * D Z| ≤
      ∑ Z ∈ Finset.univ.filter (fun Z => ty Z = k), p Z * (ν * √(n : ℝ) * ε) := by
    intro k hk
    obtain ⟨Z₀, _, hZ₀⟩ := Finset.mem_image.1 hk
    have h1 : Finset.univ.filter (fun Z => ty Z = k) = ofType blk k := by
      ext Z
      rw [Finset.mem_filter, mem_ofType]
      exact ⟨fun h2 b => (hty Z b).symm.trans (congrFun h2.2 b),
        fun h2 => ⟨Finset.mem_univ Z, funext fun b => (hty Z b).trans (h2 b)⟩⟩
    have h2 : ∀ Z ∈ ofType blk k, p Z = p Z₀ := fun Z hZ => hconst Z Z₀ fun b => by
      rw [mem_ofType.1 hZ b, ← hty Z₀ b, hZ₀]
    have h3 : ∑ b, k b = Z₀.card := by
      rw [← sum_card_inter_cell blk Z₀]
      exact Finset.sum_congr rfl fun b _ => by rw [← hty Z₀ b, hZ₀]
    have h4 : ∑ Z ∈ ofType blk k, p Z * D Z = p Z₀ * ∑ Z ∈ ofType blk k, D Z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Z hZ => by rw [h2 Z hZ]
    have h5 : ∑ Z ∈ ofType blk k, p Z * (ν * √(n : ℝ) * ε) =
        p Z₀ * (ν * √(n : ℝ) * ε * ((ofType blk k).card : ℝ)) := by
      have h6 : ∀ Z ∈ ofType blk k, p Z * (ν * √(n : ℝ) * ε) = p Z₀ * (ν * √(n : ℝ) * ε) := fun Z hZ => by rw [h2 Z hZ]
      rw [Finset.sum_congr rfl h6, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h4, h5, abs_mul, abs_of_nonneg (hp Z₀)]
    by_cases h6 : p Z₀ = 0
    · rw [h6, zero_mul, zero_mul]
    · have h7 := hsmall Z₀ h6
      have h8 := abs_sum_ofType_le blk D hD0 hstep Z₀.card k h3 h7
      refine mul_le_mul_of_nonneg_left (h8.trans ?_) (hp Z₀)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 hε0) (Nat.cast_nonneg _)
  have hmaps : ∀ Z ∈ (Finset.univ : Finset (Finset (Fin n))), ty Z ∈ Finset.univ.image ty := fun Z hZ =>
    Finset.mem_image_of_mem ty hZ
  have e1 : ∑ Z, p Z * (offAccQ Q₁ Q₂ x Z - haarAccQ Q₁ Q₂ x) = ∑ Z, p Z * D Z :=
    Finset.sum_congr rfl fun Z _ => by rw [hD]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to hmaps fun Z => p Z * D Z]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hfib).trans ?_)
  rw [Finset.sum_fiberwise_of_maps_to hmaps fun Z => p Z * (ν * √(n : ℝ) * ε), ← Finset.sum_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (mul_pos hν0 hr0).le hε0) hp1).trans hC

end StrongDesign.HubGraph

end
