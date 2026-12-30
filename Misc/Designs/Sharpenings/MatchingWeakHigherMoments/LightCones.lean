import Misc.Designs.Sharpenings.MatchingsHoles.Tail

/-!
# Backward light cones in random perfect matchings

A list `Λ` of permutations of the sites stands for matching layers, **the last layer first**. `cone Λ i` is the set of sites
from which the site `i` can be reached at the end. `TreeOK Λ i` says that the cone is a binary tree with `2^|Λ|` different
sites. A site of `B` is *bad* if its cone is not a tree or meets the cone of another site of `B`.

## Main result

* **`listAvg_pow_badSites_le`**: `E K^b ≤ exp (K² 4^s |B|²/n)` for the number `b` of bad sites of `B` after `s` random perfect
  matchings and `K ≥ 1`. So there are few bad sites if `|B|` is at most a small constant times `n`.
-/

open Finset

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

variable {n : ℕ}

/-- The partner of the site `i` in the matching of `σ`; `i` itself if it is idle. -/
def mateSite (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if (σ⁻¹ i).val % 2 = 0 then
    if h : (σ⁻¹ i).val + 1 < n then σ ⟨(σ⁻¹ i).val + 1, h⟩ else i
  else σ ⟨(σ⁻¹ i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (σ⁻¹ i).isLt⟩

/-- The backward light cone of the site `i`. The head of the list is the last layer. -/
def cone : List (Equiv.Perm (Fin n)) → Fin n → Finset (Fin n)
  | [], i => {i}
  | σ :: Λ, i => cone Λ i ∪ cone Λ (mateSite σ i)

/-- The backward light cone of `i` is a binary tree without repeated sites. -/
def TreeOK : List (Equiv.Perm (Fin n)) → Fin n → Prop
  | [], _ => True
  | σ :: Λ, i => TreeOK Λ i ∧ TreeOK Λ (mateSite σ i) ∧ Disjoint (cone Λ i) (cone Λ (mateSite σ i))

open Classical in
/-- The sites of `B` whose cone is not a tree or meets the cone of another site of `B`. -/
def badSites (Λ : List (Equiv.Perm (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun i => ¬ (TreeOK Λ i ∧ ∀ j ∈ B, j ≠ i → Disjoint (cone Λ i) (cone Λ j))

/-- The gates of the layers `Λ` in firing order. -/
def layersOf (Λ : List (Equiv.Perm (Fin n))) : List (Edge n) := (Λ.reverse.map matchLayer).flatten

/-- The average over `s` independent uniformly random permutations. -/
def listAvg (n s : ℕ) (F : List (Equiv.Perm (Fin n)) → ℝ) : ℝ :=
  (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ τ : Fin s → Equiv.Perm (Fin n), F (List.ofFn τ)

/-- The first factor of the average is the last layer. -/
theorem listAvg_succ (s : ℕ) (F : List (Equiv.Perm (Fin n)) → ℝ) :
    listAvg n (s + 1) F = StrongKDesign.permAvg n fun σ => listAvg n s fun Λ => F (σ :: Λ) := by
  have hc : (Fintype.card (Fin (s + 1) → Equiv.Perm (Fin n)) : ℝ) =
      (n.factorial : ℝ) * (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin,
      pow_succ', Nat.cast_mul]
  have hs : ∑ τ : Fin (s + 1) → Equiv.Perm (Fin n), F (List.ofFn τ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Fin s → Equiv.Perm (Fin n), F (σ :: List.ofFn τ) := by
    rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Equiv.Perm (Fin n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  unfold listAvg StrongKDesign.permAvg
  rw [hs, hc, mul_inv, mul_assoc, ← Finset.mul_sum]

theorem listAvg_mono (s : ℕ) {F G : List (Equiv.Perm (Fin n)) → ℝ} (h : ∀ Λ, F Λ ≤ G Λ) :
    listAvg n s F ≤ listAvg n s G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => h (List.ofFn τ)) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem listAvg_const_mul (s : ℕ) (c : ℝ) (F : List (Equiv.Perm (Fin n)) → ℝ) :
    listAvg n s (fun Λ => c * F Λ) = c * listAvg n s F := by
  unfold listAvg
  rw [← Finset.mul_sum]
  ring

theorem listAvg_zero (F : List (Equiv.Perm (Fin n)) → ℝ) : listAvg n 0 F = F [] := by
  have h : ∀ τ : Fin 0 → Equiv.Perm (Fin n), F (List.ofFn τ) = F [] := fun τ => by rw [List.ofFn_zero]
  unfold listAvg
  rw [Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    pow_zero, Nat.cast_one, inv_one, one_mul, one_nsmul]

/-! ## The partner of a site -/

theorem mateSite_of_inv_eq {σ : Equiv.Perm (Fin n)} {i p : Fin n} (h : σ⁻¹ i = p) :
    mateSite σ i = if p.val % 2 = 0 then
      if h : p.val + 1 < n then σ ⟨p.val + 1, h⟩ else i
    else σ ⟨p.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ := by
  subst h
  rfl

theorem mateSite_ptA (σ : Equiv.Perm (Fin n)) (k : Fin (n / 2)) : mateSite σ (ptA σ k) = ptB σ k := by
  have hk := k.isLt
  have h0 : 2 * k.val < n := by omega
  have h1 : 2 * k.val + 1 < n := by omega
  have hp : σ⁻¹ (ptA σ k) = ⟨2 * k.val, h0⟩ := Equiv.symm_apply_apply σ _
  have h2 : (⟨2 * k.val, h0⟩ : Fin n).val % 2 = 0 := by
    show 2 * k.val % 2 = 0
    omega
  have h3 : (⟨2 * k.val, h0⟩ : Fin n).val + 1 < n := h1
  have key := mateSite_of_inv_eq hp
  rw [ite_eq_left h2, dite_eq_left h3] at key
  exact key

theorem mateSite_ptB (σ : Equiv.Perm (Fin n)) (k : Fin (n / 2)) : mateSite σ (ptB σ k) = ptA σ k := by
  have hk := k.isLt
  have h0 : 2 * k.val < n := by omega
  have h1 : 2 * k.val + 1 < n := by omega
  have hp : σ⁻¹ (ptB σ k) = ⟨2 * k.val + 1, h1⟩ := Equiv.symm_apply_apply σ _
  have h2 : ¬ (⟨2 * k.val + 1, h1⟩ : Fin n).val % 2 = 0 := by
    show ¬ (2 * k.val + 1) % 2 = 0
    omega
  have h3 : ∀ (x : Fin n), x.val = 2 * k.val → σ x = ptA σ k := fun x hx =>
    congrArg (fun y => σ y) (Fin.ext hx : x = ⟨2 * k.val, h0⟩)
  have key := mateSite_of_inv_eq hp
  rw [ite_eq_right h2] at key
  exact key.trans (h3 _ (by
    show 2 * k.val + 1 - 1 = 2 * k.val
    omega))

/-- Every site belongs to a pair of the matching. -/
theorem exists_pt (hn : Even n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ∃ k : Fin (n / 2), i = ptA σ k ∨ i = ptB σ k := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨p, hp⟩ : ∃ p, p = σ.symm i := ⟨_, rfl⟩
  have hi : i = σ p := by
    rw [hp]
    exact (Equiv.apply_symm_apply σ i).symm
  have hlt := p.isLt
  have hk : p.val / 2 < n / 2 := by omega
  refine ⟨⟨p.val / 2, hk⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one p.val with h | h
  · left
    have h1 : p = ⟨2 * (p.val / 2), by omega⟩ := Fin.ext (by
      show p.val = 2 * (p.val / 2)
      omega)
    exact hi.trans (congrArg (fun y => σ y) h1)
  · right
    have h1 : p = ⟨2 * (p.val / 2) + 1, by omega⟩ := Fin.ext (by
      show p.val = 2 * (p.val / 2) + 1
      omega)
    exact hi.trans (congrArg (fun y => σ y) h1)

theorem mateSite_mateSite (hn : Even n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : mateSite σ (mateSite σ i) = i := by
  obtain ⟨k, h | h⟩ := exists_pt hn σ i
  · rw [h, mateSite_ptA, mateSite_ptB]
  · rw [h, mateSite_ptB, mateSite_ptA]

theorem mateSite_ne (hn : Even n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : mateSite σ i ≠ i := by
  obtain ⟨k, h | h⟩ := exists_pt hn σ i
  · rw [h, mateSite_ptA]
    exact (pt_ne σ k).symm
  · rw [h, mateSite_ptB]
    exact pt_ne σ k

theorem mateSite_injective (hn : Even n) (σ : Equiv.Perm (Fin n)) : Function.Injective (mateSite σ) := fun i j h => by
  rw [← mateSite_mateSite hn σ i, h, mateSite_mateSite hn σ j]

/-- The sites of `B` whose partner is in `B`. -/
theorem card_filter_mateSite_le (hn : Even n) (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    (B.filter fun i => mateSite σ i ∈ B).card ≤ 2 * insideCount B σ := by
  have hsub : (B.filter fun i => mateSite σ i ∈ B) ⊆
      ((univ.filter fun k : Fin (n / 2) => ptA σ k ∈ B ∧ ptB σ k ∈ B).image (ptA σ)) ∪
        ((univ.filter fun k : Fin (n / 2) => ptA σ k ∈ B ∧ ptB σ k ∈ B).image (ptB σ)) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    obtain ⟨k, h | h⟩ := exists_pt hn σ i
    · rw [h] at hi1 hi2 ⊢
      rw [mateSite_ptA] at hi2
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ k, hi1, hi2⟩))
    · rw [h] at hi1 hi2 ⊢
      rw [mateSite_ptB] at hi2
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ k, hi2, hi1⟩))
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((univ.filter fun k : Fin (n / 2) => ptA σ k ∈ B ∧ ptB σ k ∈ B).image (ptA σ)).card ≤ insideCount B σ :=
    card_image_le
  have h3 : ((univ.filter fun k : Fin (n / 2) => ptA σ k ∈ B ∧ ptB σ k ∈ B).image (ptB σ)).card ≤ insideCount B σ :=
    card_image_le
  omega

/-! ## Bad sites -/

theorem mem_badSites {Λ : List (Equiv.Perm (Fin n))} {B : Finset (Fin n)} {i : Fin n} :
    i ∈ badSites Λ B ↔ i ∈ B ∧ ¬ (TreeOK Λ i ∧ ∀ j ∈ B, j ≠ i → Disjoint (cone Λ i) (cone Λ j)) := by
  classical
  unfold badSites
  exact mem_filter

/-- If a site of `B` is bad and its partner is not in `B`, then one of the two is bad for the other layers. -/
theorem bad_or_mate_bad (hn : Even n) {σ : Equiv.Perm (Fin n)} {Λ : List (Equiv.Perm (Fin n))} {B : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ badSites (σ :: Λ) B) (hm : mateSite σ i ∉ B) :
    i ∈ badSites Λ (B ∪ B.image (mateSite σ)) ∨ mateSite σ i ∈ badSites Λ (B ∪ B.image (mateSite σ)) := by
  obtain ⟨hiB, hbad⟩ := mem_badSites.1 hi
  have hi1 : i ∈ B ∪ B.image (mateSite σ) := mem_union_left _ hiB
  have hi2 : mateSite σ i ∈ B ∪ B.image (mateSite σ) := mem_union_right _ (mem_image_of_mem _ hiB)
  by_contra hno
  obtain ⟨h1, h2⟩ := not_or.1 hno
  have g1 : TreeOK Λ i ∧ ∀ j ∈ B ∪ B.image (mateSite σ), j ≠ i → Disjoint (cone Λ i) (cone Λ j) :=
    Classical.byContradiction fun h => h1 (mem_badSites.2 ⟨hi1, h⟩)
  have g2 : TreeOK Λ (mateSite σ i) ∧ ∀ j ∈ B ∪ B.image (mateSite σ), j ≠ mateSite σ i →
      Disjoint (cone Λ (mateSite σ i)) (cone Λ j) :=
    Classical.byContradiction fun h => h2 (mem_badSites.2 ⟨hi2, h⟩)
  have ht : TreeOK (σ :: Λ) i := by
    show TreeOK Λ i ∧ TreeOK Λ (mateSite σ i) ∧ Disjoint (cone Λ i) (cone Λ (mateSite σ i))
    exact ⟨g1.1, g2.1, g1.2 _ hi2 (mateSite_ne hn σ i)⟩
  refine hbad ⟨ht, fun j hj hji => ?_⟩
  have hj1 : j ∈ B ∪ B.image (mateSite σ) := mem_union_left _ hj
  have hj2 : mateSite σ j ∈ B ∪ B.image (mateSite σ) := mem_union_right _ (mem_image_of_mem _ hj)
  have n1 : j ≠ mateSite σ i := fun h => hm (by rw [← h]; exact hj)
  have n2 : mateSite σ j ≠ i := fun h => hm (by rw [← h, mateSite_mateSite hn σ j]; exact hj)
  have n3 : mateSite σ j ≠ mateSite σ i := fun h => hji (mateSite_injective hn σ h)
  show Disjoint (cone Λ i ∪ cone Λ (mateSite σ i)) (cone Λ j ∪ cone Λ (mateSite σ j))
  exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨g1.2 j hj1 hji, g1.2 _ hj2 n2⟩,
    disjoint_union_right.2 ⟨g2.2 j hj1 n1, g2.2 _ hj2 n3⟩⟩

/-- **One layer.** The bad sites are at most the sites of pairs inside `B`, and one for each bad site of `B ∪ mate B` for the
other layers. -/
theorem card_badSites_cons_le (hn : Even n) (σ : Equiv.Perm (Fin n)) (Λ : List (Equiv.Perm (Fin n)))
    (B : Finset (Fin n)) :
    (badSites (σ :: Λ) B).card ≤ 2 * insideCount B σ + (badSites Λ (B ∪ B.image (mateSite σ))).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := badSites (σ :: Λ) B) (fun i => mateSite σ i ∈ B)
  have h2 : ((badSites (σ :: Λ) B).filter fun i => mateSite σ i ∈ B).card ≤ 2 * insideCount B σ := by
    refine (card_le_card fun i hi => ?_).trans (card_filter_mateSite_le hn σ B)
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨(mem_badSites.1 hi1).1, hi2⟩
  have h3 : ((badSites (σ :: Λ) B).filter fun i => ¬ mateSite σ i ∈ B).card ≤
      (badSites Λ (B ∪ B.image (mateSite σ))).card := by
    have key : ∀ i, i ∈ ((badSites (σ :: Λ) B).filter fun i => ¬ mateSite σ i ∈ B) →
        i ∈ badSites (σ :: Λ) B ∧ i ∈ B ∧ mateSite σ i ∉ B := fun i hi =>
      ⟨(mem_filter.1 hi).1, (mem_badSites.1 (mem_filter.1 hi).1).1, (mem_filter.1 hi).2⟩
    obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin n → Fin n,
        (∀ i, i ∈ badSites Λ (B ∪ B.image (mateSite σ)) → f i = i) ∧
          ∀ i, i ∉ badSites Λ (B ∪ B.image (mateSite σ)) → f i = mateSite σ i :=
      ⟨fun i => if i ∈ badSites Λ (B ∪ B.image (mateSite σ)) then i else mateSite σ i,
        fun i h => ite_eq_left h, fun i h => ite_eq_right h⟩
    refine card_le_card_of_injOn f (fun i hi => ?_) fun i hi i' hi' h => ?_
    · obtain ⟨a0, _, a2⟩ := key i hi
      have hmem : f i ∈ badSites Λ (B ∪ B.image (mateSite σ)) := by
        by_cases hb : i ∈ badSites Λ (B ∪ B.image (mateSite σ))
        · rw [hf1 i hb]
          exact hb
        · rw [hf2 i hb]
          exact (bad_or_mate_bad hn a0 a2).resolve_left hb
      exact hmem
    · obtain ⟨_, a1, a2⟩ := key i hi
      obtain ⟨_, b1, b2⟩ := key i' hi'
      by_cases hb : i ∈ badSites Λ (B ∪ B.image (mateSite σ))
      · by_cases hb' : i' ∈ badSites Λ (B ∪ B.image (mateSite σ))
        · rwa [hf1 i hb, hf1 i' hb'] at h
        · rw [hf1 i hb, hf2 i' hb'] at h
          have h0 : mateSite σ i' ∈ B := by
            rw [← h]
            exact a1
          exact absurd h0 b2
      · by_cases hb' : i' ∈ badSites Λ (B ∪ B.image (mateSite σ))
        · rw [hf2 i hb, hf1 i' hb'] at h
          have h0 : mateSite σ i ∈ B := by
            rw [h]
            exact b1
          exact absurd h0 a2
        · rw [hf2 i hb, hf2 i' hb'] at h
          exact mateSite_injective hn σ h
  omega

/-- Without layers no site is bad. -/
theorem badSites_nil (B : Finset (Fin n)) : badSites [] B = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  have ht : TreeOK ([] : List (Equiv.Perm (Fin n))) i := by
    show True
    exact trivial
  refine (mem_badSites.1 hi).2 ⟨ht, fun j _ hji => ?_⟩
  show Disjoint ({i} : Finset (Fin n)) {j}
  exact disjoint_singleton.2 hji.symm

/-- The bound with the constant that the induction over the layers gives. -/
theorem listAvg_pow_badSites_le_aux (hn : Even n) (h2 : 2 ≤ n) {K : ℝ} (hK : 1 ≤ K) (s : ℕ) (B : Finset (Fin n)) :
    listAvg n s (fun Λ => K ^ (badSites Λ B).card) ≤
      Real.exp (K ^ 2 * ((4 ^ s - 1) / 6) * ((B.card : ℝ) ^ 2 / n)) := by
  have hn0 : (0 : ℝ) < n := by
    have h : 0 < n := by omega
    exact_mod_cast h
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  induction s generalizing B with
  | zero =>
    have e1 : K ^ 2 * (((4 : ℝ) ^ 0 - 1) / 6) * ((B.card : ℝ) ^ 2 / n) = 0 := by
      rw [pow_zero, sub_self, zero_div, mul_zero, zero_mul]
    have e2 : listAvg n 0 (fun Λ => K ^ (badSites Λ B).card) = 1 := by
      rw [listAvg_zero, badSites_nil, card_empty, pow_zero]
    rw [e1, Real.exp_zero]
    exact e2.le
  | succ s ih =>
    have h4 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
    have hc : 0 ≤ K ^ 2 * (((4 : ℝ) ^ s - 1) / 6) :=
      mul_nonneg (by linarith only [hK2]) (div_nonneg (by linarith only [h4]) (by norm_num))
    -- one layer, for a fixed permutation
    have hσ : ∀ σ : Equiv.Perm (Fin n), listAvg n s (fun Λ => K ^ (badSites (σ :: Λ) B).card) ≤
        Real.exp (K ^ 2 * ((4 ^ s - 1) / 6) * ((2 * (B.card : ℝ)) ^ 2 / n)) * (K ^ 2) ^ insideCount B σ := by
      intro σ
      have hcard : ((B ∪ B.image (mateSite σ)).card : ℝ) ≤ 2 * (B.card : ℝ) := by
        have h5 : (B ∪ B.image (mateSite σ)).card ≤ 2 * B.card := by
          have h6 := card_union_le B (B.image (mateSite σ))
          have h7 : (B.image (mateSite σ)).card ≤ B.card := card_image_le
          omega
        exact_mod_cast h5
      have h8 : listAvg n s (fun Λ => K ^ (badSites (σ :: Λ) B).card) ≤
          (K ^ 2) ^ insideCount B σ *
            listAvg n s (fun Λ => K ^ (badSites Λ (B ∪ B.image (mateSite σ))).card) := by
        rw [← listAvg_const_mul]
        refine listAvg_mono s fun Λ => ?_
        have h : K ^ (badSites (σ :: Λ) B).card ≤
            (K ^ 2) ^ insideCount B σ * K ^ (badSites Λ (B ∪ B.image (mateSite σ))).card := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hK (card_badSites_cons_le hn σ Λ B)
        exact h
      have h9 : ((B ∪ B.image (mateSite σ)).card : ℝ) ^ 2 / n ≤ (2 * (B.card : ℝ)) ^ 2 / n :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hn0.le
      have h10 := (ih (B ∪ B.image (mateSite σ))).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h9 hc))
      refine h8.trans ?_
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left h10 (pow_nonneg (by linarith only [hK2]) _)
    rw [listAvg_succ]
    refine (permAvg_mono hσ).trans ?_
    rw [permAvg_const_mul]
    refine (mul_le_mul_of_nonneg_left (permAvg_pow_insideCount_le hn h2 B hK2) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (B.card : ℝ) ^ 2 / n := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by
      rw [hv]
      positivity
    have e1 : (2 * (B.card : ℝ)) ^ 2 / n = 4 * v := by
      rw [hv]
      ring
    have e2 : (B.card : ℝ) ^ 2 / (2 * n) = v / 2 := by
      rw [hv, mul_comm (2 : ℝ) (n : ℝ), div_div]
    have e3 : K ^ 2 * (((4 : ℝ) ^ (s + 1) - 1) / 6) * v =
        K ^ 2 * (((4 : ℝ) ^ s - 1) / 6) * (4 * v) + (K ^ 2 - 1) * (v / 2) + v / 2 := by
      ring
    rw [e1, e2, ← hv, e3]
    linarith only [hv0]

/-- **Few bad sites.** -/
theorem listAvg_pow_badSites_le (hn : Even n) (h2 : 2 ≤ n) (s : ℕ) {K : ℝ} (hK : 1 ≤ K) (B : Finset (Fin n)) :
    listAvg n s (fun Λ => K ^ (badSites Λ B).card) ≤ Real.exp (K ^ 2 * 4 ^ s * (B.card : ℝ) ^ 2 / n) := by
  refine (listAvg_pow_badSites_le_aux hn h2 hK s B).trans (Real.exp_le_exp.2 ?_)
  have h4 : (0 : ℝ) ≤ 4 ^ s := by positivity
  have h5 : ((4 : ℝ) ^ s - 1) / 6 ≤ 4 ^ s := by linarith only [h4]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (sq_nonneg K)) (by positivity)

end StrongKDesign.MatchWeak

end
