import Designs.Weak.Relative.SecondMoments.Collision.PathSum

/-!
# Average over the chosen sites and over the units

Step 5 of the plan. For a mixture of unit states in which single sites are rare, the total weight of the colourings,
averaged over a uniformly random site in every unit and over the mixture, is at most `K R^(cuts F E) y^|E Δ B|` for
every set `E`, with `2 u y < 1`. The constants depend on `q` only.

* `exists_average_bound`: the statement above.
* `colourWeight_le`: the bound for one partition. Every site of `Z = E Δ B` costs a factor `(1 + δ)/x`, and a further
  factor `1 + Y` if it is a part by itself.
* `sum_unitFactor_le`: the average over the chosen site of one part. If `E` is constant on a part of at least `c` sites,
  the factor is at most `1 + Y x^c ≤ 1 + δ`; if not, its average is at most `1`.
* `sum_mixture_le`: the average over the mixture of the factors `1 + Y`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- A choice of one site in every part. -/
abbrev Choice (P : Finpartition (univ : Finset (Fin n))) : Type := ∀ R : P.parts, (R : Finset (Fin n))

/-- The parts in the order in which their chosen sites occur in `F`. -/
def unitList (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) : List (Finset (Fin n)) :=
  F.filterMap fun i => if h : ∃ R : P.parts, (s R : Fin n) = i then some (h.choose : Finset (Fin n)) else none

open Classical in
/-- The weight of all colourings of the units of `P` at the set `B`, averaged over the choice of the sites. -/
def colourWeight (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P,
    ∑ A : Fin (unitList F P s).length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured (unitList F P s) A)),
      K ^ (runs (coloured (unitList F P s) A)).length * q⁻¹ ^ ∑ i, misfits B ((unitList F P s).get i) (A i)

namespace PathWeight

/-! ## Counting sites -/

/-- The number of sites of `R` in `Z`, as a sum over `R`. -/
def zcount (Z R : Finset (Fin n)) : ℕ := ∑ i ∈ R, if i ∈ Z then 1 else 0

theorem ite_le_one (c : Prop) [Decidable c] : (if c then 1 else 0 : ℕ) ≤ 1 := by
  by_cases h : c
  · exact (ite_eq_left h).le
  · rw [ite_eq_right h]
    exact Nat.zero_le 1

theorem mem_symmDiff_of_not_iff {E B : Finset (Fin n)} {i : Fin n} (h : ¬(i ∈ E ↔ i ∈ B)) : i ∈ symmDiff E B := by
  rw [Finset.mem_symmDiff]
  by_cases h1 : i ∈ E
  · by_cases h2 : i ∈ B
    · exact absurd (iff_of_true h1 h2) h
    · exact Or.inl ⟨h1, h2⟩
  · by_cases h2 : i ∈ B
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (iff_of_false h1 h2) h

theorem misfits_le (E B R : Finset (Fin n)) (c : Bool) :
    misfits E R c ≤ misfits B R c + zcount (symmDiff E B) R := by
  unfold misfits zcount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : i ∈ symmDiff E B
  · rw [ite_eq_left h1]
    exact (ite_le_one _).trans (Nat.le_add_left _ _)
  · have h2 : i ∈ E ↔ i ∈ B := by
      by_contra h3
      exact h1 (mem_symmDiff_of_not_iff h3)
    rw [ite_eq_right h1, Nat.add_zero]
    by_cases h5 : i ∈ B ↔ c = true
    · have h6 : ¬¬(i ∈ E ↔ c = true) := fun h7 => h7 (h2.trans h5)
      rw [ite_eq_right h6]
      exact Nat.zero_le _
    · rw [ite_eq_left h5]
      exact ite_le_one _

theorem misfits_true (E R : Finset (Fin n)) : misfits E R true = (R.filter fun i => ¬i ∈ E).card := by
  unfold misfits
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  simp

theorem misfits_false (E R : Finset (Fin n)) : misfits E R false = (R.filter fun i => i ∈ E).card := by
  unfold misfits
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  simp

theorem sum_get (f : Finset (Fin n) → ℕ) (U : List (Finset (Fin n))) :
    ∑ i : Fin U.length, f (U.get i) = (U.map f).sum := by
  have h : U.map f = List.ofFn fun i : Fin U.length => f (U.get i) := by
    have h1 : (List.ofFn U.get).map f = List.ofFn fun i : Fin U.length => f (U.get i) := by
      rw [List.map_ofFn]
      rfl
    rw [List.ofFn_get] at h1
    exact h1
  rw [h, List.sum_ofFn]

/-! ## Parts of a partition -/

theorem part_unique (P : Finpartition (univ : Finset (Fin n))) {R R' : Finset (Fin n)} (hR : R ∈ P.parts)
    (hR' : R' ∈ P.parts) {i : Fin n} (h : i ∈ R) (h' : i ∈ R') : R = R' := by
  by_contra hne
  have hd : Disjoint R R' := P.disjoint (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hR') hne
  exact Finset.disjoint_left.1 hd h h'

theorem prod_parts (P : Finpartition (univ : Finset (Fin n))) (g : Fin n → ℝ) :
    ∏ R : P.parts, ∏ i ∈ (R : Finset (Fin n)), g i = ∏ i, g i := by
  have h : ∏ i ∈ P.parts.biUnion id, g i = ∏ R ∈ P.parts, ∏ i ∈ id R, g i := Finset.prod_biUnion P.disjoint
  rw [P.biUnion_parts] at h
  rw [h]
  exact Finset.prod_coe_sort P.parts fun R => ∏ i ∈ R, g i

theorem sum_zcount_parts (P : Finpartition (univ : Finset (Fin n))) (Z : Finset (Fin n)) :
    ∑ R : P.parts, zcount Z (R : Finset (Fin n)) = Z.card := by
  have h : ∑ i ∈ P.parts.biUnion id, (if i ∈ Z then 1 else 0 : ℕ) =
      ∑ R ∈ P.parts, ∑ i ∈ id R, (if i ∈ Z then 1 else 0 : ℕ) := Finset.sum_biUnion P.disjoint
  have h2 : (univ.filter fun i : Fin n => i ∈ Z) = Z := by
    ext i
    simp
  rw [P.biUnion_parts, ← Finset.card_filter, h2] at h
  rw [h]
  exact Finset.sum_coe_sort P.parts fun R => zcount Z R

/-! ## Averages over the choices -/

theorem sum_choice_prod (P : Finpartition (univ : Finset (Fin n))) (G : P.parts → Fin n → ℝ) :
    ∑ s : Choice P, ∏ R : P.parts, G R (s R : Fin n) = ∏ R : P.parts, ∑ i ∈ (R : Finset (Fin n)), G R i := by
  have h := Finset.prod_univ_sum (fun R : P.parts => (Finset.univ : Finset (R : Finset (Fin n))))
    (fun (R : P.parts) (i : (R : Finset (Fin n))) => G R (i : Fin n))
  rw [Fintype.piFinset_univ] at h
  refine h.symm.trans ?_
  exact Finset.prod_congr rfl fun R _ => Finset.sum_coe_sort (R : Finset (Fin n)) fun i => G R i

/-- The average of a product is at most the product of bounds for the averages of the factors. -/
theorem average_prod_le (P : Finpartition (univ : Finset (Fin n))) (G : P.parts → Fin n → ℝ) (H : P.parts → ℝ)
    (hG : ∀ (R : P.parts) (i : Fin n), 0 ≤ G R i) (hH : ∀ R, 0 ≤ H R)
    (h : ∀ R : P.parts, ∑ i ∈ (R : Finset (Fin n)), G R i ≤ ((R : Finset (Fin n)).card : ℝ) * H R) :
    (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P, ∏ R : P.parts, G R (s R : Fin n) ≤ ∏ R : P.parts, H R := by
  have h1 : ∑ s : Choice P, ∏ R : P.parts, G R (s R : Fin n) ≤
      (Fintype.card (Choice P) : ℝ) * ∏ R : P.parts, H R :=
    calc ∑ s : Choice P, ∏ R : P.parts, G R (s R : Fin n)
        = ∏ R : P.parts, ∑ i ∈ (R : Finset (Fin n)), G R i := sum_choice_prod P G
      _ ≤ ∏ R : P.parts, ((R : Finset (Fin n)).card : ℝ) * H R :=
          Finset.prod_le_prod₀ (fun R _ => Finset.sum_nonneg fun i _ => hG R i) fun R _ => h R
      _ = ∏ R : P.parts, ∑ i ∈ (R : Finset (Fin n)), H R :=
          Finset.prod_congr rfl fun R _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s : Choice P, ∏ R : P.parts, H R := (sum_choice_prod P fun R _ => H R).symm
      _ = (Fintype.card (Choice P) : ℝ) * ∏ R : P.parts, H R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hP : 0 ≤ ∏ R : P.parts, H R := Finset.prod_nonneg fun R _ => hH R
  by_cases h0 : (Fintype.card (Choice P) : ℝ) = 0
  · rw [h0, inv_zero, zero_mul]
    exact hP
  · calc (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P, ∏ R : P.parts, G R (s R : Fin n)
        ≤ (Fintype.card (Choice P) : ℝ)⁻¹ * ((Fintype.card (Choice P) : ℝ) * ∏ R : P.parts, H R) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = ∏ R : P.parts, H R := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-! ## The units with their chosen sites -/

/-- The part whose chosen site is `i`, together with `i`. -/
def unitPick (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) (i : Fin n) :
    Option (Finset (Fin n) × Fin n) :=
  if h : ∃ R : P.parts, (s R : Fin n) = i then some ((h.choose : Finset (Fin n)), i) else none

/-- The parts with their chosen sites, in the order of `F`. -/
def unitPairs (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) :
    List (Finset (Fin n) × Fin n) := F.filterMap (unitPick P s)

theorem choice_injective (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) {R R' : P.parts}
    (h : (s R : Fin n) = s R') : R = R' := by
  have h1 : (s R : Fin n) ∈ (R' : Finset (Fin n)) := by
    rw [h]
    exact (s R').2
  exact Subtype.ext (part_unique P R.2 R'.2 (s R).2 h1)

theorem unitPick_choice (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) (R : P.parts) :
    unitPick P s (s R) = some ((R : Finset (Fin n)), (s R : Fin n)) := by
  have hex : ∃ R' : P.parts, (s R' : Fin n) = s R := ⟨R, rfl⟩
  have h1 : hex.choose = R := choice_injective P s hex.choose_spec
  unfold unitPick
  rw [dite_eq_left hex, h1]

theorem unitPick_some (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) {i : Fin n}
    {p : Finset (Fin n) × Fin n} (h : unitPick P s i = some p) :
    (∃ R : P.parts, ((R : Finset (Fin n)), (s R : Fin n)) = p) ∧ p.2 = i := by
  unfold unitPick at h
  by_cases hex : ∃ R : P.parts, (s R : Fin n) = i
  · rw [dite_eq_left hex] at h
    have h1 : ((hex.choose : Finset (Fin n)), i) = p := Option.some.inj h
    have h2 : ((hex.choose : Finset (Fin n)), (s hex.choose : Fin n)) = ((hex.choose : Finset (Fin n)), i) :=
      congrArg (Prod.mk (hex.choose : Finset (Fin n))) hex.choose_spec
    exact ⟨⟨hex.choose, h2.trans h1⟩, (congrArg Prod.snd h1).symm⟩
  · rw [dite_eq_right hex] at h
    cases h

theorem unitPairs_perm {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) :
    (unitPairs F P s).Perm
      ((Finset.univ : Finset P.parts).toList.map fun R : P.parts => ((R : Finset (Fin n)), (s R : Fin n))) := by
  have hn1 : (unitPairs F P s).Nodup := by
    unfold unitPairs
    apply List.Nodup.filterMap _ hF.1
    intro i i' p hp hp'
    exact (unitPick_some P s hp).2.symm.trans (unitPick_some P s hp').2
  have hn2 : ((Finset.univ : Finset P.parts).toList.map
      fun R : P.parts => ((R : Finset (Fin n)), (s R : Fin n))).Nodup :=
    List.Nodup.map (fun (R R' : P.parts) h => Subtype.ext (congrArg Prod.fst h)) (Finset.nodup_toList _)
  refine (List.perm_ext_iff_of_nodup hn1 hn2).2 fun p => ?_
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 h
    obtain ⟨⟨R, hR⟩, _⟩ := unitPick_some P s hi
    exact List.mem_map.2 ⟨R, Finset.mem_toList.2 (Finset.mem_univ R), hR⟩
  · intro h
    obtain ⟨R, _, hR⟩ := List.mem_map.1 h
    exact List.mem_filterMap.2 ⟨s R, hF.2 _, (unitPick_choice P s R).trans (congrArg some hR)⟩

theorem mem_unitPairs {F : List (Fin n)} {P : Finpartition (univ : Finset (Fin n))} {s : Choice P}
    {p : Finset (Fin n) × Fin n} (h : p ∈ unitPairs F P s) : p.2 ∈ p.1 := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 h
  obtain ⟨⟨R, hR⟩, _⟩ := unitPick_some P s hi
  rw [← hR]
  exact (s R).2

theorem prod_unitPairs {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) (f : Finset (Fin n) × Fin n → ℝ) :
    ((unitPairs F P s).map f).prod = ∏ R : P.parts, f ((R : Finset (Fin n)), (s R : Fin n)) := by
  have h1 : ((unitPairs F P s).map f).prod = (((Finset.univ : Finset P.parts).toList.map
      fun R : P.parts => ((R : Finset (Fin n)), (s R : Fin n))).map f).prod := ((unitPairs_perm hF P s).map f).prod_eq
  rw [h1, List.map_map]
  exact Finset.prod_map_toList _ _

theorem sum_unitPairs {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) (f : Finset (Fin n) × Fin n → ℕ) :
    ((unitPairs F P s).map f).sum = ∑ R : P.parts, f ((R : Finset (Fin n)), (s R : Fin n)) := by
  have hp := (unitPairs_perm hF P s).map f
  have h1 : ((unitPairs F P s).map f).sum = (((Finset.univ : Finset P.parts).toList.map
      fun R : P.parts => ((R : Finset (Fin n)), (s R : Fin n))).map f).sum := by
    first
      | exact hp.sum_eq
      | exact hp.sum_nat
  rw [h1, List.map_map]
  exact Finset.sum_map_toList _ _

theorem filterMap_map {α β γ : Type*} {f : α → Option β} {g : β → γ} {h : α → Option γ}
    (H : ∀ a, (f a).map g = h a) (l : List α) : (l.filterMap f).map g = l.filterMap h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hf : f a with
    | none =>
      have h1 : h a = none := (H a).symm.trans (congrArg (Option.map g) hf)
      rw [List.filterMap_cons_none hf, List.filterMap_cons_none h1, ih]
    | some b =>
      have h1 : h a = some (g b) := (H a).symm.trans (congrArg (Option.map g) hf)
      rw [List.filterMap_cons_some hf, List.filterMap_cons_some h1, List.map_cons, ih]

theorem unitPairs_map_fst (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) :
    (unitPairs F P s).map Prod.fst = unitList F P s := by
  unfold unitPairs unitList
  have hH : ∀ i, (unitPick P s i).map Prod.fst =
      if h : ∃ R : P.parts, (s R : Fin n) = i then some (h.choose : Finset (Fin n)) else none := by
    intro i
    unfold unitPick
    by_cases hex : ∃ R : P.parts, (s R : Fin n) = i
    · rw [dite_eq_left hex, dite_eq_left hex]
      rfl
    · rw [dite_eq_right hex, dite_eq_right hex]
      rfl
  exact filterMap_map hH F

theorem sum_zcount_unitList {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) (Z : Finset (Fin n)) :
    ∑ i : Fin (unitList F P s).length, zcount Z ((unitList F P s).get i) = Z.card := by
  rw [sum_get (zcount Z) (unitList F P s), ← unitPairs_map_fst F P s, List.map_map]
  exact (sum_unitPairs hF P s (zcount Z ∘ Prod.fst)).trans (sum_zcount_parts P Z)

theorem length_unitList {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) : (unitList F P s).length = Fintype.card P.parts := by
  rw [← unitPairs_map_fst F P s, List.length_map, (unitPairs_perm hF P s).length_eq, List.length_map,
    Finset.length_toList, Finset.card_univ]

/-! ## Changes of `E` along the chosen sites -/

theorem cuts_skip (a b : Fin n) (F : List (Fin n)) (E : Finset (Fin n)) : cuts (a :: F) E ≤ cuts (a :: b :: F) E := by
  rcases F with _ | ⟨d, F⟩
  · exact Nat.zero_le _
  · have key : (if a ∈ E ↔ d ∈ E then 0 else 1 : ℕ) ≤
        (if a ∈ E ↔ b ∈ E then 0 else 1) + (if b ∈ E ↔ d ∈ E then 0 else 1) := by
      by_cases h1 : a ∈ E ↔ b ∈ E
      · by_cases h2 : b ∈ E ↔ d ∈ E
        · rw [ite_eq_left (h1.trans h2)]
          exact Nat.zero_le _
        · have h3 : ¬(a ∈ E ↔ d ∈ E) := fun h => h2 (h1.symm.trans h)
          rw [ite_eq_right h2, ite_eq_right h3]
          exact Nat.le_add_left _ _
      · rw [ite_eq_right h1]
        refine le_trans ?_ (Nat.le_add_right _ _)
        by_cases h3 : a ∈ E ↔ d ∈ E
        · rw [ite_eq_left h3]
          exact Nat.zero_le _
        · exact (ite_eq_right h3).le
    rw [cuts_cons_cons a d F E, cuts_cons_cons a b (d :: F) E, cuts_cons_cons b d F E, ← Nat.add_assoc]
    exact Nat.add_le_add_right key _

theorem cuts_tail (b : Fin n) (F : List (Fin n)) (E : Finset (Fin n)) : cuts F E ≤ cuts (b :: F) E := by
  rcases F with _ | ⟨d, F⟩
  · exact Nat.zero_le _
  · rw [cuts_cons_cons b d F E]
    exact Nat.le_add_left _ _

theorem cuts_filterMap_cons_le {β : Type} {f : Fin n → Option (β × Fin n)} (hf : ∀ i p, f i = some p → p.2 = i)
    (E : Finset (Fin n)) (F : List (Fin n)) :
    ∀ a, cuts (a :: (F.filterMap f).map Prod.snd) E ≤ cuts (a :: F) E := by
  induction F with
  | nil =>
    intro a
    exact le_rfl
  | cons b F ih =>
    intro a
    cases hb : f b with
    | none =>
      rw [List.filterMap_cons_none hb]
      exact (ih a).trans (cuts_skip a b F E)
    | some p =>
      rw [List.filterMap_cons_some hb, List.map_cons, hf b p hb, cuts_cons_cons a b _ E, cuts_cons_cons a b F E]
      exact Nat.add_le_add_left (ih b) _

theorem cuts_filterMap_le {β : Type} {f : Fin n → Option (β × Fin n)} (hf : ∀ i p, f i = some p → p.2 = i)
    (E : Finset (Fin n)) (F : List (Fin n)) : cuts ((F.filterMap f).map Prod.snd) E ≤ cuts F E := by
  induction F with
  | nil => exact le_rfl
  | cons b F ih =>
    cases hb : f b with
    | none =>
      rw [List.filterMap_cons_none hb]
      exact ih.trans (cuts_tail b F E)
    | some p =>
      rw [List.filterMap_cons_some hb, List.map_cons, hf b p hb]
      exact cuts_filterMap_cons_le hf E F b

/-! ## The factor of one unit, averaged over its site -/

theorem unitFactor_nonneg {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) (E B R : Finset (Fin n)) (s : Fin n) :
    0 ≤ unitFactor x Y E B R s := by
  unfold unitFactor
  split_ifs
  · exact zero_le_one
  · exact add_nonneg (pow_nonneg hx _) (mul_nonneg hY (pow_nonneg hx _))

theorem mul_pow_le {x w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 1 ≤ w) (hxw : x * w = w - 1) (k : ℕ) :
    (k : ℝ) * x ^ k ≤ w := by
  have h : ∀ k : ℕ, (k : ℝ) * x ^ k ≤ w * (1 - x ^ k) := by
    intro k
    induction k with
    | zero =>
      exact le_of_eq (by rw [pow_zero, Nat.cast_zero, zero_mul, sub_self, mul_zero])
    | succ k ih =>
      have hp1 : x ^ k ≤ 1 := pow_le_one₀ hx0.le hx1.le
      have hp0 : 0 ≤ x ^ k := pow_nonneg hx0.le k
      have h1 : x * x ^ k ≤ 1 * 1 := mul_le_mul hx1.le hp1 hp0 zero_le_one
      have e1 : x * ((k : ℝ) * x ^ k) ≤ x * (w * (1 - x ^ k)) := mul_le_mul_of_nonneg_left ih hx0.le
      have e2 : x * (w * (1 - x ^ k)) = (w - 1) * (1 - x ^ k) := by rw [← mul_assoc, hxw]
      have e3 : w * (1 - x * x ^ k) = w - (w - 1) * x ^ k := by
        rw [← hxw]
        ring
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      calc ((k : ℝ) + 1) * (x * x ^ k) = x * ((k : ℝ) * x ^ k) + x * x ^ k := by ring
        _ ≤ (w - 1) * (1 - x ^ k) + x * x ^ k := by linarith only [e1, e2]
        _ ≤ w - (w - 1) * x ^ k := by linarith only [h1]
        _ = w * (1 - x * x ^ k) := e3.symm
  have h2 : 0 ≤ w * x ^ k := mul_nonneg (by linarith only [hw]) (pow_nonneg hx0.le k)
  linarith only [h k, h2]

/-- The average over a unit on which `E` is not constant, `a` sites in `E` and `b` sites outside. -/
theorem nonconstant_real {x w Y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 1 ≤ w) (hxw : x * w = w - 1) (hY : 0 ≤ Y)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 2 * Y * w ^ 2 ≤ (a : ℝ) + b) :
    (a : ℝ) * (x ^ b + Y * x ^ a) + b * (x ^ a + Y * x ^ b) ≤ (a : ℝ) + b := by
  have h1 : (a : ℝ) * x ^ b ≤ a * x :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0.le hx1.le (by omega)) (Nat.cast_nonneg a)
  have h2 : (b : ℝ) * x ^ a ≤ b * x :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0.le hx1.le (by omega)) (Nat.cast_nonneg b)
  have h3 : Y * ((a : ℝ) * x ^ a) ≤ Y * w := mul_le_mul_of_nonneg_left (mul_pow_le hx0 hx1 hw hxw a) hY
  have h4 : Y * ((b : ℝ) * x ^ b) ≤ Y * w := mul_le_mul_of_nonneg_left (mul_pow_le hx0 hx1 hw hxw b) hY
  have h5 : 2 * Y * w ^ 2 * (1 - x) ≤ ((a : ℝ) + b) * (1 - x) :=
    mul_le_mul_of_nonneg_right hc (by linarith only [hx1])
  have h6 : w * (1 - x) = 1 := by linear_combination (-1 : ℝ) * hxw
  have h7 : 2 * Y * w ^ 2 * (1 - x) = 2 * (Y * w) := by
    calc 2 * Y * w ^ 2 * (1 - x) = 2 * (Y * w) * (w * (1 - x)) := by ring
      _ = 2 * (Y * w) := by rw [h6, mul_one]
  calc (a : ℝ) * (x ^ b + Y * x ^ a) + b * (x ^ a + Y * x ^ b)
      = a * x ^ b + b * x ^ a + (Y * (a * x ^ a) + Y * (b * x ^ b)) := by ring
    _ ≤ a * x + b * x + (Y * w + Y * w) := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = ((a : ℝ) + b) * x + 2 * Y * w ^ 2 * (1 - x) := by
        rw [h7]
        ring
    _ ≤ ((a : ℝ) + b) * x + ((a : ℝ) + b) * (1 - x) := add_le_add le_rfl h5
    _ = (a : ℝ) + b := by ring

theorem one_le_one_add_ite {Y : ℝ} (hY : 0 ≤ Y) (p : Prop) [Decidable p] : 1 ≤ 1 + (if p then Y else 0) := by
  have h : 0 ≤ (if p then Y else 0) := by
    split_ifs
    · exact hY
    · exact le_rfl
  linarith only [h]

/-- The cost of a site: `1 + δ` in `Z`, and a further `1 + Y` if it is a part by itself. -/
def siteFactor (δ Y : ℝ) (Z : Finset (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (i : Fin n) : ℝ :=
  if i ∈ Z then (1 + δ) * (1 + if {i} ∈ P.parts then Y else 0) else 1

theorem one_le_siteFactor {δ Y : ℝ} (hδ : 0 ≤ δ) (hY : 0 ≤ Y) (Z : Finset (Fin n))
    (P : Finpartition (univ : Finset (Fin n))) (i : Fin n) : 1 ≤ siteFactor δ Y Z P i := by
  unfold siteFactor
  by_cases h : i ∈ Z
  · rw [ite_eq_left h]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hδ]) (one_le_one_add_ite hY _)
  · exact (ite_eq_right h).ge

/-- **Average over the site of one unit.** -/
theorem sum_unitFactor_le {x w Y δ : ℝ} {c : ℕ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 1 ≤ w) (hxw : x * w = w - 1)
    (hY : 0 ≤ Y) (hδ : 0 ≤ δ) (hc1 : 2 * Y * w ^ 2 ≤ c) (hc2 : Y * x ^ c ≤ δ)
    (P : Finpartition (univ : Finset (Fin n))) (E B : Finset (Fin n)) {R : Finset (Fin n)} (hR : R ∈ P.parts)
    (hcard : R.card = 1 ∨ c ≤ R.card) :
    ∑ i ∈ R, unitFactor x Y E B R i ≤ (R.card : ℝ) * ∏ i ∈ R, siteFactor δ Y (symmDiff E B) P i := by
  have hG : 1 ≤ ∏ i ∈ R, siteFactor δ Y (symmDiff E B) P i :=
    Finset.one_le_prod₀ fun i _ => one_le_siteFactor hδ hY (symmDiff E B) P i
  have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hRG : (R.card : ℝ) ≤ (R.card : ℝ) * ∏ i ∈ R, siteFactor δ Y (symmDiff E B) P i :=
    le_mul_of_one_le_right hR0 hG
  by_cases hE : ∀ i ∈ R, ∀ j ∈ R, (i ∈ E ↔ j ∈ E)
  · by_cases hB : ∀ i ∈ R, (i ∈ E ↔ i ∈ B)
    · have h1 : ∑ i ∈ R, unitFactor x Y E B R i = ∑ _i ∈ R, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have h2 : ∀ j ∈ R, (j ∈ E ↔ i ∈ E) ∧ (j ∈ E ↔ j ∈ B) := fun j hj => ⟨hE j hj i hi, hB j hj⟩
        unfold unitFactor
        exact ite_eq_left h2
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hRG
    · obtain ⟨z, hz, hzB⟩ : ∃ z ∈ R, ¬(z ∈ E ↔ z ∈ B) := by
        by_contra h
        refine hB fun i hi => ?_
        by_contra h2
        exact h ⟨i, hi, h2⟩
      have hzZ : z ∈ symmDiff E B := mem_symmDiff_of_not_iff hzB
      have hF : ∀ i ∈ R, unitFactor x Y E B R i = 1 + Y * x ^ R.card := by
        intro i hi
        have h0 : misfits E R (decide (i ∈ E)) = 0 := by
          unfold misfits
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hn
          exact hn ((hE j hj i hi).trans decide_eq_true_iff.symm)
        have h1 : misfits E R (!decide (i ∈ E)) = R.card := by
          unfold misfits
          refine congrArg Finset.card (Finset.filter_eq_self.2 fun j hj hn => ?_)
          exact not_iff_not_decide E i ((hE j hj i hi).symm.trans hn)
        have h2 : ¬∀ j ∈ R, (j ∈ E ↔ i ∈ E) ∧ (j ∈ E ↔ j ∈ B) := fun h => hzB (h z hz).2
        unfold unitFactor
        rw [ite_eq_right h2, h0, h1, pow_zero]
      have hz1 : 1 + Y * x ^ R.card ≤ siteFactor δ Y (symmDiff E B) P z := by
        unfold siteFactor
        rw [ite_eq_left hzZ]
        rcases hcard with h1 | h1
        · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
          have hzr : z = r := by
            rw [hr] at hz
            exact Finset.mem_singleton.1 hz
          have h2 : {z} ∈ P.parts := by
            rw [hzr, ← hr]
            exact hR
          rw [ite_eq_left h2, h1, pow_one]
          have h3 : Y * x ≤ Y * 1 := mul_le_mul_of_nonneg_left hx1.le hY
          have h4 : 1 + Y ≤ (1 + δ) * (1 + Y) :=
            le_mul_of_one_le_left (by linarith only [hY]) (by linarith only [hδ])
          linarith only [h3, h4]
        · have h2 : Y * x ^ R.card ≤ Y * x ^ c :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1.le h1) hY
          have h3 : 1 ≤ 1 + (if {z} ∈ P.parts then Y else 0) := one_le_one_add_ite hY _
          have h5 : 1 + δ ≤ (1 + δ) * (1 + (if {z} ∈ P.parts then Y else 0)) :=
            le_mul_of_one_le_right (by linarith only [hδ]) h3
          linarith only [h2, h5, hc2]
      have hz2 : siteFactor δ Y (symmDiff E B) P z ≤ ∏ i ∈ R, siteFactor δ Y (symmDiff E B) P i := by
        rw [← Finset.mul_prod_erase R _ hz]
        refine le_mul_of_one_le_right ?_
          (Finset.one_le_prod₀ fun i _ => one_le_siteFactor hδ hY (symmDiff E B) P i)
        exact zero_le_one.trans (one_le_siteFactor hδ hY (symmDiff E B) P z)
      rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hz1.trans hz2) hR0
  · obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ R, ∃ j ∈ R, ¬(i ∈ E ↔ j ∈ E) := by
      by_contra h
      refine hE fun i hi j hj => ?_
      by_contra h2
      exact h ⟨i, hi, j, hj, h2⟩
    obtain ⟨k, hk, hkE⟩ : ∃ k ∈ R, k ∈ E := by
      by_cases h1 : i ∈ E
      · exact ⟨i, hi, h1⟩
      · by_cases h2 : j ∈ E
        · exact ⟨j, hj, h2⟩
        · exact absurd (iff_of_false h1 h2) hij
    obtain ⟨l, hl, hlE⟩ : ∃ l ∈ R, l ∉ E := by
      by_cases h1 : i ∈ E
      · by_cases h2 : j ∈ E
        · exact absurd (iff_of_true h1 h2) hij
        · exact ⟨j, hj, h2⟩
      · exact ⟨i, hi, h1⟩
    have ha : 1 ≤ misfits E R false := by
      rw [misfits_false]
      exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, hkE⟩⟩
    have hb : 1 ≤ misfits E R true := by
      rw [misfits_true]
      exact Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hlE⟩⟩
    have hab : misfits E R false + misfits E R true = R.card := by
      rw [misfits_false, misfits_true]
      exact Finset.card_filter_add_card_filter_not (s := R) (fun m => m ∈ E)
    have habR : (misfits E R false : ℝ) + misfits E R true = R.card := by
      rw [← hab, Nat.cast_add]
    have hcR : c ≤ R.card := by
      rcases hcard with h1 | h1
      · omega
      · exact h1
    have hF : ∀ m ∈ R, unitFactor x Y E B R m =
        if m ∈ E then x ^ misfits E R true + Y * x ^ misfits E R false
        else x ^ misfits E R false + Y * x ^ misfits E R true := by
      intro m _
      have h1 : ¬∀ i' ∈ R, (i' ∈ E ↔ m ∈ E) ∧ (i' ∈ E ↔ i' ∈ B) := fun h =>
        hij ((h i hi).1.trans (h j hj).1.symm)
      unfold unitFactor
      rw [ite_eq_right h1]
      by_cases h2 : m ∈ E
      · have h3 : decide (m ∈ E) = true := decide_eq_true h2
        rw [ite_eq_left h2, h3, Bool.not_true]
      · have h3 : decide (m ∈ E) = false := decide_eq_false h2
        rw [ite_eq_right h2, h3, Bool.not_false]
    have hc3 : 2 * Y * w ^ 2 ≤ (misfits E R false : ℝ) + misfits E R true := by
      rw [habR]
      exact hc1.trans (Nat.cast_le.2 hcR)
    have h4 := nonconstant_real hx0 hx1 hw hxw hY ha hb hc3
    have h5 : ∑ m ∈ R, unitFactor x Y E B R m =
        (misfits E R false : ℝ) * (x ^ misfits E R true + Y * x ^ misfits E R false) +
          misfits E R true * (x ^ misfits E R false + Y * x ^ misfits E R true) := by
      rw [Finset.sum_congr rfl hF, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ← misfits_false E R, ← misfits_true E R]
    rw [h5]
    exact (h4.trans habR.le).trans hRG

/-! ## The bound for one partition -/

open Classical in
/-- The weight of all colourings of the units `U` at the set `B`. -/
def innerSum (q K : ℝ) (B : Finset (Fin n)) (U : List (Finset (Fin n))) : ℝ :=
  ∑ A : Fin U.length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A)),
    K ^ (runs (coloured U A)).length * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i)

theorem colourWeight_eq (q K : ℝ) (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n)))
    (B : Finset (Fin n)) :
    colourWeight q K F P B = (Fintype.card (Choice P) : ℝ)⁻¹ * ∑ s : Choice P, innerSum q K B (unitList F P s) := rfl

/-- The set `B` is replaced by `E` at the price `1/x` per site of `E Δ B`. -/
theorem innerSum_le {q K x : ℝ} (hq0 : 0 ≤ q⁻¹) (hqx : q⁻¹ ≤ x) (hx0 : 0 < x) (hx1 : x < 1) (hK : 0 ≤ K)
    (E B : Finset (Fin n)) (U : List (Finset (Fin n))) {N : ℕ}
    (hN : ∑ i : Fin U.length, zcount (symmDiff E B) (U.get i) = N) :
    innerSum q K B U ≤ x⁻¹ ^ N * colourSum x K E B U := by
  have hv : 0 ≤ x⁻¹ ^ N := pow_nonneg (inv_nonneg.2 hx0.le) N
  unfold innerSum colourSum
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun A _ => ?_
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, m = ∑ i, misfits E (U.get i) (A i) := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' = ∑ i, misfits B (U.get i) (A i) := ⟨_, rfl⟩
    have h1 : m ≤ m' + N := by
      rw [hm, hm', ← hN, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => misfits_le E B (U.get i) (A i)
    have e1 : q⁻¹ ^ m' ≤ x ^ m' := pow_le_pow_left₀ hq0 hqx m'
    have e2 : x ^ (m' + N) ≤ x ^ m := pow_le_pow_of_le_one hx0.le hx1.le h1
    have e3 : x⁻¹ ^ N * x ^ (m' + N) = x ^ m' :=
      calc x⁻¹ ^ N * x ^ (m' + N) = x ^ m' * (x⁻¹ * x) ^ N := by
            rw [pow_add, mul_pow]
            ring
        _ = x ^ m' := by rw [inv_mul_cancel₀ hx0.ne', one_pow, mul_one]
    have e4 : q⁻¹ ^ m' ≤ x⁻¹ ^ N * x ^ m :=
      calc q⁻¹ ^ m' ≤ x ^ m' := e1
        _ = x⁻¹ ^ N * x ^ (m' + N) := e3.symm
        _ ≤ x⁻¹ ^ N * x ^ m := mul_le_mul_of_nonneg_left e2 hv
    have e5 : colourTerm x K E B (coloured U A) = K ^ (runs (coloured U A)).length * x ^ m := by
      unfold colourTerm
      rw [ite_eq_left h.2, misfitSum_coloured, hm]
    rw [e5, ← hm']
    calc K ^ (runs (coloured U A)).length * q⁻¹ ^ m'
        ≤ K ^ (runs (coloured U A)).length * (x⁻¹ ^ N * x ^ m) := mul_le_mul_of_nonneg_left e4 (pow_nonneg hK _)
      _ = x⁻¹ ^ N * (K ^ (runs (coloured U A)).length * x ^ m) := by ring
  · exact mul_nonneg hv (colourTerm_nonneg hx0.le hK E B _)

open Classical in
/-- With the set of all sites as a part there is only one unit, and no colouring that is not constant. -/
theorem innerSum_eq_zero (q K : ℝ) (B : Finset (Fin n)) (U : List (Finset (Fin n))) (hU : U.length ≤ 1) :
    innerSum q K B U = 0 := by
  unfold innerSum
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨i, j, hij⟩ := (Finset.mem_filter.1 hA).2.1
  have h : i = j := Fin.ext (by have h1 := i.isLt; have h2 := j.isLt; omega)
  exact absurd (congrArg A h) hij

/-- **The bound for one partition.** -/
theorem colourWeight_le {q K x w δ : ℝ} {c : ℕ} (hq0 : 0 ≤ q⁻¹) (hqx : q⁻¹ ≤ x) (hx0 : 0 < x) (hx1 : x < 1)
    (hK : 1 ≤ K) (hw : 1 ≤ w) (hxw : x * w = w - 1) (hδ : 0 ≤ δ) (hc1 : 2 * (K ^ 2 * w ^ 2) * w ^ 2 ≤ c)
    (hc2 : K ^ 2 * w ^ 2 * x ^ c ≤ δ) {F : List (Fin n)} (hF : IsOrder F)
    (P : Finpartition (univ : Finset (Fin n))) (hP : ∀ R ∈ P.parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ)
    (E B : Finset (Fin n)) :
    colourWeight q K F P B ≤ x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts F E) *
      ∏ i, siteFactor δ (K ^ 2 * w ^ 2) (symmDiff E B) P i := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hY : 0 ≤ K ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg K) (sq_nonneg w)
  have hR1 : 1 ≤ K * (1 + K ^ 2 * w ^ 2) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by linarith only [hY]))
  have hR0 : 0 ≤ K * (1 + K ^ 2 * w ^ 2) ^ 2 := by linarith only [hR1]
  have hv : 0 ≤ x⁻¹ ^ (symmDiff E B).card := pow_nonneg (inv_nonneg.2 hx0.le) _
  have hC : 0 ≤ x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts F E) :=
    mul_nonneg hv (mul_nonneg hK0 (pow_nonneg hR0 _))
  have hS : ∀ i, 0 ≤ siteFactor δ (K ^ 2 * w ^ 2) (symmDiff E B) P i := fun i =>
    zero_le_one.trans (one_le_siteFactor hδ hY (symmDiff E B) P i)
  rw [colourWeight_eq]
  by_cases huniv : (univ : Finset (Fin n)) ∈ P.parts
  · have h0 : ∀ s : Choice P, innerSum q K B (unitList F P s) = 0 := by
      intro s
      refine innerSum_eq_zero q K B _ ?_
      rw [length_unitList hF P s]
      have h1 : ∀ R : P.parts, (R : Finset (Fin n)) = univ := fun R =>
        part_unique P R.2 huniv (s R).2 (Finset.mem_univ _)
      exact Fintype.card_le_one_iff.2 fun R R' => Subtype.ext ((h1 R).trans (h1 R').symm)
    rw [Finset.sum_eq_zero fun s _ => h0 s, mul_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ => hS i)
  · have hP2 : ∀ R ∈ P.parts, R.card = 1 ∨ c ≤ R.card := by
      intro R hR
      rcases hP R hR with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hR (by rw [h]; exact huniv)
    have h1 : ∀ s : Choice P, innerSum q K B (unitList F P s) ≤
        x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts F E) *
          ∏ R : P.parts, unitFactor x (K ^ 2 * w ^ 2) E B (R : Finset (Fin n)) (s R : Fin n) := by
      intro s
      have hprod : 0 ≤ ∏ R : P.parts, unitFactor x (K ^ 2 * w ^ 2) E B (R : Finset (Fin n)) (s R : Fin n) :=
        Finset.prod_nonneg fun R _ => unitFactor_nonneg hx0.le hY E B _ _
      have e1 := innerSum_le hq0 hqx hx0 hx1 hK0 E B (unitList F P s) (sum_zcount_unitList hF P s (symmDiff E B))
      have e2 := colourSum_le hx0 hx1 hK hw hxw E B (unitPairs F P s) fun u hu => mem_unitPairs hu
      rw [unitPairs_map_fst F P s,
        prod_unitPairs hF P s fun p => unitFactor x (K ^ 2 * w ^ 2) E B p.1 p.2] at e2
      have e3 : cuts ((unitPairs F P s).map Prod.snd) E ≤ cuts F E :=
        cuts_filterMap_le (f := unitPick P s) (fun i p hp => (unitPick_some P s hp).2) E F
      have e4 : (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts ((unitPairs F P s).map Prod.snd) E ≤
          (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts F E := pow_le_pow_right₀ hR1 e3
      have e5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 hprod) hK0
      refine (e1.trans (mul_le_mul_of_nonneg_left (e2.trans e5) hv)).trans (le_of_eq ?_)
      have key : ∀ a b c d : ℝ, a * (b * (c * d)) = a * (b * c) * d := fun a b c d => by ring
      exact key _ _ _ _
    have h2 : (Fintype.card (Choice P) : ℝ)⁻¹ *
        ∑ s : Choice P, ∏ R : P.parts, unitFactor x (K ^ 2 * w ^ 2) E B (R : Finset (Fin n)) (s R : Fin n) ≤
          ∏ i, siteFactor δ (K ^ 2 * w ^ 2) (symmDiff E B) P i := by
      rw [← prod_parts P fun i => siteFactor δ (K ^ 2 * w ^ 2) (symmDiff E B) P i]
      exact average_prod_le P (fun R i => unitFactor x (K ^ 2 * w ^ 2) E B (R : Finset (Fin n)) i)
        (fun R => ∏ i ∈ (R : Finset (Fin n)), siteFactor δ (K ^ 2 * w ^ 2) (symmDiff E B) P i)
        (fun R i => unitFactor_nonneg hx0.le hY E B _ i) (fun R => Finset.prod_nonneg fun i _ => hS i)
        (fun R => sum_unitFactor_le hx0 hx1 hw hxw hY hδ hc1 hc2 P E B R.2 (hP2 _ R.2))
    have h3 : ∑ s : Choice P, innerSum q K B (unitList F P s) ≤
        x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w ^ 2) ^ 2) ^ cuts F E) *
          ∑ s : Choice P, ∏ R : P.parts, unitFactor x (K ^ 2 * w ^ 2) E B (R : Finset (Fin n)) (s R : Fin n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => h1 s
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card (Choice P))))
    refine h4.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hC))
    exact mul_left_comm _ _ _

/-! ## The average over the mixture -/

theorem prod_siteFactor (δ Y : ℝ) (Z : Finset (Fin n)) (P : Finpartition (univ : Finset (Fin n))) :
    ∏ i, siteFactor δ Y Z P i =
      (1 + δ) ^ Z.card * ∑ S ∈ Z.powerset, ∏ i ∈ S, if {i} ∈ P.parts then Y else 0 := by
  have h1 : ∏ i, siteFactor δ Y Z P i = ∏ i ∈ Z, (1 + δ) * (1 + if {i} ∈ P.parts then Y else 0) := by
    unfold siteFactor
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]

/-- **Average over the mixture.** Sites that are parts by themselves are rare. -/
theorem sum_mixture_le {δ Y η : ℝ} (hδ : 0 ≤ δ) (hY : 0 ≤ Y) {Ω : Type} [Fintype Ω] (W : Ω → ℝ)
    (P : Ω → Finpartition (univ : Finset (Fin n)))
    (hη : ∀ Z : Finset (Fin n), ∑ ω with ∀ z ∈ Z, {z} ∈ (P ω).parts, W ω ≤ η ^ Z.card) (Z : Finset (Fin n)) :
    ∑ ω, W ω * ∏ i, siteFactor δ Y Z (P ω) i ≤ ((1 + δ) * (1 + Y * η)) ^ Z.card := by
  have h1 : ∀ S : Finset (Fin n), ∑ ω, W ω * ∏ i ∈ S, (if {i} ∈ (P ω).parts then Y else 0) ≤ (Y * η) ^ S.card := by
    intro S
    have h2 := hη S
    rw [Finset.sum_filter] at h2
    have h3 : ∑ ω, W ω * ∏ i ∈ S, (if {i} ∈ (P ω).parts then Y else 0) =
        Y ^ S.card * ∑ ω, if ∀ z ∈ S, {z} ∈ (P ω).parts then W ω else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : ∀ z ∈ S, {z} ∈ (P ω).parts
      · have h6 : ∏ i ∈ S, (if {i} ∈ (P ω).parts then Y else 0) = Y ^ S.card := by
          rw [Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi), Finset.prod_const]
        rw [ite_eq_left h, h6]
        exact mul_comm _ _
      · obtain ⟨z, hz, hz2⟩ : ∃ z ∈ S, {z} ∉ (P ω).parts := by
          by_contra h4
          refine h fun z hz => ?_
          by_contra h5
          exact h4 ⟨z, hz, h5⟩
        have h6 : ∏ i ∈ S, (if {i} ∈ (P ω).parts then Y else 0) = 0 :=
          Finset.prod_eq_zero hz (ite_eq_right hz2)
        rw [ite_eq_right h, h6, mul_zero, mul_zero]
    rw [h3, mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hY _)
  have h4 : ∑ ω, W ω * ∏ i, siteFactor δ Y Z (P ω) i =
      (1 + δ) ^ Z.card * ∑ S ∈ Z.powerset, ∑ ω, W ω * ∏ i ∈ S, (if {i} ∈ (P ω).parts then Y else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [prod_siteFactor, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  have h5 : ∑ S ∈ Z.powerset, (Y * η) ^ S.card = (1 + Y * η) ^ Z.card := by
    have h6 : ∏ _i ∈ Z, (1 + Y * η) = ∑ S ∈ Z.powerset, ∏ _i ∈ S, Y * η := by rw [Finset.prod_one_add]
    rw [Finset.prod_const] at h6
    rw [h6]
    exact Finset.sum_congr rfl fun S _ => (Finset.prod_const _).symm
  rw [h4, mul_pow, ← h5]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => h1 S) (pow_nonneg (by linarith only [hδ]) _)

/-! ## The constants -/

theorem exists_rate_constants {q : ℝ} (hq : 2 ≤ q) :
    ∃ x δ : ℝ, q⁻¹ ≤ x ∧ 0 < x ∧ x < 1 ∧ 0 < δ ∧ 2 * moveRate q * (x⁻¹ * ((1 + δ) * (1 + δ))) < 1 := by
  have hq0 : 0 < q := by linarith only [hq]
  have hs : 0 < q ^ 2 + 1 := by
    have h : 0 ≤ q ^ 2 := sq_nonneg q
    linarith only [h]
  have hqq : 0 ≤ (q - 2) * q := mul_nonneg (by linarith only [hq]) hq0.le
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * moveRate q := ⟨_, rfl⟩
  have hmq : m = 2 * q / (q ^ 2 + 1) := by
    rw [hm, moveRate, mul_div_assoc]
  have hm0 : 0 < m := by
    rw [hmq]
    exact div_pos (by linarith only [hq0]) hs
  have hm1 : m < 1 := by
    rw [hmq, div_lt_one hs]
    linarith only [hqq]
  have hqm : q⁻¹ ≤ m := by
    rw [hmq, le_div_iff₀ hs]
    have h1 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
    have h2 : q⁻¹ * (q ^ 2 + 1) = q + q⁻¹ := by
      calc q⁻¹ * (q ^ 2 + 1) = q⁻¹ * q * q + q⁻¹ := by ring
        _ = q + q⁻¹ := by rw [h1, one_mul]
    have h3 : q⁻¹ ≤ 1 := by
      have h4 : 0 ≤ q⁻¹ * (q - 1) := mul_nonneg (inv_nonneg.2 hq0.le) (by linarith only [hq])
      rw [mul_sub, h1, mul_one] at h4
      linarith only [h4]
    linarith only [h2, h3, hq]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - m) / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith only [hδ, hm1]
  have hδ1 : δ ≤ 1 := by linarith only [hδ, hm0]
  have hx0 : 0 < m + 4 * δ := by linarith only [hm0, hδ0]
  have hx1 : m + 4 * δ < 1 := by linarith only [hδ, hm1]
  refine ⟨m + 4 * δ, δ, by linarith only [hqm, hδ0], hx0, hx1, hδ0, ?_⟩
  have d1 : m * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hm1.le hδ0.le
  have d2 : m * (δ * δ) ≤ 1 * (δ * δ) := mul_le_mul_of_nonneg_right hm1.le (mul_nonneg hδ0.le hδ0.le)
  have d3 : δ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hδ1 hδ0.le
  have h1 : m * ((1 + δ) * (1 + δ)) < m + 4 * δ := by
    calc m * ((1 + δ) * (1 + δ)) = m + 2 * (m * δ) + m * (δ * δ) := by ring
      _ < m + 4 * δ := by linarith only [d1, d2, d3, hδ0]
  rw [← hm]
  calc m * ((m + 4 * δ)⁻¹ * ((1 + δ) * (1 + δ))) = m * ((1 + δ) * (1 + δ)) / (m + 4 * δ) := by
        rw [div_eq_mul_inv]
        ring
    _ < 1 := (div_lt_one hx0).2 h1

end PathWeight

open PathWeight

/-- **Average.** `c`, `η`, `y`, `R` depend on `q` and `K` only. -/
theorem exists_average_bound {q K : ℝ} (hq : 2 ≤ q) (hK : 1 ≤ K) :
    ∃ (c : ℕ) (η y R : ℝ), 2 ≤ c ∧ 0 < η ∧ 1 ≤ y ∧ 2 * moveRate q * y < 1 ∧ 1 ≤ R ∧
      ∀ (n : ℕ) (F : List (Fin n)), 2 ≤ n → IsOrder F →
      ∀ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (P : Ω → Finpartition (univ : Finset (Fin n))),
        (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → (∀ ω, ∀ R ∈ (P ω).parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ) →
        (∀ Z : Finset (Fin n), ∑ ω with ∀ z ∈ Z, {z} ∈ (P ω).parts, w ω ≤ η ^ Z.card) →
        ∀ E B : Finset (Fin n), Transient B →
          ∑ ω, w ω * colourWeight q K F (P ω) B ≤ K * R ^ cuts F E * y ^ (symmDiff E B).card := by
  obtain ⟨x, δ, hqx, hx0, hx1, hδ, hy⟩ := exists_rate_constants hq
  obtain ⟨hw, hxw⟩ := inv_one_sub_facts hx0 hx1
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = (1 - x)⁻¹ := ⟨_, rfl⟩
  rw [← hw₀] at hw hxw
  have hq0 : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith only [hq])
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hY1 : 1 ≤ K ^ 2 * w₀ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) (one_le_pow₀ hw)
  have hY0 : 0 < K ^ 2 * w₀ ^ 2 := by linarith only [hY1]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hY0) hx1
  have hN2 : K ^ 2 * w₀ ^ 2 * x ^ N ≤ δ := by
    have h := (lt_div_iff₀ hY0).1 hN
    rw [mul_comm]
    exact h.le
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = max 2 (max N ⌈2 * (K ^ 2 * w₀ ^ 2) * w₀ ^ 2⌉₊) := ⟨_, rfl⟩
  have hc0 : 2 ≤ c := by
    rw [hc]
    exact le_max_left _ _
  have hcN : N ≤ c := by
    rw [hc]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hc1 : 2 * (K ^ 2 * w₀ ^ 2) * w₀ ^ 2 ≤ (c : ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    rw [hc]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hc2 : K ^ 2 * w₀ ^ 2 * x ^ c ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1.le hcN) hY0.le).trans hN2
  have hη : K ^ 2 * w₀ ^ 2 * (δ / (K ^ 2 * w₀ ^ 2)) = δ := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hY0.ne'
  have hx2 : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1.le
  have hδ1 : 1 ≤ 1 + δ := by linarith only [hδ]
  refine ⟨c, δ / (K ^ 2 * w₀ ^ 2), x⁻¹ * ((1 + δ) * (1 + δ)), K * (1 + K ^ 2 * w₀ ^ 2) ^ 2, hc0,
    div_pos hδ hY0, one_le_mul_of_one_le_of_one_le hx2 (one_le_mul_of_one_le_of_one_le hδ1 hδ1), hy,
    one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by linarith only [hY0])), ?_⟩
  intro n F _ hF Ω instΩ W P hW _ hP hrare E B _
  have hR0 : 0 ≤ K * (1 + K ^ 2 * w₀ ^ 2) ^ 2 := mul_nonneg hK0 (sq_nonneg _)
  have hC : 0 ≤ x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w₀ ^ 2) ^ 2) ^ cuts F E) :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hx0.le) _) (mul_nonneg hK0 (pow_nonneg hR0 _))
  have h1 : ∑ ω, W ω * colourWeight q K F (P ω) B ≤
      x⁻¹ ^ (symmDiff E B).card * (K * (K * (1 + K ^ 2 * w₀ ^ 2) ^ 2) ^ cuts F E) *
        ∑ ω, W ω * ∏ i, siteFactor δ (K ^ 2 * w₀ ^ 2) (symmDiff E B) (P ω) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    refine (mul_le_mul_of_nonneg_left
      (colourWeight_le hq0 hqx hx0 hx1 hK hw hxw hδ.le hc1 hc2 hF (P ω) (hP ω) E B) (hW ω)).trans (le_of_eq ?_)
    exact mul_left_comm _ _ _
  have h2 := sum_mixture_le hδ.le hY0.le W P hrare (symmDiff E B)
  rw [hη] at h2
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 hC)).trans (le_of_eq ?_)
  rw [mul_pow x⁻¹]
  have key : ∀ a b c d : ℝ, a * (b * c) * d = b * c * (a * d) := fun a b c d => by ring
  exact key _ _ _ _

end BlockEquilibration.Collision

end
