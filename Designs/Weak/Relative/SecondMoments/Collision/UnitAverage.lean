import Designs.Weak.Relative.SecondMoments.Collision.PathSum

/-!
# Units with chosen sites, and the average over a mixture of partitions

* `zcount Z R`, `misfits_le`: the number of sites of `R` in `Z`. Replacing the set `B` by `E` changes the number of
  misfits of a part by at most the number of its sites in `E Δ B`.
* `unitPairs F P s`: the parts of the partition `P` with their chosen sites `s`, in the order in which these sites occur
  in the list `F`. A set has at most as many cuts along the chosen sites as along `F` (`cuts_filterMap_le`).
* `innerSum q K B U`: the weight of all colourings of the units `U` at the set `B`. The set `B` can be replaced by `E` at
  the price `1/x` per site of `E Δ B` (`innerSum_le`).
* `sum_mixture_le`: the average over the mixture of the factors `1 + δ` for a site of `Z` and `1 + Y` for a site of `Z`
  that is a part by itself, if such sites are rare.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- A choice of one site in every part. -/
abbrev Choice (P : Finpartition (univ : Finset (Fin n))) : Type := ∀ R : P.parts, (R : Finset (Fin n))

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

/-! ## Parts of a partition -/

theorem part_unique (P : Finpartition (univ : Finset (Fin n))) {R R' : Finset (Fin n)} (hR : R ∈ P.parts)
    (hR' : R' ∈ P.parts) {i : Fin n} (h : i ∈ R) (h' : i ∈ R') : R = R' := by
  by_contra hne
  have hd : Disjoint R R' := P.disjoint (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hR') hne
  exact Finset.disjoint_left.1 hd h h'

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

/-! ## The cost of a site -/

/-- The cost of a site: `1 + δ` in `Z`, and a further `1 + Y` if it is a part by itself. -/
def siteFactor (δ Y : ℝ) (Z : Finset (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (i : Fin n) : ℝ :=
  if i ∈ Z then (1 + δ) * (1 + if {i} ∈ P.parts then Y else 0) else 1

/-! ## The bound for one partition -/

open Classical in
/-- The weight of all colourings of the units `U` at the set `B`. -/
def innerSum (q K : ℝ) (B : Finset (Fin n)) (U : List (Finset (Fin n))) : ℝ :=
  ∑ A : Fin U.length → Bool with (∃ i j, A i ≠ A j) ∧ Agrees B (runs (coloured U A)),
    K ^ (runs (coloured U A)).length * q⁻¹ ^ ∑ i, misfits B (U.get i) (A i)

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

end PathWeight

end BlockEquilibration.Collision

end
