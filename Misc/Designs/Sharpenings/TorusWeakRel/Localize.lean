import Misc.Designs.Sharpenings.TorusWeakRel.Rate

/-!
# A set of small diameter keeps almost the largest weight

`exists_local_set`: for every `T ≥ 1` some nonempty set of diameter `O(T²)` keeps the weight `κ b ^ T` over `T` layers,
where `b` is the decay rate.

Let `w` be the weight of the nonempty sets, `t` the total weight and `r = 2 q/(q² + 1)`. If `w ≤ β` for the sets of
small diameter, then `(1 - r) w ≤ (1 - t) β` for all sets (`local_le`), by induction on the set. If some coordinate has
a gap of length `2 T`, the two sides of the gap are independent (`run_split`), and the bound for the two parts gives the
bound for the whole. If there is no gap, then either some coordinate takes many values and `t` is small by `mass_le`, or
the diameter is small (`span_le`).
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open StrongKDesign (brickPartner setWeight)

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## A gap in a coordinate -/

private theorem abs_dirs_le {a T : ℕ} {p : (Fin D → ℤ) → Fin D → ℤ} (hp : p ∈ dirs σ a T) (x : Fin D → ℤ)
    (j : Fin D) : |p x j - x j| ≤ 1 := by
  unfold dirs at hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact abs_brickPartner_le (σ t).1 (σ t).2 x j

/-- The two sides of a gap of twice the number of layers are independent. -/
private theorem run_split {c : ℝ} {ps : List ((Fin D → ℤ) → Fin D → ℤ)} {i : Fin D}
    (hp : ∀ p ∈ ps, ∀ x, |p x i - x i| ≤ 1) {a : ℤ} {A B : Finset (Fin D → ℤ)} (hA : ∀ x ∈ A, x i ≤ a)
    (hB : ∀ x ∈ B, a + 2 * (ps.length : ℤ) < x i) {f : Finset (Fin D → ℤ) → ℝ}
    (hf : ∀ X Y, f (X ∪ Y) = f X * f Y) : run c ps f (A ∪ B) = run c ps f A * run c ps f B := by
  have hU : Reach ps fun t => {x | x i ≤ a + (t : ℤ)} := by
    intro t ht x hx
    have h1 : |ps[t] x i - x i| ≤ 1 := hp _ (List.getElem_mem ht) x
    have h2 := (abs_le.1 h1).2
    have h3 : x i ≤ a + (t : ℤ) := hx
    have h4 : x i ≤ a + ((t + 1 : ℕ) : ℤ) := by
      push_cast
      linarith only [h3]
    have h5 : ps[t] x i ≤ a + ((t + 1 : ℕ) : ℤ) := by
      push_cast
      linarith only [h2, h3]
    exact ⟨h4, h5⟩
  have hZ : Reach ps fun t => {x | a + 2 * (ps.length : ℤ) - (t : ℤ) < x i} := by
    intro t ht x hx
    have h1 : |ps[t] x i - x i| ≤ 1 := hp _ (List.getElem_mem ht) x
    have h2 := (abs_le.1 h1).1
    have h3 : a + 2 * (ps.length : ℤ) - (t : ℤ) < x i := hx
    have h4 : a + 2 * (ps.length : ℤ) - ((t + 1 : ℕ) : ℤ) < x i := by
      push_cast
      linarith only [h3]
    have h5 : a + 2 * (ps.length : ℤ) - ((t + 1 : ℕ) : ℤ) < ps[t] x i := by
      push_cast
      linarith only [h2, h3]
    exact ⟨h4, h5⟩
  refine run_union ps _ _ hU hZ (Set.disjoint_left.2 fun x hx hz => ?_) (fun X Y _ _ => hf X Y) (fun x hx => ?_)
    fun x hx => ?_
  · have h1 : x i ≤ a + (ps.length : ℤ) := hx
    have h2 : a + 2 * (ps.length : ℤ) - (ps.length : ℤ) < x i := hz
    linarith only [h1, h2]
  · have h1 : x i ≤ a := hA x (Finset.mem_coe.1 hx)
    have h2 : x i ≤ a + ((0 : ℕ) : ℤ) := by
      rw [Nat.cast_zero, add_zero]
      exact h1
    exact h2
  · have h1 : a + 2 * (ps.length : ℤ) < x i := hB x (Finset.mem_coe.1 hx)
    have h2 : a + 2 * (ps.length : ℤ) - ((0 : ℕ) : ℤ) < x i := by
      rw [Nat.cast_zero, sub_zero]
      exact h1
    exact h2

/-- The indicator of the empty set. -/
private def voidInd (A : Finset (Fin D → ℤ)) : ℝ := if A = ∅ then 1 else 0

private theorem voidInd_nonneg (A : Finset (Fin D → ℤ)) : 0 ≤ voidInd A := by
  unfold voidInd
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem voidInd_union (X Y : Finset (Fin D → ℤ)) : voidInd (X ∪ Y) = voidInd X * voidInd Y := by
  by_cases hX : X = ∅ <;> simp [voidInd, hX]

private theorem ne_add_voidInd (A : Finset (Fin D → ℤ)) : ne A + voidInd A = 1 := by
  by_cases hA : A = ∅ <;> simp [ne, voidInd, hA]

private theorem run_one_eq (c : ℝ) (ps : List ((Fin D → ℤ) → Fin D → ℤ)) (A : Finset (Fin D → ℤ)) :
    run c ps (fun _ => 1) A = run c ps ne A + run c ps voidInd A := by
  have e : (fun _ => 1 : Finset (Fin D → ℤ) → ℝ) = fun B => ne B + voidInd B :=
    funext fun B => (ne_add_voidInd B).symm
  exact (congrFun (congrArg (run c ps) e) A).trans (run_add c ps ne voidInd A)

/-- The bound `(1 - r) w ≤ (1 - t) β` passes from two independent parts to the whole. -/
private theorem split_arith {r β t w e t₁ w₁ e₁ t₂ w₂ e₂ : ℝ} (hβ : 0 ≤ β) (hw₁ : 0 ≤ w₁) (he₁ : 0 ≤ e₁)
    (hw₂ : 0 ≤ w₂) (he₂ : 0 ≤ e₂) (h₁ : t₁ ≤ 1) (h₂ : t₂ ≤ 1) (ht₁ : t₁ = w₁ + e₁) (ht₂ : t₂ = w₂ + e₂)
    (ht : t = w + e) (hm : t = t₁ * t₂) (he : e = e₁ * e₂) (H₁ : (1 - r) * w₁ ≤ (1 - t₁) * β)
    (H₂ : (1 - r) * w₂ ≤ (1 - t₂) * β) : (1 - r) * w ≤ (1 - t) * β := by
  have hw : w = (w₁ + e₁) * (w₂ + e₂) - e₁ * e₂ := by
    rw [← ht₁, ← ht₂, ← hm, ← he]
    linarith only [ht]
  rw [hw, hm]
  rw [ht₁] at H₁ h₁ ⊢
  rw [ht₂] at H₂ h₂ ⊢
  have a1 := mul_le_mul_of_nonneg_right H₁ (add_nonneg hw₂ he₂)
  have a2 := mul_le_mul_of_nonneg_left H₂ he₁
  have a3 := mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)) hβ
  have a4 := mul_nonneg (mul_nonneg hw₁ (sub_nonneg.2 h₂)) hβ
  linarith only [a1, a2, a3, a4]

/-! ## No gap -/

/-- A set of integers in which every element but the largest is followed by another one at distance at most `g`. -/
private theorem span_le {S : Finset ℤ} {g : ℕ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ z ∈ S, x < z ∧ z ≤ x + (g : ℤ)) (n : ℕ) :
    ∀ x ∈ S, (S.filter fun z => x < z).card ≤ n → ∀ y ∈ S, y ≤ x + (g : ℤ) * (n : ℤ) := by
  induction n with
  | zero =>
    intro x _ hc y hy
    rw [Nat.cast_zero, mul_zero, add_zero]
    by_contra hxy
    have h1 : y ∈ S.filter fun z => x < z := Finset.mem_filter.2 ⟨hy, not_le.1 hxy⟩
    have h2 : 0 < (S.filter fun z => x < z).card := Finset.card_pos.2 ⟨y, h1⟩
    omega
  | succ n ih =>
    intro x hx hc y hy
    have hg : (0 : ℤ) ≤ (g : ℤ) := Nat.cast_nonneg g
    have hgn : (0 : ℤ) ≤ (g : ℤ) * (n : ℤ) := mul_nonneg hg (Nat.cast_nonneg n)
    have e : (g : ℤ) * ((n + 1 : ℕ) : ℤ) = (g : ℤ) * (n : ℤ) + (g : ℤ) := by
      push_cast
      ring
    rw [e]
    rcases le_or_gt y x with h | h
    · linarith only [h, hg, hgn]
    · obtain ⟨z, hz, hxz, hzx⟩ := hS x hx y hy h
      have hsub : (S.filter fun u => z < u) ⊆ S.filter fun u => x < u := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hxz.trans hu.2⟩
      have hlt : (S.filter fun u => z < u).card < (S.filter fun u => x < u).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨z, ?_, ?_⟩)
        · rw [Finset.mem_filter]
          exact ⟨hz, hxz⟩
        · rw [Finset.mem_filter]
          exact fun hu => lt_irrefl z hu.2
      have h1 := ih z hz (by omega) y hy
      linarith only [h1, hzx]

/-! ## From sets of small diameter to all sets -/

private theorem local_le (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {T M : ℕ} (hT : 4 ≤ T) {β : ℝ}
    (hM : (2 * hop q) ^ M ≤ β)
    (h : ∀ A : Finset (Fin D → ℤ), A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ (2 * T * M : ℕ)) → run (hop q) (dirs σ 0 T) ne A ≤ β)
    (A : Finset (Fin D → ℤ)) :
    (1 - 2 * hop q) * run (hop q) (dirs σ 0 T) ne A ≤ (1 - run (hop q) (dirs σ 0 T) (fun _ => 1) A) * β := by
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have hr45 := two_hop_le hq
  have hr0 : 0 ≤ 2 * hop q := by linarith only [hc]
  have hr1 : 2 * hop q ≤ 1 := by linarith only [hr45]
  have hβ : 0 ≤ β := (pow_nonneg hr0 M).trans hM
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with hA | hA
  · have h1 : run (hop q) (dirs σ 0 T) ne A = 0 := by
      rw [hA, run_empty]
      simp [ne]
    have h2 : run (hop q) (dirs σ 0 T) (fun _ => 1) A = 1 := by
      rw [hA]
      exact run_empty (hop q) (dirs σ 0 T) fun _ => 1
    exact le_of_eq (by rw [h1, h2, mul_zero, sub_self, zero_mul])
  by_cases hg : ∃ (i : Fin D) (a : ℤ), (∃ x ∈ A, x i ≤ a) ∧ (∃ y ∈ A, a < y i) ∧
      ∀ z ∈ A, z i ≤ a ∨ a + 2 * (T : ℤ) < z i
  · obtain ⟨i, a, ⟨x, hx, hxa⟩, ⟨y, hy, hya⟩, hz⟩ := hg
    obtain ⟨A₁, A₂, hAA, hs₁, hs₂, h₁, h₂⟩ : ∃ A₁ A₂ : Finset (Fin D → ℤ), A₁ ∪ A₂ = A ∧ A₁ ⊂ A ∧ A₂ ⊂ A ∧
        (∀ z ∈ A₁, z i ≤ a) ∧ ∀ z ∈ A₂, a + 2 * ((dirs σ 0 T).length : ℤ) < z i := by
      refine ⟨A.filter fun z => z i ≤ a, A.filter fun z => ¬ z i ≤ a, ?_, Finset.filter_ssubset.mpr ⟨y, hy, ?_⟩,
        Finset.filter_ssubset.mpr ⟨x, hx, ?_⟩, fun z hzA => (Finset.mem_filter.1 hzA).2, fun z hzA => ?_⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · exact not_le.2 hya
      · exact fun hn => hn hxa
      · rw [length_dirs]
        exact (hz z (Finset.mem_filter.1 hzA).1).resolve_left (Finset.mem_filter.1 hzA).2
    have hp : ∀ p ∈ dirs σ 0 T, ∀ x : Fin D → ℤ, |p x i - x i| ≤ 1 := fun p hp x => abs_dirs_le hp x i
    have e1 : run (hop q) (dirs σ 0 T) (fun _ => 1) A =
        run (hop q) (dirs σ 0 T) (fun _ => 1) A₁ * run (hop q) (dirs σ 0 T) (fun _ => 1) A₂ := by
      rw [← hAA]
      exact run_split (f := fun _ => 1) hp h₁ h₂ fun _ _ => (one_mul (1 : ℝ)).symm
    have e2 : run (hop q) (dirs σ 0 T) voidInd A =
        run (hop q) (dirs σ 0 T) voidInd A₁ * run (hop q) (dirs σ 0 T) voidInd A₂ := by
      rw [← hAA]
      exact run_split (f := voidInd) hp h₁ h₂ voidInd_union
    have n1 : ∀ B, 0 ≤ run (hop q) (dirs σ 0 T) ne B := fun B => run_nonneg hc (dirs σ 0 T) ne_nonneg B
    have n2 : ∀ B, 0 ≤ run (hop q) (dirs σ 0 T) voidInd B := fun B => run_nonneg hc (dirs σ 0 T) voidInd_nonneg B
    have n3 : ∀ B, run (hop q) (dirs σ 0 T) (fun _ => 1) B ≤ 1 := fun B => run_one_le hc hr1 (dirs σ 0 T) B
    have n4 := run_one_eq (hop q) (dirs σ 0 T)
    exact split_arith hβ (n1 A₁) (n2 A₁) (n1 A₂) (n2 A₂) (n3 A₁) (n3 A₂) (n4 A₁) (n4 A₂) (n4 A) e1 e2 (ih A₁ hs₁)
      (ih A₂ hs₂)
  -- no gap: `t ≤ r` and `w ≤ β`
  have hmass : ∀ i, run (hop q) (dirs σ 0 T) (fun _ => 1) A ≤ (2 * hop q) ^ vals i A := fun i =>
    mass_le hq hD hσ hT i A
  have ht : run (hop q) (dirs σ 0 T) (fun _ => 1) A ≤ 2 * hop q := by
    obtain ⟨i⟩ : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    have hv0 : 0 < (A.image fun x => x i).card := Finset.card_pos.2 (hA.image _)
    have hv : 1 ≤ vals i A := hv0
    exact ((hmass i).trans (pow_le_pow_of_le_one hr0 hr1 hv)).trans_eq (pow_one _)
  have hw : run (hop q) (dirs σ 0 T) ne A ≤ β := by
    by_cases hv : ∃ i, M ≤ vals i A
    · obtain ⟨i, hi⟩ := hv
      have h1 : run (hop q) (dirs σ 0 T) ne A ≤ run (hop q) (dirs σ 0 T) (fun _ => 1) A :=
        run_mono hc (dirs σ 0 T) (g := fun _ => 1) ne_le_one A
      exact ((h1.trans (hmass i)).trans (pow_le_pow_of_le_one hr0 hr1 hi)).trans hM
    · have hS : ∀ i : Fin D, ∀ u ∈ (A.image fun x => x i), ∀ v ∈ (A.image fun x => x i), u < v →
          ∃ z ∈ (A.image fun x => x i), u < z ∧ z ≤ u + ((2 * T : ℕ) : ℤ) := by
        intro i u hu v hv huv
        obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 hu
        obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 hv
        by_contra hno
        refine hg ⟨i, u, ⟨x, hx, le_of_eq hxu⟩, ⟨y, hy, lt_of_lt_of_eq huv hyv.symm⟩, fun z hz => ?_⟩
        rcases le_or_gt (z i) u with h1 | h1
        · exact Or.inl h1
        · rcases le_or_gt (z i) (u + 2 * (T : ℤ)) with h2 | h2
          · have h3 : z i ≤ u + ((2 * T : ℕ) : ℤ) := by
              push_cast
              exact h2
            exact (hno ⟨z i, Finset.mem_image_of_mem (fun x : Fin D → ℤ => x i) hz, h1, h3⟩).elim
          · exact Or.inr h2
      have hd : ∀ i : Fin D, ∀ x ∈ A, ∀ y ∈ A, y i ≤ x i + ((2 * T * M : ℕ) : ℤ) := by
        intro i x hx y hy
        have hiM : vals i A < M := not_le.1 fun hi => hv ⟨i, hi⟩
        have hcard : ((A.image fun x => x i).filter fun z => x i < z).card ≤ vals i A :=
          Finset.card_filter_le (A.image fun x => x i) _
        have h1 : y i ≤ x i + ((2 * T : ℕ) : ℤ) * (vals i A : ℤ) :=
          span_le (hS i) (vals i A) (x i) (Finset.mem_image_of_mem (fun x : Fin D → ℤ => x i) hx) hcard (y i)
            (Finset.mem_image_of_mem (fun x : Fin D → ℤ => x i) hy)
        have h2 : ((2 * T : ℕ) : ℤ) * (vals i A : ℤ) ≤ ((2 * T * M : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_left (2 * T) hiM.le
        linarith only [h1, h2]
      refine h A hA fun x hx y hy i => abs_le.2 ⟨?_, ?_⟩
      · linarith only [hd i x hx y hy]
      · linarith only [hd i y hy x hx]
  have h1 := mul_le_mul_of_nonneg_left hw (by linarith only [hr1] : 0 ≤ 1 - 2 * hop q)
  have h2 := mul_le_mul_of_nonneg_right ht hβ
  linarith only [h1, h2]

/-! ## The set -/

private theorem exists_large (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {T M : ℕ} {κ : ℝ} (hT : 4 ≤ T)
    (hκ : κ = (1 - 2 * hop q) * decayRate q σ ^ (2 * D) / 2)
    (hM : (2 * hop q) ^ M ≤ κ * decayRate q σ ^ T) :
    ∃ A : Finset (Fin D → ℤ), A.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ (2 * T * M : ℕ)) ∧
      κ * decayRate q σ ^ T ≤ run (hop q) (dirs σ 0 T) ne A := by
  by_contra hno
  have h : ∀ A : Finset (Fin D → ℤ), A.Nonempty → (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ (2 * T * M : ℕ)) →
      run (hop q) (dirs σ 0 T) ne A ≤ κ * decayRate q σ ^ T := fun A hA hAr => by
    by_contra h1
    exact hno ⟨A, hA, hAr, (not_le.1 h1).le⟩
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have hr45 := two_hop_le hq
  have h1 : 0 < 1 - 2 * hop q := by linarith only [hr45]
  have hb0 : 0 < decayRate q σ := decayRate_pos hq hD hσ
  have hβ : 0 ≤ κ * decayRate q σ ^ T := (pow_nonneg (by linarith only [hc] : 0 ≤ 2 * hop q) M).trans hM
  have h2 : supWeight q σ T ≤ κ * decayRate q σ ^ T / (1 - 2 * hop q) := by
    unfold supWeight
    refine ciSup_le fun A => ?_
    have h3 : setWeight q σ T A = run (hop q) (dirs σ 0 T) ne A := congrFun (setWeight_eq q σ T) A
    refine h3.le.trans ((le_div_iff₀ h1).2 ?_)
    have h4 := local_le hq hD hσ hT hM h A
    have h5 : 0 ≤ run (hop q) (dirs σ 0 T) (fun _ => 1) A := run_nonneg hc _ (fun _ => zero_le_one) A
    have h6 := mul_nonneg h5 hβ
    linarith only [h4, h6]
  have h3 := (rate_pow_le_sup hq hD hσ T).trans h2
  rw [le_div_iff₀ h1, hκ, pow_add (decayRate q σ) T (2 * D)] at h3
  have h4 := mul_pos (mul_pos h1 (pow_pos hb0 (2 * D))) (pow_pos hb0 T)
  linarith only [h3, h4]

/-- **A set of small diameter keeps almost the largest weight.** -/
theorem exists_local_set (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) : ∃ (κ : ℝ) (K : ℕ), 0 < κ ∧ ∀ T, 1 ≤ T →
    ∃ A : Finset (Fin D → ℤ), A.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ i, |x i - y i| ≤ (K * T ^ 2 : ℕ)) ∧
      κ * decayRate q σ ^ T ≤ setWeight q σ T A := by
  have hb0 : 0 < decayRate q σ := decayRate_pos hq hD hσ
  have hb1 : decayRate q σ < 1 := decayRate_lt_one hq hD hσ
  have hc : 0 ≤ hop q := (hop_pos hq).le
  have hr45 := two_hop_le hq
  have hr0 : 0 ≤ 2 * hop q := by linarith only [hc]
  have hr1 : 2 * hop q < 1 := by linarith only [hr45]
  have hx0 : 0 < decayRate q σ ^ (2 * D) := pow_pos hb0 _
  have hx1 : decayRate q σ ^ (2 * D) ≤ 1 := pow_le_one₀ hb0.le hb1.le
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 - 2 * hop q) * decayRate q σ ^ (2 * D) / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (mul_pos (sub_pos.2 hr1) hx0) two_pos
  have hκ1 : κ ≤ 1 := by
    have h := mul_nonneg hr0 hx0.le
    rw [hκ]
    linarith only [h, hx1]
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (mul_pos hκ0 hb0) hr1
  refine ⟨κ * decayRate q σ ^ 4, 32 * K₀, mul_pos hκ0 (pow_pos hb0 4), fun T hT => ?_⟩
  -- the set for `S = max T 4` layers
  obtain ⟨S, hS⟩ : ∃ S, S = max T 4 := ⟨_, rfl⟩
  have hS4 : 4 ≤ S := by omega
  have hTS : T ≤ S := by omega
  have hST : S ≤ T + 4 := by omega
  have hST' : S ≤ 4 * T := by omega
  have hM : (2 * hop q) ^ (K₀ * S) ≤ κ * decayRate q σ ^ S := by
    calc (2 * hop q) ^ (K₀ * S) = ((2 * hop q) ^ K₀) ^ S := pow_mul _ _ _
      _ ≤ (κ * decayRate q σ) ^ S := pow_le_pow_left₀ (pow_nonneg hr0 _) hK₀.le S
      _ = κ ^ S * decayRate q σ ^ S := mul_pow _ _ _
      _ ≤ κ * decayRate q σ ^ S :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hκ0.le hκ1 (by omega)) (pow_nonneg hb0.le _)
  obtain ⟨A, hA, hAr, hAw⟩ := exists_large hq hD hσ hS4 hκ hM
  refine ⟨A, hA, fun x hx y hy i => (hAr x hx y hy i).trans ?_, ?_⟩
  · have h1 : 2 * S * (K₀ * S) ≤ 32 * K₀ * T ^ 2 := by
      calc 2 * S * (K₀ * S) = 2 * K₀ * (S * S) := by ring
        _ ≤ 2 * K₀ * (4 * T * (4 * T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hST' hST')
        _ = 32 * K₀ * T ^ 2 := by ring
    exact_mod_cast h1
  · have h1 : setWeight q σ T A = run (hop q) (dirs σ 0 T) ne A := congrFun (setWeight_eq q σ T) A
    have h2 : run (hop q) (dirs σ 0 S) ne A ≤ run (hop q) (dirs σ 0 T) ne A := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hTS
      rw [hm, dirs_add]
      exact run_ne_append_le hc hr1.le _ _ A
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb0.le hb1.le hST) hκ0.le
    rw [pow_add] at h3
    rw [h1]
    linarith only [h2, h3, hAw]

end StrongDesign.TorusWeak

end
