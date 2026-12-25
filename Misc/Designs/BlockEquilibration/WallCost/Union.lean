import Misc.Designs.BlockEquilibration.WallCost.Basic
import Designs.TwoCopies.ConnectedBlocks.SetPartitions

/-!
# Wall union bound and the fixed-direction lower bound

Note sections 0, 6 (Theorem 5) and 8 (Proposition 7).

* `wallUnion` (`WallUnion`): `advValue θ excess W p ≤ ∑_A θ^{m*(W;A)}` over the nonempty `p`-saturated sets `A`
  not containing `z`; proved by induction on `W` (all `p`, `z` at once).
* `wallUnionCount` (`WallUnionCount`): the counting form `(2^{|p|-1} - 1) θ^{m*(W)}`.
* `wallLowerFix` (`WallLowerFix`, Proposition 7): if `p` refines `{A, Aᶜ}`, fixed directions read off a cheapest
  wall give `fixValue θ D p ≥ θ^{m*(W;A)}`; the directions depend only on `W` and `A`. It needs `1 ≤ n`: for
  `n = 0` the excess of the empty partition is `-1`.
-/

open Finset

noncomputable section

open scoped Classical

namespace BlockEquilibration

variable {n : ℕ}

/-! ## Preliminaries -/

private theorem wu_theta_pos {q : ℝ} (hq : 1 < q) : 0 < theta q := by
  unfold theta
  have : 0 < q := by linarith
  positivity

private theorem wu_theta_lt_one {q : ℝ} (hq : 1 < q) : theta q < 1 := by
  unfold theta
  have : 0 < (q + 1) ^ 2 := by positivity
  rw [div_lt_one this]
  nlinarith

private def wuEq (A : Finset (Fin n)) : Setoid (Fin n) where
  r x y := (x ∈ A ↔ y ∈ A)
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩

private theorem wu_sat_iff {t : Setoid (Fin n)} {A : Finset (Fin n)} : Saturated t A ↔ t ≤ wuEq A := Iff.rfl

private theorem wu_sat_sup_iff (p : Setoid (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :
    Saturated (p ⊔ joinPair i j) A ↔ Saturated p A ∧ (i ∈ A ↔ j ∈ A) := by
  have hpair : joinPair i j = pairS i j := rfl
  constructor
  · intro h
    rw [wu_sat_iff] at h
    refine ⟨wu_sat_iff.2 (le_sup_left.trans h), ?_⟩
    have h2 : pairS i j ≤ wuEq A := by rw [← hpair]; exact le_sup_right.trans h
    exact pairS_le.1 h2
  · rintro ⟨h1, h2⟩
    rw [wu_sat_iff] at h1 ⊢
    rw [hpair]
    exact sup_le h1 (pairS_le.2 h2)

private theorem wu_move_rel (t : Setoid (Fin n)) (u v x y : Fin n) :
    moveTo t u v x y ↔ t (Function.update id u v x) (Function.update id u v y) := Iff.rfl

private theorem wu_update_mem_iff {A : Finset (Fin n)} {u v : Fin n} (h : u ∈ A ↔ v ∈ A) (x : Fin n) :
    Function.update id u v x ∈ A ↔ x ∈ A := by
  by_cases hx : x = u
  · subst hx; simpa using h.symm
  · rw [Function.update_of_ne hx]; rfl

private theorem wu_sat_move_of_noncross {p : Setoid (Fin n)} {A : Finset (Fin n)} (hA : Saturated p A)
    {u v : Fin n} (h : u ∈ A ↔ v ∈ A) : Saturated (moveTo p u v) A := by
  intro x y hxy
  have := hA _ _ ((wu_move_rel p u v x y).1 hxy)
  rwa [wu_update_mem_iff h, wu_update_mem_iff h] at this

private theorem wu_two_le_nParts {p : Setoid (Fin n)} {A : Finset (Fin n)} (hl : IsLive A)
    (hA : Saturated p A) : 2 ≤ nParts p := by
  obtain ⟨x, hx⟩ := hl.1
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra hcon
    exact hl.2 (eq_univ_iff_forall.2 fun y => by_contra fun h => hcon ⟨y, h⟩)
  have hne : Quotient.mk p x ≠ Quotient.mk p y := by
    intro h
    exact hy ((hA x y (Quotient.exact h)).1 hx)
  have : Finite (Quotient p) := inferInstance
  have h1 : 1 < Nat.card (Quotient p) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨_, _, hne⟩⟩
  exact h1

private theorem wu_excess_nonneg (hn : 1 ≤ n) (t : Setoid (Fin n)) : 0 ≤ excess t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : 1 ≤ numClasses t := numClasses_pos t
  have h' : (1 : ℝ) ≤ ((numClasses t : ℕ) : ℝ) := by exact_mod_cast h
  unfold excess
  exact sub_nonneg.2 h'

private theorem wu_fix_nonneg (hn : 1 ≤ n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ (D : List (Fin n × Fin n)) (t : Setoid (Fin n)), 0 ≤ fixValue θ D t
  | [], t => wu_excess_nonneg hn t
  | d :: D, t => by
    simp only [fixValue]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (wu_fix_nonneg hn h0 h1 D _))
      (mul_nonneg h0 (wu_fix_nonneg hn h0 h1 D _))


/-! ## Proposition 7 -/

private theorem wu_sat_add {p : Setoid (Fin n)} {A : Finset (Fin n)} (hA : Saturated p A) {a b : Fin n}
    (ha : a ∈ A) (hb : b ∉ A) : Saturated (moveTo p b a) (A ∪ {a, b}) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hne : ∀ x, Function.update id b a x ≠ b := by
    intro x
    by_cases hx : x = b
    · subst hx; simpa using hab
    · rw [Function.update_of_ne hx]; exact hx
  have h1 : ∀ x, x ∈ A ∪ {a, b} ↔ Function.update id b a x ∈ A ∪ {a, b} := by
    intro x
    by_cases hx : x = b
    · subst hx; simp
    · rw [Function.update_of_ne hx]; rfl
  have h2 : ∀ x, Function.update id b a x ∈ A ∪ {a, b} ↔ Function.update id b a x ∈ A := by
    intro x
    have hx := hne x
    simp only [mem_union, mem_insert, mem_singleton, hx, or_false]
    constructor
    · rintro (h | h)
      · exact h
      · rw [h]; exact ha
    · exact Or.inl
  intro x y hxy
  have := hA _ _ ((wu_move_rel p b a x y).1 hxy)
  rw [h1 x, h1 y, h2, h2]
  exact this

private theorem wu_sat_sub {p : Setoid (Fin n)} {A : Finset (Fin n)} (hA : Saturated p A) {a b : Fin n}
    (ha : a ∈ A) (hb : b ∉ A) : Saturated (moveTo p a b) (A \ {a, b}) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have h1 : ∀ x, x ∈ A \ {a, b} ↔ Function.update id a b x ∈ A \ {a, b} := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · rw [Function.update_of_ne hx]; rfl
  have h2 : ∀ x, Function.update id a b x ∈ A \ {a, b} ↔ Function.update id a b x ∈ A := by
    intro x
    by_cases hx : x = a
    · subst hx
      simp [hb]
    · rw [Function.update_of_ne hx]
      simp only [mem_sdiff, mem_insert, mem_singleton, id]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        rintro (h' | h')
        · exact hx h'
        · exact hb (h' ▸ h)
  intro x y hxy
  have := hA _ _ ((wu_move_rel p a b x y).1 hxy)
  rw [h1 x, h1 y, h2, h2]
  exact this

private theorem wu_lower_main {q : ℝ} (hq : 1 < q) (hn : 1 ≤ n) :
    ∀ (W : List (Gate n)) (A : Finset (Fin n)), ∃ D, IsOrientation W D ∧
      ∀ p : Setoid (Fin n), Saturated p A → epow (theta q) (mstarFrom W A) ≤ fixValue (theta q) D p := by
  have h0 := (wu_theta_pos hq).le
  have h1 := (wu_theta_lt_one hq).le
  intro W
  induction W with
  | nil =>
    intro A
    refine ⟨[], List.Forall₂.nil, fun p hp => ?_⟩
    by_cases hA : IsLive A
    · have h0' : mstarFrom ([] : List (Gate n)) A = 0 := by simp [hA]
      rw [h0', epow_zero]
      have h2 := wu_two_le_nParts hA hp
      have : (2 : ℝ) ≤ (nParts p : ℝ) := by exact_mod_cast h2
      show _ ≤ excess p
      unfold excess
      linarith
    · have h0' : mstarFrom ([] : List (Gate n)) A = ⊤ := by simp [hA]
      rw [h0', epow_top]
      exact wu_excess_nonneg hn p
  | cons e W ih =>
    intro A
    -- a direction step: if moving by `d` keeps `B` saturated and `B` is handled by `D'`
    have step : ∀ (d : Fin n × Fin n) (D' : List (Fin n × Fin n)) (B : Finset (Fin n)) (m : ℝ),
        (∀ p : Setoid (Fin n), Saturated p A → Saturated (moveTo p d.1 d.2) B) →
        (∀ p : Setoid (Fin n), Saturated p B → m ≤ fixValue (theta q) D' p) →
        ∀ p : Setoid (Fin n), Saturated p A →
          (theta q) * m ≤ fixValue (theta q) (d :: D') p := by
      intro d D' B m hB hD p hp
      have h3 : 0 ≤ fixValue (theta q) D' (p ⊔ joinPair d.1 d.2) := wu_fix_nonneg hn h0 h1 _ _
      have h4 := hD _ (hB p hp)
      simp only [fixValue]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) h3, mul_le_mul_of_nonneg_left h4 h0]
    by_cases hA : IsLive A
    · by_cases hc : IsCross A e
      · -- crossing gate
        obtain ⟨D1, hD1, hh1⟩ := ih (A ∪ {e.fst, e.snd})
        obtain ⟨D2, hD2, hh2⟩ := ih (A \ {e.fst, e.snd})
        have hmain : ∀ a b : Fin n, a ∈ A → b ∉ A → (a = e.fst ∧ b = e.snd ∨ a = e.snd ∧ b = e.fst) →
            ∃ D, IsOrientation (e :: W) D ∧ ∀ p : Setoid (Fin n), Saturated p A →
              epow (theta q) (mstarFrom (e :: W) A) ≤ fixValue (theta q) D p := by
          intro a b ha hb hab
          have hset : ({e.fst, e.snd} : Finset (Fin n)) = {a, b} := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          rw [hset] at hh1 hh2
          rw [mstarFrom_cons_cross hA hc, hset, epow_one_add, epow_min h0 h1]
          have hori1 : b = e.fst ∧ a = e.snd ∨ b = e.snd ∧ a = e.fst := by tauto
          have hori : ∀ x y : Fin n, (x = a ∧ y = b ∨ x = b ∧ y = a) →
              (x = e.fst ∧ y = e.snd ∨ x = e.snd ∧ y = e.fst) := by
            rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hab
            · tauto
          by_cases hm : mstarFrom W (A ∪ {a, b}) ≤ mstarFrom W (A \ {a, b})
          · refine ⟨(b, a) :: D1, List.Forall₂.cons ?_ hD1, ?_⟩
            · rcases hori b a (Or.inr ⟨rfl, rfl⟩) with ⟨h, h'⟩ | ⟨h, h'⟩
              · exact Or.inl (by rw [h, h'])
              · exact Or.inr (by rw [h, h'])
            · intro p hp
              have := step (b, a) D1 (A ∪ {a, b}) (epow (theta q) (mstarFrom W (A ∪ {a, b})))
                (fun p hp => wu_sat_add hp ha hb) (fun p hp => hh1 p hp) p hp
              rw [max_eq_left (epow_anti h0 h1 hm)]
              exact this
          · refine ⟨(a, b) :: D2, List.Forall₂.cons ?_ hD2, ?_⟩
            · rcases hori a b (Or.inl ⟨rfl, rfl⟩) with ⟨h, h'⟩ | ⟨h, h'⟩
              · exact Or.inl (by rw [h, h'])
              · exact Or.inr (by rw [h, h'])
            · intro p hp
              have := step (a, b) D2 (A \ {a, b}) (epow (theta q) (mstarFrom W (A \ {a, b})))
                (fun p hp => wu_sat_sub hp ha hb) (fun p hp => hh2 p hp) p hp
              rw [max_eq_right (epow_anti h0 h1 (not_le.1 hm).le)]
              exact this
        by_cases hf : e.fst ∈ A
        · have hs : e.snd ∉ A := fun hs => hc ⟨fun _ => hs, fun _ => hf⟩
          exact hmain e.fst e.snd hf hs (Or.inl ⟨rfl, rfl⟩)
        · have hs : e.snd ∈ A := by
            by_contra hs
            exact hc ⟨fun h => absurd h hf, fun h => absurd h hs⟩
          exact hmain e.snd e.fst hs hf (Or.inr ⟨rfl, rfl⟩)
      · -- non-crossing gate
        obtain ⟨D', hD', hh⟩ := ih A
        refine ⟨(e.fst, e.snd) :: D', List.Forall₂.cons (Or.inl rfl) hD', fun p hp => ?_⟩
        have hnc : e.fst ∈ A ↔ e.snd ∈ A := not_not.1 hc
        rw [mstarFrom_cons_not_cross hA hc]
        have h3 := hh (p ⊔ joinPair e.fst e.snd) ((wu_sat_sup_iff p A _ _).2 ⟨hp, hnc⟩)
        have h4 := hh (moveTo p e.fst e.snd) (wu_sat_move_of_noncross hp hnc)
        simp only [fixValue]
        nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h4 h0]
    · obtain ⟨D', hD', -⟩ := ih A
      refine ⟨(e.fst, e.snd) :: D', List.Forall₂.cons (Or.inl rfl) hD', fun p hp => ?_⟩
      rw [mstarFrom_of_not_live hA, epow_top]
      exact wu_fix_nonneg hn h0 h1 _ _

/-- **Proposition 7** (`WallLowerFix`), with the directions independent of the start `p`. -/
theorem wallLowerFixPos : ∀ (n : ℕ) (q : ℝ) (W : List (Gate n)) (A : Finset (Fin n)) (p : Setoid (Fin n)),
    1 ≤ n → 1 < q → Saturated p A →
      ∃ D, IsOrientation W D ∧ epow (theta q) (mstarFrom W A) ≤ fixValue (theta q) D p := by
  intro n q W A p hn hq hp
  obtain ⟨D, hD, h⟩ := wu_lower_main hq hn W A
  exact ⟨D, hD, h p hp⟩


/-! ## Theorem 5 -/

/-- The nonempty `p`-saturated sets not containing `z` (the index set of `WallUnion`). -/
private def wuSS (p : Setoid (Fin n)) (z : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter (fun A : Finset (Fin n) => A.Nonempty ∧ z ∉ A ∧ Saturated p A)

private theorem wu_mem_SS {p : Setoid (Fin n)} {z : Fin n} {A : Finset (Fin n)} :
    A ∈ wuSS p z ↔ A.Nonempty ∧ z ∉ A ∧ Saturated p A := by
  simp [wuSS]

private theorem wu_SS_live {p : Setoid (Fin n)} {z : Fin n} {A : Finset (Fin n)} (h : A ∈ wuSS p z) :
    IsLive A := by
  obtain ⟨h1, h2, -⟩ := wu_mem_SS.1 h
  exact ⟨h1, fun h' => h2 (h' ▸ mem_univ z)⟩

private theorem wu_card (p : Setoid (Fin n)) (z : Fin n) :
    (wuSS p z).card = 2 ^ (nParts p - 1) - 1 := by
  have : Fintype (Quotient p) := Fintype.ofFinite _
  set S0 : Finset (Finset (Fin n)) :=
    univ.filter (fun A : Finset (Fin n) => z ∉ A ∧ Saturated p A) with hS0
  have h1 : S0.card = 2 ^ (nParts p - 1) := by
    have : S0.card = ((univ : Finset (Quotient p)).erase (Quotient.mk p z)).powerset.card := by
      apply Finset.card_nbij' (fun A => A.image (Quotient.mk p))
        (fun S => univ.filter (fun x => Quotient.mk p x ∈ S))
      · intro A hA
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
        intro c hc
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        simp only [mem_erase, mem_univ, and_true]
        intro h
        exact hA.1 ((hA.2 x z (Quotient.exact h)).1 hx)
      · intro S hS
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · intro h
          have := hS (by simpa using h)
          simp at this
        · intro x y hxy
          simp only [mem_filter, mem_univ, true_and, Quotient.sound hxy]
      · intro A hA
        simp only [hS0, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨y, hy, hxy⟩
          exact (hA.2 y x (Quotient.exact hxy)).1 hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      · intro S hS
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS
        ext c
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hc
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          exact ⟨x, hc, rfl⟩
    rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ]
    rw [nParts, Nat.card_eq_fintype_card]
  have h2 : wuSS p z = S0.erase ∅ := by
    ext A
    simp only [wu_mem_SS, hS0, mem_erase, mem_filter, mem_univ, true_and, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.ne_empty, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨nonempty_iff_ne_empty.2 h1, h2, h3⟩
  have h3 : (∅ : Finset (Fin n)) ∈ S0 := by
    simp only [hS0, mem_filter, mem_univ, true_and]
    exact ⟨by simp, fun x y _ => by simp⟩
  rw [h2, card_erase_of_mem h3, h1]

private theorem wu_SS_merge (p : Setoid (Fin n)) (z i j : Fin n) :
    wuSS (p ⊔ joinPair i j) z = (wuSS p z).filter (fun A => (i ∈ A ↔ j ∈ A)) := by
  ext A
  simp only [wu_mem_SS, mem_filter, wu_sat_sup_iff]
  tauto

/-- The set of the move: `A'` is the image of `C` under the move `i → j` in the sense of `wuPsi`. -/
private def wuPsi (i j : Fin n) (C : Finset (Fin n)) : Finset (Fin n) :=
  if (i ∈ C ↔ j ∈ C) then C else if i ∈ C then C \ {i, j} else C ∪ {i, j}

private theorem wuPsi_of_iff {i j : Fin n} {C : Finset (Fin n)} (h : i ∈ C ↔ j ∈ C) : wuPsi i j C = C := by
  simp [wuPsi, h]

private theorem wuPsi_of_mem {i j : Fin n} {C : Finset (Fin n)} (h : ¬ (i ∈ C ↔ j ∈ C)) (hi : i ∈ C) :
    wuPsi i j C = C \ {i, j} := by
  unfold wuPsi
  rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true hi)]

private theorem wuPsi_of_not_mem {i j : Fin n} {C : Finset (Fin n)} (h : ¬ (i ∈ C ↔ j ∈ C)) (hi : i ∉ C) :
    wuPsi i j C = C ∪ {i, j} := by
  unfold wuPsi
  rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false hi)]

private theorem wu_lift {p : Setoid (Fin n)} {i j z z' : Fin n} (hij : ¬ p i j)
    (hz : (z = z' ∧ (z = i → ∀ x, x ≠ i → ¬ p x i)) ∨ (z = i ∧ z' ≠ i ∧ p z' i))
    {A' : Finset (Fin n)} (hA : A'.Nonempty) (hz' : z' ∉ A') (hsat : Saturated (moveTo p i j) A') :
    ∃ C, C.Nonempty ∧ z ∉ C ∧ Saturated p C ∧ A' = wuPsi i j C := by
  have hij' : i ≠ j := fun h => hij (h ▸ p.refl _)
  have H2 : ∀ x y, x ≠ i → y ≠ i → p x y → (x ∈ A' ↔ y ∈ A') := by
    intro x y hx hy hxy
    apply hsat x y
    rw [wu_move_rel, Function.update_of_ne hx, Function.update_of_ne hy]
    exact hxy
  have H1 : i ∈ A' ↔ j ∈ A' := by
    apply hsat i j
    rw [wu_move_rel, Function.update_self, Function.update_of_ne hij'.symm]
    exact p.refl _
  by_cases hS : Saturated p A'
  · refine ⟨A', hA, ?_, hS, ?_⟩
    · rcases hz with ⟨rfl, -⟩ | ⟨rfl, -, hp⟩
      · exact hz'
      · intro hi
        exact hz' ((hS _ _ hp).2 hi)
    · exact (wuPsi_of_iff H1).symm
  · have : ∃ y, y ≠ i ∧ p i y ∧ ¬ (i ∈ A' ↔ y ∈ A') := by
      unfold Saturated at hS
      simp only [not_forall] at hS
      obtain ⟨x, y, hxy, hn⟩ := hS
      by_cases hx : x = i
      · subst hx
        refine ⟨y, ?_, hxy, hn⟩
        rintro rfl
        exact hn Iff.rfl
      · by_cases hy : y = i
        · subst hy
          exact ⟨x, hx, p.symm hxy, fun h => hn h.symm⟩
        · exact absurd (H2 x y hx hy hxy) hn
    obtain ⟨y, hy, hpy, hn⟩ := this
    by_cases hi : i ∈ A'
    · have hyn : y ∉ A' := fun h => hn ⟨fun _ => h, fun _ => hi⟩
      have star : ∀ w, w ≠ i → p w i → w ∉ A' := by
        intro w hw hwi hwA
        exact hyn ((H2 w y hw hy (p.trans hwi hpy)).1 hwA)
      have hj : j ∈ A' := H1.1 hi
      refine ⟨A'.erase i, ⟨j, mem_erase.2 ⟨hij'.symm, hj⟩⟩, ?_, ?_, ?_⟩
      · rcases hz with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
        · exact fun h => hz' (mem_of_mem_erase h)
        · simp
      · intro u v huv
        simp only [mem_erase]
        by_cases hu : u = i
        · by_cases hv : v = i
          · rw [hu, hv]
          · have := star v hv (hu ▸ p.symm huv)
            simp [hu, this]
        · by_cases hv : v = i
          · have := star u hu (hv ▸ huv)
            simp [hv, this]
          · simp [hu, hv, H2 u v hu hv huv]
      · have h1 : ¬ (i ∈ A'.erase i ↔ j ∈ A'.erase i) := by
          simp [mem_erase, hij'.symm, hj]
        have h2 : i ∉ A'.erase i := by simp
        rw [wuPsi_of_not_mem h1 h2]
        ext x
        simp only [mem_union, mem_erase, mem_insert, mem_singleton]
        constructor
        · intro h
          by_cases hx : x = i
          · exact Or.inr (Or.inl hx)
          · exact Or.inl ⟨hx, h⟩
        · rintro (⟨-, h⟩ | rfl | rfl)
          · exact h
          · exact hi
          · exact hj
    · have hyA : y ∈ A' := by
        by_contra h
        exact hn ⟨fun h' => absurd h' hi, fun h' => absurd h' h⟩
      have star : ∀ w, w ≠ i → p w i → w ∈ A' := by
        intro w hw hwi
        exact (H2 w y hw hy (p.trans hwi hpy)).2 hyA
      have hj : j ∉ A' := fun h => hi (H1.2 h)
      refine ⟨insert i A', ⟨i, mem_insert_self _ _⟩, ?_, ?_, ?_⟩
      · rcases hz with ⟨rfl, hzi⟩ | ⟨rfl, hz'i, hp⟩
        · have hzi' : z ≠ i := fun h => hzi h y hy (p.symm hpy)
          simp [hzi', hz']
        · exact absurd (star z' hz'i hp) hz'
      · intro u v huv
        simp only [mem_insert]
        by_cases hu : u = i
        · by_cases hv : v = i
          · rw [hu, hv]
          · have := star v hv (hu ▸ p.symm huv)
            simp [hu, this]
        · by_cases hv : v = i
          · have := star u hu (hv ▸ huv)
            simp [hv, this]
          · simp [hu, hv, H2 u v hu hv huv]
      · have h1 : ¬ (i ∈ insert i A' ↔ j ∈ insert i A') := by
          simp [mem_insert, hij'.symm, hj]
        rw [wuPsi_of_mem h1 (mem_insert_self _ _)]
        ext x
        simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · intro h
          refine ⟨Or.inr h, ?_⟩
          rintro (rfl | rfl)
          · exact hi h
          · exact hj h
        · rintro ⟨h | h, h'⟩
          · exact absurd (Or.inl h) h'
          · exact h

/-- The term that the gate `{i, j}` produces at a set `C`. -/
private def wuH (i j : Fin n) (f : Finset (Fin n) → ℝ) (C : Finset (Fin n)) : ℝ :=
  if (i ∈ C ↔ j ∈ C) then f C else max (f (C ∪ {i, j})) (f (C \ {i, j}))

private theorem wu_H_swap (i j : Fin n) (f : Finset (Fin n) → ℝ) (C : Finset (Fin n)) :
    wuH j i f C = wuH i j f C := by
  unfold wuH
  rw [Finset.pair_comm j i]
  exact if_congr iff_comm rfl rfl

private theorem wu_move_bound (f : Finset (Fin n) → ℝ) (hf : ∀ A, 0 ≤ f A) {p : Setoid (Fin n)}
    {i j : Fin n} (hij : ¬ p i j) (z : Fin n) :
    ∃ z', ∑ A' ∈ wuSS (moveTo p i j) z', f A' ≤ ∑ C ∈ wuSS p z, wuH i j f C := by
  have key : ∀ z', ((z = z' ∧ (z = i → ∀ x, x ≠ i → ¬ p x i)) ∨ (z = i ∧ z' ≠ i ∧ p z' i)) →
      ∑ A' ∈ wuSS (moveTo p i j) z', f A' ≤ ∑ C ∈ wuSS p z, wuH i j f C := by
    intro z' hz
    have hsub : wuSS (moveTo p i j) z' ⊆ (wuSS p z).image (wuPsi i j) := by
      intro A' hA'
      obtain ⟨h1, h2, h3⟩ := wu_mem_SS.1 hA'
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ := wu_lift hij hz h1 h2 h3
      exact mem_image.2 ⟨C, wu_mem_SS.2 ⟨hC1, hC2, hC3⟩, hC4.symm⟩
    calc ∑ A' ∈ wuSS (moveTo p i j) z', f A'
        ≤ ∑ A' ∈ (wuSS p z).image (wuPsi i j), f A' :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
      _ ≤ ∑ C ∈ wuSS p z, f (wuPsi i j C) := sum_image_le_of_nonneg (fun _ _ => hf _)
      _ ≤ ∑ C ∈ wuSS p z, wuH i j f C := by
          apply sum_le_sum
          intro C _
          unfold wuPsi wuH
          split_ifs with h1 h2
          · exact le_rfl
          · exact le_max_right _ _
          · exact le_max_left _ _
  by_cases hzc : z = i ∧ ∃ x, x ≠ i ∧ p x i
  · obtain ⟨hzi, x, hx, hxp⟩ := hzc
    exact ⟨x, key x (Or.inr ⟨hzi, hx, hxp⟩)⟩
  · exact ⟨z, key z (Or.inl ⟨rfl, fun hzi x hx hp => hzc ⟨hzi, x, hx, hp⟩⟩)⟩


private theorem wu_main {q : ℝ} (hq : 1 < q) (W : List (Gate n)) :
    ∀ (p : Setoid (Fin n)) (z : Fin n), advValue (theta q) excess W p ≤
      ∑ A ∈ wuSS p z, epow (theta q) (mstarFrom W A) := by
  have h0 := (wu_theta_pos hq).le
  have h1 := (wu_theta_lt_one hq).le
  induction W with
  | nil =>
    intro p z
    have hz : 1 ≤ nParts p := by
      have : Nonempty (Fin n) := ⟨z⟩
      exact numClasses_pos p
    have hterm : ∀ A ∈ wuSS p z, epow (theta q) (mstarFrom ([] : List (Gate n)) A) = 1 := by
      intro A hA
      have h2 : mstarFrom ([] : List (Gate n)) A = 0 := by simp [wu_SS_live hA]
      rw [h2, epow_zero]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, wu_card]
    show excess p ≤ _
    have hlt : nParts p - 1 < 2 ^ (nParts p - 1) := Nat.lt_two_pow_self
    have h3 : nParts p ≤ 2 ^ (nParts p - 1) := by omega
    have h4 : (nParts p : ℝ) ≤ 2 ^ (nParts p - 1) := by exact_mod_cast h3
    have h5 : 1 ≤ 2 ^ (nParts p - 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub h5]
    unfold excess
    push_cast
    linarith
  | cons e W ih =>
    intro p z
    set f : Finset (Fin n) → ℝ := fun A => epow (theta q) (mstarFrom W A) with hfdef
    have hf : ∀ A, 0 ≤ f A := fun A => epow_nonneg h0 _
    by_cases hp : p e.fst e.snd
    · have : advValue (theta q) excess (e :: W) p = advValue (theta q) excess W p := by
        simp [advValue, hp]
      rw [this]
      refine (ih p z).trans (le_of_eq (sum_congr rfl fun A hA => ?_))
      obtain ⟨-, -, hs⟩ := wu_mem_SS.1 hA
      rw [mstarFrom_cons_of_not_cross]
      exact not_not.2 (hs _ _ hp)
    · have hp' : ¬ p e.snd e.fst := fun h => hp (p.symm h)
      -- the two sums
      set N : ℝ := ∑ A ∈ wuSS p z, (if (e.fst ∈ A ↔ e.snd ∈ A) then f A else 0) with hN
      set Q : ℝ := ∑ A ∈ wuSS p z, (if (e.fst ∈ A ↔ e.snd ∈ A) then 0 else
        max (f (A ∪ {e.fst, e.snd})) (f (A \ {e.fst, e.snd}))) with hQ
      have hQ0 : 0 ≤ Q := by
        apply sum_nonneg
        intro A _
        split_ifs
        · exact le_rfl
        · exact le_trans (hf _) (le_max_left _ _)
      have hH : ∑ C ∈ wuSS p z, wuH e.fst e.snd f C = N + Q := by
        rw [hN, hQ, ← sum_add_distrib]
        refine sum_congr rfl fun C _ => ?_
        unfold wuH
        split_ifs <;> simp
      have hcons : ∑ A ∈ wuSS p z, epow (theta q) (mstarFrom (e :: W) A) = N + theta q * Q := by
        rw [hN, hQ, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun A hA => ?_
        have hl := wu_SS_live hA
        by_cases hc : e.fst ∈ A ↔ e.snd ∈ A
        · rw [mstarFrom_cons_not_cross hl (not_not.2 hc)]
          simp [hc, hfdef]
        · rw [mstarFrom_cons_cross hl hc, epow_one_add, epow_min h0 h1]
          simp [hc, hfdef]
      have hmerge : advValue (theta q) excess W (p ⊔ joinPair e.fst e.snd) ≤ N := by
        refine (ih _ z).trans (le_of_eq ?_)
        rw [wu_SS_merge, sum_filter]
      obtain ⟨z1, hz1⟩ := wu_move_bound f hf hp z
      obtain ⟨z2, hz2⟩ := wu_move_bound f hf hp' z
      rw [hH] at hz1
      rw [sum_congr rfl fun C _ => wu_H_swap e.fst e.snd f C, hH] at hz2
      have hmv1 : advValue (theta q) excess W (moveTo p e.fst e.snd) ≤ N + Q := (ih _ z1).trans hz1
      have hmv2 : advValue (theta q) excess W (moveTo p e.snd e.fst) ≤ N + Q := (ih _ z2).trans hz2
      have hadv : advValue (theta q) excess (e :: W) p =
          max (advValue (theta q) excess W (p ⊔ joinPair e.fst e.snd))
            ((1 - theta q) * advValue (theta q) excess W (p ⊔ joinPair e.fst e.snd) +
              theta q * max (advValue (theta q) excess W (moveTo p e.fst e.snd))
                (advValue (theta q) excess W (moveTo p e.snd e.fst))) := by
        simp [advValue, hp]
      rw [hadv, hcons]
      have hθQ : 0 ≤ theta q * Q := mul_nonneg h0 hQ0
      refine max_le (by linarith) ?_
      have hm : max (advValue (theta q) excess W (moveTo p e.fst e.snd))
          (advValue (theta q) excess W (moveTo p e.snd e.fst)) ≤ N + Q := max_le hmv1 hmv2
      nlinarith [mul_le_mul_of_nonneg_left hmerge (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hm h0]

/-- **Theorem 5** (wall union bound). -/
theorem wallUnion : WallUnion := by
  intro n q W p z hq
  exact wu_main hq W p z

/-- **Theorem 5**, counting form. -/
theorem wallUnionCount : WallUnionCount := by
  intro n q W p hn hq
  have h0 := (wu_theta_pos hq).le
  have h1 := (wu_theta_lt_one hq).le
  let z : Fin n := ⟨0, hn⟩
  refine (wu_main hq W p z).trans ?_
  calc ∑ A ∈ wuSS p z, epow (theta q) (mstarFrom W A)
      ≤ ∑ A ∈ wuSS p z, epow (theta q) (mstar W) :=
        sum_le_sum fun A _ => epow_anti h0 h1 (mstar_le W A)
    _ = (2 ^ (nParts p - 1) - 1) * epow (theta q) (mstar W) := by
        rw [sum_const, nsmul_eq_mul, wu_card, Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rfl

/-- **Proposition 7**. -/
theorem wallLowerFix : WallLowerFix := wallLowerFixPos

end BlockEquilibration
