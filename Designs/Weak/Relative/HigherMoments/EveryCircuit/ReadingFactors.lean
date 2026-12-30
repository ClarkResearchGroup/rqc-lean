import Designs.Weak.Relative.HigherMoments.EveryCircuit.Instructions

/-!
# The factors of a thread

In the proof that a legal reading bounds the links (`Reading.lean`), a thread with the sites `s₀, ..., s_m` stands for a
product of powers `(L + V)^r`, one for the pair of the first and the last site and one for each pair `{s₁, s₂}`,
`{s₃, s₄}`, .... This file lists these factors as triples `(x, y, r)` and describes how the list changes under the
instructions. There is no operator in it.

## Main definitions and results

* `Factor`, `factorSites`: a pair of sites with an exponent, and the sites of a list of factors.
* `FactorsLe l l'`: up to the order of the factors and of the two sites in each of them, `l'` has the same pairs as `l`
  with larger exponents.
* `threadFactors`, `readFactors`: the factors of a thread, and of all threads.
* `factorSites_readFactors`: the sites of the factors are the sites of the threads.
* **`meet_cases`**: the three possible effects of a meeting.
* `readFactors_turn`, `readFactors_flip`, `readFactors_slide`, `readFactors_lift`, `readFactors_perm`: the other
  instructions.
* **`exists_start_factors`**: the factors at the start are the links and pairs of sites that are in one block.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Lists of factors -/

/-- Two sites and an exponent. -/
abbrev Factor (n : ℕ) : Type := Fin n × Fin n × ℝ

/-- The sites of a list of factors. -/
def factorSites (l : List (Factor n)) : List (Fin n) := l.flatMap fun f => [f.1, f.2.1]

theorem factorSites_cons (f : Factor n) (l : List (Factor n)) : factorSites (f :: l) = f.1 :: f.2.1 :: factorSites l :=
  rfl

theorem factorSites_append (l l' : List (Factor n)) : factorSites (l ++ l') = factorSites l ++ factorSites l' :=
  List.flatMap_append

theorem mem_factorSites {l : List (Factor n)} {x : Fin n} :
    x ∈ factorSites l ↔ ∃ f ∈ l, x = f.1 ∨ x = f.2.1 := by
  simp [factorSites]

/-- The same pair of sites, possibly in the other order, with a larger exponent. -/
def FactorLe (f g : Factor n) : Prop :=
  (f.1 = g.1 ∧ f.2.1 = g.2.1 ∨ f.1 = g.2.1 ∧ f.2.1 = g.1) ∧ f.2.2 ≤ g.2.2

/-- The same pairs of sites with larger exponents, in any order. -/
inductive FactorsLe : List (Factor n) → List (Factor n) → Prop
  | perm {l l' : List (Factor n)} (h : l.Perm l') : FactorsLe l l'
  | cons {f g : Factor n} {l l' : List (Factor n)} (h : FactorLe f g) (h' : FactorsLe l l') :
      FactorsLe (f :: l) (g :: l')
  | trans {l l' l'' : List (Factor n)} (h : FactorsLe l l') (h' : FactorsLe l' l'') : FactorsLe l l''

theorem FactorLe.of_le (x y : Fin n) {r s : ℝ} (h : r ≤ s) : FactorLe (x, y, r) (x, y, s) := ⟨Or.inl ⟨rfl, rfl⟩, h⟩

theorem FactorLe.swap (x y : Fin n) (r : ℝ) : FactorLe (x, y, r) (y, x, r) := ⟨Or.inr ⟨rfl, rfl⟩, le_rfl⟩

namespace FactorsLe

variable {l l' m m' : List (Factor n)}

theorem refl (l : List (Factor n)) : FactorsLe l l := .perm (.refl l)

theorem cons_self (f : Factor n) (h : FactorsLe l l') : FactorsLe (f :: l) (f :: l') :=
  .cons ⟨Or.inl ⟨rfl, rfl⟩, le_rfl⟩ h

theorem append_left (m : List (Factor n)) (h : FactorsLe l l') : FactorsLe (m ++ l) (m ++ l') := by
  induction m with
  | nil => exact h
  | cons f m ih => exact cons_self f ih

theorem append_right (m : List (Factor n)) (h : FactorsLe l l') : FactorsLe (l ++ m) (l' ++ m) :=
  (perm List.perm_append_comm).trans ((h.append_left m).trans (perm List.perm_append_comm))

theorem append (h : FactorsLe l l') (h' : FactorsLe m m') : FactorsLe (l ++ m) (l' ++ m') :=
  (h.append_right m).trans (h'.append_left l')

/-- The sites are the same. -/
theorem sites_perm (h : FactorsLe l l') : (factorSites l).Perm (factorSites l') := by
  induction h with
  | perm h => exact h.flatMap_right _
  | @cons f g l l' h _ ih =>
    rw [factorSites_cons, factorSites_cons]
    rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact (ih.cons _).cons _
    · rw [h1, h2]
      exact (List.Perm.swap _ _ _).trans ((ih.cons _).cons _)
  | trans _ _ ih ih' => exact ih.trans ih'

end FactorsLe

/-- A factor with the given site can be put in front, with that site first. -/
theorem exists_factor_front {l : List (Factor n)} {x : Fin n} (hx : x ∈ factorSites l) :
    ∃ r s R, FactorsLe l ((x, r, s) :: R) ∧ FactorsLe ((x, r, s) :: R) l ∧ ∃ f ∈ l, f.2.2 = s := by
  obtain ⟨f, hf, hxf⟩ := mem_factorSites.1 hx
  obtain ⟨R, hR⟩ : ∃ R, l.Perm (f :: R) := ⟨_, List.perm_cons_erase hf⟩
  obtain ⟨a, b, s⟩ := f
  rcases hxf with rfl | rfl
  · exact ⟨b, s, R, .perm hR, .perm hR.symm, _, hf, rfl⟩
  · exact ⟨a, s, R, (FactorsLe.perm hR).trans (.cons (.swap _ _ _) (.refl _)),
      (FactorsLe.cons (.swap _ _ _) (.refl _)).trans (.perm hR.symm), _, hf, rfl⟩

/-! ## The factors of a thread -/

/-- The consecutive pairs of a list of sites, with the exponent `-σ`. -/
def midFactors (σ : ℝ) : List (Fin n) → List (Factor n)
  | x :: y :: w => (x, y, -σ) :: midFactors σ w
  | [_] => []
  | [] => []

/-- The consecutive pairs of a list of sites with the exponent `-σ`, and the last site together with `a` with the
exponent `τ`. -/
def factorsFrom (τ σ : ℝ) (a : Fin n) : List (Fin n) → List (Factor n)
  | x :: y :: w => (x, y, -σ) :: factorsFrom τ σ a w
  | [z] => [(a, z, τ)]
  | [] => []

/-- The factors of a thread with the given sites. -/
def threadFactors (τ σ : ℝ) : List (Fin n) → List (Factor n)
  | [] => []
  | a :: w => factorsFrom τ σ a w

theorem odd_length_tail {x y : Fin n} {w : List (Fin n)} (h : Odd (x :: y :: w).length) : Odd w.length := by
  rw [Nat.odd_iff] at h ⊢
  simp only [List.length_cons] at h
  omega

theorem even_length_tail {x y : Fin n} {w : List (Fin n)} (h : Even (x :: y :: w).length) : Even w.length := by
  rw [Nat.even_iff] at h ⊢
  simp only [List.length_cons] at h
  omega

theorem factorsFrom_append {τ σ : ℝ} {a : Fin n} (w : List (Fin n)) : ∀ u : List (Fin n), Even u.length →
    factorsFrom τ σ a (u ++ w) = midFactors σ u ++ factorsFrom τ σ a w
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | x :: y :: u, h => congrArg ((x, y, -σ) :: ·) (factorsFrom_append w u (even_length_tail h))

theorem midFactors_append {σ : ℝ} (w : List (Fin n)) : ∀ u : List (Fin n), Even u.length →
    midFactors σ (u ++ w) = midFactors σ u ++ midFactors σ w
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | x :: y :: u, h => congrArg ((x, y, -σ) :: ·) (midFactors_append w u (even_length_tail h))

theorem factorsFrom_concat {τ σ : ℝ} {a z : Fin n} {w : List (Fin n)} (h : Even w.length) :
    factorsFrom τ σ a (w ++ [z]) = midFactors σ w ++ [(a, z, τ)] := factorsFrom_append [z] w h

theorem factorSites_factorsFrom {τ σ : ℝ} {a : Fin n} : ∀ w : List (Fin n), Odd w.length →
    (factorSites (factorsFrom τ σ a w)).Perm (a :: w)
  | [], h => absurd h (by simp)
  | [_], _ => .refl _
  | x :: y :: w, h => by
    have h1 := factorSites_factorsFrom (τ := τ) (σ := σ) (a := a) w (odd_length_tail h)
    exact ((h1.cons y).cons x).trans (((List.Perm.swap a y w).cons x).trans (List.Perm.swap a x _))

theorem factorSites_threadFactors {τ σ : ℝ} : ∀ w : List (Fin n), Even w.length →
    (factorSites (threadFactors τ σ w)).Perm w
  | [], _ => .refl _
  | a :: w, h => factorSites_factorsFrom w (by
    rw [Nat.even_iff, List.length_cons] at h
    rw [Nat.odd_iff]
    omega)

theorem midFactors_le {σ σ' : ℝ} (h : σ' ≤ σ) : ∀ w : List (Fin n), FactorsLe (midFactors σ w) (midFactors σ' w)
  | [] => .refl _
  | [_] => .refl _
  | x :: y :: w => .cons (.of_le x y (neg_le_neg h)) (midFactors_le h w)

theorem factorsFrom_le {τ σ σ' : ℝ} (h : σ' ≤ σ) (a : Fin n) : ∀ w : List (Fin n),
    FactorsLe (factorsFrom τ σ a w) (factorsFrom τ σ' a w)
  | [] => .refl _
  | [_] => .refl _
  | x :: y :: w => .cons (.of_le x y (neg_le_neg h)) (factorsFrom_le h a w)

theorem threadFactors_le {τ σ σ' : ℝ} (h : σ' ≤ σ) : ∀ w : List (Fin n),
    FactorsLe (threadFactors τ σ w) (threadFactors τ σ' w)
  | [] => .refl _
  | a :: w => factorsFrom_le h a w

/-- An even list of sites is empty or has a first and a last site and an even number of sites between them. -/
theorem eq_nil_or_ends {u : List (Fin n)} (h : Even u.length) :
    u = [] ∨ ∃ a w z, u = a :: (w ++ [z]) ∧ Even w.length := by
  rcases u with _ | ⟨a, w⟩
  · exact Or.inl rfl
  · right
    have hw : w ≠ [] := by
      rintro rfl
      simp at h
    refine ⟨a, w.dropLast, w.getLast hw, by rw [List.dropLast_append_getLast hw], ?_⟩
    have h1 := List.length_pos_iff.2 hw
    rw [Nat.even_iff, List.length_cons] at h
    rw [Nat.even_iff, List.length_dropLast]
    omega

/-! ### Reversal -/

theorem midFactors_reverse {σ : ℝ} : ∀ w : List (Fin n), Even w.length →
    FactorsLe (midFactors σ w) (midFactors σ w.reverse)
  | [], _ => .refl _
  | [_], h => absurd h (by simp)
  | x :: y :: w, h => by
    have h1 := even_length_tail h
    have h2 : (x :: y :: w).reverse = w.reverse ++ [y, x] := by simp
    rw [h2, midFactors_append _ _ (by rwa [List.length_reverse])]
    exact (FactorsLe.cons (.swap x y (-σ)) (midFactors_reverse w h1)).trans
      (.perm (List.perm_append_comm (l₁ := [(y, x, -σ)])))

theorem threadFactors_reverse {τ σ : ℝ} {w : List (Fin n)} (h : Even w.length) :
    FactorsLe (threadFactors τ σ w) (threadFactors τ σ w.reverse) := by
  rcases eq_nil_or_ends h with rfl | ⟨a, u, z, rfl, hu⟩
  · exact .refl _
  · have h1 : (a :: (u ++ [z])).reverse = z :: (u.reverse ++ [a]) := by simp
    have h2 : Even u.reverse.length := by rwa [List.length_reverse]
    rw [h1]
    change FactorsLe (factorsFrom τ σ a (u ++ [z])) (factorsFrom τ σ z (u.reverse ++ [a]))
    rw [factorsFrom_concat hu, factorsFrom_concat h2]
    exact (midFactors_reverse u hu).append (.cons (.swap a z τ) (.refl _))

/-! ### Meetings and turns -/

/-- **A meeting.** Two neighbours `x`, `y` of a thread, the first at an even position, are removed. Either the thread is
finished, or one of them belongs to the pair of the first and the last site and the other to a middle pair, or both
belong to middle pairs. The partners `r` and `r'` form a new pair. -/
theorem meet_cases {u v : List (Fin n)} (x y : Fin n) (hu : Even u.length) (hv : Even v.length) (τ σ : ℝ) :
    (u = [] ∧ v = []) ∨
    (∃ x' y' r r' M, (x' = x ∧ y' = y ∨ x' = y ∧ y' = x) ∧
      FactorsLe (threadFactors τ σ (u ++ x :: y :: v)) ((x', r, τ) :: (y', r', -σ) :: M) ∧
      ∀ σ' ≤ σ, FactorsLe ((r, r', τ) :: M) (threadFactors τ σ' (u ++ v))) ∨
    (∃ r r' M, FactorsLe (threadFactors τ σ (u ++ x :: y :: v)) ((x, r, -σ) :: (y, r', -σ) :: M) ∧
      ∀ σ' ≤ σ, FactorsLe ((r, r', -σ') :: M) (threadFactors τ σ' (u ++ v))) := by
  rcases eq_nil_or_ends hu with rfl | ⟨a, w, p, rfl, hw⟩
  · rcases eq_nil_or_ends hv with rfl | ⟨a, w, z, rfl, hw⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨x, y, z, a, midFactors σ w, Or.inl ⟨rfl, rfl⟩, ?_, fun σ' h => ?_⟩)
      · change FactorsLe ((y, a, -σ) :: factorsFrom τ σ x (w ++ [z])) _
        rw [factorsFrom_concat hw]
        exact .perm ((List.perm_append_comm (l₂ := [(x, z, τ)])).cons _ |>.trans (List.Perm.swap _ _ _))
      · change FactorsLe _ (factorsFrom τ σ' a (w ++ [z]))
        rw [factorsFrom_concat hw]
        exact (FactorsLe.cons (.swap z a τ) (midFactors_le h w)).trans
          (.perm (List.perm_append_comm (l₁ := [(a, z, τ)])))
  · right
    have e1 : ∀ t : List (Fin n), a :: (w ++ [p]) ++ t = a :: (w ++ p :: t) := fun t => by simp
    rw [e1, e1]
    have e2 : ∀ (σ : ℝ) (t : List (Fin n)), threadFactors τ σ (a :: (w ++ t)) =
        midFactors σ w ++ factorsFrom τ σ a t := fun σ t => factorsFrom_append t w hw
    simp only [e2]
    rcases v with _ | ⟨c, v⟩
    · left
      refine ⟨y, x, a, p, midFactors σ w, Or.inr ⟨rfl, rfl⟩, ?_, fun σ' h => ?_⟩
      · change FactorsLe (midFactors σ w ++ [(p, x, -σ), (a, y, τ)]) _
        refine (FactorsLe.perm List.perm_append_comm).trans ?_
        refine (FactorsLe.perm (List.Perm.swap _ _ _)).trans ?_
        exact .cons (.swap a y τ) (.cons (.swap p x (-σ)) (.refl _))
      · change FactorsLe _ (midFactors σ' w ++ [(a, p, τ)])
        exact (FactorsLe.cons_self _ (midFactors_le h w)).trans (.perm (List.perm_append_comm (l₁ := [(a, p, τ)])))
    · right
      refine ⟨p, c, midFactors σ w ++ factorsFrom τ σ a v, ?_, fun σ' h => ?_⟩
      · change FactorsLe (midFactors σ w ++ (p, x, -σ) :: (y, c, -σ) :: factorsFrom τ σ a v) _
        refine (FactorsLe.perm List.perm_middle).trans (.cons (.swap p x (-σ)) ?_)
        exact .perm List.perm_middle
      · change FactorsLe _ (midFactors σ' w ++ (p, c, -σ') :: factorsFrom τ σ' a v)
        exact (FactorsLe.cons_self _ ((midFactors_le h w).append (factorsFrom_le h a v))).trans
          (.perm List.perm_middle.symm)

/-- Two sites are inserted at an odd position. -/
theorem threadFactors_insert {u v : List (Fin n)} (x y : Fin n) (hu : Odd u.length) (τ σ : ℝ) :
    ((x, y, -σ) :: threadFactors τ σ (u ++ v)).Perm (threadFactors τ σ (u ++ x :: y :: v)) := by
  rcases u with _ | ⟨a, w⟩
  · simp at hu
  · have hw : Even w.length := by
      rw [Nat.odd_iff, List.length_cons] at hu
      rw [Nat.even_iff]
      omega
    change (_ :: factorsFrom τ σ a (w ++ v)).Perm (factorsFrom τ σ a (w ++ x :: y :: v))
    rw [factorsFrom_append _ w hw, factorsFrom_append _ w hw]
    exact List.perm_middle.symm

/-! ### A change of the sites -/

/-- The factors with other sites. -/
def mapFactor (g : Fin n → Fin n) (f : Factor n) : Factor n := (g f.1, g f.2.1, f.2.2)

theorem factorsFrom_map (g : Fin n → Fin n) {τ σ : ℝ} (a : Fin n) : ∀ w : List (Fin n),
    factorsFrom τ σ (g a) (w.map g) = (factorsFrom τ σ a w).map (mapFactor g)
  | [] => rfl
  | [_] => rfl
  | x :: y :: w => congrArg ((g x, g y, -σ) :: ·) (factorsFrom_map g a w)

theorem threadFactors_map (g : Fin n → Fin n) {τ σ : ℝ} : ∀ w : List (Fin n),
    threadFactors τ σ (w.map g) = (threadFactors τ σ w).map (mapFactor g)
  | [] => rfl
  | a :: w => factorsFrom_map g a w

theorem factorSites_map (g : Fin n → Fin n) (l : List (Factor n)) :
    factorSites (l.map (mapFactor g)) = (factorSites l).map g := by
  induction l with
  | nil => rfl
  | cons f l ih => exact congrArg (fun t => g f.1 :: g f.2.1 :: t) ih

/-! ## The factors of a state -/

/-- The factors of all threads: the exponent of the middle pairs of a thread of level `l` is `-(σ c^l)`. -/
def readFactors (τ σ c : ℝ) (T : List (Thread n)) : List (Factor n) :=
  T.flatMap fun θ => threadFactors τ (σ * c ^ θ.level) θ.sites

/-- Every thread has an even number of sites. -/
def EvenThreads (T : List (Thread n)) : Prop := ∀ θ ∈ T, Even θ.sites.length

section States

variable {τ σ c : ℝ} {T T₁ T₂ : List (Thread n)}

theorem readFactors_mid (T₁ T₂ : List (Thread n)) (θ : Thread n) : readFactors τ σ c (T₁ ++ θ :: T₂) =
    readFactors τ σ c T₁ ++ (threadFactors τ (σ * c ^ θ.level) θ.sites ++ readFactors τ σ c T₂) := by
  simp only [readFactors, List.flatMap_append, List.flatMap_cons]

theorem threadSites_mid (T₁ T₂ : List (Thread n)) (θ : Thread n) :
    threadSites (T₁ ++ θ :: T₂) = threadSites T₁ ++ (θ.sites ++ threadSites T₂) := by
  simp only [threadSites, List.flatMap_append, List.flatMap_cons]

/-- **The sites of the factors are the sites of the threads.** -/
theorem factorSites_readFactors (h : EvenThreads T) : (factorSites (readFactors τ σ c T)).Perm (threadSites T) := by
  induction T with
  | nil => exact .refl _
  | cons θ T ih =>
    have h1 : readFactors τ σ c (θ :: T) = threadFactors τ (σ * c ^ θ.level) θ.sites ++ readFactors τ σ c T := rfl
    have h2 : threadSites (θ :: T) = θ.sites ++ threadSites T := rfl
    rw [h1, h2, factorSites_append]
    exact (factorSites_threadFactors _ (h θ (by simp))).append (ih fun θ' h' => h θ' (by simp [h']))

/-- One thread is changed. -/
theorem readFactors_mid_le {θ θ' : Thread n} (h : FactorsLe (threadFactors τ (σ * c ^ θ.level) θ.sites)
    (threadFactors τ (σ * c ^ θ'.level) θ'.sites)) :
    FactorsLe (readFactors τ σ c (T₁ ++ θ :: T₂)) (readFactors τ σ c (T₁ ++ θ' :: T₂)) := by
  rw [readFactors_mid, readFactors_mid]
  exact (h.append_right _).append_left _

theorem pow_level_le (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hc' : c ≤ 1) {l l' : ℕ} (h : l ≤ l') : σ * c ^ l' ≤ σ * c ^ l :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc' h) hσ

theorem readFactors_lift (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hc' : c ≤ 1) {l l' : ℕ} (h : l ≤ l') (u : List (Fin n)) :
    FactorsLe (readFactors τ σ c (T₁ ++ ⟨l, u⟩ :: T₂)) (readFactors τ σ c (T₁ ++ ⟨l', u⟩ :: T₂)) :=
  readFactors_mid_le (threadFactors_le (pow_level_le hσ hc hc' h) u)

theorem readFactors_flip {l : ℕ} {u : List (Fin n)} (hu : Even u.length) :
    FactorsLe (readFactors τ σ c (T₁ ++ ⟨l, u⟩ :: T₂)) (readFactors τ σ c (T₁ ++ ⟨l, u.reverse⟩ :: T₂)) :=
  readFactors_mid_le (threadFactors_reverse hu)

theorem readFactors_drop (l : ℕ) : readFactors τ σ c (T₁ ++ ⟨l, []⟩ :: T₂) = readFactors τ σ c (T₁ ++ T₂) := by
  rw [readFactors_mid, readFactors, readFactors, readFactors, List.flatMap_append]
  rfl

theorem readFactors_perm {T' : List (Thread n)} (h : T.Perm T') :
    (readFactors τ σ c T).Perm (readFactors τ σ c T') := h.flatMap_right _

theorem readFactors_turn {l : ℕ} {u v : List (Fin n)} (x y : Fin n) (hu : Odd u.length) :
    ((x, y, -(σ * c ^ l)) :: readFactors τ σ c (T₁ ++ ⟨l, u ++ v⟩ :: T₂)).Perm
      (readFactors τ σ c (T₁ ++ ⟨l, u ++ x :: y :: v⟩ :: T₂)) := by
  rw [readFactors_mid, readFactors_mid]
  refine List.perm_middle.symm.trans (List.Perm.append_left _ ?_)
  exact (threadFactors_insert x y hu τ (σ * c ^ l)).append_right _

/-- The site `x` is replaced by `y` in all sites. -/
def moveSite (x y z : Fin n) : Fin n := if z = x then y else z

theorem map_moveSite {x y : Fin n} {w : List (Fin n)} (h : x ∉ w) : w.map (moveSite x y) = w := by
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id w)
  refine ite_eq_right fun h' => h ?_
  rwa [← h']

theorem readFactors_map (g : Fin n → Fin n) (T : List (Thread n)) :
    readFactors τ σ c (T.map fun θ => ⟨θ.level, θ.sites.map g⟩) = (readFactors τ σ c T).map (mapFactor g) := by
  induction T with
  | nil => rfl
  | cons θ T ih =>
    change threadFactors τ (σ * c ^ θ.level) (θ.sites.map g) ++ readFactors τ σ c (T.map fun θ => ⟨θ.level, _⟩) =
      (threadFactors τ (σ * c ^ θ.level) θ.sites ++ readFactors τ σ c T).map (mapFactor g)
    rw [ih, threadFactors_map, List.map_append]

theorem map_threads_moveSite {x y : Fin n} (h : x ∉ threadSites T) :
    (T.map fun θ => (⟨θ.level, θ.sites.map (moveSite x y)⟩ : Thread n)) = T := by
  refine (List.map_congr_left fun θ hθ => ?_).trans (List.map_id T)
  have h1 : x ∉ θ.sites := fun h' => h (List.mem_flatMap.2 ⟨θ, hθ, h'⟩)
  rw [map_moveSite h1]
  rfl

theorem readFactors_slide {l : ℕ} {u v : List (Fin n)} {x y : Fin n}
    (h : (threadSites (T₁ ++ ⟨l, u ++ x :: v⟩ :: T₂)).Nodup) :
    readFactors τ σ c (T₁ ++ ⟨l, u ++ y :: v⟩ :: T₂) =
      (readFactors τ σ c (T₁ ++ ⟨l, u ++ x :: v⟩ :: T₂)).map (mapFactor (moveSite x y)) := by
  have h1 : (threadSites T₁ ++ (u ++ x :: v ++ threadSites T₂)).Perm
      (x :: (threadSites T₁ ++ (u ++ (v ++ threadSites T₂)))) := by
    rw [List.append_assoc, List.cons_append, ← List.append_assoc, ← List.append_assoc (threadSites T₁)]
    exact List.perm_middle
  rw [threadSites_mid] at h
  have h2 := (List.nodup_cons.1 (h1.nodup_iff.1 h)).1
  simp only [List.mem_append, not_or] at h2
  obtain ⟨h3, h4, h5, h6⟩ := h2
  rw [← readFactors_map, List.map_append, List.map_cons, map_threads_moveSite h3, map_threads_moveSite h6,
    List.map_append, List.map_cons, map_moveSite h4, map_moveSite h5, moveSite, ite_eq_left rfl]

/-- All exponents are small. -/
theorem abs_readFactors_le (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) :
    ∀ f ∈ readFactors τ σ c T, |f.2.2| ≤ σ := by
  have key : ∀ (s : ℝ), 0 ≤ s → s ≤ σ → ∀ (a : Fin n) (w : List (Fin n)), ∀ f ∈ factorsFrom τ s a w, |f.2.2| ≤ σ := by
    intro s hs hsσ a w
    induction w using factorsFrom.induct with
    | case1 x y w ih =>
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · rwa [abs_neg, abs_of_nonneg hs]
      · exact ih f hf
    | case2 z =>
      intro f hf
      rw [List.mem_singleton.1 hf, abs_of_nonneg hτ]
      exact hτσ
    | case3 => exact fun f hf => absurd hf List.not_mem_nil
  intro f hf
  obtain ⟨θ, -, hf⟩ := List.mem_flatMap.1 hf
  have h1 : σ * c ^ θ.level ≤ σ := mul_le_of_le_one_right hσ (pow_le_one₀ hc hc')
  have h0 : 0 ≤ σ * c ^ θ.level := mul_nonneg hσ (pow_nonneg hc _)
  rcases hs : θ.sites with _ | ⟨a, w⟩
  · rw [hs] at hf
    exact absurd hf List.not_mem_nil
  · rw [hs] at hf
    exact key _ h0 h1 a w f hf

/-! ## The start -/

theorem PairsInBlocks.even {P : List (Finset (Fin n))} {w : List (Fin n)} (h : PairsInBlocks P w) :
    Even w.length := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    rw [Nat.even_iff] at ih ⊢
    simp only [List.length_cons]
    omega

theorem PairsInBlocks.exists_pairs {P : List (Finset (Fin n))} {w : List (Fin n)} (h : PairsInBlocks P w) :
    ∃ m : List (Fin n × Fin n), (∀ p ∈ m, SameBlock P p.1 p.2) ∧ 2 * m.length = w.length ∧
      ∀ s : ℝ, midFactors s w = m.map fun p => (p.1, p.2, -s) := by
  induction h with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl⟩
  | @cons x y w h _ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    refine ⟨(x, y) :: m, ?_, ?_, fun s => congrArg ((x, y, -s) :: ·) (h3 s)⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [h, h1 p hp]
    · simp only [List.length_cons]
      omega

theorem evenThreads_of_startsAs {P : List (Finset (Fin n))} {d : List (Edge n)}
    (h : List.Forall₂ (StartsAs P) d T) : EvenThreads T := by
  induction h with
  | nil => exact fun θ hθ => absurd hθ List.not_mem_nil
  | cons h _ ih =>
    intro θ hθ
    rcases List.mem_cons.1 hθ with rfl | hθ
    · obtain ⟨-, w, hw, hs⟩ := h
      have h1 := hw.even
      rw [Nat.even_iff] at h1 ⊢
      rw [hs]
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega
    · exact ih θ hθ

/-- **The factors at the start** are the links, with the exponent `τ`, and pairs of sites that are in one block, with
the exponent `-σ`. -/
theorem exists_start_factors {P : List (Finset (Fin n))} {d : List (Edge n)}
    (h : List.Forall₂ (StartsAs P) d T) (τ σ c : ℝ) :
    ∃ m : List (Fin n × Fin n), (∀ p ∈ m, SameBlock P p.1 p.2) ∧
      2 * (m.length + d.length) = (threadSites T).length ∧
      ((m.map fun p => (p.1, p.2, -σ)) ++ d.map fun l => (l.1.1, l.1.2, τ)).Perm (readFactors τ σ c T) := by
  induction h with
  | nil => exact ⟨[], by simp, rfl, .refl _⟩
  | @cons l θ d T h _ ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih
    obtain ⟨h0, w, hw, hs⟩ := h
    obtain ⟨m', h1', h2', h3'⟩ := hw.exists_pairs
    refine ⟨m' ++ m, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      exacts [h1' p hp, h1 p hp]
    · have e1 : threadSites (θ :: T) = θ.sites ++ threadSites T := rfl
      rw [e1, hs]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have e1 : readFactors τ σ c (θ :: T) = threadFactors τ (σ * c ^ θ.level) θ.sites ++ readFactors τ σ c T := rfl
      have e2 : threadFactors τ σ (l.1.1 :: (w ++ [l.1.2])) = midFactors σ w ++ [(l.1.1, l.1.2, τ)] :=
        factorsFrom_concat hw.even
      rw [e1, h0, hs, pow_zero, mul_one, e2, h3', List.map_append, List.append_assoc, List.append_assoc, List.map_cons]
      refine List.Perm.append_left _ (List.perm_middle.trans ?_)
      exact h3.cons _

end States

end StrongKDesign

end
