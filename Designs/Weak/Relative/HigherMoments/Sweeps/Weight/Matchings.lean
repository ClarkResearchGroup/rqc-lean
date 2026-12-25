import Designs.Weak.Relative.HigherMoments.Sweeps.Weight.Definition

/-!
# From matchings of blocks to matchings of sites

Continuation of `Definition.lean`. The blocks are consecutive pieces of a list of sites. If the path gap holds in the
form
`γ (1 - E a) ≤ ∑ (1 - E {s, s'})`, with the sum over consecutive sites `s, s'` of `a` (`GapHyp`), then the matching sum over
blocks is at most the matching sum over sites with weight `2 z / γ`. The latter is at most a convex combination of products
`∏ (1 + w (1 - E {s, s'}))` over matchings of consecutive sites. A bound `S† (∏ ...) S ≤ 1` for each matching gives
`S† W S ≤ 1` for the exponential weight `W = wBlk (1 + α) T bs`.

## Main results

* `zBlk_le_zSite`: blocks to sites.
* `zSite_le_ySite`: the convex recursion `ySite` dominates.
* `conj_ySite_le_one`: `S† ySite S ≤ 1` from the products over matchings.
-/

noncomputable section

namespace StrongKDesign

namespace IntervalProj

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} [DecidableEq V] (E : Finset V → 𝒜)

/-- The operator of a link: `1 - E {s, s'}`. -/
def lk (s s' : V) : 𝒜 := 1 - E {s, s'}

/-- The sum of the link operators over consecutive sites of the list. -/
def lkSum : List V → 𝒜
  | [] => 0
  | [_] => 0
  | s :: s' :: l => lk E s s' + lkSum (s' :: l)

/-- The matching sum over consecutive sites. -/
def zSite (z : ℝ) (T : 𝒜) : List V → 𝒜
  | [] => T
  | [_] => T
  | s :: s' :: l => zSite z T (s' :: l) + z • (lk E s s' * zSite z T l)

/-- The convex recursion: with probability one half the link is used, with factor `1 + w (1 - E {s, s'})`. -/
def ySite (w : ℝ) (T : 𝒜) : List V → 𝒜
  | [] => T
  | [_] => T
  | s :: s' :: l => (1 / 2 : ℝ) • ySite w T (s' :: l) + (1 / 2 : ℝ) • ((1 + w • lk E s s') * ySite w T l)

variable {E}

/-- The list has no repetition and avoids `UT`. -/
def SiteOK (UT : Finset V) (l : List V) : Prop := l.Nodup ∧ Disjoint l.toFinset UT

theorem SiteOK.tail {UT : Finset V} {s : V} {l : List V} (h : SiteOK UT (s :: l)) : SiteOK UT l :=
  ⟨(List.nodup_cons.1 h.1).2, Finset.disjoint_of_subset_left (by simp [Finset.subset_insert]) h.2⟩

theorem SiteOK.append_right {UT : Finset V} {a l : List V} (h : SiteOK UT (a ++ l)) : SiteOK UT l := by
  induction a with
  | nil => exact h
  | cons s a ih => exact ih h.tail

theorem disj_pair {UT : Finset V} {s s' : V} {l : List V} (h : SiteOK UT (s :: s' :: l)) :
    Disjoint (l.toFinset ∪ UT) {s, s'} := by
  obtain ⟨h1, h2⟩ := h
  rw [Finset.disjoint_left] at h2 ⊢
  simp only [List.nodup_cons, List.mem_cons, not_or] at h1
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases Finset.mem_union.1 hx with h | h
  · rw [List.mem_toFinset] at h
    rcases hx' with rfl | rfl
    · exact h1.1.2 h
    · exact h1.2.1 h
  · exact h2 (by simp only [List.mem_toFinset, List.mem_cons]; tauto) h

theorem zSite_loc (hE : TwirlFam E) {z : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) :
    ∀ l : List V, Loc E (l.toFinset ∪ UT) (zSite E z T l)
  | [] => hT.mono Finset.subset_union_right
  | [_] => hT.mono Finset.subset_union_right
  | s :: s' :: l => by
    refine ((zSite_loc hE hT (s' :: l)).mono ?_).add (Loc.smul (Loc.mul ?_ ((zSite_loc hE hT l).mono ?_)) z)
    · intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; tauto
    · refine (loc_one_sub hE {s, s'}).mono ?_
      intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    · intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; tauto

theorem ySite_loc (hE : TwirlFam E) {w : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) :
    ∀ l : List V, Loc E (l.toFinset ∪ UT) (ySite E w T l)
  | [] => hT.mono Finset.subset_union_right
  | [_] => hT.mono Finset.subset_union_right
  | s :: s' :: l => by
    refine (((ySite_loc hE hT (s' :: l)).mono ?_).smul _).add
      (Loc.smul (Loc.mul (Loc.one.add (Loc.smul ?_ w)) ((ySite_loc hE hT l).mono ?_)) _)
    · intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; tauto
    · refine (loc_one_sub hE {s, s'}).mono ?_
      intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    · intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; tauto

/-- An operator local to `U` commutes with the link sum of a list that avoids `U`. -/
theorem commute_lkSum {U : Finset V} {X : 𝒜} (hX : Loc E U X) :
    ∀ a : List V, Disjoint U a.toFinset → Commute X (lkSum E a)
  | [], _ => Commute.zero_right X
  | [_], _ => Commute.zero_right X
  | s :: s' :: l, hd => by
    refine Commute.add_right ((Commute.one_right X).sub_right (hX _ ?_)) (commute_lkSum hX (s' :: l) ?_)
    · refine Finset.disjoint_of_subset_right ?_ hd
      intro x; simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine Finset.disjoint_of_subset_right ?_ hd
      intro x; simp only [List.mem_toFinset, List.mem_cons]; tauto

theorem lkSum_append (a : List V) (s : V) (l : List V) :
    lkSum E (a ++ s :: l) = lkSum E (a ++ [s]) + lkSum E (s :: l) := by
  induction a with
  | nil => simp [lkSum]
  | cons t a ih =>
    cases a with
    | nil => simp [lkSum]
    | cons t' a =>
      simp only [List.cons_append, lkSum] at ih ⊢
      rw [ih, add_assoc]

variable [PartialOrder 𝒜]

variable (E) in
/-- The path gap for lists of sites. -/
def GapHyp (γ : ℝ) : Prop := ∀ a : List V, a.Nodup → 2 ≤ a.length → γ • (1 - E a.toFinset) ≤ lkSum E a

variable [StarOrderedRing 𝒜]

theorem lk_nonneg (hE : TwirlFam E) (s s' : V) : 0 ≤ lk E s s' := (hE.proj _).one_sub_nonneg

theorem lkSum_nonneg (hE : TwirlFam E) : ∀ a : List V, 0 ≤ lkSum E a
  | [] => le_rfl
  | [_] => le_rfl
  | s :: s' :: l => add_nonneg (lk_nonneg hE s s') (lkSum_nonneg hE (s' :: l))

/-- `lk s s' * X` is monotone in operators `X` local to a set that avoids `s, s'`. -/
theorem lk_mul_le (hE : TwirlFam E) {U : Finset V} {X Y : 𝒜} {s s' : V} (hX : Loc E U X) (hY : Loc E U Y)
    (hd : Disjoint U {s, s'}) (h : X ≤ Y) : lk E s s' * X ≤ lk E s s' * Y :=
  mul_le_mul_of_commute_left h (lk_nonneg hE s s') ((Commute.one_right _).sub_right ((hY.sub hX) _ hd)).symm

theorem lk_mul_nonneg (hE : TwirlFam E) {U : Finset V} {X : 𝒜} {s s' : V} (hX : Loc E U X)
    (hd : Disjoint U {s, s'}) (h : 0 ≤ X) : 0 ≤ lk E s s' * X := one_sub_mul_nonneg hE hX h hd

theorem zSite_nonneg (hE : TwirlFam E) {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) : ∀ l : List V, SiteOK UT l → 0 ≤ zSite E z T l
  | [], _ => hT0
  | [_], _ => hT0
  | _ :: s' :: l, h => add_nonneg (zSite_nonneg hE hz hT hT0 (s' :: l) h.tail)
      (smul_nonneg hz (lk_mul_nonneg hE (zSite_loc hE hT l) (disj_pair h) (zSite_nonneg hE hz hT hT0 l h.tail.tail)))

theorem zSite_le_cons (hE : TwirlFam E) {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) (s : V) (l : List V) (h : SiteOK UT (s :: l)) :
    zSite E z T l ≤ zSite E z T (s :: l) := by
  cases l with
  | nil => exact le_rfl
  | cons s' l =>
    exact le_add_of_nonneg_right (smul_nonneg hz
      (lk_mul_nonneg hE (zSite_loc hE hT l) (disj_pair h) (zSite_nonneg hE hz hT hT0 l h.tail.tail)))

theorem zSite_le_append (hE : TwirlFam E) {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) (l : List V) : ∀ a : List V, SiteOK UT (a ++ l) → zSite E z T l ≤ zSite E z T (a ++ l)
  | [], _ => le_rfl
  | s :: a, h => (zSite_le_append hE hz hT hT0 l a h.tail).trans (zSite_le_cons hE hz hT hT0 s (a ++ l) h)

/-- Adding the sites `a` in front of `s :: l`: half of the new terms with links up to `s` go with the sites `l`, half of
the new terms with links inside `a` go with the sites `s :: l`. -/
theorem zSite_append_ge (hE : TwirlFam E) {w : ℝ} (hw : 0 ≤ w) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) (s : V) (l : List V) : ∀ a : List V, SiteOK UT (a ++ s :: l) →
      zSite E (2 * w) T (s :: l) + w • (lkSum E (a ++ [s]) * zSite E (2 * w) T l) +
        w • (lkSum E a * zSite E (2 * w) T (s :: l)) ≤ zSite E (2 * w) T (a ++ s :: l)
  | [], _ => by simp [lkSum]
  | [_], h => by
    have h0 := lk_mul_nonneg hE (zSite_loc hE (z := 2 * w) hT l) (disj_pair h)
      (zSite_nonneg hE (by positivity) hT hT0 l h.tail.tail)
    simp only [List.cons_append, List.nil_append, lkSum, zero_mul, smul_zero, add_zero, zSite]
    exact add_le_add_right (smul_le_smul_of_nonneg_right (by linarith) h0) _
  | t :: t' :: a, h => by
    have hz : 0 ≤ 2 * w := by positivity
    have ih := zSite_append_ge hE hw hT hT0 s l (t' :: a) h.tail
    have h2 : SiteOK UT (a ++ s :: l) := h.tail.tail
    have hd : Disjoint ((a ++ s :: l).toFinset ∪ UT) {t, t'} := disj_pair h
    have m1 : zSite E (2 * w) T (s :: l) ≤ zSite E (2 * w) T (a ++ s :: l) := zSite_le_append hE hz hT hT0 _ a h2
    have m2 : zSite E (2 * w) T l ≤ zSite E (2 * w) T (s :: l) :=
      zSite_le_cons hE hz hT hT0 s l h2.append_right
    have l0 : Loc E ((a ++ s :: l).toFinset ∪ UT) (zSite E (2 * w) T (a ++ s :: l)) := zSite_loc hE hT _
    have l1 : Loc E ((a ++ s :: l).toFinset ∪ UT) (zSite E (2 * w) T (s :: l)) :=
      (zSite_loc hE hT _).mono (by
        intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_append]; tauto)
    have l2 : Loc E ((a ++ s :: l).toFinset ∪ UT) (zSite E (2 * w) T l) :=
      (zSite_loc hE hT _).mono (by
        intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_cons]; tauto)
    have k1 := smul_le_smul_of_nonneg_left (lk_mul_le hE l1 l0 hd m1) hw
    have k2 := smul_le_smul_of_nonneg_left (lk_mul_le hE l2 l0 hd (m2.trans m1)) hw
    show _ ≤ zSite E (2 * w) T (t' :: a ++ s :: l) + (2 * w) • (lk E t t' * zSite E (2 * w) T (a ++ s :: l))
    refine le_trans (le_of_eq ?_) (add_le_add ih (add_le_add k2 k1) |>.trans (le_of_eq ?_))
    · simp only [List.cons_append, lkSum, add_mul, smul_add]
      abel
    · rw [two_mul, add_smul]

/-- The blocks are non-empty lists of sites that satisfy `good`. -/
def BlksOK (good : Finset V → Prop) (bs : List (List V)) : Prop := ∀ b ∈ bs, b ≠ [] ∧ good b.toFinset

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
theorem un_blocks (UT : Finset V) : ∀ bs : List (List V),
    un UT (bs.map List.toFinset) = bs.flatten.toFinset ∪ UT
  | [] => by simp [un]
  | b :: bs => by simp [un, un_blocks UT bs, Finset.union_assoc]

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] in
theorem blkChain_of {good : Finset V → Prop} {UT : Finset V} : ∀ bs : List (List V), BlksOK good bs →
    SiteOK UT bs.flatten → BlkChain good UT (bs.map List.toFinset)
  | [], _, _ => trivial
  | b :: bs, h, hs => by
    refine ⟨(h b List.mem_cons_self).2, ?_, blkChain_of bs (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
      (SiteOK.append_right (a := b) hs)⟩
    rw [un_blocks, Finset.disjoint_union_right]
    have h1 := hs.1
    rw [List.flatten_cons, List.nodup_append] at h1
    refine ⟨?_, Finset.disjoint_of_subset_left ?_ hs.2⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact h1.2.2 x (List.mem_toFinset.1 hx) x (List.mem_toFinset.1 hx') rfl
    · intro x; simp only [List.mem_toFinset, List.flatten_cons, List.mem_append]; tauto

/-- **From blocks to sites**, with the links inside the first block kept for the next step. -/
theorem zBlk_add_le_zSite (hE : TwirlFam E) {good : Finset V → Prop} {γ w z : ℝ} (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hγ : z = w * γ) (hgap : GapHyp E γ) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT0 : 0 ≤ T) :
    ∀ (bs : List (List V)) (b : List V), BlksOK good (b :: bs) → SiteOK UT (b :: bs).flatten →
      zBlk E z T ((b :: bs).map List.toFinset) + w • (lkSum E b * zSite E (2 * w) T bs.flatten) ≤
          zSite E (2 * w) T (b :: bs).flatten ∧
        zBlk E z T (bs.map List.toFinset) ≤ zSite E (2 * w) T bs.flatten
  | [], b, _, hs => by
    refine ⟨?_, le_rfl⟩
    have hz : 0 ≤ 2 * w := by positivity
    rw [List.flatten_cons, List.flatten_nil, List.append_nil] at *
    show T + w • (lkSum E b * T) ≤ _
    clear * - hE hT hT0 hs hw hz
    induction b with
    | nil => simp [lkSum, zSite]
    | cons s a ih =>
      cases a with
      | nil => simp [lkSum, zSite]
      | cons s' a =>
        have ih := ih hs.tail
        have l0 := zSite_loc hE (z := 2 * w) hT a
        have k1 : T ≤ zSite E (2 * w) T a := by
          have := zSite_le_append hE hz hT hT0 [] a (by rw [List.append_nil]; exact hs.tail.tail)
          rwa [List.append_nil] at this
        have k2 := lk_mul_le hE (hT.mono Finset.subset_union_right) l0 (disj_pair hs) k1
        have k3 := lk_mul_nonneg hE l0 (disj_pair hs) (zSite_nonneg hE hz hT hT0 a hs.tail.tail)
        have k4 := (smul_le_smul_of_nonneg_left k2 hw).trans
          (smul_le_smul_of_nonneg_right (show w ≤ 2 * w by linarith) k3)
        refine le_trans (le_of_eq ?_) (add_le_add ih k4)
        simp only [lkSum, add_mul, smul_add]
        abel
  | b' :: bs, b, hb, hs => by
    have hz2 : 0 ≤ 2 * w := by positivity
    have hb' : BlksOK good (b' :: bs) := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hs' : SiteOK UT (b' :: bs).flatten := SiteOK.append_right (a := b) hs
    obtain ⟨ih1, ih2⟩ := zBlk_add_le_zSite hE hw hz hγ hgap hT hT0 bs b' hb' hs'
    have hs'' : SiteOK UT bs.flatten := SiteOK.append_right (a := b') hs'
    have hch := blkChain_of (UT := UT) (b' :: bs) hb' hs'
    set L := bs.map List.toFinset with hL
    have hZ0 : 0 ≤ zBlk E z T L := zBlk_nonneg hE hz hT hT0 L hch.2.2
    have hS0 : 0 ≤ zSite E (2 * w) T bs.flatten := zSite_nonneg hE hz2 hT hT0 _ hs''
    have hSl := zSite_loc hE (z := 2 * w) hT bs.flatten
    have hZl : Loc E (bs.flatten.toFinset ∪ UT) (zBlk E z T L) := by
      have := zBlk_loc hE (z := z) hT L
      rwa [hL, un_blocks] at this
    have hnd := hs.1
    have hdis : Disjoint (bs.flatten.toFinset ∪ UT) (b ++ b').toFinset := by
      have h1 := hs.2
      rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc, List.nodup_append] at hnd
      rw [Finset.disjoint_union_left]
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact hnd.2.2 x (List.mem_toFinset.1 hx') x (List.mem_toFinset.1 hx) rfl
      · refine (Finset.disjoint_of_subset_left ?_ h1).symm
        intro x; simp only [List.mem_toFinset, List.flatten_cons, List.mem_append]; tauto
    have hb1 := (hb b List.mem_cons_self).1
    have hb2 := (hb b' (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hnd2 : (b ++ b').Nodup := by
      rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc] at hnd
      exact (List.nodup_append.1 hnd).1
    have hlen : 2 ≤ (b ++ b').length := by
      have := List.length_pos_iff.2 hb1
      have := List.length_pos_iff.2 hb2
      rw [List.length_append]
      omega
    have hg := hgap (b ++ b') hnd2 hlen
    -- the pair of blocks
    have p1 : z • ((1 - E (b.toFinset ∪ b'.toFinset)) * zBlk E z T L) ≤
        w • (lkSum E (b ++ b') * zSite E (2 * w) T bs.flatten) := by
      have e (X : 𝒜) : z • X = w • γ • X := by rw [hγ, mul_smul]
      rw [← List.toFinset_append, e]
      refine smul_le_smul_of_nonneg_left ?_ hw
      rw [← smul_mul_assoc]
      have pp : (0 : 𝒜) ≤ 1 - E (b ++ b').toFinset := (hE.proj _).one_sub_nonneg
      have cc : ∀ {X}, Loc E (bs.flatten.toFinset ∪ UT) X → Commute X (1 - E (b ++ b').toFinset) := fun hX =>
        (Commute.one_right _).sub_right (hX _ hdis)
      refine (mul_le_mul_of_commute hg hZ0 ?_).trans ?_
      · exact (commute_lkSum hZl _ hdis).symm.sub_left ((cc hZl).symm.smul_left _)
      · exact mul_le_mul_of_commute_left ih2 (lkSum_nonneg hE _) (commute_lkSum (hSl.sub hZl) _ hdis).symm
    refine ⟨?_, ?_⟩
    · obtain ⟨s, a', rfl⟩ := List.exists_cons_of_ne_nil hb2
      have q1 := zSite_append_ge hE hw hT hT0 s (a' ++ bs.flatten) b (by simpa using hs)
      have q2 : zSite E (2 * w) T bs.flatten ≤ zSite E (2 * w) T (a' ++ bs.flatten) :=
        zSite_le_append hE hz2 hT hT0 _ a' (by simpa using SiteOK.tail (by simpa using hs'))
      have hdis2 : Disjoint ((a' ++ bs.flatten).toFinset ∪ UT) (b ++ [s]).toFinset := by
        have h1 := hs.2
        have h2 := hs.1
        have e : (b :: (s :: a') :: bs).flatten = (b ++ [s]) ++ (a' ++ bs.flatten) := by simp
        rw [e] at h1 h2
        rw [List.nodup_append] at h2
        rw [Finset.disjoint_union_left]
        constructor
        · rw [Finset.disjoint_left]
          intro x hx hx'
          exact h2.2.2 x (List.mem_toFinset.1 hx') x (List.mem_toFinset.1 hx) rfl
        · refine (Finset.disjoint_of_subset_left ?_ h1).symm
          intro x; simp only [List.mem_toFinset, List.mem_append]; tauto
      have hSl2 := zSite_loc hE (z := 2 * w) hT (a' ++ bs.flatten)
      have hSl' : Loc E ((a' ++ bs.flatten).toFinset ∪ UT) (zSite E (2 * w) T bs.flatten) :=
        hSl.mono (by intro x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_append]; tauto)
      have q3 : lkSum E (b ++ [s]) * zSite E (2 * w) T bs.flatten ≤
          lkSum E (b ++ [s]) * zSite E (2 * w) T (a' ++ bs.flatten) :=
        mul_le_mul_of_commute_left q2 (lkSum_nonneg hE _) (commute_lkSum (hSl2.sub hSl') _ hdis2).symm
      have q3' := smul_le_smul_of_nonneg_left q3 hw
      rw [lkSum_append, add_mul, smul_add] at p1
      have e1 : zBlk E z T ((b :: (s :: a') :: bs).map List.toFinset) =
          zBlk E z T (((s :: a') :: bs).map List.toFinset) +
            z • ((1 - E (b.toFinset ∪ (s :: a').toFinset)) * zBlk E z T L) := rfl
      have e2 : (b :: (s :: a') :: bs).flatten = b ++ s :: (a' ++ bs.flatten) := by simp
      have e3 : ((s :: a') :: bs).flatten = s :: (a' ++ bs.flatten) := by simp
      rw [e3] at ih1
      rw [e1, e2, e3]
      refine le_trans ?_ q1
      refine add_le_add_left ?_ _
      calc _ ≤ zBlk E z T (((s :: a') :: bs).map List.toFinset) +
            (w • (lkSum E (b ++ [s]) * zSite E (2 * w) T bs.flatten) +
              w • (lkSum E (s :: a') * zSite E (2 * w) T bs.flatten)) := add_le_add_right p1 _
        _ = (zBlk E z T (((s :: a') :: bs).map List.toFinset) +
              w • (lkSum E (s :: a') * zSite E (2 * w) T bs.flatten)) +
              w • (lkSum E (b ++ [s]) * zSite E (2 * w) T bs.flatten) := by abel
        _ ≤ _ := add_le_add ih1 q3'
    · refine le_trans (le_add_of_nonneg_right ?_) ih1
      refine smul_nonneg hw ?_
      refine Commute.mul_nonneg (lkSum_nonneg hE _) hS0 (commute_lkSum hSl _ ?_).symm
      refine Finset.disjoint_of_subset_right ?_ hdis
      intro x; simp only [List.mem_toFinset, List.mem_append]; tauto

/-- **The matching sum over blocks is at most the matching sum over sites.** -/
theorem zBlk_le_zSite (hE : TwirlFam E) {good : Finset V → Prop} {γ w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hγ : z = w * γ) (hgap : GapHyp E γ) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT0 : 0 ≤ T)
    (bs : List (List V)) (hb : BlksOK good bs) (hs : SiteOK UT bs.flatten) :
    zBlk E z T (bs.map List.toFinset) ≤ zSite E (2 * w) T bs.flatten := by
  cases bs with
  | nil => exact le_rfl
  | cons b bs =>
    have h := (zBlk_add_le_zSite hE hw hz hγ hgap hT hT0 bs b hb hs).1
    refine le_trans (le_add_of_nonneg_right (smul_nonneg hw ?_)) h
    have hs' := SiteOK.append_right (a := b) hs
    refine Commute.mul_nonneg (lkSum_nonneg hE _) (zSite_nonneg hE (by positivity) hT hT0 _ hs')
      (commute_lkSum (zSite_loc hE hT _) _ ?_).symm
    have := (blkChain_of (UT := UT) (b :: bs) hb hs).2.1
    rw [un_blocks] at this
    exact this.symm

/-! ## The convex recursion -/

/-- The lower bound for the convex recursion, with one extra copy of the first link. -/
def zPlus (z : ℝ) (T : 𝒜) (E : Finset V → 𝒜) : List V → 𝒜
  | [] => T
  | [_] => T
  | s :: s' :: l => zSite E z T (s' :: l) + (2 * z) • (lk E s s' * zSite E z T l)

theorem zPlus_le_ySite (hE : TwirlFam E) {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) : ∀ l : List V, SiteOK UT l →
      zPlus z T E l ≤ ySite E (4 * z) T l ∧ zSite E z T l ≤ ySite E (4 * z) T l
  | [], _ => ⟨le_rfl, le_rfl⟩
  | [_], _ => ⟨le_rfl, le_rfl⟩
  | s :: s' :: l, h => by
    have ih1 := (zPlus_le_ySite hE hz hT hT0 (s' :: l) h.tail).1
    have ih2 := (zPlus_le_ySite hE hz hT hT0 l h.tail.tail).2
    have k0 := lk_mul_nonneg hE (zSite_loc hE (z := z) hT l) (disj_pair h) (zSite_nonneg hE hz hT hT0 l h.tail.tail)
    have k1 := lk_mul_le hE (zSite_loc hE hT l) (ySite_loc hE (w := 4 * z) hT l) (disj_pair h) ih2
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    -- the average of the two bounds without the link
    have k2 : zSite E z T (s' :: l) ≤ (1 / 2 : ℝ) • zPlus z T E (s' :: l) + (1 / 2 : ℝ) • zSite E z T l := by
      cases l with
      | nil =>
        refine le_of_eq ?_
        simp only [zSite, zPlus]
        module
      | cons s'' l =>
        refine le_of_eq ?_
        simp only [zSite, zPlus]
        module
    have k3 : zPlus z T E (s :: s' :: l) ≤ ySite E (4 * z) T (s :: s' :: l) := by
      calc zPlus z T E (s :: s' :: l) ≤ ((1 / 2 : ℝ) • zPlus z T E (s' :: l) + (1 / 2 : ℝ) • zSite E z T l) +
            (2 * z) • (lk E s s' * zSite E z T l) := add_le_add_left k2 _
        _ ≤ ((1 / 2 : ℝ) • ySite E (4 * z) T (s' :: l) + (1 / 2 : ℝ) • ySite E (4 * z) T l) +
            (2 * z) • (lk E s s' * ySite E (4 * z) T l) :=
            add_le_add (add_le_add (smul_le_smul_of_nonneg_left ih1 half) (smul_le_smul_of_nonneg_left ih2 half))
              (smul_le_smul_of_nonneg_left k1 (by positivity))
        _ = ySite E (4 * z) T (s :: s' :: l) := by
            simp only [ySite, add_mul, one_mul, smul_mul_assoc]
            module
    refine ⟨k3, le_trans ?_ k3⟩
    exact add_le_add_right (smul_le_smul_of_nonneg_right (by linarith) k0) _

/-- **The convex recursion dominates the matching sum.** -/
theorem zSite_le_ySite (hE : TwirlFam E) {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V} (hT : Loc E UT T)
    (hT0 : 0 ≤ T) (l : List V) (h : SiteOK UT l) : zSite E z T l ≤ ySite E (4 * z) T l :=
  (zPlus_le_ySite hE hz hT hT0 l h).2

variable (E) in
/-- The product of `1 + w (1 - E {s, s'})` over a list of links. -/
def lkProd (w : ℝ) (es : List (V × V)) : 𝒜 := (es.map fun e => 1 + w • lk E e.1 e.2).prod

/-- `es ++ (links of l)`: an accumulated list of links extended by a matching of consecutive sites of `l`. -/
inductive ExtMatch : List V → List (V × V) → List (V × V) → Prop
  | done (es : List (V × V)) : ExtMatch [] es es
  | last (s : V) (es : List (V × V)) : ExtMatch [s] es es
  | skip {s s' : V} {l : List V} {es fs : List (V × V)} : ExtMatch (s' :: l) es fs → ExtMatch (s :: s' :: l) es fs
  | use {s s' : V} {l : List V} {es fs : List (V × V)} :
      ExtMatch l (es ++ [(s, s')]) fs → ExtMatch (s :: s' :: l) es fs

/-- **From the products over matchings to the convex recursion.** -/
theorem conj_ySite_le_one {w : ℝ} {T S : 𝒜} : ∀ (l : List V) (es : List (V × V)),
    (∀ fs, ExtMatch l es fs → star S * (lkProd E w fs * T) * S ≤ 1) →
      star S * (lkProd E w es * ySite E w T l) * S ≤ 1
  | [], es, h => h es (.done es)
  | [_], es, h => h es (.last _ es)
  | s :: s' :: l, es, h => by
    have h1 := conj_ySite_le_one (s' :: l) es (fun fs hf => h fs (.skip hf))
    have h2 := conj_ySite_le_one l (es ++ [(s, s')]) (fun fs hf => h fs (.use hf))
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h3 := add_le_add (smul_le_smul_of_nonneg_left h1 half) (smul_le_smul_of_nonneg_left h2 half)
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
    · have e : lkProd E w (es ++ [(s, s')]) = lkProd E w es * (1 + w • lk E s s') := by simp [lkProd]
      rw [e]
      simp only [ySite, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    · rw [← add_smul]
      norm_num

end IntervalProj

end StrongKDesign

end
