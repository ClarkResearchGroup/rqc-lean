import Architectures.RandomEdges.TreeWord

/-!
# Local clocks for a family of disjoint subtrees

Generalizes the classes of `Architectures/RandomEdges/TreeWord.lean` (one class per child of `z`, one for the edge
owned by `z`) to an arbitrary family of pairwise disjoint subtrees inside the subtree of `z`: a single descendant `x`
of `z` at any depth, the children of `z`, or any antichain of descendants.

## Main definitions (namespace `StrongDesign`)

* `SubFamily par z I`: a family `x : I → Fin n` of vertices in `darySub par z` whose subtrees are pairwise disjoint;
  `SubFamily.single hx` for a single descendant `x` (`I = Unit`).
* Classes: `subEdges root par z F o`, the own edges of `F.x i` for `o = some i` and the remaining own edges of `z`
  for `o = none`. `SubClass root par z F` is the subtype of `Option I` that contains every `some i` and contains
  `none` only when its edge set is nonempty (`IsSubClass`); `subSome i` is the class `some i`. Class gates
  `SubGate root par z F o`, the class law `subRho root par z F o = #(subEdges o) / #(ownEdges z)`, the in-class law
  `subW q root par z F o g = coinW q g.1.2 / #(subEdges o)` (for `some i` this is `ownW q root par (F.x i)`,
  `subW_some`), and `subToOwn`, the map from class-tagged gates to own gates of `z`.

## Main results

* Class structure: `IsDaryTree.disjoint_subEdges`, `IsDaryTree.biUnion_subEdges` (the class edge sets partition
  `ownEdges root par z`), `IsDaryTree.subToOwn_bijective`, `ownW_subToOwn`
  (`ownW z (subToOwn ⟨o, g⟩) = subRho o * subW o g`), `IsDaryTree.sum_subW`, `IsDaryTree.sum_subRho`.
* `IsDaryTree.wordEx_ownW_sub_ilv`: an i.i.d. own-gate word of `z` is the interleaving of an i.i.d. class pattern
  and independent i.i.d. class words.
* `runIn_take_ilv_of`: the list form of local clocks for an arbitrary class-tagged alphabet.
* `IsDaryTree.runIn_sub_ilv` (local clocks): the chain on the subtree of `F.x i`, run along the first `s` gates of
  the interleaved word, is `localRun (F.x i)` along the first `prefCount pat (subSome i) s` letters of the class
  word; `IsDaryTree.localRun_sub_subset_ilv`: it is contained in the chain of `z` from any larger start;
  `IsDaryTree.localRun_sub_mono_ilv`, `IsDaryTree.localRun_single_mono_ilv`: monotone events transfer from the
  local chain of `F.x i` (resp. of a single descendant) to the chain of `z`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ} {d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem darySub_subset_of_mem {z x : Fin n} (hx : x ∈ darySub par z) : darySub par x ⊆ darySub par z := by
  intro y hy
  obtain ⟨k, hk⟩ := mem_darySub.1 hy
  obtain ⟨m, hm⟩ := mem_darySub.1 hx
  exact mem_darySub.2 ⟨m + k, by rw [Function.iterate_add_apply, hk, hm]⟩

theorem ownEdges_subset_of_mem {z x : Fin n} (hx : x ∈ darySub par z) :
    ownEdges root par x ⊆ ownEdges root par z := by
  intro e he
  obtain ⟨y, hy, hyo⟩ := mem_treeEdgesIn.1 he
  exact mem_treeEdgesIn.2 ⟨y, darySub_subset_of_mem hx hy, hyo⟩

/-! ## Families of disjoint subtrees -/

/-- A family of vertices in the subtree of `z` with pairwise disjoint subtrees. -/
structure SubFamily (par : Fin n → Fin n) (z : Fin n) (I : Type*) where
  /-- The roots of the subtrees. -/
  x : I → Fin n
  mem : ∀ i, x i ∈ darySub par z
  disj : ∀ i j, i ≠ j → Disjoint (darySub par (x i)) (darySub par (x j))

/-- The family consisting of a single descendant `x` of `z`. -/
def SubFamily.single {z x : Fin n} (hx : x ∈ darySub par z) : SubFamily par z Unit :=
  ⟨fun _ => x, fun _ => hx, fun i j h => absurd (Subsingleton.elim i j) h⟩

@[simp] theorem SubFamily.single_x {z x : Fin n} (hx : x ∈ darySub par z) (i : Unit) :
    (SubFamily.single hx).x i = x := rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The edges of a class: the own edges of `F.x i` for `some i`, the remaining own edges of `z` for `none`. -/
def subEdges (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) :
    Option I → Finset (Edge n)
  | none => ownEdges root par z \ univ.biUnion fun i => ownEdges root par (F.x i)
  | some i => ownEdges root par (F.x i)

/-- The classes: every `some i`, and `none` when the remaining edge set is nonempty. -/
def IsSubClass (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) : Option I → Prop
  | none => (subEdges root par z F none).Nonempty
  | some _ => True

instance (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) :
    DecidablePred (IsSubClass root par z F) := fun o => by
  cases o <;> dsimp only [IsSubClass] <;> infer_instance

/-- The class index. -/
abbrev SubClass (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) :=
  {o : Option I // IsSubClass root par z F o}

/-- The class of the subtree of `F.x i`. -/
def subSome {root : Fin n} {z : Fin n} (F : SubFamily par z I) (i : I) : SubClass root par z F :=
  ⟨some i, trivial⟩

omit [DecidableEq I] in
@[simp] theorem subSome_val {z : Fin n} (F : SubFamily par z I) (i : I) :
    (subSome (root := root) F i).1 = some i := rfl

/-- The gates of a class. For `some i` this is `OwnGate root par (F.x i)`. -/
abbrev SubGate (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) (o : Option I) :=
  {g : Edge n × Bool // g.1 ∈ subEdges root par z F o}

/-- The law of the class of an own gate of `z`. -/
def subRho (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) (o : Option I) : ℝ :=
  #(subEdges root par z F o) / #(ownEdges root par z)

/-- The law of a gate within its class: uniform on the class edges, times the coin. -/
def subW (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I) (o : Option I)
    (g : SubGate root par z F o) : ℝ :=
  coinW q g.1.2 / #(subEdges root par z F o)

omit [DecidableEq I] in
/-- Within the class of `F.x i`, the law is the own-gate law of `F.x i`. -/
theorem subW_some (q : ℕ) {z : Fin n} (F : SubFamily par z I) (i : I) (g : SubGate root par z F (some i)) :
    subW q root par z F (some i) g = ownW q root par (F.x i) g := rfl

omit [DecidableEq I] in
theorem subRho_nonneg {z : Fin n} (F : SubFamily par z I) (o : Option I) : 0 ≤ subRho root par z F o :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq I] in
theorem subW_nonneg (q : ℕ) {z : Fin n} (F : SubFamily par z I) (o : Option I) (g : SubGate root par z F o) :
    0 ≤ subW q root par z F o g :=
  div_nonneg (coinW_nonneg q _) (Nat.cast_nonneg _)

/-- A class-tagged gate as an own gate of `z`. -/
def subToOwn (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (F : SubFamily par z I)
    (p : Σ o : SubClass root par z F, SubGate root par z F o.1) : OwnGate root par z :=
  ⟨p.2.1, by
    obtain ⟨⟨o, ho⟩, g, hg⟩ := p
    cases o with
    | none =>
      have hg' : g.1 ∈ ownEdges root par z \ univ.biUnion fun i => ownEdges root par (F.x i) := hg
      exact (mem_sdiff.1 hg').1
    | some i => exact ownEdges_subset_of_mem (F.mem i) hg⟩

omit [DecidableEq I] in
@[simp] theorem subToOwn_val {z : Fin n} (F : SubFamily par z I)
    (p : Σ o : SubClass root par z F, SubGate root par z F o.1) : (subToOwn root par z F p).1 = p.2.1 := rfl

omit [DecidableEq I] in
theorem ownW_subToOwn (q : ℕ) {z : Fin n} (F : SubFamily par z I)
    (p : Σ o : SubClass root par z F, SubGate root par z F o.1) :
    ownW q root par z (subToOwn root par z F p) = subRho root par z F p.1.1 * subW q root par z F p.1.1 p.2 := by
  have hk : (#(subEdges root par z F p.1.1) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨_, p.2.2⟩).ne'
  rw [ownW, subRho, subW, subToOwn_val]
  field_simp

namespace IsDaryTree

omit [DecidableEq I] in
/-- Different classes have disjoint edge sets. -/
theorem disjoint_subEdges (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I)
    {o o' : Option I} (hne : o ≠ o') : Disjoint (subEdges root par z F o) (subEdges root par z F o') := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hne
    | some j =>
      exact disjoint_left.2 fun e he he' => (mem_sdiff.1 he).2 (mem_biUnion.2 ⟨j, mem_univ _, he'⟩)
  | some i =>
    cases o' with
    | none =>
      exact disjoint_right.2 fun e he he' => (mem_sdiff.1 he).2 (mem_biUnion.2 ⟨i, mem_univ _, he'⟩)
    | some j =>
      exact T.disjoint_treeEdgesIn (F.disj i j fun h => hne (congrArg some h))

omit [DecidableEq I] in
/-- Each class has at least one edge. -/
theorem subEdges_nonempty (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {z : Fin n} (F : SubFamily par z I)
    {o : Option I} (ho : IsSubClass root par z F o) : (subEdges root par z F o).Nonempty := by
  cases o with
  | none => exact ho
  | some i => exact T.ownEdges_nonempty hn (F.x i)

omit [DecidableEq I] in
/-- The in-class law is a probability law. -/
theorem sum_subW (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {z : Fin n} (F : SubFamily par z I)
    (o : SubClass root par z F) : ∑ g, subW q root par z F o.1 g = 1 :=
  sum_coin_div_card (T.subEdges_nonempty hn F o.2) q

/-- **Classes.** Every own gate of `z` lies in exactly one class. -/
theorem subToOwn_bijective (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) :
    Function.Bijective (subToOwn root par z F) := by
  constructor
  · rintro ⟨i, g⟩ ⟨i', g'⟩ h
    have hg : g.1 = g'.1 := congrArg Subtype.val h
    have hi : i = i' := by
      by_contra hne
      exact disjoint_left.1 (T.disjoint_subEdges F fun h => hne (Subtype.ext h)) g.2 (by rw [hg]; exact g'.2)
    subst hi
    have : g = g' := Subtype.ext hg
    subst this
    rfl
  · rintro ⟨g, hg⟩
    by_cases hb : g.1 ∈ univ.biUnion fun i => ownEdges root par (F.x i)
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hb
      exact ⟨⟨subSome F i, ⟨g, hi⟩⟩, rfl⟩
    · have h : g.1 ∈ subEdges root par z F none := mem_sdiff.2 ⟨hg, hb⟩
      exact ⟨⟨⟨none, ⟨_, h⟩⟩, ⟨g, h⟩⟩, rfl⟩

/-- The class edge sets cover the own edges of `z`. -/
theorem biUnion_subEdges (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) :
    (univ : Finset (SubClass root par z F)).biUnion (fun o => subEdges root par z F o.1) =
      ownEdges root par z := by
  ext e
  constructor
  · intro he
    obtain ⟨o, -, he⟩ := mem_biUnion.1 he
    exact (subToOwn root par z F ⟨o, ⟨(e, true), he⟩⟩).2
  · intro he
    obtain ⟨⟨o, g⟩, hp⟩ := (T.subToOwn_bijective F).2 ⟨(e, true), he⟩
    have hg1 : g.1 = (e, true) := congrArg Subtype.val hp
    have h2 := g.2
    rw [hg1] at h2
    exact mem_biUnion.2 ⟨o, mem_univ _, h2⟩

/-- The class law is a probability law. -/
theorem sum_subRho (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {z : Fin n} (F : SubFamily par z I) :
    ∑ o : SubClass root par z F, subRho root par z F o.1 = 1 := by
  have h1 : ∀ o : SubClass root par z F, subRho root par z F o.1 =
      ∑ g : SubGate root par z F o.1, subRho root par z F o.1 * subW 0 root par z F o.1 g := fun o => by
    rw [← mul_sum, T.sum_subW hn 0 F o, mul_one]
  have h2 := Fintype.sum_sigma (fun p : (Σ o : SubClass root par z F, SubGate root par z F o.1) =>
    subRho root par z F p.1.1 * subW 0 root par z F p.1.1 p.2)
  have h3 := (T.subToOwn_bijective F).sum_comp (ownW 0 root par z)
  simp only [ownW_subToOwn] at h3
  rw [Finset.sum_congr rfl fun o _ => h1 o, ← h2, h3, T.sum_ownW hn 0 z]

/-- **Interleaving.** An i.i.d. word of own gates of `z` is obtained by drawing an i.i.d. class pattern with law
`subRho` and independent i.i.d. class words with laws `subW`, and interleaving them. -/
theorem wordEx_ownW_sub_ilv (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {z : Fin n}
    (F : SubFamily par z I) (L : ℕ) (G : (Fin L → OwnGate root par z) → ℝ) :
    Rqc.wordEx (ownW q root par z) L G =
      ∑ c : Fin L → SubClass root par z F,
        ∑ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
          (∏ t, subRho root par z F (c t).1) * (∏ o, ∏ t, subW q root par z F o.1 (γ o t)) *
            G (fun t => subToOwn root par z F (Rqc.ilv c γ t)) := by
  rw [wordEx_comp_of_support (ownW q root par z) (T.subToOwn_bijective F).1
    (fun x hx => absurd (Set.mem_range.2 ((T.subToOwn_bijective F).2 x)) hx)]
  simp only [ownW_subToOwn]
  exact (Rqc.sum_ilv (fun o : SubClass root par z F => subRho root par z F o.1)
    (fun o => subW q root par z F o.1) (fun o => T.sum_subW hn q F o) L
    (fun ω => G (fun t => subToOwn root par z F (ω t)))).symm

end IsDaryTree

/-! ## Local clocks -/

/-- **Local clocks, list form, any alphabet.** Let `S` be touched by a class-tagged letter exactly when its class is
`i`. For `D ⊆ S`, the chain frozen outside `S`, run along the first `s` letters of the interleaved word, is the same
chain run along the first `prefCount pat i s` letters of the class-`i` word. -/
theorem runIn_take_ilv_of {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (f : (Σ i, β i) → Edge n × Bool) {S : Finset (Fin n)} {L : ℕ} (pat : Fin L → ι) (γ : ∀ i, Fin L → β i)
    (i : ι) (hi : ∀ p, touches S (f p).1 ↔ p.1 = i) {s : ℕ} (hs : s ≤ L) {D : Finset (Fin n)} (hD : D ⊆ S) :
    runIn S ((List.ofFn fun t => f (Rqc.ilv pat γ t)).take s) D =
      runIn S ((List.ofFn fun j => f ⟨i, γ i j⟩).take (prefCount pat i s)) D := by
  induction s with
  | zero => simp [prefCount_zero]
  | succ s ih =>
    have hsL : s < L := hs
    have hD' := runIn_subset hD ((List.ofFn fun t => f (Rqc.ilv pat γ t)).take s)
    rw [ih hsL.le] at hD'
    rw [take_succ_ofFn _ hsL, runIn_append, ih hsL.le]
    by_cases hp : pat ⟨s, hsL⟩ = i
    · have hk : prefCount pat i s < L := lt_of_le_of_lt (prefCount_le_self pat i s) hsL
      rw [prefCount_succ_of_eq pat i hsL hp, take_succ_ofFn _ hk, runIn_append]
      have hx : f (Rqc.ilv pat γ ⟨s, hsL⟩) = f ⟨i, γ i ⟨prefCount pat i s, hk⟩⟩ :=
        congrArg f (Rqc.ilv_eq_of_class pat γ hp (k := ⟨prefCount pat i s, hk⟩)
          (ilvCount_eq_prefCount pat i ⟨s, hsL⟩))
      simp only [hx]
    · rw [prefCount_succ_of_ne pat i hsL hp, runIn_cons, runIn_nil]
      exact stepIn_of_not_touches hD' (fun h => hp ((hi _).1 h)) _

namespace IsDaryTree

/-- An own gate of `z` touches the subtree of `F.x i` iff its class is `subSome F i`. -/
theorem touches_darySub_sub_iff (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) (i : I)
    (p : Σ o : SubClass root par z F, SubGate root par z F o.1) :
    touches (darySub par (F.x i)) (subToOwn root par z F p).1.1 ↔ p.1 = subSome F i := by
  obtain ⟨⟨o, ho⟩, g, hg⟩ := p
  have htree : IsTreeEdge root par g.1 :=
    isTreeEdge_of_mem_treeEdgesIn (subToOwn root par z F ⟨⟨o, ho⟩, g, hg⟩).2
  show touches (darySub par (F.x i)) g.1 ↔ (⟨o, ho⟩ : SubClass root par z F) = subSome F i
  rw [touches_darySub_iff htree]
  constructor
  · intro h
    by_contra hne
    have hne' : o ≠ some i := fun h' => hne (Subtype.ext h')
    exact disjoint_left.1 (T.disjoint_subEdges F hne') hg h
  · intro h
    have ho' : o = some i := congrArg Subtype.val h
    subst ho'
    exact hg

/-- **Local clocks.** Let `ω` be the own-gate word of `z` obtained by interleaving the class pattern `pat` with the
class words `γ`. For `D ⊆ sub (F.x i)`, the chain on the subtree of `F.x i` run along the first `s` gates of `ω` is
the local chain of `F.x i` run along the first `k` letters of its class word, where `k` is the number of positions
of class `subSome F i` among the first `s`. -/
theorem runIn_sub_ilv (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) (i : I) {L : ℕ}
    (pat : Fin L → SubClass root par z F) (γ : ∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1)
    {s : ℕ} (hs : s ≤ L) {D : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i)) :
    runIn (darySub par (F.x i)) ((List.ofFn fun t => (subToOwn root par z F (Rqc.ilv pat γ t)).1).take s) D =
      localRun root par (F.x i)
        (wordTake (γ (subSome F i)) (prefCount pat (subSome F i) s) (prefCount_le pat _ s)) D := by
  rw [runIn_take_ilv_of (fun p => (subToOwn root par z F p).1) pat γ (subSome F i)
    (T.touches_darySub_sub_iff F i) hs hD]
  unfold localRun
  congr 1
  exact (ofFn_wordTake _ Subtype.val _ _).symm

/-- **Domination at the local clock.** The local chain of `F.x i`, run on its class word up to its own clock, is
contained in the local chain of `z` run along the interleaved word up to time `s`, from any larger start. -/
theorem localRun_sub_subset_ilv (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par z F)
    (γ : ∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1) {s : ℕ} (hs : s ≤ L)
    {D D' : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i)) (hDD' : D ⊆ D') :
    localRun root par (F.x i)
        (wordTake (γ (subSome F i)) (prefCount pat (subSome F i) s) (prefCount_le pat _ s)) D ⊆
      localRun root par z (wordTake (fun t => subToOwn root par z F (Rqc.ilv pat γ t)) s hs) D' := by
  rw [← T.runIn_sub_ilv F i pat γ hs hD]
  have h : List.ofFn (fun t => (wordTake (fun t => subToOwn root par z F (Rqc.ilv pat γ t)) s hs t).1) =
      (List.ofFn fun t => (subToOwn root par z F (Rqc.ilv pat γ t)).1).take s :=
    ofFn_wordTake _ Subtype.val s hs
  unfold localRun
  rw [h]
  exact runIn_mono (darySub_subset_of_mem (F.mem i)) _ hDD'

/-- **Monotone events.** A monotone property of configurations that holds for the local chain of `F.x i` at its
own clock holds for the chain of `z` at time `s`. -/
theorem localRun_sub_mono_ilv (T : IsDaryTree d H root par ht) {z : Fin n} (F : SubFamily par z I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par z F)
    (γ : ∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1) {s : ℕ} (hs : s ≤ L)
    {D D' : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i)) (hDD' : D ⊆ D')
    {P : Finset (Fin n) → Prop} (hP : ∀ A B, A ⊆ B → P A → P B)
    (h : P (localRun root par (F.x i)
      (wordTake (γ (subSome F i)) (prefCount pat (subSome F i) s) (prefCount_le pat _ s)) D)) :
    P (localRun root par z (wordTake (fun t => subToOwn root par z F (Rqc.ilv pat γ t)) s hs) D') :=
  hP _ _ (T.localRun_sub_subset_ilv F i pat γ hs hD hDD') h

/-- **Monotone events, single descendant.** For a descendant `x` of `z` (family `SubFamily.single hx`, classes
`subSome _ ()` for the own gates of `x` and possibly `none` for the rest): a monotone property that holds for the
local chain of `x` after the first `k = prefCount pat (subSome _ ()) s` letters of its class word holds for the chain
of `z` after `s` gates, from any `D' ⊇ D`. -/
theorem localRun_single_mono_ilv (T : IsDaryTree d H root par ht) {z x : Fin n} (hx : x ∈ darySub par z)
    {L : ℕ} (pat : Fin L → SubClass root par z (SubFamily.single hx))
    (γ : ∀ o : SubClass root par z (SubFamily.single hx), Fin L → SubGate root par z (SubFamily.single hx) o.1)
    {s : ℕ} (hs : s ≤ L) {D D' : Finset (Fin n)} (hD : D ⊆ darySub par x) (hDD' : D ⊆ D')
    {P : Finset (Fin n) → Prop} (hP : ∀ A B, A ⊆ B → P A → P B)
    (h : P (localRun root par x
      (wordTake (γ (subSome _ ())) (prefCount pat (subSome _ ()) s) (prefCount_le pat _ s)) D)) :
    P (localRun root par z
      (wordTake (fun t => subToOwn root par z (SubFamily.single hx) (Rqc.ilv pat γ t)) s hs) D') :=
  T.localRun_sub_mono_ilv (SubFamily.single hx) () pat γ hs hD hDD' hP h

end IsDaryTree

end StrongDesign
