import Designs.Strong.Additive.SecondMoments.Trees.Chain.Basic
import RqcLean.Probability.IIDWord

/-!
# The chain on subtrees as a function of i.i.d. gate words

Probabilistic layer of `Notes/13_12_tree_upper_bound_proof.tex`, Section 10 ("The version in gates: local clocks").
A gate is a pair `(e, β) : Edge n × Bool`; a run of the chain is a word of gates, and expectations over i.i.d. gate
words are the finite sums `Rqc.wordEx` of `RqcLean/Probability/IIDWord.lean`.

## Main definitions (namespace `StrongDesign`)

* `coinW q β` (`coefP q` for `β = true`, `1 - coefP q` for `β = false`) and `coinGateW q w g = w g.1 * coinW q g.2`:
  the law of one gate of the annealed voter chain with edge weights `w`.
* `ownEdges root par z = treeEdgesIn root par (darySub par z)`, the own gates `OwnGate root par z` (gates on own
  edges), their uniform law `ownW q root par z g = coinW q g.1.2 / #(ownEdges root par z)` and the local chain
  `localRun root par z γ D = runIn (darySub par z) (gates of γ) D`.
* Classes at `z`: `OwnClass root par z`, the `o : Option (Fin n)` with `o = none` (the edge owned by `z`, only for
  `z ≠ root`) or `o = some c` for a child `c` of `z`; `classEdges root par z o`, the class alphabets
  `ClassGate root par z o`, the class law `classRho root par z o = #(classEdges o) / #(ownEdges z)` and the in-class
  law `classW q root par z o g = coinW q g.1.2 / #(classEdges o)` (for `o = some c` this is `ownW q root par c`,
  `classW_some`); `classToOwn`, the map from class-tagged gates to own gates of `z`.
* `prefCount c i s`: the number of positions `t < s` of class `i` in a pattern `c`; `wordTake γ k hk`: the first
  `k` letters of a word.

## Main results

* `wordEx_runG`: `wordEx (coinGateW q w) T (F ∘ runG · V) = ∑ D, (annVoter q w ^ T) V D * F D` (any `w`).
* `ownW_nonneg`, `sum_ownW` (`∑ ownW = 1`, for `2 ≤ n`), `wordEx_runG_root`: for the root, the full chain with
  `treeW` is the local chain of the root.
* `classToOwn_bijective` (the classes partition the own gates of `z`), `ownW_classToOwn`
  (`ownW z (classToOwn ⟨o, g⟩) = classRho z o * classW z o g`), `sum_classW` (`∑ classW o = 1`).
* `wordEx_ownW_ilv`: an i.i.d. own-gate word of `z` is the interleaving of an i.i.d. class pattern and independent
  i.i.d. class words (an instance of `Rqc.sum_ilv`).
* `runIn_take_ilv`, `runIn_child_ilv` (local clocks): along an interleaved own-gate word of `z`, the chain on the subtree of a child
  `c`, run along the first `s` gates, is `localRun c` along the first `prefCount pat (some c) s` letters of the
  class-`c` word; `localRun_child_subset_ilv`: it is contained in the chain on the subtree of `z`.
* Helper: `wordEx_comp_of_support` (reindexing `Rqc.wordEx` along an injective map whose range carries the law).
-/

open Finset

noncomputable section

namespace StrongDesign

/-! ## Reindexing i.i.d. words along the support of the law -/

/-- If the law `π` vanishes off the range of an injective `ι`, i.i.d. words with law `π` are the images under `ι`
of i.i.d. words with law `π ∘ ι`. -/
theorem wordEx_comp_of_support {α β : Type*} [Fintype α] [Fintype β] (π : α → ℝ) {ι : β → α}
    (hι : Function.Injective ι) (h0 : ∀ x, x ∉ Set.range ι → π x = 0) (M : ℕ) (G : (Fin M → α) → ℝ) :
    Rqc.wordEx π M G = Rqc.wordEx (fun y => π (ι y)) M (fun η => G (fun t => ι (η t))) := by
  induction M with
  | zero =>
    unfold Rqc.wordEx Rqc.wordW
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    congr 1
    funext t
    exact t.elim0
  | succ M ih =>
    rw [Rqc.wordEx_succ, Rqc.wordEx_succ]
    refine (Fintype.sum_of_injective ι hι _ _ (fun x hx => by rw [h0 x hx, zero_mul]) fun y => ?_).symm
    rw [ih]
    congr 2
    funext η
    refine congrArg G (funext fun t => ?_)
    cases t using Fin.cases <;> rfl

variable {n : ℕ}

/-! ## The full chain as a function of a gate word -/

/-- The law of the coin: `coefP q` for `true`, `1 - coefP q` for `false`. -/
def coinW (q : ℕ) (β : Bool) : ℝ := if β then coefP q else 1 - coefP q

theorem coinW_nonneg (q : ℕ) (β : Bool) : 0 ≤ coinW q β := by
  unfold coinW
  split_ifs
  · exact Coins.coefP_nonneg q
  · exact Coins.one_sub_coefP_nonneg q

theorem sum_coinW (q : ℕ) : ∑ β, coinW q β = 1 := by
  simp [coinW]

/-- The law of one gate of the annealed voter chain with edge weights `w`. -/
def coinGateW (q : ℕ) (w : Edge n → ℝ) (g : Edge n × Bool) : ℝ := w g.1 * coinW q g.2

theorem coinGateW_nonneg (q : ℕ) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (g : Edge n × Bool) :
    0 ≤ coinGateW q w g :=
  mul_nonneg (hw _) (coinW_nonneg q _)

theorem sum_coinGateW (q : ℕ) {w : Edge n → ℝ} (hw : ∑ e, w e = 1) : ∑ g, coinGateW q w g = 1 := by
  simp only [coinGateW, Fintype.sum_prod_type, ← Finset.mul_sum, sum_coinW, mul_one, hw]

/-- **Bridge.** Running the chain along an i.i.d. gate word with law `coinGateW q w` is the annealed voter
`annVoter q w`. -/
theorem wordEx_runG (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    Rqc.wordEx (coinGateW q w) T (fun ω => F (runG (List.ofFn ω) V)) =
      ∑ D, (annVoter q w ^ T) V D * F D := by
  induction T generalizing V with
  | zero =>
    unfold Rqc.wordEx Rqc.wordW
    simp [Matrix.one_apply]
  | succ T ih =>
    rw [Rqc.wordEx_succ]
    have h1 : ∀ x : Edge n × Bool, Rqc.wordEx (coinGateW q w) T
        (fun ω => F (runG (List.ofFn (Fin.cons x ω : Fin (T + 1) → Edge n × Bool)) V)) =
          ∑ D, (annVoter q w ^ T) (Coins.step V x.1 x.2) D * F D := by
      intro x
      rw [← ih]
      congr 1
      funext ω
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, runG_cons]
    simp only [h1]
    rw [add_comm T 1, annVoter_pow_add_apply_sum, pow_one, annVoter_apply_sum_step, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Fintype.sum_bool, coinGateW, coinW, ite_true, Bool.false_eq_true, ite_false]
    ring

/-! ## Own gates of a subtree -/

/-- The own edges of `z`: the ordered tree edges owned in the subtree of `z`. -/
abbrev ownEdges (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Finset (Edge n) :=
  treeEdgesIn root par (darySub par z)

/-- The own gates of `z`: gates on own edges of `z`. -/
abbrev OwnGate (root : Fin n) (par : Fin n → Fin n) (z : Fin n) := {g : Edge n × Bool // g.1 ∈ ownEdges root par z}

/-- The uniform law on own edges of `z`, times the coin. -/
def ownW (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (g : OwnGate root par z) : ℝ :=
  coinW q g.1.2 / #(ownEdges root par z)

/-- The local chain of `z`: the chain frozen outside the subtree of `z`, run along a word of own gates. -/
def localRun (root : Fin n) (par : Fin n → Fin n) (z : Fin n) {M : ℕ} (γ : Fin M → OwnGate root par z)
    (D : Finset (Fin n)) : Finset (Fin n) :=
  runIn (darySub par z) (List.ofFn fun t => (γ t).1) D

theorem ownW_nonneg (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (g : OwnGate root par z) :
    0 ≤ ownW q root par z g :=
  div_nonneg (coinW_nonneg q _) (Nat.cast_nonneg _)

/-- Sum over gates whose edge lies in a finite set `E`. -/
theorem sum_subtype_gate (E : Finset (Edge n)) (f : Edge n × Bool → ℝ) :
    ∑ g : {g : Edge n × Bool // g.1 ∈ E}, f g.1 = ∑ e ∈ E, ∑ β, f (e, β) := by
  rw [← Finset.sum_product (s := E) (t := univ) (f := f)]
  exact (Finset.sum_subtype (E ×ˢ univ) (p := fun g : Edge n × Bool => g.1 ∈ E) (fun g => by simp) f).symm

/-- A uniform-on-edges law with coin sums to one when there is at least one edge. -/
theorem sum_coin_div_card {E : Finset (Edge n)} (hE : E.Nonempty) (q : ℕ) :
    ∑ g : {g : Edge n × Bool // g.1 ∈ E}, coinW q g.1.2 / #E = 1 := by
  have : (#E : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  calc _ = ∑ e ∈ E, ∑ β, coinW q β / #E := sum_subtype_gate E (fun g => coinW q g.2 / #E)
    _ = 1 := by
      simp only [← Finset.sum_div, sum_coinW, Finset.sum_const, nsmul_eq_mul]
      field_simp

variable {d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

namespace IsDaryTree

theorem ownEdges_nonempty (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (z : Fin n) :
    (ownEdges root par z).Nonempty := by
  rw [← Finset.card_pos]
  by_cases hz : z = root
  · subst hz
    rw [T.card_treeEdgesIn_root]
    omega
  · rw [T.card_treeEdgesIn_darySub hz]
    have := Finset.card_pos.2 ⟨z, mem_darySub_self (par := par) z⟩
    omega

/-- The own-gate law is a probability law. -/
theorem sum_ownW (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (z : Fin n) :
    ∑ g, ownW q root par z g = 1 :=
  sum_coin_div_card (T.ownEdges_nonempty hn z) q

/-- **The root.** With the uniform tree weights, the full chain is the local chain of the root (gates on non-tree
edges have weight `0`). -/
theorem wordEx_runG_root (T : IsDaryTree d H root par ht) (q M : ℕ) (V : Finset (Fin n))
    (F : Finset (Fin n) → ℝ) :
    Rqc.wordEx (coinGateW q (treeW root par)) M (fun ω => F (runG (List.ofFn ω) V)) =
      Rqc.wordEx (ownW q root par root) M (fun γ => F (localRun root par root γ V)) := by
  have hsub : darySub par root = univ := T.darySub_root
  rw [wordEx_comp_of_support (coinGateW q (treeW root par)) (ι := fun g : OwnGate root par root => g.1)
    Subtype.val_injective]
  · congr 1
    · funext g
      have hg := g.2
      simp only [ownEdges, hsub, mem_treeEdgesIn_univ] at hg
      have hcard : ((#(ownEdges root par root) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
        rw [T.card_treeEdgesIn_root]
        have h1 : 1 ≤ n := root.pos
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat]
      rw [coinGateW, ownW, treeW_of_isTreeEdge hg, hcard]
      ring
    · funext γ
      rw [localRun, hsub, runIn_univ]
  · intro x hx
    have hx' : ¬ IsTreeEdge root par x.1 := by
      intro h
      refine hx ⟨⟨x, ?_⟩, rfl⟩
      simp only [ownEdges, hsub, mem_treeEdgesIn_univ]
      exact h
    rw [coinGateW, treeW_of_not_isTreeEdge hx', zero_mul]

end IsDaryTree

/-! ## Classes at a site -/

/-- The classes at `z`: `none` (the edge owned by `z`, only for `z ≠ root`) and `some c` for the children `c`. -/
def IsOwnClass (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Option (Fin n) → Prop
  | none => z ≠ root
  | some c => c ∈ daryChildren root par z

instance (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : DecidablePred (IsOwnClass root par z) := fun o => by
  cases o <;> dsimp only [IsOwnClass] <;> infer_instance

/-- The class index at `z`. -/
abbrev OwnClass (root : Fin n) (par : Fin n → Fin n) (z : Fin n) := {o : Option (Fin n) // IsOwnClass root par z o}

/-- The edges of a class: those owned by `z` for `none`, the own edges of `c` for `some c`. -/
def classEdges (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Option (Fin n) → Finset (Edge n)
  | none => treeEdgesIn root par {z}
  | some c => ownEdges root par c

/-- The gates of a class. For `some c` this is `OwnGate root par c`. -/
abbrev ClassGate (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (o : Option (Fin n)) :=
  {g : Edge n × Bool // g.1 ∈ classEdges root par z o}

/-- The law of the class of an own gate of `z`: `#(classEdges o) / #(ownEdges z)`. -/
def classRho (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (o : Option (Fin n)) : ℝ :=
  #(classEdges root par z o) / #(ownEdges root par z)

/-- The law of a gate within its class: uniform on the class edges, times the coin. -/
def classW (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (o : Option (Fin n))
    (g : ClassGate root par z o) : ℝ :=
  coinW q g.1.2 / #(classEdges root par z o)

/-- Within the class of a child `c`, the law is the own-gate law of `c`. -/
theorem classW_some (q : ℕ) (z c : Fin n) (g : ClassGate root par z (some c)) :
    classW q root par z (some c) g = ownW q root par c g := rfl

/-- A class-tagged gate as an own gate of `z`. -/
def classToOwn (root : Fin n) (par : Fin n → Fin n) (z : Fin n)
    (p : Σ i : OwnClass root par z, ClassGate root par z i.1) : OwnGate root par z :=
  ⟨p.2.1, by
    obtain ⟨⟨o, ho⟩, g, hg⟩ := p
    show g.1 ∈ treeEdgesIn root par (darySub par z)
    cases o with
    | none =>
      obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 hg
      rw [mem_singleton] at hx
      exact mem_treeEdgesIn.2 ⟨x, by rw [hx]; exact mem_darySub_self z, hxo⟩
    | some c =>
      obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 hg
      exact mem_treeEdgesIn.2 ⟨x, darySub_subset_of_child ho hx, hxo⟩⟩

@[simp] theorem classToOwn_val (z : Fin n) (p : Σ i : OwnClass root par z, ClassGate root par z i.1) :
    (classToOwn root par z p).1 = p.2.1 := rfl

theorem ownW_classToOwn (q : ℕ) (z : Fin n) (p : Σ i : OwnClass root par z, ClassGate root par z i.1) :
    ownW q root par z (classToOwn root par z p) = classRho root par z p.1.1 * classW q root par z p.1.1 p.2 := by
  have hk : (#(classEdges root par z p.1.1) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨_, p.2.2⟩).ne'
  rw [ownW, classRho, classW, classToOwn_val]
  field_simp

namespace IsDaryTree

/-- Different classes at `z` have disjoint edge sets. -/
theorem disjoint_classEdges (T : IsDaryTree d H root par ht) {z : Fin n} {o o' : Option (Fin n)}
    (ho : IsOwnClass root par z o) (ho' : IsOwnClass root par z o') (hne : o ≠ o') :
    Disjoint (classEdges root par z o) (classEdges root par z o') := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hne
    | some c' =>
      exact T.disjoint_treeEdgesIn (disjoint_singleton_left.2 (T.not_mem_darySub_child ho'))
  | some c =>
    cases o' with
    | none =>
      exact T.disjoint_treeEdgesIn (disjoint_singleton_right.2 (T.not_mem_darySub_child ho))
    | some c' =>
      exact T.disjoint_treeEdgesIn (T.darySub_disjoint ho ho' fun h => hne (congrArg some h))

/-- Each class at `z` has at least one edge. -/
theorem classEdges_nonempty (T : IsDaryTree d H root par ht) {z : Fin n} {o : Option (Fin n)}
    (ho : IsOwnClass root par z o) : (classEdges root par z o).Nonempty := by
  cases o with
  | none =>
    have hz : z ≠ root := ho
    exact ⟨⟨(z, par z), (T.par_ne_self hz).symm⟩,
      mem_treeEdgesIn.2 ⟨z, mem_singleton_self z, hz, Or.inl ⟨rfl, rfl⟩⟩⟩
  | some c =>
    have hc := (mem_daryChildren.1 (show c ∈ daryChildren root par z from ho)).1
    exact ⟨⟨(c, par c), (T.par_ne_self hc).symm⟩,
      mem_treeEdgesIn.2 ⟨c, mem_darySub_self c, hc, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- The in-class law is a probability law. -/
theorem sum_classW (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} (i : OwnClass root par z) :
    ∑ g, classW q root par z i.1 g = 1 :=
  sum_coin_div_card (T.classEdges_nonempty i.2) q

/-- **Classes.** Every own gate of `z` lies in exactly one class. -/
theorem classToOwn_bijective (T : IsDaryTree d H root par ht) (z : Fin n) :
    Function.Bijective (classToOwn root par z) := by
  constructor
  · rintro ⟨i, g⟩ ⟨i', g'⟩ h
    have hg : g.1 = g'.1 := congrArg Subtype.val h
    have hi : i = i' := by
      by_contra hne
      exact disjoint_left.1 (T.disjoint_classEdges i.2 i'.2 fun h => hne (Subtype.ext h)) g.2
        (by rw [hg]; exact g'.2)
    subst hi
    have : g = g' := Subtype.ext hg
    subst this
    rfl
  · rintro ⟨g, hg⟩
    have hg' := hg
    rw [ownEdges, T.treeEdgesIn_darySub, mem_union, mem_biUnion] at hg'
    rcases hg' with h | ⟨c, hc, h⟩
    · have hz : z ≠ root := by
        obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 h
        rw [mem_singleton] at hx
        exact hx ▸ hxo.1
      exact ⟨⟨⟨none, hz⟩, ⟨g, h⟩⟩, rfl⟩
    · exact ⟨⟨⟨some c, hc⟩, ⟨g, h⟩⟩, rfl⟩

/-- **Interleaving at a site.** An i.i.d. word of own gates of `z` is obtained by drawing an i.i.d. class pattern
with law `classRho` and independent i.i.d. class words with laws `classW`, and interleaving them. -/
theorem wordEx_ownW_ilv (T : IsDaryTree d H root par ht) (q : ℕ) (z : Fin n) (L : ℕ)
    (F : (Fin L → OwnGate root par z) → ℝ) :
    Rqc.wordEx (ownW q root par z) L F =
      ∑ c : Fin L → OwnClass root par z, ∑ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
        (∏ t, classRho root par z (c t).1) * (∏ i, ∏ t, classW q root par z i.1 (γ i t)) *
          F (fun t => classToOwn root par z (Rqc.ilv c γ t)) := by
  rw [wordEx_comp_of_support (ownW q root par z) (T.classToOwn_bijective z).1
    (fun x hx => absurd (Set.mem_range.2 ((T.classToOwn_bijective z).2 x)) hx)]
  simp only [ownW_classToOwn]
  exact (Rqc.sum_ilv (fun i : OwnClass root par z => classRho root par z i.1)
    (fun i => classW q root par z i.1) (fun i => T.sum_classW q i) L
    (fun ω => F (fun t => classToOwn root par z (ω t)))).symm

end IsDaryTree

/-! ## Local clocks -/

/-- The number of positions `t < s` of class `i` in the pattern `c`. -/
def prefCount {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (s : ℕ) : ℕ :=
  #{t : Fin L | (t : ℕ) < s ∧ c t = i}

/-- The first `k` letters of a word of length `L ≥ k`. -/
def wordTake {α : Type*} {L : ℕ} (γ : Fin L → α) (k : ℕ) (hk : k ≤ L) : Fin k → α :=
  fun j => γ (Fin.castLE hk j)

theorem prefCount_le {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (s : ℕ) :
    prefCount c i s ≤ L := by
  unfold prefCount
  exact (card_filter_le _ _).trans (by simp)

theorem prefCount_le_self {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (s : ℕ) :
    prefCount c i s ≤ s := by
  unfold prefCount
  calc #{t : Fin L | (t : ℕ) < s ∧ c t = i} ≤ #(range s) :=
        card_le_card_of_injOn (fun t => (t : ℕ)) (fun t ht => by simp at ht ⊢; exact ht.1)
          (fun t _ t' _ h => Fin.ext h)
    _ = s := card_range s

theorem prefCount_zero {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) : prefCount c i 0 = 0 := by
  simp [prefCount]

theorem prefCount_succ_of_eq {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {s : ℕ} (hs : s < L)
    (h : c ⟨s, hs⟩ = i) : prefCount c i (s + 1) = prefCount c i s + 1 := by
  unfold prefCount
  have hset : (univ.filter fun t : Fin L => (t : ℕ) < s + 1 ∧ c t = i) =
      insert ⟨s, hs⟩ (univ.filter fun t : Fin L => (t : ℕ) < s ∧ c t = i) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge (t : ℕ) s with h3 | h3
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl (Fin.ext (by show (t : ℕ) = s; omega))
    · rintro (h1 | ⟨h1, h2⟩)
      · subst h1
        exact ⟨by show s < s + 1; omega, h⟩
      · exact ⟨by omega, h2⟩
  rw [hset, card_insert_of_notMem (by simp)]

theorem prefCount_succ_of_ne {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {s : ℕ} (hs : s < L)
    (h : c ⟨s, hs⟩ ≠ i) : prefCount c i (s + 1) = prefCount c i s := by
  unfold prefCount
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra h3
    have ht : t = ⟨s, hs⟩ := Fin.ext (by show (t : ℕ) = s; omega)
    exact h (by rw [← ht]; exact h2)
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem ilvCount_eq_prefCount {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (t : Fin L) :
    Rqc.ilvCount c i t = prefCount c i t := by
  unfold Rqc.ilvCount prefCount
  congr 1

theorem take_succ_ofFn {α : Type*} {L : ℕ} (f : Fin L → α) {s : ℕ} (hs : s < L) :
    (List.ofFn f).take (s + 1) = (List.ofFn f).take s ++ [f ⟨s, hs⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn]
  simp [hs]

theorem ofFn_wordTake {α β : Type*} {L : ℕ} (γ : Fin L → α) (f : α → β) (k : ℕ) (hk : k ≤ L) :
    List.ofFn (fun j => f (wordTake γ k hk j)) = (List.ofFn fun t => f (γ t)).take k := by
  apply List.ext_getElem
  · simp [hk]
  · intro j h1 h2
    simp [wordTake]

/-- **Local clocks, list form.** Let `S` be touched by a class-tagged gate exactly when its class is `i`. For
`D ⊆ S`, the chain frozen outside `S`, run along the first `s` gates of the interleaved word, is the same chain run
along the first `prefCount pat i s` letters of the class-`i` word. -/
theorem runIn_take_ilv {z : Fin n} {S : Finset (Fin n)} {L : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1) (i : OwnClass root par z)
    (hi : ∀ p, touches S (classToOwn root par z p).1.1 ↔ p.1 = i) {s : ℕ} (hs : s ≤ L)
    {D : Finset (Fin n)} (hD : D ⊆ S) :
    runIn S ((List.ofFn fun t => (classToOwn root par z (Rqc.ilv pat γ t)).1).take s) D =
      runIn S ((List.ofFn fun j => (γ i j).1).take (prefCount pat i s)) D := by
  induction s with
  | zero => simp [prefCount_zero]
  | succ s ih =>
    have hsL : s < L := hs
    have hD' := runIn_subset hD ((List.ofFn fun t => (classToOwn root par z (Rqc.ilv pat γ t)).1).take s)
    rw [ih hsL.le] at hD'
    rw [take_succ_ofFn _ hsL, runIn_append, ih hsL.le]
    by_cases hp : pat ⟨s, hsL⟩ = i
    · have hk : prefCount pat i s < L := lt_of_le_of_lt (prefCount_le_self pat i s) hsL
      rw [prefCount_succ_of_eq pat i hsL hp, take_succ_ofFn _ hk, runIn_append]
      have hx : (classToOwn root par z (Rqc.ilv pat γ ⟨s, hsL⟩)).1 = (γ i ⟨prefCount pat i s, hk⟩).1 := by
        have h := Rqc.ilv_eq_of_class pat γ hp (k := ⟨prefCount pat i s, hk⟩)
          (ilvCount_eq_prefCount pat i ⟨s, hsL⟩)
        exact congrArg (fun p => (classToOwn root par z p).1) h
      simp only [hx]
    · rw [prefCount_succ_of_ne pat i hsL hp, runIn_cons, runIn_nil]
      exact stepIn_of_not_touches hD' (fun h => hp ((hi _).1 h)) _

namespace IsDaryTree

/-- An own gate of `z` of class `o` touches the subtree of a child `c` iff `o = some c`. -/
theorem touches_darySub_child_iff (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) (p : Σ i : OwnClass root par z, ClassGate root par z i.1) :
    touches (darySub par c) (classToOwn root par z p).1.1 ↔ p.1.1 = some c := by
  obtain ⟨⟨o, ho⟩, g, hg⟩ := p
  have htree : IsTreeEdge root par g.1 :=
    isTreeEdge_of_mem_treeEdgesIn (classToOwn root par z ⟨⟨o, ho⟩, g, hg⟩).2
  show touches (darySub par c) g.1 ↔ o = some c
  rw [touches_darySub_iff htree c]
  constructor
  · intro h
    by_contra hne
    exact disjoint_left.1 (T.disjoint_classEdges ho (show IsOwnClass root par z (some c) from hc) hne) hg h
  · rintro rfl
    exact hg

/-- **Local clocks.** Let `ω` be the own-gate word of `z` obtained by interleaving the class pattern `pat` with
the class words `γ`, and let `c` be a child of `z`. For `D ⊆ sub c`, the chain on the subtree of `c` run along the
first `s` gates of `ω` is the local chain of `c` run along the first `k` letters of the class-`c` word, where `k`
is the number of class-`c` positions among the first `s`. -/
theorem runIn_child_ilv (T : IsDaryTree d H root par ht) {z c : Fin n} (hc : c ∈ daryChildren root par z)
    {L : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1) {s : ℕ} (hs : s ≤ L)
    {D : Finset (Fin n)} (hD : D ⊆ darySub par c) :
    runIn (darySub par c) ((List.ofFn fun t => (classToOwn root par z (Rqc.ilv pat γ t)).1).take s) D =
      localRun root par c
        (wordTake (γ ⟨some c, hc⟩) (prefCount pat ⟨some c, hc⟩ s) (prefCount_le pat _ s)) D := by
  rw [runIn_take_ilv pat γ ⟨some c, hc⟩
    (fun p => (T.touches_darySub_child_iff hc p).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) hs hD]
  unfold localRun
  congr 1
  exact (ofFn_wordTake _ Subtype.val _ _).symm

/-- **Domination at the child's clock.** The local chain of a child `c`, run on its own class word up to its own
clock, is contained in the local chain of `z` run along the interleaved word up to time `s`. -/
theorem localRun_child_subset_ilv (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {L : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1) {s : ℕ} (hs : s ≤ L)
    {D D' : Finset (Fin n)} (hD : D ⊆ darySub par c) (hDD' : D ⊆ D') :
    localRun root par c
        (wordTake (γ ⟨some c, hc⟩) (prefCount pat ⟨some c, hc⟩ s) (prefCount_le pat _ s)) D ⊆
      localRun root par z (wordTake (fun t => classToOwn root par z (Rqc.ilv pat γ t)) s hs) D' := by
  rw [← T.runIn_child_ilv hc pat γ hs hD]
  have h : List.ofFn (fun t => (wordTake (fun t => classToOwn root par z (Rqc.ilv pat γ t)) s hs t).1) =
      (List.ofFn fun t => (classToOwn root par z (Rqc.ilv pat γ t)).1).take s :=
    ofFn_wordTake _ Subtype.val s hs
  unfold localRun
  rw [h]
  exact runIn_darySub_child_subset hc _ hDD'

end IsDaryTree

end StrongDesign
