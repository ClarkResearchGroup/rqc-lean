import Architectures.RandomEdges.TreeFirst
import Architectures.RandomEdges.TreeEst

/-!
# Descent: pathwise containment and clocks in the interleaved model with long class words

Setting of `Architectures/RandomEdges/TreeFirstBlock.lean`: `T : IsDaryTree d H root par ht`, a site `z`, a class
pattern `pat : Fin L → OwnClass root par z` and class words `γ` of length `L + ℓ`, with the real-time own-gate word
`rtOwn pat γ`. This file proves the pathwise facts behind the first-life descent of
`Architectures/RandomEdges/TreeDescent.lean`: the own chain of a child `c` run on its block `childBlock pat γ c t`
sits inside the chain of `z`, and a Chernoff bound for the number of own gates of `c` in a window. It does not import
`TreeEmbed.lean` (which clashes with `TreeFirst*.lean` on the name `StrongDesign.firstChildCls`); the few facts needed
from there are restated here with names containing `descent`.

## Main definitions (namespace `StrongDesign`)

* `descentGates root par z c`: the own gates of `z` on own edges of `c`.

## Main results

* Generic: `pathOf_eq_take_descent`, `estBy_emb_descent` (change of time for `estBy`),
  `prefCount_mono_descent`, `exists_prefCount_eq_descent`, `prefCount_add_descent`, `localRun_blockAt_descent`.
* `rtOwn_val_descent`, `IsDaryTree.touches_rtOwn_descent`, `IsDaryTree.rtOwn_mem_iff_descent`: the letters of the
  real-time word and their classes.
* `IsDaryTree.runIn_restart_descent` (restart, list form) and `IsDaryTree.localRun_childBlock_descent`: if the child
  `c` is active in the chain of `z` at real time `t ≤ L` and its clock gains at least `ℓ` between `t` and `L`, then
  for every `u ≤ ℓ` some configuration of the chain of `z` at a time `≤ L` contains the own chain of `c` from `{c}`
  after the first `u` letters of `childBlock pat γ c t`.
* `IsDaryTree.letterCount_rtOwn_descent`: own gates of `c` in a window of `rtOwn pat γ` = letters of class `c` of
  the pattern in that window.
* `mass_descentGates`, `IsDaryTree.wordProb_window_descent` (Chernoff for the own gates of `c` in a window
  of length `M` of an own-gate word of `z`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Generic facts -/

/-- `pathOf` as a chain along a prefix of the gate list. -/
theorem pathOf_eq_take_descent {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D₀ : Finset (Fin n))
    (s : ℕ) : pathOf root par z γ D₀ s = runIn (darySub par z) ((List.ofFn fun t => (γ t).1).take s) D₀ := by
  unfold pathOf localRun
  rw [ofFn_wordTake γ Subtype.val (min s L) (min_le_right s L)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

open Classical in
/-- **Change of time.** If every configuration of `P₁` up to step `ℓ` is contained in some configuration of `P₂`
up to step `M`, establishment by `ℓ` along `P₁` implies establishment by `M` along `P₂`. -/
theorem estBy_emb_descent (root : Fin n) (par : Fin n → Fin n) (d : ℕ) {P₁ P₂ : ℕ → Finset (Fin n)} {ℓ M : ℕ}
    (h : ∀ u ≤ ℓ, ∃ t ≤ M, P₁ u ⊆ P₂ t) :
    ∀ (j : ℕ) (x : Fin n), estBy root par d j x P₁ ℓ → estBy root par d j x P₂ M
  | 0, _, _ => trivial
  | 1, x, hx => by
    simp only [estBy] at hx ⊢
    obtain ⟨u, hu, hx⟩ := hx
    obtain ⟨t, ht, hsub⟩ := h u hu
    exact ⟨t, ht, (Nat.mul_le_mul_left 20 (starInact_anti hsub)).trans hx⟩
  | j + 2, x, hx => by
    simp only [estBy] at hx ⊢
    exact hx.trans (Nat.mul_le_mul_left 20
      (card_filter_le_of_imp fun c _ hc => estBy_emb_descent root par d h (j + 1) c hc))

theorem prefCount_mono_descent {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {s s' : ℕ}
    (h : s ≤ s') : prefCount c i s ≤ prefCount c i s' := by
  unfold prefCount
  exact card_le_card fun t ht => by
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨by omega, ht.2⟩

/-- The clock takes every value between its values at `τ` and `t` (it moves by at most one per step). -/
theorem exists_prefCount_eq_descent {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {τ t : ℕ}
    (hτt : τ ≤ t) (htL : t ≤ L) {v : ℕ} (h1 : prefCount c i τ ≤ v) (h2 : v ≤ prefCount c i t) :
    ∃ s, τ ≤ s ∧ s ≤ t ∧ prefCount c i s = v := by
  induction t, hτt using Nat.le_induction with
  | base => exact ⟨τ, le_rfl, le_rfl, le_antisymm h1 h2⟩
  | succ t hτt ih =>
    have htL' : t < L := by omega
    by_cases hv : v ≤ prefCount c i t
    · obtain ⟨s, h3, h4, h5⟩ := ih htL'.le hv
      exact ⟨s, h3, by omega, h5⟩
    · refine ⟨t + 1, by omega, le_rfl, ?_⟩
      by_cases hc : c ⟨t, htL'⟩ = i
      · rw [prefCount_succ_of_eq c i htL' hc] at h2 ⊢
        omega
      · rw [prefCount_succ_of_ne c i htL' hc] at h2
        omega

/-- The clock gained over `[a, a + M)` is the number of class-`i` letters in the window. -/
theorem prefCount_add_descent {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (a : ℕ) :
    ∀ (M : ℕ) (h : a + M ≤ L),
      prefCount c i (a + M) = prefCount c i a + Rqc.letterCount {i} (Rqc.blockAt c a h)
  | 0, h => by simp [Rqc.letterCount]
  | M + 1, h => by
    have hs : a + M < L := by omega
    have ih := prefCount_add_descent c i a M (by omega)
    have hl : Rqc.letterCount {i} (Rqc.blockAt c a h) =
        Rqc.letterCount {i} (Rqc.blockAt c a (by omega : a + M ≤ L)) + if c ⟨a + M, hs⟩ = i then 1 else 0 := by
      unfold Rqc.letterCount
      rw [card_filter, card_filter, Fin.sum_univ_castSucc]
      simp [Rqc.blockAt]
    rw [← add_assoc, hl, ← add_assoc, ← ih]
    by_cases hc : c ⟨a + M, hs⟩ = i
    · rw [prefCount_succ_of_eq c i hs hc]
      simp [hc]
    · rw [prefCount_succ_of_ne c i hs hc]
      simp [hc]

theorem take_succ_drop_ofFn_descent {α : Type*} {L : ℕ} (f : Fin L → α) (m j k : ℕ) (hk : m + j = k)
    (hkL : k < L) : ((List.ofFn f).drop m).take (j + 1) = ((List.ofFn f).drop m).take j ++ [f ⟨k, hkL⟩] := by
  subst hk
  rw [List.take_add_one]
  simp [hkL]

/-- A site of `S` that is not an endpoint of `e` keeps its state under one gate. -/
theorem mem_stepIn_of_not_touches_descent {S S' X : Finset (Fin n)} {e : Edge n} {y : Fin n} (hy' : y ∈ S')
    (hyX : y ∈ X) (hyS : y ∈ S) (h : ¬ touches S e) (β : Bool) : y ∈ stepIn S' X e β := by
  rw [mem_stepIn_iff hy']
  right
  refine ⟨?_, hyX⟩
  rintro ⟨-, h1 | h1⟩
  · exact h (Or.inl (h1 ▸ hyS))
  · exact h (Or.inr (h1 ▸ hyS))

theorem localRun_blockAt_descent {c : Fin n} {L : ℕ} (v : Fin L → OwnGate root par c) {m ℓ u : ℕ}
    (hm : m + ℓ ≤ L) (hu : u ≤ ℓ) (D : Finset (Fin n)) :
    localRun root par c (wordTake (Rqc.blockAt v m hm) u hu) D =
      runIn (darySub par c) (((List.ofFn fun j => (v j).1).drop m).take u) D := by
  unfold localRun
  congr 1
  apply List.ext_getElem
  · simp
    omega
  · intro k h1 h2
    simp [wordTake, Rqc.blockAt]

/-! ## The real-time word -/

section RealTime

variable {z : Fin n} {L ℓ : ℕ}

/-- The letter of the real-time word at a time `t` of class `i` is the letter of the class-`i` word at the clock
of `i` at time `t`. -/
theorem rtOwn_val_descent (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) {t : Fin L}
    {i : OwnClass root par z} (hp : pat t = i) {k : ℕ} (hk : k < L + ℓ) (hkt : prefCount pat i t = k) :
    (rtOwn pat γ t).1 = (γ i ⟨k, hk⟩).1 := by
  subst hp
  have h1 : Rqc.ilvCount pat (pat t) t < L + ℓ :=
    (Rqc.ilvCount_lt_classCount pat rfl).trans_le (classCount_le_add pat ℓ (pat t))
  have e : (⟨Rqc.ilvCount pat (pat t) t, h1⟩ : Fin (L + ℓ)) = ⟨k, hk⟩ :=
    Fin.ext ((ilvCount_eq_prefCount pat (pat t) t).trans hkt)
  show (γ (pat t) ⟨Rqc.ilvCount pat (pat t) t, h1⟩).1 = _
  rw [e]

/-- An own gate of `z` in the real-time word touches the subtree of the child `c` iff its class is `c`. -/
theorem IsDaryTree.touches_rtOwn_descent (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (t : Fin L) :
    touches (darySub par c) (rtOwn pat γ t).1.1 ↔ pat t = ⟨some c, hc⟩ :=
  (T.touches_darySub_child_iff hc (Rqc.rtWord pat (classCount_le_add pat ℓ) γ t)).trans
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- An own gate of `z` in the real-time word lies on an own edge of the child `c` iff its class is `c`. -/
theorem IsDaryTree.rtOwn_mem_iff_descent (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) (t : Fin L) :
    (rtOwn pat γ t).1.1 ∈ ownEdges root par c ↔ pat t = ⟨some c, hc⟩ := by
  constructor
  · intro h
    by_contra hne
    have hne' : (pat t).1 ≠ some c := fun h' => hne (Subtype.ext h')
    exact disjoint_left.1 (T.disjoint_classEdges (pat t).2 (show IsOwnClass root par z (some c) from hc) hne')
      (rtOwn_mem pat γ t) h
  · intro h
    have hm := rtOwn_mem pat γ t
    rw [h] at hm
    exact hm

/-- **Restart, list form.** If `D ⊆ darySub c` is contained in the chain of `z` at real time `τ`, then at every
real time `s ∈ [τ, L]` the chain of `z` contains the own chain of `c` started from `D` and run on the letters of its
class word at positions `[prefCount τ, prefCount s)`. -/
theorem IsDaryTree.runIn_restart_descent (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) {τ : ℕ} {D D₀ : Finset (Fin n)}
    (hD : D ⊆ darySub par c)
    (hDτ : D ⊆ runIn (darySub par z) ((List.ofFn fun t => (rtOwn pat γ t).1).take τ) D₀)
    {s : ℕ} (hτs : τ ≤ s) (hsL : s ≤ L) :
    runIn (darySub par c) (((List.ofFn fun j => (γ ⟨some c, hc⟩ j).1).drop
        (prefCount pat ⟨some c, hc⟩ τ)).take
        (prefCount pat ⟨some c, hc⟩ s - prefCount pat ⟨some c, hc⟩ τ)) D ⊆
      runIn (darySub par z) ((List.ofFn fun t => (rtOwn pat γ t).1).take s) D₀ := by
  have hSz : darySub par c ⊆ darySub par z := darySub_subset_of_child hc
  induction s, hτs using Nat.le_induction with
  | base => rw [Nat.sub_self, List.take_zero, runIn_nil]; exact hDτ
  | succ s hτs ih =>
    have hs : s < L := hsL
    have hmono := prefCount_mono_descent pat ⟨some c, hc⟩ hτs
    have ih' := ih hs.le
    rw [take_succ_ofFn _ hs, runIn_append, runIn_cons, runIn_nil]
    by_cases hp : pat ⟨s, hs⟩ = ⟨some c, hc⟩
    · have hk : prefCount pat ⟨some c, hc⟩ s < L + ℓ := by
        have := prefCount_le_self pat ⟨some c, hc⟩ s
        omega
      rw [prefCount_succ_of_eq pat _ hs hp,
        show prefCount pat ⟨some c, hc⟩ s + 1 - prefCount pat ⟨some c, hc⟩ τ =
          (prefCount pat ⟨some c, hc⟩ s - prefCount pat ⟨some c, hc⟩ τ) + 1 by omega,
        take_succ_drop_ofFn_descent _ _ _ _ (by omega) hk, runIn_append, runIn_cons, runIn_nil,
        rtOwn_val_descent pat γ hp hk rfl]
      exact stepIn_mono hSz ih' _ _
    · rw [prefCount_succ_of_ne pat _ hs hp]
      have hnt : ¬ touches (darySub par c) (rtOwn pat γ ⟨s, hs⟩).1.1 :=
        fun h => hp ((T.touches_rtOwn_descent hc pat γ _).1 h)
      intro y hy
      have hyS := runIn_subset hD _ hy
      exact mem_stepIn_of_not_touches_descent (hSz hyS) (ih' hy) hyS hnt _

/-- **Restart, block form.** If the child `c` is active in the chain of `z` at real time `t ≤ L` and the clock of
`c` gains at least `ℓ` between `t` and `L`, then for every `u ≤ ℓ` there is a time `s ≤ L` at which the chain of `z`
contains the own chain of `c` from `{c}` after the first `u` letters of the block `childBlock pat γ c t`. -/
theorem IsDaryTree.localRun_childBlock_descent (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) {t u : ℕ} (htL : t ≤ L)
    (hu : u ≤ ℓ) (hcl : prefCount pat ⟨some c, hc⟩ t + ℓ ≤ prefCount pat ⟨some c, hc⟩ L)
    (hact : c ∈ localRun root par z (wordTake (rtOwn pat γ) t htL) {z}) :
    ∃ s ≤ L, localRun root par c (wordTake (childBlock pat γ ⟨c, hc⟩ t) u hu) {c} ⊆
      pathOf root par z (rtOwn pat γ) {z} s := by
  obtain ⟨s, h1, h2, h3⟩ := exists_prefCount_eq_descent pat ⟨some c, hc⟩ htL le_rfl
    (Nat.le_add_right (prefCount pat ⟨some c, hc⟩ t) u) (by omega)
  refine ⟨s, h2, ?_⟩
  have hact' : {c} ⊆ runIn (darySub par z) ((List.ofFn fun t => (rtOwn pat γ t).1).take t) {z} := by
    rw [singleton_subset_iff, ← pathOf_eq_take_descent, pathOf_eq _ _ htL]
    exact hact
  have h := T.runIn_restart_descent hc pat γ (singleton_subset_iff.2 (mem_darySub_self c)) hact' h1 h2
  rw [h3, Nat.add_sub_cancel_left] at h
  have hm : prefCount pat ⟨some c, hc⟩ t + ℓ ≤ L + ℓ := by
    have := prefCount_le pat ⟨some c, hc⟩ t
    omega
  have e : localRun root par c (wordTake (childBlock pat γ ⟨c, hc⟩ t) u hu) {c} =
      runIn (darySub par c) (((List.ofFn fun j => (γ ⟨some c, hc⟩ j).1).drop
        (prefCount pat ⟨some c, hc⟩ t)).take u) {c} :=
    localRun_blockAt_descent (c := c) (γ ⟨some c, hc⟩) hm hu {c}
  rw [e, pathOf_eq_take_descent]
  exact h

/-! ## Own gates of a child in a window -/

/-- The own gates of `z` on own edges of `c`. -/
def descentGates (root : Fin n) (par : Fin n → Fin n) (z c : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.1 ∈ ownEdges root par c

/-- The number of own gates of `c` in a window of the real-time word is the number of letters of class `c` of the
pattern in that window. -/
theorem IsDaryTree.letterCount_rtOwn_descent (T : IsDaryTree d H root par ht) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) {a M : ℕ} (h : a + M ≤ L) :
    Rqc.letterCount (descentGates root par z c) (Rqc.blockAt (rtOwn pat γ) a h) =
      Rqc.letterCount {(⟨some c, hc⟩ : OwnClass root par z)} (Rqc.blockAt pat a h) := by
  unfold Rqc.letterCount descentGates
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Rqc.blockAt]
  exact T.rtOwn_mem_iff_descent hc pat γ _

end RealTime

/-- The mass of the own gates of `z` on own edges of a child `c` is `#(ownEdges c) / #(ownEdges z)`. -/
theorem mass_descentGates (q : ℕ) {z c : Fin n} (hc : c ∈ daryChildren root par z) :
    ∑ g ∈ descentGates root par z c, ownW q root par z g =
      (#(ownEdges root par c) : ℝ) / #(ownEdges root par z) := by
  unfold descentGates
  rw [Finset.sum_filter]
  have h := sum_subtype_gate (ownEdges root par z)
    (fun g => if g.1 ∈ ownEdges root par c then coinW q g.2 / #(ownEdges root par z) else 0)
  refine h.trans ?_
  have h2 : ∀ e ∈ ownEdges root par z, (∑ β : Bool, if e ∈ ownEdges root par c then
      coinW q β / #(ownEdges root par z) else 0) =
      if e ∈ ownEdges root par c then 1 / (#(ownEdges root par z) : ℝ) else 0 := by
    intro e _
    split_ifs
    · rw [← Finset.sum_div, sum_coinW]
    · simp
  have hsub : (ownEdges root par z).filter (fun e => e ∈ ownEdges root par c) = ownEdges root par c := by
    ext e
    rw [mem_filter]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 he
    exact mem_treeEdgesIn.2 ⟨x, darySub_subset_of_child hc hx, hxo⟩
  rw [sum_congr rfl h2, ← Finset.sum_filter, sum_const, nsmul_eq_mul, hsub]
  ring

/-- **Own gates of a child in a window (Chernoff).** For `a + M ≤ L` and `ℓ ≤ (1 - δ) (E_c / E_z) M`, the
probability that fewer than `ℓ` of the letters at positions `[a, a + M)` of an own-gate word of `z` lie on own edges
of the child `c` is at most `exp (-(δ² (E_c / E_z) M / 2))`. -/
theorem IsDaryTree.wordProb_window_descent (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {L a M ℓ : ℕ} (h : a + M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M) :
    Rqc.wordProb (ownW q root par z) L {ω | Rqc.letterCount (descentGates root par z c) (Rqc.blockAt ω a h) < ℓ} ≤
      Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M / 2)) := by
  have hπ0 := ownW_nonneg q root par z
  have hπ1 := T.sum_ownW hn q z
  have hA := mass_descentGates (root := root) (par := par) q hc
  have hset : Rqc.wordProb (ownW q root par z) L
      {ω | Rqc.letterCount (descentGates root par z c) (Rqc.blockAt ω a h) < ℓ} =
      Rqc.wordProb (ownW q root par z) M {ω | Rqc.letterCount (descentGates root par z c) ω < ℓ} := by
    unfold Rqc.wordProb
    rw [← Rqc.wordEx_blockAt hπ1 a h]
    rfl
  rw [hset]
  refine (wordProb_mono_set hπ0 ?_).trans
    ((Rqc.wordProb_letterCount_le hπ0 hπ1 (descentGates root par z c) M hδ0 hδ1).trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hA]
    have : (Rqc.letterCount (descentGates root par z c) ω : ℝ) < ℓ := by exact_mod_cast hω
    linarith
  · rw [hA]

end StrongDesign
