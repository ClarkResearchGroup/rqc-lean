import Designs.Strong.Additive.SecondMoments.Trees.Active.ActChild
import Designs.Strong.Additive.SecondMoments.Trees.Chain.WordSub
import RqcLean.Probability.IIDSkip

/-!
# Embedding the chain of a descendant into the chain of an ancestor

Setting of `WordSub.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`, a family
`F : SubFamily par r I` of disjoint subtrees inside the subtree of `r`, and the interleaved model of an own-gate word
of `r` (class pattern `pat`, class words `γ`). The own chain of `F.x i`, run on a piece of its class word, sits inside
the chain of `r`; this gives the embedding of a seed: an establishment estimate for `F.x i` on its own chain transfers
to the chain of `r`, at the cost of a Chernoff bound for the clock of `F.x i`.

## Main definitions (namespace `StrongDesign`)

* `embWord root par r F pat γ`: the real-time own-gate word `t ↦ subToOwn (Rqc.ilv pat γ t)` of `r`.
* `embPatW root par r F`: the law of the class pattern (`subRho`); `embCast F i`: the class word of `F.x i` read as a
  word of own gates of `F.x i`.
* `IsDaryTree.embChildren T hz`: the children of `z ∈ darySub r`, as a `SubFamily par r` with `x = Subtype.val`.

## Main results

* Paths: `pathOf_eq_take_emb` (list form of `pathOf`); `pathOf_append_suffix`
  (`pathOf (Fin.append γ₁ γ₂) D₀ (a + s) = pathOf γ₂ (pathOf γ₁ D₀ a) s`), `pathOf_append_le_suffix` (`s ≤ a`).
* Establishment: `estBy_emb` (change of time: if every `P₁ u`, `u ≤ ℓ`, is contained in some `P₂ t`, `t ≤ M`, then
  `estBy j x P₁ ℓ → estBy j x P₂ M`), `estBy_shift` (`estBy j x (P (a + ·)) s → estBy j x P (a + s)`).
* Restart: `IsDaryTree.runIn_restart_emb` (from any `D ⊆ darySub (F.x i)` contained in the chain of `r` at real
  time `τ`: the own chain of `F.x i` on the class letters at positions `[prefCount τ, prefCount t)` is contained in
  the chain of `r` at time `t`), `IsDaryTree.runIn_restart_single_emb` (`D = {F.x i}`),
  `IsDaryTree.localRun_blockAt_restart_emb`, `IsDaryTree.localRun_blockAt_clock_emb` (block form with
  `Rqc.blockAt`, compatible with `Rqc.skipBlock`).
* Children: `IsDaryTree.embChildren_x`, `IsDaryTree.subEdges_embChildren`, `IsDaryTree.subRho_embChildren`.
* Clock (Chernoff): `IsDaryTree.wordProb_window_lt_emb` (fewer than `N ≤ (1 - δ) ρ M` letters of class
  `subSome F i` in the window `(a, a + M]` has probability at most `exp (-(δ² ρ M / 2))`, `ρ = subRho (some i)`),
  `IsDaryTree.wordProb_prefCount_add_lt_emb` (the same for `prefCount (a + M) < prefCount a + ℓ`);
  `prefCount_add_emb`.
* Seed: `IsDaryTree.estBy_of_clock_emb` (pathwise), `IsDaryTree.wordProb_not_estBy_emb`: for `F.x i ∈ D₀`,
  `ℓ ≤ M ≤ L`, `0 ≤ δ ≤ 1`, `ℓ ≤ (1 - δ) ρ M`,
  `P_r(¬ estBy j (F.x i) (pathOf r γ D₀) M) ≤ P_{F.x i}(¬ estBy j (F.x i) (pathOf (F.x i) γ' {F.x i}) ℓ) +
  exp (-(δ² ρ M / 2))`; `IsDaryTree.wordProb_estBy_emb` (complement form);
  `IsDaryTree.wordProb_not_estBy_single_emb`, `IsDaryTree.wordProb_estBy_single_emb` (single descendant `x`,
  `ρ = #(ownEdges x) / #(ownEdges r)`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Paths: suffixes, shifts, change of time -/

/-- `pathOf` as a chain along a prefix of the gate list. -/
theorem pathOf_eq_take_emb {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D₀ : Finset (Fin n))
    (s : ℕ) : pathOf root par z γ D₀ s = runIn (darySub par z) ((List.ofFn fun t => (γ t).1).take s) D₀ := by
  unfold pathOf localRun
  rw [ofFn_wordTake γ Subtype.val (min s L) (min_le_right s L)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp

theorem ofFn_append_suffix {z : Fin n} {a b : ℕ} (γ₁ : Fin a → OwnGate root par z)
    (γ₂ : Fin b → OwnGate root par z) :
    (List.ofFn fun t => (Fin.append γ₁ γ₂ t).1) =
      (List.ofFn fun t => (γ₁ t).1) ++ List.ofFn fun t => (γ₂ t).1 := by
  rw [List.ofFn_add]
  simp [Fin.append_right]

/-- **Suffix.** Along a concatenated word, the path after `a + s` steps is the path of the second part, started
from the configuration after the first part. -/
theorem pathOf_append_suffix {z : Fin n} {a b : ℕ} (γ₁ : Fin a → OwnGate root par z)
    (γ₂ : Fin b → OwnGate root par z) (D₀ : Finset (Fin n)) (s : ℕ) :
    pathOf root par z (Fin.append γ₁ γ₂) D₀ (a + s) =
      pathOf root par z γ₂ (pathOf root par z γ₁ D₀ a) s := by
  rw [pathOf_eq_take_emb, pathOf_eq_take_emb, pathOf_eq_take_emb, ofFn_append_suffix,
    show a + s = (List.ofFn fun t => (γ₁ t).1).length + s by simp, List.take_length_add_append, runIn_append]
  rw [List.take_of_length_le (l := List.ofFn fun t => (γ₁ t).1) (by simp)]

/-- **Prefix.** Before the end of the first part, the path along a concatenated word is the path of the first part. -/
theorem pathOf_append_le_suffix {z : Fin n} {a b : ℕ} (γ₁ : Fin a → OwnGate root par z)
    (γ₂ : Fin b → OwnGate root par z) (D₀ : Finset (Fin n)) {s : ℕ} (hs : s ≤ a) :
    pathOf root par z (Fin.append γ₁ γ₂) D₀ s = pathOf root par z γ₁ D₀ s := by
  rw [pathOf_eq_take_emb, pathOf_eq_take_emb, ofFn_append_suffix, List.take_append_of_le_length (by simpa using hs)]

open Classical in
/-- **Change of time.** If every configuration of `P₁` up to step `ℓ` is contained in some configuration of `P₂`
up to step `M`, establishment by `ℓ` along `P₁` implies establishment by `M` along `P₂`. -/
theorem estBy_emb (root : Fin n) (par : Fin n → Fin n) (d : ℕ) {P₁ P₂ : ℕ → Finset (Fin n)} {ℓ M : ℕ}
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
      (card_filter_le_of_imp fun c _ hc => estBy_emb root par d h (j + 1) c hc))

/-- **Shift.** Establishment along the shifted path `s ↦ P (a + s)` by step `s` gives establishment along `P` by
step `a + s`. -/
theorem estBy_shift (root : Fin n) (par : Fin n → Fin n) (d : ℕ) (P : ℕ → Finset (Fin n)) (a s j : ℕ)
    (x : Fin n) (h : estBy root par d j x (fun u => P (a + u)) s) : estBy root par d j x P (a + s) :=
  estBy_emb root par d (fun u hu => ⟨a + u, Nat.add_le_add_left hu a, subset_rfl⟩) j x h

/-! ## Clocks -/

theorem prefCount_mono_emb {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {s s' : ℕ}
    (h : s ≤ s') : prefCount c i s ≤ prefCount c i s' := by
  unfold prefCount
  exact card_le_card fun t ht => by
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    exact ⟨by omega, ht.2⟩

/-- The clock takes every value between its values at `τ` and `t` (it moves by at most one per step). -/
theorem exists_prefCount_eq_emb {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) {τ t : ℕ}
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

theorem take_succ_drop_ofFn_emb {α : Type*} {L : ℕ} (f : Fin L → α) (m j k : ℕ) (hk : m + j = k) (hkL : k < L) :
    ((List.ofFn f).drop m).take (j + 1) = ((List.ofFn f).drop m).take j ++ [f ⟨k, hkL⟩] := by
  subst hk
  rw [List.take_add_one]
  simp [hkL]

/-- A site of `S` that is not an endpoint of `e` keeps its state under one gate. -/
theorem mem_stepIn_of_not_touches_emb {S S' X : Finset (Fin n)} {e : Edge n} {y : Fin n} (hy' : y ∈ S')
    (hyX : y ∈ X) (hyS : y ∈ S) (h : ¬ touches S e) (β : Bool) : y ∈ stepIn S' X e β := by
  rw [mem_stepIn_iff hy']
  right
  refine ⟨?_, hyX⟩
  rintro ⟨-, h1 | h1⟩
  · exact h (Or.inl (h1 ▸ hyS))
  · exact h (Or.inr (h1 ▸ hyS))

theorem localRun_blockAt_emb {c : Fin n} {L : ℕ} (v : Fin L → OwnGate root par c) {m ℓ u : ℕ}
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

/-! ## Restart form of the containment -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The real-time word of own gates of `r` in the interleaved model. -/
def embWord (root : Fin n) (par : Fin n → Fin n) (r : Fin n) (F : SubFamily par r I) {L : ℕ}
    (pat : Fin L → SubClass root par r F) (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) :
    Fin L → OwnGate root par r :=
  fun t => subToOwn root par r F (Rqc.ilv pat γ t)

namespace IsDaryTree

/-- **Restart, list form.** If `D ⊆ darySub (F.x i)` is contained in the chain of `r` at real time `τ`, then at
every real time `s ∈ [τ, L]` the chain of `r` contains the own chain of `F.x i` started from `D` and run on the
letters of its class word at positions `[prefCount τ, prefCount s)`. -/
theorem runIn_drop_subset_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {τ : ℕ} {D D₀ : Finset (Fin n)}
    (hD : D ⊆ darySub par (F.x i))
    (hDτ : D ⊆ runIn (darySub par r) ((List.ofFn fun t => (embWord root par r F pat γ t).1).take τ) D₀)
    {s : ℕ} (hτs : τ ≤ s) (hsL : s ≤ L) :
    runIn (darySub par (F.x i)) (((List.ofFn fun j => (γ (subSome F i) j).1).drop
        (prefCount pat (subSome F i) τ)).take
        (prefCount pat (subSome F i) s - prefCount pat (subSome F i) τ)) D ⊆
      runIn (darySub par r) ((List.ofFn fun t => (embWord root par r F pat γ t).1).take s) D₀ := by
  have hSr : darySub par (F.x i) ⊆ darySub par r := darySub_subset_of_mem (F.mem i)
  induction s, hτs using Nat.le_induction with
  | base => rw [Nat.sub_self, List.take_zero, runIn_nil]; exact hDτ
  | succ s hτs ih =>
    have hs : s < L := hsL
    have hmono := prefCount_mono_emb pat (subSome F i) hτs
    have ih' := ih hs.le
    rw [take_succ_ofFn _ hs, runIn_append, runIn_cons, runIn_nil]
    by_cases hp : pat ⟨s, hs⟩ = subSome F i
    · have hk : prefCount pat (subSome F i) s < L := lt_of_le_of_lt (prefCount_le_self pat _ s) hs
      rw [prefCount_succ_of_eq pat _ hs hp,
        show prefCount pat (subSome F i) s + 1 - prefCount pat (subSome F i) τ =
          (prefCount pat (subSome F i) s - prefCount pat (subSome F i) τ) + 1 by omega,
        take_succ_drop_ofFn_emb _ _ _ _ (by omega) hk, runIn_append, runIn_cons, runIn_nil]
      have hx : Rqc.ilv pat γ ⟨s, hs⟩ =
          ⟨subSome F i, γ (subSome F i) ⟨prefCount pat (subSome F i) s, hk⟩⟩ :=
        Rqc.ilv_eq_of_class pat γ hp (ilvCount_eq_prefCount pat _ ⟨s, hs⟩)
      have hw : (embWord root par r F pat γ ⟨s, hs⟩).1 =
          (γ (subSome F i) ⟨prefCount pat (subSome F i) s, hk⟩).1 := by
        unfold embWord
        rw [hx]
        rfl
      rw [hw]
      exact stepIn_mono hSr ih' _ _
    · rw [prefCount_succ_of_ne pat _ hs hp]
      have hnt : ¬ touches (darySub par (F.x i)) (embWord root par r F pat γ ⟨s, hs⟩).1.1 :=
        fun h => hp ((T.touches_darySub_sub_iff F i _).1 h)
      intro y hy
      have hyS := runIn_subset hD _ hy
      exact mem_stepIn_of_not_touches_emb (hSr hyS) (ih' hy) hyS hnt _

/-- **Restart.** Let `τ ≤ t ≤ L` and let `D ⊆ darySub (F.x i)` be contained in the configuration of the chain of
`r` at real time `τ` (e.g. `D = {F.x i}` when `F.x i` is active then). The own chain of `F.x i` started from `D`
and run on the letters of its class word at positions `prefCount τ ≤ k < prefCount t` is contained in the
configuration of the chain of `r` at real time `t`. -/
theorem runIn_restart_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {τ t : ℕ} (hτt : τ ≤ t)
    (htL : t ≤ L)
    {D D₀ : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i))
    (hDτ : D ⊆ pathOf root par r (embWord root par r F pat γ) D₀ τ) :
    runIn (darySub par (F.x i)) (((List.ofFn fun j => (γ (subSome F i) j).1).drop
        (prefCount pat (subSome F i) τ)).take
        (prefCount pat (subSome F i) t - prefCount pat (subSome F i) τ)) D ⊆
      pathOf root par r (embWord root par r F pat γ) D₀ t := by
  rw [pathOf_eq_take_emb] at hDτ ⊢
  exact T.runIn_drop_subset_emb F i pat γ hD hDτ hτt htL

/-- **Restart from an active site.** The case `D = {F.x i}` of `runIn_restart_emb`, with the hypothesis in the
form `F.x i ∈ localRun r (wordTake w τ _) D₀`. -/
theorem runIn_restart_single_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {τ t : ℕ} (hτt : τ ≤ t)
    (htL : t ≤ L)
    {D₀ : Finset (Fin n)}
    (hx : F.x i ∈ localRun root par r (wordTake (embWord root par r F pat γ) τ (hτt.trans htL)) D₀) :
    runIn (darySub par (F.x i)) (((List.ofFn fun j => (γ (subSome F i) j).1).drop
        (prefCount pat (subSome F i) τ)).take
        (prefCount pat (subSome F i) t - prefCount pat (subSome F i) τ)) {F.x i} ⊆
      localRun root par r (wordTake (embWord root par r F pat γ) t htL) D₀ := by
  rw [← pathOf_eq (embWord root par r F pat γ) D₀ htL]
  refine T.runIn_restart_emb F i pat γ hτt htL (singleton_subset_iff.2 (mem_darySub_self _)) ?_
  rw [pathOf_eq (embWord root par r F pat γ) D₀ (hτt.trans htL)]
  exact singleton_subset_iff.2 hx

/-- **Restart, block form.** With the block of length `ℓ` of the class word of `F.x i` starting at its clock
`prefCount τ` (`Rqc.blockAt`, as in `Rqc.skipBlock`): for every `u ≤ ℓ` with `prefCount τ + u ≤ prefCount t`, there
is a real time `s ∈ [τ, t]` at which the clock of `F.x i` is `prefCount τ + u` and the chain of `r` contains the own
chain of `F.x i` started from `D` and run on the first `u` letters of the block. -/
theorem localRun_blockAt_restart_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I)
    (i : I) {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {τ t ℓ u : ℕ} (hτt : τ ≤ t)
    (htL : t ≤ L) (hm : prefCount pat (subSome F i) τ + ℓ ≤ L) (hu : u ≤ ℓ)
    (hut : prefCount pat (subSome F i) τ + u ≤ prefCount pat (subSome F i) t)
    {D D₀ : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i))
    (hDτ : D ⊆ pathOf root par r (embWord root par r F pat γ) D₀ τ) :
    ∃ s, τ ≤ s ∧ s ≤ t ∧ prefCount pat (subSome F i) s = prefCount pat (subSome F i) τ + u ∧
      localRun root par (F.x i) (wordTake (Rqc.blockAt (γ (subSome F i)) (prefCount pat (subSome F i) τ) hm) u hu)
        D ⊆ pathOf root par r (embWord root par r F pat γ) D₀ s := by
  obtain ⟨s, h1, h2, h3⟩ := exists_prefCount_eq_emb pat (subSome F i) hτt htL (Nat.le_add_right _ u) hut
  refine ⟨s, h1, h2, h3, ?_⟩
  have h := T.runIn_restart_emb F i pat γ h1 (h2.trans htL) hD hDτ
  rw [h3, Nat.add_sub_cancel_left] at h
  exact (subset_of_eq (localRun_blockAt_emb (c := F.x i) (γ (subSome F i)) hm hu D)).trans h

/-- **Restart, block form at the end time.** If the clock of `F.x i` at real time `t` is exactly
`prefCount τ + u`, the containment holds at time `t`. -/
theorem localRun_blockAt_clock_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I)
    (i : I) {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {τ t ℓ u : ℕ} (hτt : τ ≤ t)
    (htL : t ≤ L) (hm : prefCount pat (subSome F i) τ + ℓ ≤ L) (hu : u ≤ ℓ)
    (hut : prefCount pat (subSome F i) τ + u = prefCount pat (subSome F i) t)
    {D D₀ : Finset (Fin n)} (hD : D ⊆ darySub par (F.x i))
    (hDτ : D ⊆ pathOf root par r (embWord root par r F pat γ) D₀ τ) :
    localRun root par (F.x i) (wordTake (Rqc.blockAt (γ (subSome F i)) (prefCount pat (subSome F i) τ) hm) u hu)
      D ⊆ pathOf root par r (embWord root par r F pat γ) D₀ t := by
  have h := T.runIn_restart_emb F i pat γ hτt htL hD hDτ
  rw [← hut, Nat.add_sub_cancel_left] at h
  exact (subset_of_eq (localRun_blockAt_emb (c := F.x i) (γ (subSome F i)) hm hu D)).trans h

/-! ## The children of a site as a family -/

/-- The children of `z ∈ darySub r`, as a family of disjoint subtrees inside the subtree of `r`. -/
def embChildren (T : IsDaryTree d H root par ht) {r z : Fin n} (hz : z ∈ darySub par r) :
    SubFamily par r {c // c ∈ daryChildren root par z} :=
  ⟨Subtype.val, fun c => darySub_subset_of_mem hz (darySub_subset_of_child c.2 (mem_darySub_self c.1)),
    fun c c' hne => T.darySub_disjoint c.2 c'.2 fun h => hne (Subtype.ext h)⟩

@[simp] theorem embChildren_x (T : IsDaryTree d H root par ht) {r z : Fin n} (hz : z ∈ darySub par r)
    (c : {c // c ∈ daryChildren root par z}) : (T.embChildren hz).x c = c.1 := rfl

theorem subEdges_embChildren (T : IsDaryTree d H root par ht) {r z : Fin n} (hz : z ∈ darySub par r)
    (c : {c // c ∈ daryChildren root par z}) :
    subEdges root par r (T.embChildren hz) (some c) = ownEdges root par c.1 := rfl

theorem subRho_embChildren (T : IsDaryTree d H root par ht) {r z : Fin n} (hz : z ∈ darySub par r)
    (c : {c // c ∈ daryChildren root par z}) :
    subRho root par r (T.embChildren hz) (some c) =
      (#(ownEdges root par c.1) : ℝ) / #(ownEdges root par r) := rfl

end IsDaryTree

/-! ## The clock of a class (Chernoff) -/

/-- The law of the class pattern of the family `F` (`subRho`). -/
def embPatW (root : Fin n) (par : Fin n → Fin n) (r : Fin n) (F : SubFamily par r I)
    (o : SubClass root par r F) : ℝ :=
  subRho root par r F o.1

omit [DecidableEq I] in
theorem embPatW_nonneg {r : Fin n} (F : SubFamily par r I) (o : SubClass root par r F) :
    0 ≤ embPatW root par r F o :=
  subRho_nonneg F o.1

theorem IsDaryTree.sum_embPatW (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {r : Fin n}
    (F : SubFamily par r I) : ∑ o, embPatW root par r F o = 1 :=
  T.sum_subRho hn F

/-- The clock gained over `(a, a + M]` is the number of class-`i` letters in the window. -/
theorem prefCount_add_emb {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (i : ι) (a : ℕ) :
    ∀ (M : ℕ) (h : a + M ≤ L),
      prefCount c i (a + M) = prefCount c i a + Rqc.letterCount {i} (Rqc.blockAt c a h)
  | 0, h => by simp [Rqc.letterCount]
  | M + 1, h => by
    have hs : a + M < L := by omega
    have ih := prefCount_add_emb c i a M (by omega)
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

/-- **The clock of a class over a window (Chernoff).** For `a + M ≤ L` and `N ≤ (1 - δ) ρ M` with
`ρ = subRho (some i)`, the probability that fewer than `N` of the pattern letters at real times in `(a, a + M]` have
class `subSome F i` is at most `exp (-(δ² ρ M / 2))`. -/
theorem IsDaryTree.wordProb_window_lt_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {r : Fin n}
    (F : SubFamily par r I) (i : I) {L a M N : ℕ} (h : a + M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) ≤ (1 - δ) * subRho root par r F (some i) * M) :
    Rqc.wordProb (embPatW root par r F) L
        {pat | Rqc.letterCount {subSome F i} (Rqc.blockAt pat a h) < N} ≤
      Real.exp (-(δ ^ 2 * subRho root par r F (some i) * M / 2)) := by
  have hπ0 := embPatW_nonneg (root := root) F
  have hπ1 := T.sum_embPatW hn F
  have hA : ∑ x ∈ ({subSome F i} : Finset (SubClass root par r F)), embPatW root par r F x =
      subRho root par r F (some i) := by
    rw [sum_singleton]
    rfl
  have hset : Rqc.wordProb (embPatW root par r F) L
      {pat | Rqc.letterCount {subSome F i} (Rqc.blockAt pat a h) < N} =
      Rqc.wordProb (embPatW root par r F) M {ω | Rqc.letterCount {subSome F i} ω < N} := by
    unfold Rqc.wordProb
    rw [← Rqc.wordEx_blockAt hπ1 a h]
    rfl
  rw [hset]
  refine (wordProb_mono_set hπ0 ?_).trans
    ((Rqc.wordProb_letterCount_le hπ0 hπ1 {subSome F i} M hδ0 hδ1).trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hA]
    have : (Rqc.letterCount {subSome F i} ω : ℝ) < N := by exact_mod_cast hω
    linarith
  · rw [hA]

/-- **The clock of a class (Chernoff), clock form.** For `a + M ≤ L` and `ℓ ≤ (1 - δ) ρ M`, the probability that
the clock of `subSome F i` gains fewer than `ℓ` over `(a, a + M]` is at most `exp (-(δ² ρ M / 2))`. -/
theorem IsDaryTree.wordProb_prefCount_add_lt_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {r : Fin n}
    (F : SubFamily par r I) (i : I) {L a M ℓ : ℕ} (h : a + M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * subRho root par r F (some i) * M) :
    Rqc.wordProb (embPatW root par r F) L
        {pat | prefCount pat (subSome F i) (a + M) < prefCount pat (subSome F i) a + ℓ} ≤
      Real.exp (-(δ ^ 2 * subRho root par r F (some i) * M / 2)) := by
  have hset : {pat : Fin L → SubClass root par r F |
      prefCount pat (subSome F i) (a + M) < prefCount pat (subSome F i) a + ℓ} =
      {pat | Rqc.letterCount {subSome F i} (Rqc.blockAt pat a h) < ℓ} := by
    ext pat
    simp only [Set.mem_ofPred_eq, prefCount_add_emb pat (subSome F i) a M h]
    omega
  rw [hset]
  exact T.wordProb_window_lt_emb hn F i h hδ0 hδ1 hℓ

/-! ## Embedding a seed -/

/-- **Marginal of one coordinate** of a product weight with total mass one in each coordinate. -/
theorem sum_prod_marg_emb {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*} [∀ p, Fintype (β p)]
    (w : ∀ p, β p → ℝ) (hw : ∀ p, ∑ x, w p x = 1) (p₀ : κ) (g : β p₀ → ℝ) :
    ∑ γ : (∀ p, β p), (∏ p, w p (γ p)) * g (γ p₀) = ∑ x, w p₀ x * g x := by
  have h := Rqc.sum_prod_comp_injective (κ := Unit) w hw (e := fun _ => p₀) (fun _ _ _ => rfl)
    (fun η => g (η ()))
  rw [h]
  exact Fintype.sum_equiv (Equiv.funUnique Unit (β p₀)) _ _ fun η => by simp

namespace IsDaryTree

/-- **Embedding, pathwise.** If the clock of `F.x i` has reached `ℓ` by real time `M` and `F.x i ∈ D₀`,
establishment of `F.x i` by step `ℓ` along its own chain from `{F.x i}` on the first `ℓ` letters of its class word implies
establishment by step `M` along the chain of `r` from `D₀`. -/
theorem estBy_of_clock_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I)
    {L : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) {ℓ M : ℕ} (hℓL : ℓ ≤ L)
    (hML : M ≤ L)
    (hclk : ℓ ≤ prefCount pat (subSome F i) M) {D₀ : Finset (Fin n)} (hx : F.x i ∈ D₀) (j : ℕ)
    (h : estBy root par d j (F.x i)
      (pathOf root par (F.x i) (wordTake (γ (subSome F i)) ℓ hℓL) {F.x i}) ℓ) :
    estBy root par d j (F.x i) (pathOf root par r (embWord root par r F pat γ) D₀) M := by
  refine estBy_emb root par d (fun u hu => ?_) j (F.x i) h
  obtain ⟨s, -, hsM, hs⟩ := exists_prefCount_eq_emb pat (subSome F i) (Nat.zero_le M) hML
    (by rw [prefCount_zero]; exact Nat.zero_le u) (hu.trans hclk)
  refine ⟨s, hsM, ?_⟩
  have hD : ({F.x i} : Finset (Fin n)) ⊆ darySub par (F.x i) := singleton_subset_iff.2 (mem_darySub_self _)
  have hD0 : ({F.x i} : Finset (Fin n)) ⊆ pathOf root par r (embWord root par r F pat γ) D₀ 0 := by
    rw [pathOf_eq_take_emb, List.take_zero, runIn_nil]
    exact singleton_subset_iff.2 hx
  have key := T.runIn_restart_emb F i pat γ (Nat.zero_le s) (hsM.trans hML) hD hD0
  rw [prefCount_zero, List.drop_zero, Nat.sub_zero, hs] at key
  refine (subset_of_eq ?_).trans key
  refine (pathOf_eq_take_emb (z := F.x i) (wordTake (γ (subSome F i)) ℓ hℓL) {F.x i} u).trans ?_
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro k h1 h2
    simp [wordTake]

/-- The class word of `F.x i`, as a word of own gates of `F.x i`. -/
def embCast {r : Fin n} (F : SubFamily par r I) (i : I) {L : ℕ} (v : Fin L → SubGate root par r F (some i)) :
    Fin L → OwnGate root par (F.x i) :=
  v

omit [DecidableEq I] in
/-- The class word of `F.x i`, read through `embCast`, has the law of the own words of `F.x i`. -/
theorem sum_embCast (q : ℕ) {r : Fin n} (F : SubFamily par r I) (i : I) {L : ℕ}
    (g : (Fin L → OwnGate root par (F.x i)) → ℝ) :
    ∑ v : Fin L → SubGate root par r F (some i), (∏ t, subW q root par r F (some i) (v t)) * g (embCast F i v) =
      Rqc.wordEx (ownW q root par (F.x i)) L g :=
  rfl

/-- **Splitting the interleaved sum.** A function of the class pattern plus a function of the first `ℓ` letters
of the class word of `F.x i` has expectation the sum of the two expectations under the pattern law and the own law
of `F.x i`. -/
theorem sum_ilv_split_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r : Fin n}
    (F : SubFamily par r I) (i : I) {L ℓ : ℕ} (hℓL : ℓ ≤ L) (fA : (Fin L → SubClass root par r F) → ℝ)
    (fB : (Fin ℓ → OwnGate root par (F.x i)) → ℝ) :
    ∑ pat : Fin L → SubClass root par r F,
        ∑ γ : (∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1),
          (∏ t, subRho root par r F (pat t).1) * (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) *
            (fA pat + fB (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL)) =
      Rqc.wordEx (embPatW root par r F) L fA + Rqc.wordEx (ownW q root par (F.x i)) ℓ fB := by
  have hσ1 : ∀ o : SubClass root par r F, ∑ v : Fin L → SubGate root par r F o.1,
      ∏ t, subW q root par r F o.1 (v t) = 1 :=
    fun o => Rqc.sum_wordW (T.sum_subW hn q F o) L
  have hall : ∑ γ : (∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1),
      ∏ o, ∏ t, subW q root par r F o.1 (γ o t) = 1 :=
    Rqc.sum_pi_prod_eq_one (β := fun o : SubClass root par r F => Fin L → SubGate root par r F o.1)
      (fun o v => ∏ t, subW q root par r F o.1 (v t)) hσ1
  have hB : Rqc.wordEx (ownW q root par (F.x i)) L (fun ω => fB (wordTake ω ℓ hℓL)) =
      Rqc.wordEx (ownW q root par (F.x i)) ℓ fB :=
    Rqc.wordEx_comp_injective (T.sum_ownW hn q (F.x i)) (Fin.castLE_injective hℓL) fB
  have hmarg : ∑ γ : (∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1),
      (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) * fB (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL) =
      ∑ v : Fin L → SubGate root par r F (some i),
        (∏ t, subW q root par r F (some i) (v t)) * fB (wordTake (embCast F i v) ℓ hℓL) :=
    sum_prod_marg_emb (β := fun o : SubClass root par r F => Fin L → SubGate root par r F o.1)
      (fun o (v : Fin L → SubGate root par r F o.1) => ∏ t, subW q root par r F o.1 (v t))
      hσ1 (subSome F i) (fun v => fB (wordTake (embCast F i v) ℓ hℓL))
  rw [sum_embCast q F i (fun ω => fB (wordTake ω ℓ hℓL)), hB] at hmarg
  have hpatsum : ∑ pat : Fin L → SubClass root par r F, ∏ t, subRho root par r F (pat t).1 = 1 :=
    Rqc.sum_wordW (T.sum_embPatW hn F) L
  have h1 : ∀ pat : Fin L → SubClass root par r F,
      ∑ γ : (∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1),
        (∏ t, subRho root par r F (pat t).1) * (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) *
          (fA pat + fB (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL)) =
      (∏ t, subRho root par r F (pat t).1) * fA pat +
        (∏ t, subRho root par r F (pat t).1) * Rqc.wordEx (ownW q root par (F.x i)) ℓ fB := by
    intro pat
    simp only [mul_add, sum_add_distrib]
    congr 1
    · rw [← sum_mul, ← mul_sum, hall, mul_one]
    · rw [← hmarg, mul_sum]
      exact sum_congr rfl fun γ _ => by ring
  rw [sum_congr rfl fun pat _ => h1 pat, sum_add_distrib, ← sum_mul, hpatsum, one_mul]
  rfl

/-- **Embedding, pointwise.** The indicator of non-establishment by `M` along the chain of `r` is at most the
indicator of a slow clock plus the indicator of non-establishment by `ℓ` along the own chain of `F.x i`. -/
theorem indicator_le_emb (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I) (j : ℕ)
    {D₀ : Finset (Fin n)} (hx : F.x i ∈ D₀) {ℓ M L : ℕ} (hℓL : ℓ ≤ L) (hML : M ≤ L)
    (pat : Fin L → SubClass root par r F) (γ : ∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1) :
    ({γ | ¬ estBy root par d j (F.x i) (pathOf root par r γ D₀) M} : Set (Fin L → OwnGate root par r)).indicator
        (fun _ => (1 : ℝ)) (embWord root par r F pat γ) ≤
      ({pat | prefCount pat (subSome F i) M < ℓ} : Set (Fin L → SubClass root par r F)).indicator
          (fun _ => (1 : ℝ)) pat +
        ({γ' | ¬ estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} :
          Set (Fin ℓ → OwnGate root par (F.x i))).indicator (fun _ => (1 : ℝ))
          (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL) := by
  have hA0 := Set.indicator_nonneg (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (s := ({pat | prefCount pat (subSome F i) M < ℓ} : Set (Fin L → SubClass root par r F))) pat
  have hB0 := Set.indicator_nonneg (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (s := ({γ' | ¬ estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} :
      Set (Fin ℓ → OwnGate root par (F.x i)))) (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL)
  by_cases hE : embWord root par r F pat γ ∈
      ({γ | ¬ estBy root par d j (F.x i) (pathOf root par r γ D₀) M} : Set (Fin L → OwnGate root par r))
  · rw [Set.indicator_of_mem hE]
    by_cases hpA : pat ∈ ({pat | prefCount pat (subSome F i) M < ℓ} : Set (Fin L → SubClass root par r F))
    · rw [Set.indicator_of_mem hpA]
      linarith
    · by_cases hγB : wordTake (embCast F i (γ (subSome F i))) ℓ hℓL ∈
          ({γ' | ¬ estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} :
            Set (Fin ℓ → OwnGate root par (F.x i)))
      · rw [Set.indicator_of_mem hγB]
        linarith
      · exfalso
        have hpA' : ¬ prefCount pat (subSome F i) M < ℓ := hpA
        have hγB' : ¬ ¬ estBy root par d j (F.x i)
            (pathOf root par (F.x i) (wordTake (embCast F i (γ (subSome F i))) ℓ hℓL) {F.x i}) ℓ := hγB
        have hE' : ¬ estBy root par d j (F.x i) (pathOf root par r (embWord root par r F pat γ) D₀) M := hE
        exact hE' (T.estBy_of_clock_emb F i pat γ hℓL hML (not_lt.1 hpA') hx j (not_not.1 hγB'))
  · rw [Set.indicator_of_notMem hE]
    linarith

/-- **Embedding a seed.** Let `F.x i ∈ D₀`, `ℓ ≤ M ≤ L`, `0 ≤ δ ≤ 1` and `ℓ ≤ (1 - δ) ρ M` with
`ρ = subRho (some i) = #(ownEdges (F.x i)) / #(ownEdges r)`. The probability that `F.x i` is not established by step
`M` along the chain of `r` from `D₀` is at most the probability that it is not established by step `ℓ` along its own
chain from `{F.x i}`, plus `exp (-(δ² ρ M / 2))`. -/
theorem wordProb_not_estBy_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r : Fin n}
    (F : SubFamily par r I) (i : I) (j : ℕ) {D₀ : Finset (Fin n)} (hx : F.x i ∈ D₀) {ℓ M L : ℕ}
    (hℓM : ℓ ≤ M) (hML : M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * subRho root par r F (some i) * M) :
    Rqc.wordProb (ownW q root par r) L {γ | ¬ estBy root par d j (F.x i) (pathOf root par r γ D₀) M} ≤
      Rqc.wordProb (ownW q root par (F.x i)) ℓ
          {γ' | ¬ estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} +
        Real.exp (-(δ ^ 2 * subRho root par r F (some i) * M / 2)) := by
  have hℓL : ℓ ≤ L := hℓM.trans hML
  have hA : Rqc.wordProb (embPatW root par r F) L {pat | prefCount pat (subSome F i) M < ℓ} ≤
      Real.exp (-(δ ^ 2 * subRho root par r F (some i) * M / 2)) := by
    have h := T.wordProb_prefCount_add_lt_emb hn F i (a := 0) (by omega : 0 + M ≤ L) hδ0 hδ1 hℓ
    simp only [zero_add, prefCount_zero] at h
    exact h
  have hρ0 : ∀ pat : Fin L → SubClass root par r F, 0 ≤ ∏ t, subRho root par r F (pat t).1 :=
    fun pat => prod_nonneg fun t _ => subRho_nonneg F _
  have hσ0 : ∀ γ : (∀ o : SubClass root par r F, Fin L → SubGate root par r F o.1),
      0 ≤ ∏ o, ∏ t, subW q root par r F o.1 (γ o t) :=
    fun γ => prod_nonneg fun o _ => prod_nonneg fun t _ => subW_nonneg q F _ _
  unfold Rqc.wordProb
  rw [T.wordEx_ownW_sub_ilv hn q F L]
  refine (sum_le_sum fun pat _ => sum_le_sum fun γ _ =>
    mul_le_mul_of_nonneg_left (T.indicator_le_emb F i j hx hℓL hML pat γ)
      (mul_nonneg (hρ0 pat) (hσ0 γ))).trans ?_
  rw [T.sum_ilv_split_emb hn q F i hℓL, add_comm]
  exact add_le_add le_rfl hA

/-- **Embedding a seed, complement form.** Under the hypotheses of `wordProb_not_estBy_emb`, the probability that
`F.x i` is established by step `M` along the chain of `r` is at least the probability that it is established by
step `ℓ` along its own chain from `{F.x i}`, minus `exp (-(δ² ρ M / 2))`. -/
theorem wordProb_estBy_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r : Fin n}
    (F : SubFamily par r I) (i : I) (j : ℕ) {D₀ : Finset (Fin n)} (hx : F.x i ∈ D₀) {ℓ M L : ℕ}
    (hℓM : ℓ ≤ M) (hML : M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * subRho root par r F (some i) * M) :
    Rqc.wordProb (ownW q root par (F.x i)) ℓ
        {γ' | estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} -
        Real.exp (-(δ ^ 2 * subRho root par r F (some i) * M / 2)) ≤
      Rqc.wordProb (ownW q root par r) L {γ | estBy root par d j (F.x i) (pathOf root par r γ D₀) M} := by
  have h := T.wordProb_not_estBy_emb hn q F i j hx hℓM hML hδ0 hδ1 hℓ
  rw [show {γ : Fin L → OwnGate root par r | ¬ estBy root par d j (F.x i) (pathOf root par r γ D₀) M} =
      {γ | estBy root par d j (F.x i) (pathOf root par r γ D₀) M}ᶜ from rfl,
    show {γ' : Fin ℓ → OwnGate root par (F.x i) |
      ¬ estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ} =
      {γ' | estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ}ᶜ from rfl,
    Rqc.wordProb_compl (T.sum_ownW hn q r), Rqc.wordProb_compl (T.sum_ownW hn q (F.x i))] at h
  linarith

/-- **Embedding a seed, single descendant.** For `x ∈ darySub r` with `x ∈ D₀` and
`ℓ ≤ (1 - δ) ρ M`, `ρ = #(ownEdges x) / #(ownEdges r)`: `wordProb_not_estBy_emb` for `SubFamily.single`. -/
theorem wordProb_not_estBy_single_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r x : Fin n}
    (hxr : x ∈ darySub par r) (j : ℕ) {D₀ : Finset (Fin n)} (hx : x ∈ D₀) {ℓ M L : ℕ}
    (hℓM : ℓ ≤ M) (hML : M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par r)) * M) :
    Rqc.wordProb (ownW q root par r) L {γ | ¬ estBy root par d j x (pathOf root par r γ D₀) M} ≤
      Rqc.wordProb (ownW q root par x) ℓ {γ' | ¬ estBy root par d j x (pathOf root par x γ' {x}) ℓ} +
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par r)) * M / 2)) :=
  T.wordProb_not_estBy_emb hn q (SubFamily.single hxr) () j hx hℓM hML hδ0 hδ1 hℓ

/-- **Embedding a seed, single descendant, complement form.** -/
theorem wordProb_estBy_single_emb (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r x : Fin n}
    (hxr : x ∈ darySub par r) (j : ℕ) {D₀ : Finset (Fin n)} (hx : x ∈ D₀) {ℓ M L : ℕ}
    (hℓM : ℓ ≤ M) (hML : M ≤ L) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par r)) * M) :
    Rqc.wordProb (ownW q root par x) ℓ {γ' | estBy root par d j x (pathOf root par x γ' {x}) ℓ} -
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par r)) * M / 2)) ≤
      Rqc.wordProb (ownW q root par r) L {γ | estBy root par d j x (pathOf root par r γ D₀) M} :=
  T.wordProb_estBy_emb hn q (SubFamily.single hxr) () j hx hℓM hML hδ0 hδ1 hℓ

end IsDaryTree

end StrongDesign
