import Designs.Strong.Additive.SecondMoments.Trees.FirstLife.Block

/-!
# Gates at a site: seeds, failures, and their masses

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Chain/Word.lean`: own gates of a site `z` with law
`ownW q root par z`, `E_z = #(ownEdges root par z)`, `p = coefP q`.

## Main definitions (namespace `StrongDesign`)

* `Joins z c e`: the edge `e` joins `z` and `c` (either orientation); `AtZ z e`: `z` is an endpoint of `e`.
* Sets of own gates of `z`: `seedG z c` (coin `true` on an edge joining `z` and `c`), `falseG z c` (coin `false`
  on such an edge), `killG z` (coin `false` on an edge at `z`), `relG z` (the relevant gates: seeds of all
  children and `killG`), `relOff z c = relG z \ (seedG z c ∪ falseG z c)` (relevant gates not on the edge
  `{z, c}`).
* `chainAt ω t`: the chain of `z` from `{z}` after the first `t` gates of `ω`.

## Main results

* Masses (`IsDaryTree.mass_seedG`, `mass_falseG`, `mass_killG_le`, `mass_relG`, `mass_relOff`): `2p/E_z`,
  `2(1-p)/E_z`, `≤ (2d+2)(1-p)/E_z`, `2dp/E_z + m(killG)`, `m(relG) - 2/E_z`.
* Pathwise: `mem_chainAt_self` (no `killG` gate so far: `z` is active), `mem_chainAt_child` (a seed of `c`
  while `z` is active makes `c` active), `chainAt_wordInit`.
* `IsDaryTree.not_mem_relOff`: a gate on an own edge of the child `c` is not in `relOff z c`;
  `mem_falseG_of_kill`: a `killG` gate outside `relOff z c` is in `falseG z c`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- `e` joins `z` and `c`. -/
def Joins (z c : Fin n) (e : Edge n) : Prop := (e.1.1 = z ∧ e.1.2 = c) ∨ (e.1.1 = c ∧ e.1.2 = z)

instance (z c : Fin n) (e : Edge n) : Decidable (Joins z c e) := by unfold Joins; infer_instance

/-- `z` is an endpoint of `e`. -/
def AtZ (z : Fin n) (e : Edge n) : Prop := e.1.1 = z ∨ e.1.2 = z

instance (z : Fin n) (e : Edge n) : Decidable (AtZ z e) := by unfold AtZ; infer_instance

theorem atZ_of_joins {z c : Fin n} {e : Edge n} (h : Joins z c e) : AtZ z e := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Seeds of `c`: coin `true` on an edge joining `z` and `c`. -/
def seedG (root : Fin n) (par : Fin n → Fin n) (z c : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.2 = true ∧ Joins z c g.1.1

/-- Failures on the edge `{z, c}`. -/
def falseG (root : Fin n) (par : Fin n → Fin n) (z c : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.2 = false ∧ Joins z c g.1.1

/-- Failures at `z`: coin `false` on an edge at `z`. -/
def killG (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.2 = false ∧ AtZ z g.1.1

/-- The relevant gates at `z`: seeds of the children and failures at `z`. -/
def relG (root : Fin n) (par : Fin n → Fin n) (z : Fin n) : Finset (OwnGate root par z) :=
  (daryChildren root par z).biUnion (seedG root par z) ∪ killG root par z

/-- The relevant gates at `z` that are not on the edge `{z, c}`. -/
def relOff (root : Fin n) (par : Fin n → Fin n) (z c : Fin n) : Finset (OwnGate root par z) :=
  relG root par z \ (seedG root par z c ∪ falseG root par z c)

theorem mem_seedG {z c : Fin n} {g : OwnGate root par z} :
    g ∈ seedG root par z c ↔ g.1.2 = true ∧ Joins z c g.1.1 := by simp [seedG]

theorem mem_falseG {z c : Fin n} {g : OwnGate root par z} :
    g ∈ falseG root par z c ↔ g.1.2 = false ∧ Joins z c g.1.1 := by simp [falseG]

theorem mem_killG {z : Fin n} {g : OwnGate root par z} :
    g ∈ killG root par z ↔ g.1.2 = false ∧ AtZ z g.1.1 := by simp [killG]

theorem disjoint_seedG_killG {z c : Fin n} : Disjoint (seedG root par z c) (killG root par z) := by
  rw [disjoint_left]
  intro g h1 h2
  rw [mem_seedG] at h1
  rw [mem_killG] at h2
  rw [h1.1] at h2
  exact Bool.noConfusion h2.1

theorem seedG_subset_relG {z c : Fin n} (hc : c ∈ daryChildren root par z) :
    seedG root par z c ⊆ relG root par z :=
  fun _ hg => mem_union_left _ (mem_biUnion.2 ⟨c, hc, hg⟩)

theorem falseG_subset_killG {z c : Fin n} : falseG root par z c ⊆ killG root par z := by
  intro g hg
  rw [mem_falseG] at hg
  rw [mem_killG]
  exact ⟨hg.1, atZ_of_joins hg.2⟩

theorem killG_subset_relG {z : Fin n} : killG root par z ⊆ relG root par z := fun _ hg => mem_union_right _ hg

theorem IsDaryTree.ne_of_mem_daryChildren (T : IsDaryTree d H root par ht) {z c : Fin n} (hc : c ∈ daryChildren root par z) :
    c ≠ z := by
  obtain ⟨hr, hp⟩ := mem_daryChildren.1 hc
  intro h
  exact T.par_ne_self hr (hp.trans h.symm)

theorem IsDaryTree.eq_of_joins (T : IsDaryTree d H root par ht) {z c c' : Fin n} (hc : c ∈ daryChildren root par z)
    (hc' : c' ∈ daryChildren root par z) {e : Edge n} (h : Joins z c e) (h' : Joins z c' e) : c = c' := by
  have h1 := T.ne_of_mem_daryChildren hc
  have h2 := T.ne_of_mem_daryChildren hc'
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact a2.symm.trans b2
  · exact absurd (b1.symm.trans a1) h2
  · exact absurd (a1.symm.trans b1) h1
  · exact a1.symm.trans b1

theorem IsDaryTree.eq_of_mem_seedG (T : IsDaryTree d H root par ht) {z c c' : Fin n} (hc : c ∈ daryChildren root par z)
    (hc' : c' ∈ daryChildren root par z) {g : OwnGate root par z} (h : g ∈ seedG root par z c)
    (h' : g ∈ seedG root par z c') : c = c' :=
  T.eq_of_joins hc hc' (mem_seedG.1 h).2 (mem_seedG.1 h').2

theorem seedG_subset_relOff (T : IsDaryTree d H root par ht) {z c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z) (hne : c₂ ≠ c₁) :
    seedG root par z c₂ ⊆ relOff root par z c₁ := by
  intro g hg
  rw [relOff, mem_sdiff]
  refine ⟨seedG_subset_relG hc₂ hg, fun h => ?_⟩
  rcases mem_union.1 h with h | h
  · exact hne (T.eq_of_mem_seedG hc₂ hc₁ hg h)
  · exact disjoint_left.1 disjoint_seedG_killG hg (falseG_subset_killG h)

/-- A gate on an own edge of the child `c` is relevant only if it is on the edge `{z, c}`. -/
theorem IsDaryTree.joins_of_atZ (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {e : Edge n} (he : e ∈ ownEdges root par c) (hz : AtZ z e) :
    Joins z c e := by
  obtain ⟨x, hx, hxr, ho⟩ := mem_treeEdgesIn.1 he
  have hzc : z ∉ darySub par c := T.not_mem_darySub_child hc
  have hxz : x ≠ z := fun h => hzc (h ▸ hx)
  have hpx : par x = z := by
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with h3 | h3
    · exact absurd (h1.symm.trans h3) hxz
    · exact h2.symm.trans h3
    · exact h2.symm.trans h3
    · exact absurd (h1.symm.trans h3) hxz
  have hxc : x = c := by
    by_contra hxc
    exact hzc (hpx ▸ par_mem_darySub hx hxc)
  subst hxc
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2.trans hpx⟩
  · exact Or.inl ⟨h2.trans hpx, h1⟩

theorem atZ_of_mem_relG {z : Fin n} {g : OwnGate root par z} (hg : g ∈ relG root par z) : AtZ z g.1.1 := by
  rcases mem_union.1 hg with h | h
  · obtain ⟨c, _, h⟩ := mem_biUnion.1 h
    exact atZ_of_joins (mem_seedG.1 h).2
  · exact (mem_killG.1 h).2

/-- A gate on an own edge of the child `c` is not in `relOff z c`. -/
theorem IsDaryTree.not_mem_relOff (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {g : OwnGate root par z} (hg : g.1.1 ∈ ownEdges root par c) :
    g ∉ relOff root par z c := by
  intro h
  rw [relOff, mem_sdiff] at h
  have hj := T.joins_of_atZ hc hg (atZ_of_mem_relG h.1)
  apply h.2
  cases hb : g.1.2
  · exact mem_union_right _ (mem_falseG.2 ⟨hb, hj⟩)
  · exact mem_union_left _ (mem_seedG.2 ⟨hb, hj⟩)

/-- A failure at `z` outside `relOff z c` is a failure on the edge `{z, c}`. -/
theorem mem_falseG_of_kill {z c : Fin n} {g : OwnGate root par z} (hk : g ∈ killG root par z)
    (h : g ∉ relOff root par z c) : g ∈ falseG root par z c := by
  rw [relOff, mem_sdiff, not_and, not_not] at h
  rcases mem_union.1 (h (killG_subset_relG hk)) with h1 | h1
  · exact absurd hk (disjoint_left.1 disjoint_seedG_killG h1)
  · exact h1

/-! ## Masses -/

/-- The mass of the gates with coin `β₀` on own edges with property `Q`. -/
theorem sum_ownW_filter (q : ℕ) (z : Fin n) (β₀ : Bool) (Q : Edge n → Prop) [DecidablePred Q] :
    ∑ g ∈ univ.filter (fun g : OwnGate root par z => g.1.2 = β₀ ∧ Q g.1.1), ownW q root par z g =
      coinW q β₀ * #((ownEdges root par z).filter Q) / #(ownEdges root par z) := by
  rw [Finset.sum_filter]
  have h := sum_subtype_gate (ownEdges root par z)
    (fun g => if g.2 = β₀ ∧ Q g.1 then coinW q g.2 / #(ownEdges root par z) else 0)
  refine h.trans ?_
  have h2 : ∀ e ∈ ownEdges root par z, (∑ β : Bool, if β = β₀ ∧ Q e then coinW q β / #(ownEdges root par z)
      else 0) = if Q e then coinW q β₀ / #(ownEdges root par z) else 0 := by
    intro e _
    rw [Fintype.sum_bool]
    cases β₀ <;> by_cases hq : Q e <;> simp [hq]
  rw [sum_congr rfl h2, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem mass_le_one (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (z : Fin n)
    (s : Finset (OwnGate root par z)) : ∑ g ∈ s, ownW q root par z g ≤ 1 := by
  rw [← T.sum_ownW hn q z]
  exact sum_le_univ_sum_of_nonneg fun g => ownW_nonneg q root par z g

theorem mass_nonneg (q : ℕ) (z : Fin n) (s : Finset (OwnGate root par z)) :
    0 ≤ ∑ g ∈ s, ownW q root par z g :=
  sum_nonneg fun g _ => ownW_nonneg q root par z g

/-- The two orientations of the edge `{z, c}` are own edges of `z`. -/
theorem IsDaryTree.card_joins (T : IsDaryTree d H root par ht) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) : #((ownEdges root par z).filter (Joins z c)) = 2 := by
  have hzc : z ≠ c := (T.ne_of_mem_daryChildren hc).symm
  obtain ⟨hcr, hpc⟩ := mem_daryChildren.1 hc
  have hcz : c ∈ darySub par z := darySub_subset_of_child hc (mem_darySub_self c)
  let e₁ : Edge n := ⟨(z, c), hzc⟩
  let e₂ : Edge n := ⟨(c, z), hzc.symm⟩
  have hne : e₁ ≠ e₂ := fun h => hzc (congrArg (fun e : Edge n => e.1.1) h)
  have hset : (ownEdges root par z).filter (Joins z c) = {e₁, e₂} := by
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, h | h⟩
      · left; exact Subtype.ext (Prod.ext h.1 h.2)
      · right; exact Subtype.ext (Prod.ext h.1 h.2)
    · rintro (rfl | rfl)
      · exact ⟨mem_treeEdgesIn.2 ⟨c, hcz, hcr, Or.inr ⟨rfl, hpc.symm⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨mem_treeEdgesIn.2 ⟨c, hcz, hcr, Or.inl ⟨rfl, hpc.symm⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [hset, card_pair hne]

/-- At most `2 (d + 1)` own edges of `z` are at `z`. -/
theorem IsDaryTree.card_atZ_le (T : IsDaryTree d H root par ht) {z : Fin n} (hz : 1 ≤ ht z) :
    #((ownEdges root par z).filter (AtZ z)) ≤ 2 * (d + 1) := by
  set X := insert (par z) (daryChildren root par z) with hX
  have hXc : #X ≤ d + 1 := (card_insert_le _ _).trans (by rw [T.card_daryChildren hz])
  have hsub : ((ownEdges root par z).filter (AtZ z)).map (Function.Embedding.subtype _) ⊆
      X ×ˢ {z} ∪ ({z} : Finset (Fin n)) ×ˢ X := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_map.1 hp
    rw [mem_filter] at he
    obtain ⟨x, hx, hxr, ho⟩ := mem_treeEdgesIn.1 he.1
    have hpe : (e : Fin n × Fin n) = (e.1.1, e.1.2) := rfl
    simp only [Function.Embedding.coe_subtype, mem_union, mem_product, mem_singleton]
    rw [hpe]
    have hchild : par x = z → x ∈ X := fun h => mem_insert_of_mem (mem_daryChildren.2 ⟨hxr, h⟩)
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he.2 with h3 | h3
    · right
      refine ⟨h3, ?_⟩
      rw [h2, ← h1, h3]
      exact mem_insert_self _ _
    · left
      exact ⟨by rw [h1]; exact hchild (h2.symm.trans h3), h3⟩
    · right
      exact ⟨h3, by rw [h1]; exact hchild (h2.symm.trans h3)⟩
    · left
      refine ⟨?_, h3⟩
      rw [h2, ← h1, h3]
      exact mem_insert_self _ _
  have := card_le_card hsub
  rw [card_map] at this
  refine this.trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_singleton]
  omega

/-- The mass of the seeds of a child: `2 p / E_z`. -/
theorem IsDaryTree.mass_seedG (T : IsDaryTree d H root par ht) (q : ℕ) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    ∑ g ∈ seedG root par z c, ownW q root par z g = 2 * coefP q / #(ownEdges root par z) := by
  rw [seedG, sum_ownW_filter, T.card_joins hc]
  simp [coinW]
  ring

/-- The mass of the failures on the edge `{z, c}`: `2 (1 - p) / E_z`. -/
theorem IsDaryTree.mass_falseG (T : IsDaryTree d H root par ht) (q : ℕ) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    ∑ g ∈ falseG root par z c, ownW q root par z g = 2 * (1 - coefP q) / #(ownEdges root par z) := by
  rw [falseG, sum_ownW_filter, T.card_joins hc]
  simp [coinW]
  ring

/-- The mass of the failures at `z`: at most `(2 d + 2) (1 - p) / E_z`. -/
theorem IsDaryTree.mass_killG_le (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} (hz : 1 ≤ ht z) :
    ∑ g ∈ killG root par z, ownW q root par z g ≤ (2 * d + 2) * (1 - coefP q) / #(ownEdges root par z) := by
  rw [killG, sum_ownW_filter]
  have h := T.card_atZ_le hz
  have h1 : (#((ownEdges root par z).filter (AtZ z)) : ℝ) ≤ 2 * d + 2 := by
    have : ((2 * (d + 1) : ℕ) : ℝ) = 2 * d + 2 := by push_cast; ring
    rw [← this]
    exact_mod_cast h
  have hp : 0 ≤ 1 - coefP q := Coins.one_sub_coefP_nonneg q
  simp only [coinW, Bool.false_eq_true, ite_false]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hp

/-- The mass of the relevant gates: `2 d p / E_z + m(killG)`. -/
theorem IsDaryTree.mass_relG (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} (hz : 1 ≤ ht z) :
    ∑ g ∈ relG root par z, ownW q root par z g =
      2 * d * coefP q / #(ownEdges root par z) + ∑ g ∈ killG root par z, ownW q root par z g := by
  rw [relG, sum_union]
  · rw [sum_biUnion]
    · rw [sum_congr rfl fun c hc => T.mass_seedG q hc, sum_const, T.card_daryChildren hz, nsmul_eq_mul]
      ring
    · intro c hc c' hc' hne
      rw [Function.onFun, disjoint_left]
      exact fun g h h' => hne (T.eq_of_mem_seedG hc hc' h h')
  · rw [disjoint_left]
    intro g h hk
    obtain ⟨c, _, h⟩ := mem_biUnion.1 h
    exact disjoint_left.1 disjoint_seedG_killG h hk

/-- The mass of the relevant gates off the edge `{z, c}`: `m(relG) - 2 / E_z`. -/
theorem IsDaryTree.mass_relOff (T : IsDaryTree d H root par ht) (q : ℕ) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    ∑ g ∈ relOff root par z c, ownW q root par z g =
      ∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z) := by
  have hsub : seedG root par z c ∪ falseG root par z c ⊆ relG root par z :=
    union_subset (seedG_subset_relG hc) (falseG_subset_killG.trans killG_subset_relG)
  have h := sum_sdiff hsub (f := ownW q root par z)
  rw [sum_union (disjoint_left.2 fun g h1 h2 =>
    disjoint_left.1 disjoint_seedG_killG h1 (falseG_subset_killG h2)), T.mass_seedG q hc,
    T.mass_falseG q hc] at h
  rw [relOff, ← h]
  ring

/-! ## The chain of `z` -/

/-- The chain of `z` from `{z}` after the first `t` gates of `ω`. -/
def chainAt {z : Fin n} {L : ℕ} (ω : Fin L → OwnGate root par z) (t : ℕ) : Finset (Fin n) :=
  runIn (darySub par z) ((List.ofFn fun s => (ω s).1).take t) {z}

theorem localRun_eq_chainAt {z : Fin n} {L : ℕ} (ω : Fin L → OwnGate root par z) (t : ℕ) (ht : t ≤ L) :
    localRun root par z (wordTake ω t ht) {z} = chainAt ω t := by
  unfold localRun chainAt
  rw [ofFn_wordTake ω Subtype.val t ht]

theorem chainAt_wordInit {z : Fin n} {L m : ℕ} (ω : Fin (L + m) → OwnGate root par z) {t : ℕ} (ht : t ≤ L) :
    chainAt (Rqc.wordInit ω) t = chainAt ω t := by
  unfold chainAt
  congr 1
  have h : List.ofFn (fun s => (Rqc.wordInit ω s).1) = (List.ofFn fun s => (ω s).1).take L := by
    have := ofFn_wordTake ω Subtype.val L (Nat.le_add_right L m)
    exact this
  rw [h, List.take_take, min_eq_left ht]

theorem chainAt_succ {z : Fin n} {L : ℕ} (ω : Fin L → OwnGate root par z) (s : Fin L) :
    chainAt ω (s + 1) = stepIn (darySub par z) (chainAt ω s) (ω s).1.1 (ω s).1.2 := by
  unfold chainAt
  rw [take_succ_ofFn _ s.2, runIn_append]
  rfl

theorem mem_stepIn_self {S D : Finset (Fin n)} {z : Fin n} (hzS : z ∈ S) (hzD : z ∈ D) {e : Edge n}
    {β : Bool} (h : ¬ (β = false ∧ AtZ z e)) : z ∈ stepIn S D e β := by
  rw [stepIn, mem_inter]
  refine ⟨?_, hzS⟩
  by_cases hc : IsConflict D e
  · cases β
    · rw [Coins.step_false hc]
      have h' : ¬ AtZ z e := fun ha => h ⟨rfl, ha⟩
      unfold AtZ at h'
      rw [not_or] at h'
      exact mem_erase.2 ⟨fun h => h'.2 h.symm, mem_erase.2 ⟨fun h => h'.1 h.symm, hzD⟩⟩
    · rw [Coins.step_true hc]
      exact mem_insert_of_mem (mem_insert_of_mem hzD)
  · rw [Coins.step_of_not_conflict hc]
    exact hzD

theorem mem_stepIn_child {S D : Finset (Fin n)} {z c : Fin n} (hcS : c ∈ S) (hzD : z ∈ D) {e : Edge n}
    (hj : Joins z c e) : c ∈ stepIn S D e true := by
  rw [stepIn, mem_inter]
  refine ⟨?_, hcS⟩
  by_cases hc : IsConflict D e
  · rw [Coins.step_true hc]
    rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [← h2]; exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [← h1]; exact mem_insert_self _ _
  · rw [Coins.step_of_not_conflict hc]
    unfold IsConflict at hc
    by_contra hcD
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hc (Or.inl ⟨by rw [h1]; exact hzD, by rw [h2]; exact hcD⟩)
    · exact hc (Or.inr ⟨by rw [h1]; exact hcD, by rw [h2]; exact hzD⟩)

/-- While no failure at `z` has occurred, `z` is active. -/
theorem mem_chainAt_self {z : Fin n} {L : ℕ} (ω : Fin L → OwnGate root par z) :
    ∀ t ≤ L, (∀ s : Fin L, (s : ℕ) < t → ω s ∉ killG root par z) → z ∈ chainAt ω t
  | 0, _, _ => by simp [chainAt]
  | t + 1, ht, h => by
    have hz := mem_chainAt_self ω t (by omega) fun s hs => h s (by omega)
    have := chainAt_succ ω ⟨t, by omega⟩
    simp only at this
    rw [this]
    refine mem_stepIn_self (mem_darySub_self z) hz fun hk => h ⟨t, by omega⟩ (by simp) ?_
    rw [mem_killG]
    exact hk

/-- A seed of the child `c` while `z` is active makes `c` active. -/
theorem mem_chainAt_child {z c : Fin n} (hc : c ∈ daryChildren root par z) {L : ℕ}
    (ω : Fin L → OwnGate root par z) (s : Fin L) (h : ∀ s' : Fin L, (s' : ℕ) < s → ω s' ∉ killG root par z)
    (hs : ω s ∈ seedG root par z c) : c ∈ chainAt ω (s + 1) := by
  rw [chainAt_succ]
  have hz := mem_chainAt_self ω s s.2.le h
  rw [mem_seedG] at hs
  rw [hs.1]
  exact mem_stepIn_child (darySub_subset_of_child hc (mem_darySub_self c)) hz hs.2

end StrongDesign
