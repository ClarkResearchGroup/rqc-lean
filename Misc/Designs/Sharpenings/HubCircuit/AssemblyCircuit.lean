import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Misc.Designs.Sharpenings.HubCircuit.Defs

/-!
# A strong 2-design with few gates: the circuit as a schedule

Proof plan: `Misc/Designs/Sharpenings/HubCircuit/BLUEPRINT.md`, Section 6 (AS1–AS5 and AS10).

The hub circuit is a list of pairs of sites `(cell, slot)`. Bijections carry the scramblers on `2^d₁` and `2^d₂` sites to a
cell and to the hub, and the sites to `Fin (2^D)`.

## Main results

* `siteSweep_midPart`, `siteSweep_midPart_reverse`: the layers in the middle form a sweep, in both orders.
* `length_cubeSched_le`: the number of gates of the scrambler.
* `exists_schedule`: from the statements for the pieces, a schedule on `2^D` sites that is a strong 2-design, with a bound
  on the number of gates.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Assembly

/-! ## The layers in the middle -/

section Layers

variable {T m N a : ℕ}

theorem mem_siteLayer {j : Fin T} {e : Site T m N a × Site T m N a} :
    e ∈ (siteLayer j : List (Site T m N a × Site T m N a)) ↔ e.1.1.1 j = false ∧ e.2 = siteUp j e.1 := by
  unfold siteLayer
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(Finset.mem_filter.1 (Finset.mem_toList.1 hv)).2, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩), Prod.ext rfl h2.symm⟩

theorem mem_midPart {ds : List (Fin T)} {e : Site T m N a × Site T m N a} :
    e ∈ (midPart ds : List (Site T m N a × Site T m N a)) ↔
      ∃ j, j ∈ ds ∧ e ∈ (siteLayer j : List (Site T m N a × Site T m N a)) := by
  unfold midPart
  exact List.mem_flatMap

theorem isLayer_siteLayer (j : Fin T) :
    IsLayer (fun v : Site T m N a => v.1.1 j = false) (siteUp j) (siteLayer j) := by
  refine ⟨?_, fun _ => mem_siteLayer⟩
  unfold siteLayer
  refine List.Nodup.map ?_ (Finset.nodup_toList _)
  intro v w h
  have h1 := congrArg Prod.fst h
  exact h1

/-- A layer in the reverse order is a layer. -/
theorem isLayer_reverse {V : Type} {low : V → Prop} {up : V → V} {L : List (V × V)} (h : IsLayer low up L) :
    IsLayer low up L.reverse :=
  ⟨List.nodup_reverse.2 h.1, fun e => List.mem_reverse.trans (h.2 e)⟩

theorem midPart_cons (j : Fin T) (ds : List (Fin T)) :
    (midPart (j :: ds) : List (Site T m N a × Site T m N a)) = siteLayer j ++ midPart ds := List.flatMap_cons

theorem siteSweep_midPart (ds : List (Fin T)) : SiteSweep ds (midPart ds : List (Site T m N a × Site T m N a)) := by
  induction ds with
  | nil =>
    change (midPart [] : List (Site T m N a × Site T m N a)) = []
    rfl
  | cons j ds ih => exact ⟨siteLayer j, midPart ds, isLayer_siteLayer j, ih, midPart_cons j ds⟩

theorem siteSweep_midPart_reverse (ds : List (Fin T)) :
    SiteSweep ds.reverse (midPart ds : List (Site T m N a × Site T m N a)).reverse := by
  induction ds with
  | nil =>
    change (midPart [] : List (Site T m N a × Site T m N a)).reverse = []
    rfl
  | cons j ds ih =>
    have h1 : SiteSweep [j] (siteLayer j : List (Site T m N a × Site T m N a)).reverse :=
      ⟨(siteLayer j).reverse, [], isLayer_reverse (isLayer_siteLayer j), rfl, (List.append_nil _).symm⟩
    rw [midPart_cons, List.reverse_append, List.reverse_cons]
    exact (isSweepOf_append (low := fun (i : Fin T) (v : Site T m N a) => v.1.1 i = false) (up := siteUp)
      ds.reverse [j] _).2 ⟨_, _, ih, h1, rfl⟩

/-! ## The gates act on different sites -/

theorem siteLayer_ne {j : Fin T} {e : Site T m N a × Site T m N a}
    (he : e ∈ (siteLayer j : List (Site T m N a × Site T m N a))) : e.1 ≠ e.2 ∧ e.1.2 = e.2.2 := by
  obtain ⟨h1, h2⟩ := mem_siteLayer.1 he
  have h4 : e.2.2 = (siteUp j e.1).2 := congrArg (fun v : Site T m N a => v.2) h2
  refine ⟨fun h => ?_, h4.symm⟩
  have h3 : (siteUp j e.1).1.1 j = true := by
    change Function.update e.1.1.1 j true j = true
    exact Function.update_self _ _ _
  rw [← h2, ← h, h1] at h3
  exact absurd h3 (by decide)

theorem midPart_ne {ds : List (Fin T)} {e : Site T m N a × Site T m N a}
    (he : e ∈ (midPart ds : List (Site T m N a × Site T m N a))) : e.1 ≠ e.2 ∧ e.1.2 = e.2.2 := by
  obtain ⟨j, _, h⟩ := mem_midPart.1 he
  exact siteLayer_ne h

theorem map_ne {V W : Type} {ι : W → V} (hι : Function.Injective ι) {S : List (W × W)} (hS : ∀ e ∈ S, e.1 ≠ e.2) :
    ∀ e ∈ S.map (Prod.map ι ι), e.1 ≠ e.2 := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  intro h
  exact hS x hx (hι h)

theorem cellPart_ne {s : List (Slot N a × Slot N a)} (hs : ∀ e ∈ s, e.1 ≠ e.2) :
    ∀ e ∈ (cellPart s : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 := by
  intro e he
  unfold cellPart at he
  obtain ⟨c, _, h⟩ := List.mem_flatMap.1 he
  have hinj : Function.Injective (Prod.mk c : Slot N a → Site T m N a) := by
    intro u u' h'
    have h1 := congrArg Prod.snd h'
    exact h1
  exact map_ne hinj hs e h

theorem hubPart_ne {r : List (Hub T m a × Hub T m a)} (hr : ∀ e ∈ r, e.1 ≠ e.2) :
    ∀ e ∈ (hubPart r : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 := by
  intro e he
  unfold hubPart at he
  exact map_ne hubSite_injective hr e he

theorem scramble_ne {s : List (Slot N a × Slot N a)} {r : List (Hub T m a × Hub T m a)} (hs : ∀ e ∈ s, e.1 ≠ e.2)
    (hr : ∀ e ∈ r, e.1 ≠ e.2) : ∀ e ∈ scramble s r, e.1 ≠ e.2 := by
  intro e he
  unfold scramble at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact cellPart_ne hs e he
      · exact hubPart_ne hr e he
    · exact cellPart_ne hs e he
  · exact hubPart_ne hr e he

theorem hubCircuit_ne {s : List (Slot N a × Slot N a)} {r : List (Hub T m a × Hub T m a)} (ds : List (Fin T))
    (hs : ∀ e ∈ s, e.1 ≠ e.2) (hr : ∀ e ∈ r, e.1 ≠ e.2) : ∀ e ∈ hubCircuit s r ds, e.1 ≠ e.2 := by
  intro e he
  unfold hubCircuit at he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_append.1 he with he | he
    · exact scramble_ne hs hr e he
    · exact (midPart_ne he).1
  · exact scramble_ne hs hr e (List.mem_reverse.1 he)

/-! ## Every site is touched -/

/-- The layer in direction `j` touches every site. -/
theorem exists_mem_siteLayer (j : Fin T) (v : Site T m N a) :
    ∃ e, e ∈ (siteLayer j : List (Site T m N a × Site T m N a)) ∧ (e.1 = v ∨ e.2 = v) := by
  by_cases h : v.1.1 j = false
  · exact ⟨(v, siteUp j v), mem_siteLayer.2 ⟨h, rfl⟩, Or.inl rfl⟩
  · have h1 : v.1.1 j = true := by simpa using h
    obtain ⟨w, hw⟩ : ∃ w : Site T m N a, w = ((Function.update v.1.1 j false, v.1.2), v.2) := ⟨_, rfl⟩
    have h2 : siteUp j w = v := by
      rw [hw]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      funext k
      change Function.update (Function.update v.1.1 j false) j true k = v.1.1 k
      by_cases hk : k = j
      · rw [hk, Function.update_self, h1]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    have h3 : w.1.1 j = false := by
      rw [hw]
      change Function.update v.1.1 j false j = false
      exact Function.update_self _ _ _
    exact ⟨(w, siteUp j w), mem_siteLayer.2 ⟨h3, rfl⟩, Or.inr h2⟩

theorem exists_mem_hubCircuit (hT : 1 ≤ T) (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a))
    (v : Site T m N a) : ∃ e, e ∈ hubCircuit s r (List.finRange T) ∧ (e.1 = v ∨ e.2 = v) := by
  obtain ⟨e, he, h⟩ := exists_mem_siteLayer (⟨0, hT⟩ : Fin T) v
  have h1 : e ∈ (midPart (List.finRange T) : List (Site T m N a × Site T m N a)) :=
    mem_midPart.2 ⟨⟨0, hT⟩, List.mem_finRange _, he⟩
  refine ⟨e, ?_, h⟩
  unfold hubCircuit
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr h1)))

end Layers

/-! ## Lists of gates and lists of pairs -/

section Pairs

variable {n : ℕ}

theorem pairs_ne (S : List (Edge n)) : ∀ e ∈ pairs S, e.1 ≠ e.2 := by
  intro e he
  unfold pairs at he
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
  exact x.2

theorem length_pairs (S : List (Edge n)) : (pairs S).length = S.length := List.length_map _

theorem pairs_reverse (S : List (Edge n)) : pairs S.reverse = (pairs S).reverse := List.map_reverse

theorem exists_pairs (L : List (Fin n × Fin n)) (hL : ∀ e ∈ L, e.1 ≠ e.2) : ∃ S : List (Edge n), pairs S = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons e L ih =>
    obtain ⟨S, hS⟩ := ih fun e' he' => hL e' (List.mem_cons_of_mem _ he')
    refine ⟨⟨e, hL e List.mem_cons_self⟩ :: S, ?_⟩
    change e :: pairs S = e :: L
    rw [hS]

end Pairs

/-! ## The number of gates of the scrambler -/

theorem length_flatten_le {α : Type*} (L : List (List α)) (k : ℕ) (h : ∀ l ∈ L, l.length ≤ k) :
    L.flatten.length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have h1 := h l List.mem_cons_self
    have h2 := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_comm _ _)

theorem length_filterMap_le_length {α β : Type*} (f : α → Option β) (L : List α) :
    (L.filterMap f).length ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons x L ih =>
    rw [List.filterMap_cons, List.length_cons]
    cases f x with
    | none => exact ih.trans (Nat.le_succ _)
    | some y => exact Nat.succ_le_succ ih

theorem length_hcLayer_le (d i : ℕ) : (hcLayer d i).length ≤ 2 ^ d := by
  unfold hcLayer
  refine (length_filterMap_le_length _ _).trans (le_of_eq ?_)
  rw [List.length_finRange]

theorem length_hcBlock_le (d : ℕ) (σ : Equiv.Perm (Fin d)) : (hcBlock d σ).length ≤ d * 2 ^ d := by
  unfold hcBlock
  refine (length_flatten_le _ (2 ^ d) fun l hl => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    exact length_hcLayer_le d _
  · exact Nat.mul_le_mul_right _ (le_of_eq List.length_ofFn)

theorem length_cubeSched_le (d R : ℕ) : (cubeSched d R).length ≤ R * (d * 2 ^ d) := by
  unfold cubeSched
  refine (length_flatten_le _ (d * 2 ^ d) fun l hl => ?_).trans ?_
  · rw [List.eq_of_mem_replicate hl]
    exact length_hcBlock_le d 1
  · exact Nat.mul_le_mul_right _ (le_of_eq List.length_replicate)

/-! ## The schedule -/

theorem midMixes_mono {T m N a : ℕ} {C : PairChain} {M : List (Site T m N a × Site T m N a)} {z z' δ δ' : ℝ}
    (h : MidMixes C M z δ) (hz : z' ≤ z) (hδ : δ ≤ δ') : MidMixes C M z' δ' := by
  intro lam h1 h2 h3 H hH
  obtain ⟨G, hG, hb⟩ := h lam h1 h2 (fun c => (h3 c).trans hz) H hH
  exact ⟨G, hG, hb.trans hδ⟩

/-- **The circuit on `2^D` sites.** The cells have `2^d₁` sites, the hub `2^d₂`, and there are `T` layers in the middle. If the
scramblers mix up to `z₁` and `z₂` and the middle up to `δ`, for both chains, then there is a schedule that is a strong
2-design, with at most the stated number of gates. -/
theorem exists_schedule {q : ℕ} (hq : 2 ≤ q) [NeZero q] (redA : ActiveReduction q hq) (redL : LabelReduction q hq)
    (hubA : ActiveHub q hq) (hubL : LabelHub q hq) {T m N a d₁ d₂ D R₁ R₂ : ℕ} (hT : 1 ≤ T) (ha : 1 ≤ a)
    (hcell : N + a = 2 ^ d₁) (hhub : 2 ^ (T + m) * a = 2 ^ d₂) (hD : T + m + d₁ = D) {z₁ z₂ z₃ δ ε : ℝ}
    (scrA₁ : MixesActive (activeChain q hq) (pairs (cubeSched d₁ R₁)) z₁)
    (scrA₂ : MixesActive (activeChain q hq) (pairs (cubeSched d₂ R₂)) z₂)
    (scrA₃ : MixesActive (activeChain q hq) (pairs (cubeSched d₂ R₂).reverse) z₂)
    (scrL₁ : MixesParity (labelChain q hq) (pairs (cubeSched d₁ R₁)) z₁)
    (scrL₂ : MixesParity (labelChain q hq) (pairs (cubeSched d₂ R₂)) z₂)
    (scrL₃ : MixesParity (labelChain q hq) (pairs (cubeSched d₂ R₂).reverse) z₂)
    (hz : 2 * (z₁ + 4 * (1 / 2) ^ a) ≤ z₃)
    (midA : ∀ (ds : List (Fin T)) (M : List (Site T m N a × Site T m N a)), ds.Perm (List.finRange T) →
      SiteSweep ds M → MidMixes (activeChain q hq) M z₃ δ)
    (midL : ∀ (ds : List (Fin T)) (M : List (Site T m N a × Site T m N a)), ds.Perm (List.finRange T) →
      SiteSweep ds M → MidMixes (labelChain q hq) M z₃ δ)
    (hE : hubErr T m a z₁ z₂ δ ≤ ε) :
    ∃ S : List (Edge (2 ^ D)),
      2 * S.length ≤ 8 * (2 ^ (T + m) * (R₁ * (d₁ * 2 ^ d₁))) + 8 * (R₂ * (d₂ * 2 ^ d₂)) + T * 2 ^ D ∧
      ApproxDesign.IsStrongDesign (ApproxDesign.circuitLaw q S.get) 2 ε := by
  -- the bijections
  have c1 : Fintype.card (Fin (2 ^ d₁)) = Fintype.card (Slot N a) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcell]
  have c2 : Fintype.card (Fin (2 ^ d₂)) = Fintype.card (Hub T m a) := by
    rw [Fintype.card_prod, card_cell, Fintype.card_fin, Fintype.card_fin, hhub]
  have c3 : Fintype.card (Site T m N a) = Fintype.card (Fin (2 ^ D)) := by
    rw [Fintype.card_prod, card_cell, ← c1, Fintype.card_fin, Fintype.card_fin, ← pow_add, hD]
  obtain ⟨σ⟩ : Nonempty (Fin (2 ^ d₁) ≃ Slot N a) := ⟨Fintype.equivOfCardEq c1⟩
  obtain ⟨τ⟩ : Nonempty (Fin (2 ^ d₂) ≃ Hub T m a) := ⟨Fintype.equivOfCardEq c2⟩
  obtain ⟨e⟩ : Nonempty (Site T m N a ≃ Fin (2 ^ D)) := ⟨Fintype.equivOfCardEq c3⟩
  -- the scrambler of a cell
  obtain ⟨s, hs⟩ : ∃ s : List (Slot N a × Slot N a), s = (pairs (cubeSched d₁ R₁)).map (Prod.map σ σ) := ⟨_, rfl⟩
  have s_ne : ∀ e ∈ s, e.1 ≠ e.2 := by
    rw [hs]
    exact map_ne σ.injective (pairs_ne _)
  have s_len : s.length ≤ R₁ * (d₁ * 2 ^ d₁) := by
    rw [hs, List.length_map, length_pairs]
    exact length_cubeSched_le d₁ R₁
  have sA : MixesActive (activeChain q hq) s z₁ := by
    rw [hs]
    exact scrA₁.map_equiv σ
  have sL : MixesParity (labelChain q hq) s z₁ := by
    rw [hs]
    exact scrL₁.map_equiv σ
  -- the scrambler of the hub
  obtain ⟨r, hr⟩ : ∃ r : List (Hub T m a × Hub T m a), r = (pairs (cubeSched d₂ R₂)).map (Prod.map τ τ) := ⟨_, rfl⟩
  have hr' : r.reverse = (pairs (cubeSched d₂ R₂).reverse).map (Prod.map τ τ) := by
    rw [hr, pairs_reverse]
    exact List.map_reverse.symm
  have r_ne : ∀ e ∈ r, e.1 ≠ e.2 := by
    rw [hr]
    exact map_ne τ.injective (pairs_ne _)
  have r_ne' : ∀ e ∈ r.reverse, e.1 ≠ e.2 := fun e he => r_ne e (List.mem_reverse.1 he)
  have r_len : r.length ≤ R₂ * (d₂ * 2 ^ d₂) := by
    rw [hr, List.length_map, length_pairs]
    exact length_cubeSched_le d₂ R₂
  have rA : MixesActive (activeChain q hq) r z₂ := by
    rw [hr]
    exact scrA₂.map_equiv τ
  have rA' : MixesActive (activeChain q hq) r.reverse z₂ := by
    rw [hr']
    exact scrA₃.map_equiv τ
  have rL : MixesParity (labelChain q hq) r z₂ := by
    rw [hr]
    exact scrL₂.map_equiv τ
  have rL' : MixesParity (labelChain q hq) r.reverse z₂ := by
    rw [hr']
    exact scrL₃.map_equiv τ
  -- the middle
  have m_ne : ∀ e ∈ (midPart (List.finRange T) : List (Site T m N a × Site T m N a)), e.1 ≠ e.2 ∧ e.1.2 = e.2.2 :=
    fun _ he => midPart_ne he
  have m_ne' : ∀ e ∈ (midPart (List.finRange T) : List (Site T m N a × Site T m N a)).reverse,
      e.1 ≠ e.2 ∧ e.1.2 = e.2.2 := fun _ he => midPart_ne (List.mem_reverse.1 he)
  have p1 : (List.finRange T).Perm (List.finRange T) := List.Perm.refl _
  have p2 : (List.finRange T).reverse.Perm (List.finRange T) := List.reverse_perm _
  -- both chains mix, in both orders
  have A₁ : MixesActive (activeChain q hq) (hubCircuit s r (List.finRange T)) (hubErr T m a z₁ z₂ δ) := by
    rw [hubCircuit_eq]
    exact hubA T m N a s r r.reverse _ _ z₁ z₂ z₃ δ ha s_ne r_ne r_ne' m_ne sA rA rA' hz
      (midA _ _ p1 (siteSweep_midPart _))
  have A₂ : MixesActive (activeChain q hq) (hubCircuit s r (List.finRange T)).reverse (hubErr T m a z₁ z₂ δ) := by
    rw [hubCircuit_reverse]
    exact hubA T m N a s r r.reverse _ _ z₁ z₂ z₃ δ ha s_ne r_ne r_ne' m_ne' sA rA rA' hz
      (midA _ _ p2 (siteSweep_midPart_reverse _))
  have L₁ : MixesParity (labelChain q hq) (hubCircuit s r (List.finRange T)) (hubErr T m a z₁ z₂ δ) := by
    rw [hubCircuit_eq]
    exact hubL T m N a s r r.reverse _ _ z₁ z₂ z₃ δ ha s_ne r_ne r_ne' m_ne sL rL rL' hz
      (midL _ _ p1 (siteSweep_midPart _))
  have L₂ : MixesParity (labelChain q hq) (hubCircuit s r (List.finRange T)).reverse (hubErr T m a z₁ z₂ δ) := by
    rw [hubCircuit_reverse]
    exact hubL T m N a s r r.reverse _ _ z₁ z₂ z₃ δ ha s_ne r_ne r_ne' m_ne' sL rL rL' hz
      (midL _ _ p2 (siteSweep_midPart_reverse _))
  -- the schedule
  obtain ⟨S, hS⟩ := exists_pairs ((hubCircuit s r (List.finRange T)).map (Prod.map e e))
    (map_ne e.injective (hubCircuit_ne _ s_ne r_ne))
  have hS' : pairs S.reverse = (hubCircuit s r (List.finRange T)).reverse.map (Prod.map e e) := by
    rw [pairs_reverse, hS]
    exact List.map_reverse.symm
  have B₁ : MixesActive (activeChain q hq) (pairs S) (hubErr T m a z₁ z₂ δ) := by
    rw [hS]
    exact A₁.map_equiv e
  have B₂ : MixesActive (activeChain q hq) (pairs S.reverse) (hubErr T m a z₁ z₂ δ) := by
    rw [hS']
    exact A₂.map_equiv e
  have B₃ : MixesParity (labelChain q hq) (pairs S) (hubErr T m a z₁ z₂ δ) := by
    rw [hS]
    exact L₁.map_equiv e
  have B₄ : MixesParity (labelChain q hq) (pairs S.reverse) (hubErr T m a z₁ z₂ δ) := by
    rw [hS']
    exact L₂.map_equiv e
  have touched : EveryTouched S.get := by
    intro k
    obtain ⟨g, hg, h⟩ := exists_mem_hubCircuit hT s r (e.symm k)
    have h1 : Prod.map e e g ∈ pairs S := by
      rw [hS]
      exact List.mem_map.2 ⟨g, hg, rfl⟩
    unfold pairs at h1
    obtain ⟨x, hx, hxg⟩ := List.mem_map.1 h1
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
    refine ⟨i, ?_⟩
    rw [hi]
    rcases h with h | h
    · left
      have h2 : x.1.1 = e g.1 := by
        have h3 := congrArg Prod.fst hxg
        exact h3
      rw [h2, h, Equiv.apply_symm_apply]
    · right
      have h2 : x.1.2 = e g.2 := by
        have h3 := congrArg Prod.snd hxg
        exact h3
      rw [h2, h, Equiv.apply_symm_apply]
  have hn : 2 ≤ 2 ^ D := by
    have h1 : 1 ≤ D := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ D := Nat.pow_le_pow_right two_pos h1
  refine ⟨S, ?_, (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S.get 2 ε).2
    (StrongKDesign.sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_)⟩
  · have h1 : S.length = (hubCircuit s r (List.finRange T)).length := by
      rw [← length_pairs S, hS, List.length_map]
    rw [h1, length_hubCircuit, c3, Fintype.card_fin, List.length_finRange]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ s_len))
      (Nat.mul_le_mul_left 8 r_len)) _
  · by_cases h : Q₁.forward = Q₂.forward
    · exact (redL (2 ^ D) S _ hn touched B₃ B₄ Q₁ Q₂ h α x).trans hE
    · exact (redA (2 ^ D) S _ hn touched B₁ B₂ Q₁ Q₂ h α x).trans hE

end Assembly

end HubCircuit

end StrongDesign

end
