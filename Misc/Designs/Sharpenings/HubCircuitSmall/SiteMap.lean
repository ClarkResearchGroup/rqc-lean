import Misc.Designs.Sharpenings.HubCircuit.LabelMiddle
import Misc.Designs.Sharpenings.HubCircuitSmall.Statement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall

/-!
# The hub circuit: sites as a cell and a slot

The proof uses the analysis in `Misc/Designs/Sharpenings/HubCircuit`, where a site is a pair of a cell `(t, p)`, `t ∈ {0,1}^T`,
`p < 2^m`, and a slot in `Fin N ⊕ Fin a`. With `T + m + 3 h = D`, `a = 2^(2h)` and `N = 2^(3h) - 2^(2h)`, the site `x < 2^D` has
the first `T` bits of `x` as `t`, the next `m` bits as `p`, and the last `3 h` bits as the slot; the slots `< a` are those of
the hub.

## Main definitions

* `slotVal`: the number of a slot. `IsSiteMap e`: the bijection `e` is the one just described.
* `img e L`: the gates `L` as pairs of (cell, slot).

## Main results

* `exists_isSiteMap`: the bijection exists.
* `siteSweep_img`, `siteSweep_img_reverse`: the middle is a sweep of the `T` directions, in both orders.
* `img_middle_slot`: the gates in the middle join sites with the same slot.
* `img_onHub`: gates on the hub are a `hubPart`.
* `img_cellLayer`: a layer in one of the last `3 h` directions acts inside the cells, in the same way in every cell.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open HubCircuit (Cube Cell Slot Site Hub SiteSweep hubPart blockOf pairs)

variable {T m h D N a : ℕ}

/-- The number of a slot; the slots of the hub come first. -/
def slotVal : Slot N a → ℕ
  | Sum.inl i => a + i
  | Sum.inr i => i

/-- `e x` has the first `T` bits of `x`, then the next `m`, then the rest. -/
structure IsSiteMap (e : Fin (2 ^ D) ≃ Site T m N a) : Prop where
  bit : ∀ (x : Fin (2 ^ D)) (j : Fin T), (e x).1.1 j = x.val.testBit j
  mid : ∀ x : Fin (2 ^ D), ((e x).1.2 : ℕ) = x.val / 2 ^ T % 2 ^ m
  slot : ∀ x : Fin (2 ^ D), slotVal (e x).2 = x.val / 2 ^ (T + m)

/-- The gates `L` as pairs of (cell, slot). -/
def img (e : Fin (2 ^ D) ≃ Site T m N a) (L : List (Edge (2 ^ D))) : List (Site T m N a × Site T m N a) :=
  (pairs L).map (Prod.map e e)

theorem img_append (e : Fin (2 ^ D) ≃ Site T m N a) (L L' : List (Edge (2 ^ D))) :
    img e (L ++ L') = img e L ++ img e L' := by
  unfold img HubCircuit.pairs
  rw [List.map_append, List.map_append]

theorem img_reverse (e : Fin (2 ^ D) ≃ Site T m N a) (L : List (Edge (2 ^ D))) :
    img e L.reverse = (img e L).reverse := by
  unfold img HubCircuit.pairs
  rw [List.map_reverse, List.map_reverse]

/-- The images determine the gates. -/
theorem img_symm (e : Fin (2 ^ D) ≃ Site T m N a) (L : List (Edge (2 ^ D))) :
    (img e L).map (Prod.map e.symm e.symm) = pairs L := by
  unfold img
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (pairs L)]
  exact List.map_congr_left fun g _ => Prod.ext (e.symm_apply_apply g.1) (e.symm_apply_apply g.2)

/-! ## Bits -/

theorem SiteMap.testBit_mid (z : ℕ) {j : ℕ} (hj : j < m) : (z / 2 ^ T % 2 ^ m).testBit j = z.testBit (j + T) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj]

/-- A site is given by its first `T` bits, the next `m` bits and the rest. -/
theorem SiteMap.eq_of_parts {x y : Fin (2 ^ D)} (h1 : ∀ j, j < T → x.val.testBit j = y.val.testBit j)
    (h2 : x.val / 2 ^ T % 2 ^ m = y.val / 2 ^ T % 2 ^ m) (h3 : x.val / 2 ^ (T + m) = y.val / 2 ^ (T + m)) : x = y := by
  refine Hypercube.fin_ext_bits fun j => ?_
  by_cases hj : j < T
  · exact h1 j hj
  by_cases hj' : j < T + m
  · have e0 : j - T + T = j := by omega
    have e1 : ∀ z : ℕ, (z / 2 ^ T % 2 ^ m).testBit (j - T) = z.testBit j := by
      intro z
      rw [SiteMap.testBit_mid z (show j - T < m by omega), e0]
    rw [← e1 x.val, ← e1 y.val, h2]
  · have e0 : j - (T + m) + (T + m) = j := by omega
    have e1 : ∀ z : ℕ, (z / 2 ^ (T + m)).testBit (j - (T + m)) = z.testBit j := by
      intro z
      rw [Nat.testBit_div_two_pow, e0]
    rw [← e1 x.val, ← e1 y.val, h3]

/-- Flipping a bit below `t` does not change `x / 2^t`. -/
theorem SiteMap.div_flp {i t : ℕ} (hi : i < D) (hit : i < t) (x : Fin (2 ^ D)) :
    (Hypercube.flp D i x).val / 2 ^ t = x.val / 2 ^ t := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  have hj : ¬ (j + t = i) := by omega
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Hypercube.testBit_flp hi, ite_eq_right hj]

/-- Flipping a bit from `T + m` on does not change the bits `T, …, T + m - 1`. -/
theorem SiteMap.mid_flp {i : ℕ} (hi : i < D) (hit : T + m ≤ i) (x : Fin (2 ^ D)) :
    (Hypercube.flp D i x).val / 2 ^ T % 2 ^ m = x.val / 2 ^ T % 2 ^ m := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < m
  · have hj' : ¬ (j + T = i) := by omega
    rw [SiteMap.testBit_mid _ hj, SiteMap.testBit_mid _ hj, Hypercube.testBit_flp hi, ite_eq_right hj']
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hj]

/-! ## Slots -/

theorem SiteMap.slotVal_injective : Function.Injective (slotVal : Slot N a → ℕ) := by
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · have h1 : a + (i : ℕ) = a + (j : ℕ) := huv
    have h2 : i = j := Fin.ext (by omega)
    rw [h2]
  · have h1 : a + (i : ℕ) = (j : ℕ) := huv
    have h2 := j.2
    exfalso
    omega
  · have h1 : (i : ℕ) = a + (j : ℕ) := huv
    have h2 := i.2
    exfalso
    omega
  · have h1 : (i : ℕ) = (j : ℕ) := huv
    have h2 : i = j := Fin.ext h1
    rw [h2]

theorem SiteMap.exists_slot {k : ℕ} (hk : k < N + a) : ∃ u : Slot N a, slotVal u = k := by
  by_cases h1 : k < a
  · exact ⟨Sum.inr ⟨k, h1⟩, rfl⟩
  · have h2 : k - a < N := by omega
    refine ⟨Sum.inl ⟨k - a, h2⟩, ?_⟩
    change a + (k - a) = k
    omega

/-- The slots of the hub are those with a number below `a`. -/
theorem SiteMap.exists_inr {u : Slot N a} (hu : slotVal u < a) : ∃ i : Fin a, u = Sum.inr i := by
  rcases u with i | i
  · have h1 : a + (i : ℕ) < a := hu
    exfalso
    omega
  · exact ⟨i, rfl⟩

/-- The slots in the order of their numbers. -/
theorem SiteMap.exists_slotEquiv (hN : N + a = 2 ^ (3 * h)) :
    ∃ θ : Fin (2 ^ (3 * h)) ≃ Slot N a, ∀ k, slotVal (θ k) = k.val := by
  have h1 : ∀ k : Fin (2 ^ (3 * h)), ∃ u : Slot N a, slotVal u = k.val := fun k =>
    SiteMap.exists_slot (lt_of_lt_of_eq k.2 hN.symm)
  choose F hF using h1
  have hinj : Function.Injective F := by
    intro k k' hk
    refine Fin.ext ?_
    rw [← hF k, ← hF k', hk]
  have hcard : Fintype.card (Fin (2 ^ (3 * h))) = Fintype.card (Slot N a) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hN]
  exact ⟨Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩), hF⟩

/-! ## The bijection -/

/-- The bijection exists. -/
theorem exists_isSiteMap (hD : T + m + 3 * h = D) (hN : N + a = 2 ^ (3 * h)) :
    ∃ e : Fin (2 ^ D) ≃ Site T m N a, IsSiteMap e := by
  have h0 : ∀ x : Fin (2 ^ D), ∃ u : Slot N a, slotVal u = x.val / 2 ^ (T + m) := by
    intro x
    have hx : x.val < 2 ^ (T + m) * 2 ^ (3 * h) := by
      rw [← pow_add, hD]
      exact x.2
    exact SiteMap.exists_slot (lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hx) hN.symm)
  choose u hu using h0
  obtain ⟨F, h1, h2, h3⟩ : ∃ F : Fin (2 ^ D) → Site T m N a,
      (∀ (x : Fin (2 ^ D)) (j : Fin T), (F x).1.1 j = x.val.testBit j) ∧
        (∀ x : Fin (2 ^ D), ((F x).1.2 : ℕ) = x.val / 2 ^ T % 2 ^ m) ∧
          ∀ x : Fin (2 ^ D), slotVal (F x).2 = x.val / 2 ^ (T + m) :=
    ⟨fun x => ((fun j => x.val.testBit j, ⟨x.val / 2 ^ T % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩), u x),
      fun _ _ => rfl, fun _ => rfl, hu⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    refine SiteMap.eq_of_parts (T := T) (m := m) (fun j hj => ?_) ?_ ?_
    · have e1 := h1 x ⟨j, hj⟩
      have e2 := h1 y ⟨j, hj⟩
      rw [hxy] at e1
      exact e1.symm.trans e2
    · have e1 := h2 x
      rw [hxy] at e1
      exact e1.symm.trans (h2 y)
    · have e1 := h3 x
      rw [hxy] at e1
      exact e1.symm.trans (h3 y)
  have hcell := HubCircuit.card_cell T m
  have hcard : Fintype.card (Fin (2 ^ D)) = Fintype.card (Site T m N a) := by
    rw [Fintype.card_prod, hcell, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hN,
      ← pow_add, hD]
  exact ⟨Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩), ⟨h1, h2, h3⟩⟩

/-! ## Layers -/

theorem SiteMap.nodup_hcLayer (d i : ℕ) : (hcLayer d i).Nodup := by
  unfold hcLayer
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro x x' b hb hb'
  split at hb
  · split at hb'
    · have e1 := Option.some.inj hb
      have e2 := Option.some.inj hb'
      have h3 := congrArg (fun g : Edge (2 ^ d) => g.1.1) (e1.trans e2.symm)
      exact h3
    · exact absurd hb' (by simp)
  · exact absurd hb (by simp)

/-- Layer `i` of the hypercube has one gate for each site with bit `i` equal to `0`. -/
theorem SiteMap.isLayer_pairs {d i : ℕ} (hi : i < d) :
    HubCircuit.IsLayer (fun x : Fin (2 ^ d) => x.val.testBit i = false) (Hypercube.flp d i) (pairs (hcLayer d i)) := by
  unfold HubCircuit.pairs
  refine ⟨List.Nodup.map Subtype.val_injective (SiteMap.nodup_hcLayer d i), fun g => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact (Hypercube.hcLayer_mem hi g').1 hg'
  · rintro ⟨h1, h2⟩
    have h3 : g.2 = Hypercube.flp d i g.1 := h2
    have hne : g.1 ≠ g.2 := by
      rw [h3]
      exact Hypercube.flp_ne hi g.1
    exact ⟨⟨g, hne⟩, (Hypercube.hcLayer_mem hi _).2 ⟨h1, h2⟩, rfl⟩

theorem SiteMap.isLayer_congr {V : Type} {low low' : V → Prop} {up up' : V → V} {L : List (V × V)}
    (hL : HubCircuit.IsLayer low up L) (h1 : ∀ v, low v ↔ low' v) (h2 : ∀ v, low v → up v = up' v) :
    HubCircuit.IsLayer low' up' L := by
  refine ⟨hL.1, fun g => (hL.2 g).trans ⟨?_, ?_⟩⟩
  · rintro ⟨h3, h4⟩
    exact ⟨(h1 _).1 h3, h4.trans (h2 _ h3)⟩
  · rintro ⟨h3, h4⟩
    have h5 := (h1 _).2 h3
    exact ⟨h5, h4.trans (h2 _ h5).symm⟩

theorem SiteMap.isLayer_img_pairs (e : Fin (2 ^ D) ≃ Site T m N a) {i : ℕ} (hi : i < D) :
    HubCircuit.IsLayer (fun v : Site T m N a => (e.symm v).val.testBit i = false)
      (fun v : Site T m N a => e (Hypercube.flp D i (e.symm v))) (img e (hcLayer D i)) := by
  have h1 := HubCircuit.Mid.isLayer_map e (SiteMap.isLayer_pairs hi)
  exact h1

/-! ## The middle -/

/-- Setting one of the first `T` bits of `x` changes the cube coordinate only. -/
theorem SiteMap.map_flp_low (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D) (j : Fin T)
    (x : Fin (2 ^ D)) (hx : x.val.testBit j = false) :
    e (Hypercube.flp D j x) = HubCircuit.siteUp j (e x) := by
  have h0 := j.2
  have hj : (j : ℕ) < D := by omega
  have hj' : (j : ℕ) < T + m := by omega
  refine Prod.ext (Prod.ext ?_ (Fin.ext ?_)) (SiteMap.slotVal_injective ?_)
  · funext i
    change (e (Hypercube.flp D j x)).1.1 i = Function.update (e x).1.1 j true i
    rw [he.bit, Hypercube.testBit_flp hj]
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      simp [hx]
    · have hi' : ¬ ((i : ℕ) = (j : ℕ)) := fun h1 => hi (Fin.ext h1)
      rw [Function.update_of_ne hi, he.bit, ite_eq_right hi']
  · change ((e (Hypercube.flp D j x)).1.2 : ℕ) = ((e x).1.2 : ℕ)
    rw [he.mid, he.mid, SiteMap.div_flp hj h0]
  · change slotVal (e (Hypercube.flp D j x)).2 = slotVal (e x).2
    rw [he.slot, he.slot, SiteMap.div_flp hj hj']

theorem SiteMap.isLayer_img (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D) (j : Fin T) :
    HubCircuit.IsLayer (fun v : Site T m N a => v.1.1 j = false) (HubCircuit.siteUp j) (img e (hcLayer D j)) := by
  have h0 := j.2
  have hj : (j : ℕ) < D := by omega
  have h1 : ∀ v : Site T m N a, v.1.1 j = (e.symm v).val.testBit j := by
    intro v
    have h2 := he.bit (e.symm v) j
    rw [e.apply_symm_apply] at h2
    exact h2
  have h2 : ∀ v : Site T m N a, (e.symm v).val.testBit j = false ↔ v.1.1 j = false := fun v =>
    ⟨fun h3 => (h1 v).trans h3, fun h3 => (h1 v).symm.trans h3⟩
  have h3 : ∀ v : Site T m N a, (e.symm v).val.testBit j = false →
      e (Hypercube.flp D j (e.symm v)) = HubCircuit.siteUp j v := by
    intro v hv
    rw [SiteMap.map_flp_low e he hT j _ hv, e.apply_symm_apply]
  exact SiteMap.isLayer_congr (SiteMap.isLayer_img_pairs e hj) h2 h3

theorem SiteMap.cubeLayers_cons (D i : ℕ) (ds : List ℕ) :
    cubeLayers D (i :: ds) = hcLayer D i ++ cubeLayers D ds := List.flatMap_cons

theorem SiteMap.map_val_finRange (T : ℕ) : (List.finRange T).map (fun j : Fin T => (j : ℕ)) = List.range T := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp

theorem SiteMap.img_cubeLayers_cons (e : Fin (2 ^ D) ≃ Site T m N a) (j : Fin T) (ds : List (Fin T)) :
    img e (cubeLayers D ((j :: ds).map fun j : Fin T => (j : ℕ))) =
      img e (hcLayer D j) ++ img e (cubeLayers D (ds.map fun j : Fin T => (j : ℕ))) := by
  rw [List.map_cons, SiteMap.cubeLayers_cons, img_append]

theorem SiteMap.siteSweep_list (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D)
    (ds : List (Fin T)) : SiteSweep ds (img e (cubeLayers D (ds.map fun j : Fin T => (j : ℕ)))) := by
  induction ds with
  | nil =>
    change img e (cubeLayers D []) = []
    rfl
  | cons j ds ih => exact ⟨_, _, SiteMap.isLayer_img e he hT j, ih, SiteMap.img_cubeLayers_cons e j ds⟩

theorem SiteMap.siteSweep_list_reverse (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D)
    (ds : List (Fin T)) :
    SiteSweep ds.reverse (img e (cubeLayers D (ds.map fun j : Fin T => (j : ℕ)))).reverse := by
  induction ds with
  | nil =>
    change (img e (cubeLayers D [])).reverse = []
    rfl
  | cons j ds ih =>
    have h0 := SiteMap.isLayer_img e he hT j
    have h1 : HubCircuit.IsLayer (fun v : Site T m N a => v.1.1 j = false) (HubCircuit.siteUp j)
        (img e (hcLayer D j)).reverse :=
      ⟨List.nodup_reverse.2 h0.1, fun g => List.mem_reverse.trans (h0.2 g)⟩
    have h2 : SiteSweep [j] (img e (hcLayer D j)).reverse :=
      ⟨(img e (hcLayer D j)).reverse, [], h1, rfl, (List.append_nil _).symm⟩
    rw [SiteMap.img_cubeLayers_cons, List.reverse_append, List.reverse_cons]
    exact (HubCircuit.isSweepOf_append (low := fun (i : Fin T) (v : Site T m N a) => v.1.1 i = false)
      (up := HubCircuit.siteUp) ds.reverse [j] _).2 ⟨_, _, ih, h2, rfl⟩

/-- The middle is a sweep of the directions `0, …, T - 1`. -/
theorem siteSweep_img (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D) :
    SiteSweep (List.finRange T) (img e (cubeLayers D (List.range T))) := by
  have h1 := SiteMap.siteSweep_list e he hT (List.finRange T)
  rw [SiteMap.map_val_finRange] at h1
  exact h1

/-- The middle in the reverse order is a sweep in the reverse order. -/
theorem siteSweep_img_reverse (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D) :
    SiteSweep (List.finRange T).reverse (img e (cubeLayers D (List.range T))).reverse := by
  have h1 := SiteMap.siteSweep_list_reverse e he hT (List.finRange T)
  rw [SiteMap.map_val_finRange] at h1
  exact h1

/-- The gates in the middle join sites with the same slot. -/
theorem img_middle_slot (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hT : T + m ≤ D) :
    ∀ g ∈ img e (cubeLayers D (List.range T)), g.1.2 = g.2.2 :=
  HubCircuit.Mid.siteSweep_slot (siteSweep_img e he hT)

/-! ## The hub -/

/-- The sites of the hub are those with a slot in `Fin a`. -/
theorem img_onHub (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hD : T + m + 3 * h = D) (ha : a = 2 ^ (2 * h)) :
    ∃ τ : Fin (2 ^ (D - h)) ≃ Hub T m a, ∀ L : List (Edge (2 ^ (D - h))),
      img e (onHub D h L) = hubPart ((pairs L).map (Prod.map τ τ)) := by
  have hDh : D - h = T + m + 2 * h := by omega
  have h1 : ∀ y : Fin (2 ^ (D - h)), ∃ i : Fin a, (e (hubIncl D h y)).2 = Sum.inr i := by
    intro y
    have hy : (hubIncl D h y).val < 2 ^ (T + m) * 2 ^ (2 * h) := by
      rw [← pow_add, ← hDh]
      exact y.2
    refine SiteMap.exists_inr ?_
    rw [he.slot]
    exact lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hy) ha.symm
  choose i hi using h1
  obtain ⟨F, hF⟩ : ∃ F : Fin (2 ^ (D - h)) → Hub T m a, ∀ y, e (hubIncl D h y) = HubCircuit.hubSite (F y) :=
    ⟨fun y => ((e (hubIncl D h y)).1, i y), fun y => Prod.ext rfl (hi y)⟩
  have hinj : Function.Injective F := by
    intro y y' hy
    have h2 : e (hubIncl D h y) = e (hubIncl D h y') := by rw [hF y, hF y', hy]
    have h3 : (hubIncl D h y).val = (hubIncl D h y').val := congrArg Fin.val (e.injective h2)
    exact Fin.ext h3
  have hcell := HubCircuit.card_cell T m
  have hcard : Fintype.card (Fin (2 ^ (D - h))) = Fintype.card (Hub T m a) := by
    rw [Fintype.card_prod, hcell, Fintype.card_fin, Fintype.card_fin, ha, ← pow_add, hDh]
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin (2 ^ (D - h)) ≃ Hub T m a, ∀ y, e (hubIncl D h y) = HubCircuit.hubSite (τ y) :=
    ⟨Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩), hF⟩
  refine ⟨τ, fun L => ?_⟩
  unfold img onHub HubCircuit.hubPart HubCircuit.pairs
  simp only [List.map_map]
  exact List.map_congr_left fun g _ => Prod.ext (hτ g.1.1) (hτ g.1.2)

/-! ## The layers inside the cells -/

theorem SiteMap.symm_slot (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (θ : Fin (2 ^ (3 * h)) ≃ Slot N a)
    (hθ : ∀ k, slotVal (θ k) = k.val) (x : Fin (2 ^ D)) : (θ.symm (e x).2).val = x.val / 2 ^ (T + m) := by
  have h1 := hθ (θ.symm (e x).2)
  rw [θ.apply_symm_apply, he.slot] at h1
  exact h1.symm

/-- Flipping bit `T + m + i` of `x` flips bit `i` of the number of the slot. -/
theorem SiteMap.map_flp_high (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hD : T + m + 3 * h = D)
    (θ : Fin (2 ^ (3 * h)) ≃ Slot N a) (hθ : ∀ k, slotVal (θ k) = k.val) {i : ℕ} (hi : i < 3 * h)
    (x : Fin (2 ^ D)) :
    e (Hypercube.flp D (i + (T + m)) x) = ((e x).1, θ (Hypercube.flp (3 * h) i (θ.symm (e x).2))) := by
  have hI : i + (T + m) < D := by omega
  have hI' : T + m ≤ i + (T + m) := by omega
  refine Prod.ext (Prod.ext ?_ (Fin.ext ?_)) (SiteMap.slotVal_injective ?_)
  · funext j
    have h0 := j.2
    have hj : ¬ ((j : ℕ) = i + (T + m)) := by omega
    change (e (Hypercube.flp D (i + (T + m)) x)).1.1 j = (e x).1.1 j
    rw [he.bit, he.bit, Hypercube.testBit_flp hI, ite_eq_right hj]
  · change ((e (Hypercube.flp D (i + (T + m)) x)).1.2 : ℕ) = ((e x).1.2 : ℕ)
    rw [he.mid, he.mid, SiteMap.mid_flp hI hI']
  · change slotVal (e (Hypercube.flp D (i + (T + m)) x)).2 =
      slotVal (θ (Hypercube.flp (3 * h) i (θ.symm (e x).2)))
    rw [he.slot, hθ]
    have hk : ∀ j, (θ.symm (e x).2).val.testBit j = x.val.testBit (j + (T + m)) := by
      intro j
      rw [SiteMap.symm_slot e he θ hθ x, Nat.testBit_div_two_pow]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_div_two_pow, Hypercube.testBit_flp hI, Hypercube.testBit_flp hi]
    by_cases hj : j = i
    · rw [hj, ite_eq_left rfl, ite_eq_left rfl, hk]
    · have hj' : ¬ (j + (T + m) = i + (T + m)) := by omega
      rw [ite_eq_right hj', ite_eq_right hj, hk]

/-- Up to the order of its gates, the layer in direction `D - 3 h + i` is the layer `i` of a hypercube on the `2^(3h)` slots of
each cell. -/
theorem img_cellLayer (e : Fin (2 ^ D) ≃ Site T m N a) (he : IsSiteMap e) (hD : T + m + 3 * h = D)
    (hN : N + a = 2 ^ (3 * h)) :
    ∃ θ : Fin (2 ^ (3 * h)) ≃ Slot N a, ∀ i, i < 3 * h →
      (∀ g ∈ img e (hcLayer D (D - 3 * h + i)), g.1.1 = g.2.1) ∧
        ∀ c : Cell T m, (blockOf c (img e (hcLayer D (D - 3 * h + i)))).Perm
          ((pairs (hcLayer (3 * h) i)).map (Prod.map θ θ)) := by
  obtain ⟨θ, hθ⟩ := SiteMap.exists_slotEquiv (N := N) (a := a) (h := h) hN
  refine ⟨θ, fun i hi => ?_⟩
  have hI : D - 3 * h + i = i + (T + m) := by omega
  have hI' : i + (T + m) < D := by omega
  rw [hI]
  -- the layer on all sites
  have h1 : ∀ v : Site T m N a, (e.symm v).val.testBit (i + (T + m)) = (θ.symm v.2).val.testBit i := by
    intro v
    have h2 := SiteMap.symm_slot e he θ hθ (e.symm v)
    rw [e.apply_symm_apply] at h2
    rw [h2, Nat.testBit_div_two_pow]
  have h2 : ∀ v : Site T m N a, (e.symm v).val.testBit (i + (T + m)) = false ↔
      (θ.symm v.2).val.testBit i = false := fun v =>
    ⟨fun h3 => (h1 v).symm.trans h3, fun h3 => (h1 v).trans h3⟩
  have h3 : ∀ v : Site T m N a, (e.symm v).val.testBit (i + (T + m)) = false →
      e (Hypercube.flp D (i + (T + m)) (e.symm v)) = (v.1, θ (Hypercube.flp (3 * h) i (θ.symm v.2))) := by
    intro v _
    have h4 := SiteMap.map_flp_high e he hD θ hθ hi (e.symm v)
    rw [e.apply_symm_apply] at h4
    exact h4
  have h4 : HubCircuit.IsLayer (fun v : Site T m N a => (θ.symm v.2).val.testBit i = false)
      (fun v : Site T m N a => (v.1, θ (Hypercube.flp (3 * h) i (θ.symm v.2))))
      (img e (hcLayer D (i + (T + m)))) :=
    SiteMap.isLayer_congr (SiteMap.isLayer_img_pairs e hI') h2 h3
  -- the layer on the slots
  have h5 : HubCircuit.IsLayer (fun s : Slot N a => (θ.symm s).val.testBit i = false)
      (fun s : Slot N a => θ (Hypercube.flp (3 * h) i (θ.symm s)))
      ((pairs (hcLayer (3 * h) i)).map (Prod.map θ θ)) := by
    have h6 := HubCircuit.Mid.isLayer_map θ (SiteMap.isLayer_pairs hi)
    exact h6
  refine ⟨fun g hg => ?_, fun c => ?_⟩
  · have h6 : g.2 = (g.1.1, θ (Hypercube.flp (3 * h) i (θ.symm g.1.2))) := ((h4.2 g).1 hg).2
    have h7 := congrArg Prod.fst h6
    exact h7.symm
  · have h6 : HubCircuit.IsLayer (fun s : Slot N a => (θ.symm s).val.testBit i = false)
        (fun s : Slot N a => θ (Hypercube.flp (3 * h) i (θ.symm s)))
        (blockOf c (img e (hcLayer D (i + (T + m))))) :=
      HubCircuit.Mid.isLayer_block c h4 (fun _ => Iff.rfl) fun _ => rfl
    exact (List.perm_ext_iff_of_nodup h6.1 h5.1).2 fun g => (h6.2 g).trans (h5.2 g).symm

end HubCircuitSmall

end StrongDesign

end
