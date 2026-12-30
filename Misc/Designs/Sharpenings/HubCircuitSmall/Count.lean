import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeWall
import Misc.Designs.Sharpenings.HubCircuitSmall.Statement

/-!
# The hub circuit: the number of gates

## Main results

* `two_mul_length_hcLayer_le`: a hypercube layer has at most half as many gates as sites.
* `two_mul_length_hubGates_le`: the number of gates of the circuit.
* `everyTouched_hubGates`: every site has a gate.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuitSmall

open StrongKDesign (matchSched)

/-! ## The length of a layer -/

theorem Count.nodup_hcLayer (D i : ℕ) : (hcLayer D i).Nodup := by
  unfold hcLayer
  refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
  intro x x' b hb hb'
  split at hb
  · split at hb'
    · have e1 := Option.some.inj hb
      have e2 := Option.some.inj hb'
      exact congrArg (fun e : Edge (2 ^ D) => e.1.1) (e1.trans e2.symm)
    · exact absurd hb' (by simp)
  · exact absurd hb (by simp)

/-- There is no direction `i ≥ D`. -/
theorem Count.hcLayer_eq_nil {D i : ℕ} (hi : D ≤ i) : hcLayer D i = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
  unfold hcLayer at he
  rw [List.mem_filterMap] at he
  obtain ⟨x, -, hx⟩ := he
  split at hx
  · rename_i h
    have h1 : 2 ^ D ≤ 2 ^ i := Nat.pow_le_pow_right two_pos hi
    exact absurd (h1.trans (Nat.le_add_left _ _)) (not_le.2 h.2)
  · exact absurd hx (by simp)

/-- The two ends of all gates of a layer are different sites. -/
theorem Count.nodup_ends {D i : ℕ} (hi : i < D) :
    ((hcLayer D i).map (fun e => e.1.1) ++ (hcLayer D i).map (fun e => e.1.2)).Nodup := by
  have hnd : (hcLayer D i).Pairwise (· ≠ ·) := Count.nodup_hcLayer D i
  have h1 : ((hcLayer D i).map (fun e => e.1.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro e e' he he' hne h
    have h' : e.1.1 = e'.1.1 := h
    have p1 := ((Hypercube.hcLayer_mem hi e).1 he).2
    have p2 := ((Hypercube.hcLayer_mem hi e').1 he').2
    exact hne (Subtype.ext (Prod.ext h' (p1.trans ((congrArg (Hypercube.flp D i) h').trans p2.symm))))
  have h2 : ((hcLayer D i).map (fun e => e.1.2)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro e e' he he' hne h
    have h' : e.1.2 = e'.1.2 := h
    have p1 := ((Hypercube.hcLayer_mem hi e).1 he).2
    have p2 := ((Hypercube.hcLayer_mem hi e').1 he').2
    have h3 : Hypercube.flp D i e.1.1 = Hypercube.flp D i e'.1.1 := p1.symm.trans (h'.trans p2)
    have h4 : e.1.1 = e'.1.1 := by
      rw [← Hypercube.flp_flp hi e.1.1, h3, Hypercube.flp_flp hi e'.1.1]
    exact hne (Subtype.ext (Prod.ext h4 h'))
  refine List.nodup_append.2 ⟨h1, h2, fun x hx y hy hxy => ?_⟩
  obtain ⟨e, he, hex⟩ := List.mem_map.1 hx
  obtain ⟨e', he', hey⟩ := List.mem_map.1 hy
  have h3 : e.1.1 = e'.1.2 := (hex.trans hxy).trans hey.symm
  obtain ⟨b1, -⟩ := (Hypercube.hcLayer_mem hi e).1 he
  obtain ⟨b2, p2⟩ := (Hypercube.hcLayer_mem hi e').1 he'
  have b3 : e'.1.2.val.testBit i = true := by
    rw [p2, Hypercube.flp_bit_self hi, b2]
    rfl
  have b4 : e'.1.2.val.testBit i = false := by
    rw [← h3]
    exact b1
  exact absurd (b3.symm.trans b4) (by decide)

theorem two_mul_length_hcLayer_le (D i : ℕ) : 2 * (hcLayer D i).length ≤ 2 ^ D := by
  rcases Nat.lt_or_ge i D with hi | hi
  · have h1 := Count.nodup_ends hi
    have h2 : ((hcLayer D i).map (fun e => e.1.1) ++ (hcLayer D i).map (fun e => e.1.2)).length ≤ 2 ^ D := by
      rw [← List.toFinset_card_of_nodup h1]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [List.length_append, List.length_map, List.length_map] at h2
    rw [two_mul]
    exact h2
  · rw [Count.hcLayer_eq_nil hi]
    simp

theorem two_mul_length_cubeLayers_le (D : ℕ) (ds : List ℕ) : 2 * (cubeLayers D ds).length ≤ ds.length * 2 ^ D := by
  induction ds with
  | nil => simp [cubeLayers]
  | cons i ds ih =>
    have e : cubeLayers D (i :: ds) = hcLayer D i ++ cubeLayers D ds := by
      unfold cubeLayers
      rw [List.flatMap_cons]
    have h := two_mul_length_hcLayer_le D i
    rw [e, List.length_append, List.length_cons, Nat.mul_add 2, Nat.add_mul ds.length 1, one_mul]
    exact (Nat.add_le_add h ih).trans_eq (Nat.add_comm _ _)

/-! ## The length of the circuit -/

theorem Count.length_flatten_replicate {β : Type*} (l : List β) (r : ℕ) : (List.replicate r l).flatten.length = r * l.length := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

theorem Count.two_mul_length_cellLayers_le (D h r : ℕ) : 2 * (cellLayers D h r).length ≤ r * (3 * h) * 2 ^ D := by
  have h1 := two_mul_length_cubeLayers_le D
    (List.replicate r ((List.range (3 * h)).map fun i => D - 3 * h + i)).flatten
  rw [Count.length_flatten_replicate, List.length_map, List.length_range] at h1
  exact h1

theorem Count.length_matchSched {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) : (matchSched σ).length = R * (n / 2) := by
  simp [matchSched, matchLayer, List.length_flatten, List.map_ofFn, Function.comp_def]

theorem Count.two_mul_length_onHub_le (D h : ℕ) {R : ℕ} (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) :
    2 * (onHub D h (matchSched σ)).length ≤ R * 2 ^ (D - h) := by
  unfold onHub
  rw [List.length_map, Count.length_matchSched, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left R (Nat.mul_div_le _ 2)

theorem Count.count_arith {c b m x P y T : ℕ} (hc : 2 * c ≤ x * P) (hb : 2 * b ≤ y) (hm : 2 * m ≤ T * P) :
    2 * (4 * c + 4 * b + m) ≤ (4 * x + T) * P + 4 * y := by
  have e : (4 * x + T) * P = 4 * (x * P) + T * P := by ring
  have key : ∀ u v : ℕ, 2 * c ≤ u → 2 * m ≤ v → 2 * (4 * c + 4 * b + m) ≤ 4 * u + v + 4 * y := by
    intro u v h1 h2
    omega
  rw [e]
  exact key _ _ hc hm

/-- **The number of gates**: `4 · 3 h r + T` layers of all sites and `4 R` perfect matchings of the hub. -/
theorem two_mul_length_hubGates_le (D h T r : ℕ) {R : ℕ} (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) :
    2 * (hubGates D h T r σ).length ≤ (4 * (r * (3 * h)) + T) * 2 ^ D + 4 * (R * 2 ^ (D - h)) := by
  have hm := two_mul_length_cubeLayers_le D (List.range T)
  rw [List.length_range] at hm
  have e : (hubGates D h T r σ).length =
      4 * (cellLayers D h r).length + 4 * (onHub D h (matchSched σ)).length + (cubeLayers D (List.range T)).length := by
    unfold hubGates outerPart
    simp only [List.length_append, List.length_reverse]
    ring
  rw [e]
  exact Count.count_arith (Count.two_mul_length_cellLayers_le D h r) (Count.two_mul_length_onHub_le D h σ) hm

/-! ## Every site has a gate -/

/-- Layer `0` touches every site. -/
theorem Count.exists_mem_hcLayer_zero {D : ℕ} (hD : 0 < D) (k : Fin (2 ^ D)) :
    ∃ e ∈ hcLayer D 0, e.1.1 = k ∨ e.1.2 = k := by
  cases hk : k.val.testBit 0
  · exact ⟨⟨(k, Hypercube.flp D 0 k), Hypercube.flp_ne hD k⟩, (Hypercube.hcLayer_mem hD _).2 ⟨hk, rfl⟩, Or.inl rfl⟩
  · have hb : (Hypercube.flp D 0 k).val.testBit 0 = false := by
      rw [Hypercube.flp_bit_self hD, hk]
      rfl
    exact ⟨⟨(Hypercube.flp D 0 k, k), (Hypercube.flp_ne hD k).symm⟩,
      (Hypercube.hcLayer_mem hD _).2 ⟨hb, (Hypercube.flp_flp hD k).symm⟩, Or.inr rfl⟩

/-- The first layer in the middle touches every site. -/
theorem everyTouched_hubGates {D h T r R : ℕ} (hD : 1 ≤ D) (hT : 1 ≤ T) (σ : Fin R → Equiv.Perm (Fin (2 ^ (D - h)))) :
    EveryTouched (hubGates D h T r σ).get := by
  intro k
  obtain ⟨e, he, hk⟩ := Count.exists_mem_hcLayer_zero hD k
  have h1 : e ∈ cubeLayers D (List.range T) := List.mem_flatMap.2 ⟨0, List.mem_range.2 hT, he⟩
  have h2 : e ∈ hubGates D h T r σ := by
    unfold hubGates
    exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr h1)))
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h2
  refine ⟨i, ?_⟩
  rw [hi]
  exact hk

end HubCircuitSmall

end StrongDesign

end
