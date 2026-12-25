import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SameMoments
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows

/-!
# The gates of a matching at two given sites

The matching layer of a permutation `σ` pairs the position `k` with `mate k` (positions `2i` and `2i + 1`). For two positions
`k`, `k'` in different pairs, the layer is the gate at `σ k`, the gate at `σ k'` and the list `restGates σ k k'` of the other
gates.

## Main results

* `layer_split`, `restOf_restGates`: the decomposition of a layer.
* `layer_matched`: a layer in which `k` and `k'` are paired.
* `fibSum_labProd_mul_eqOn`, `fibSum_labProd_mul_eqOn_sq`: the first two moments of the number of other gates with
  equal labels.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ}

/-- The gate of the pair `i`. -/
def gateAt (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : Gate n :=
  ⟨ptA σ i, ptB σ i, fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this⟩

theorem layer_toGate (σ : Equiv.Perm (Fin n)) :
    (matchLayer σ).map toGate = (List.finRange (n / 2)).map (gateAt σ) := by
  unfold matchLayer
  rw [List.map_map]
  rfl

/-- The other position of the pair of `k`. -/
def mate (hn : Even n) (k : Fin n) : Fin n :=
  ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by
    obtain ⟨L, hL⟩ := hn
    have := k.isLt
    split_ifs <;> omega⟩

theorem mate_val_div (hn : Even n) (k : Fin n) : (mate hn k).val / 2 = k.val / 2 := by
  simp only [mate]
  split_ifs <;> omega

theorem mate_ne (hn : Even n) (k : Fin n) : k ≠ mate hn k := fun h => by
  have := congrArg Fin.val h
  simp only [mate] at this
  split_ifs at this <;> omega

theorem eq_mate (hn : Even n) {k k' : Fin n} (h : SamePair k k') (hk : k ≠ k') : k' = mate hn k := by
  have h1 : k.val ≠ k'.val := fun h' => hk (Fin.ext h')
  unfold SamePair at h
  apply Fin.ext
  simp only [mate]
  split_ifs <;> omega

/-- The number of the pair of `k`. -/
def pairOf (hn : Even n) (k : Fin n) : Fin (n / 2) :=
  ⟨k.val / 2, by
    obtain ⟨L, hL⟩ := hn
    have := k.isLt
    omega⟩

theorem gateAt_avoids (σ : Equiv.Perm (Fin n)) {i : Fin (n / 2)} {k : Fin n} (h : i.val ≠ k.val / 2) :
    (gateAt σ i).Avoids (σ k) := by
  constructor <;>
  · intro h'
    have := congrArg Fin.val (σ.injective h')
    simp at this
    omega

theorem gateAt_disj (σ : Equiv.Perm (Fin n)) {i j : Fin (n / 2)} (h : i ≠ j) : (gateAt σ i).Disj (gateAt σ j) := by
  have hv : i.val ≠ j.val := fun h' => h (Fin.ext h')
  exact ⟨gateAt_avoids σ (k := ⟨2 * i.val, by omega⟩) (by simp; omega),
    gateAt_avoids σ (k := ⟨2 * i.val + 1, by omega⟩) (by simp; omega)⟩

theorem pairwise_gateAt (σ : Equiv.Perm (Fin n)) (l : List (Fin (n / 2))) (hl : l.Nodup) :
    (l.map (gateAt σ)).Pairwise Gate.Disj := by
  rw [List.pairwise_map]
  exact hl.imp fun h => gateAt_disj σ h

theorem gateAt_pairOf (hn : Even n) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    gateAt σ (pairOf hn k) = ⟨σ k, σ (mate hn k), fun h => mate_ne hn k (σ.injective h)⟩ ∨
      gateAt σ (pairOf hn k) = ⟨σ (mate hn k), σ k, fun h => mate_ne hn k (σ.injective h).symm⟩ := by
  have hk := k.isLt
  rcases Nat.mod_two_eq_zero_or_one k.val with h | h
  · left
    have h1 : (⟨2 * (pairOf hn k).val, by omega⟩ : Fin n) = k := Fin.ext (by simp [pairOf]; omega)
    have h2 : (⟨2 * (pairOf hn k).val + 1, by omega⟩ : Fin n) = mate hn k :=
      Fin.ext (by simp [pairOf, mate, h]; omega)
    simp only [gateAt, ptA, ptB, h1, h2]
  · right
    have h1 : (⟨2 * (pairOf hn k).val, by omega⟩ : Fin n) = mate hn k :=
      Fin.ext (by simp [pairOf, mate, h]; omega)
    have h2 : (⟨2 * (pairOf hn k).val + 1, by omega⟩ : Fin n) = k := Fin.ext (by simp [pairOf]; omega)
    simp only [gateAt, ptA, ptB, h1, h2]

theorem gateKernel_pairOf (r : ℝ) (hn : Even n) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    BlockEquilibration.gateKernel r (gateAt σ (pairOf hn k)) =
      BlockEquilibration.gateKernel r ⟨σ k, σ (mate hn k), fun h => mate_ne hn k (σ.injective h)⟩ := by
  rcases gateAt_pairOf hn σ k with h | h
  · rw [h]
  · rw [h, gateKernel_symm]

theorem spin_pairOf (hn : Even n) (σ : Equiv.Perm (Fin n)) (k : Fin n) (z : Config n) :
    spin (z (gateAt σ (pairOf hn k)).fst) + spin (z (gateAt σ (pairOf hn k)).snd) =
      spin (z (σ k)) + spin (z (σ (mate hn k))) := by
  rcases gateAt_pairOf hn σ k with h | h
  · rw [h]
  · rw [h, add_comm]

/-- The pairs that contain neither `k` nor `k'`. -/
def restPairs (k k' : Fin n) : List (Fin (n / 2)) :=
  (List.finRange (n / 2)).filter fun i => i.val ≠ k.val / 2 ∧ i.val ≠ k'.val / 2

/-- The gates at the pairs that contain neither `k` nor `k'`. -/
def restGates (σ : Equiv.Perm (Fin n)) (k k' : Fin n) : List (Gate n) := (restPairs k k').map (gateAt σ)

theorem mem_restPairs {k k' : Fin n} {i : Fin (n / 2)} :
    i ∈ restPairs k k' ↔ i.val ≠ k.val / 2 ∧ i.val ≠ k'.val / 2 := by
  simp [restPairs]

theorem nodup_restPairs (k k' : Fin n) : (restPairs k k').Nodup := (List.nodup_finRange _).filter _

theorem perm_split (hn : Even n) {k k' : Fin n} (h : ¬ SamePair k k') :
    (List.finRange (n / 2)).Perm (pairOf hn k :: pairOf hn k' :: restPairs k k') := by
  have h' : k.val / 2 ≠ k'.val / 2 := h
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).2 fun i => ?_
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, nodup_restPairs k k'⟩⟩
    · rw [List.mem_cons, mem_restPairs, not_or]
      exact ⟨fun e => h' (congrArg Fin.val e), fun e => e.1 rfl⟩
    · rw [mem_restPairs]
      exact fun e => e.2 rfl
  · simp only [List.mem_finRange, List.mem_cons, mem_restPairs, true_iff, Fin.ext_iff, pairOf]
    tauto

theorem perm_matched (hn : Even n) {k k' : Fin n} (h : SamePair k k') :
    (List.finRange (n / 2)).Perm (pairOf hn k :: restPairs k k') := by
  have h' : k.val / 2 = k'.val / 2 := h
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ?_).2 fun i => ?_
  · refine List.nodup_cons.2 ⟨?_, nodup_restPairs k k'⟩
    rw [mem_restPairs]
    exact fun e => e.1 rfl
  · simp only [List.mem_finRange, List.mem_cons, mem_restPairs, true_iff, Fin.ext_iff, pairOf]
    omega

/-- The four sites at two positions in different pairs. -/
theorem four_sites (hn : Even n) (σ : Equiv.Perm (Fin n)) {k k' : Fin n} (h : ¬ SamePair k k') :
    Four (σ k) (σ (mate hn k)) (σ k') (σ (mate hn k')) := by
  have h' : k.val / 2 ≠ k'.val / 2 := h
  have h1 := mate_val_div hn k
  have h2 := mate_val_div hn k'
  have ne : ∀ {i j : Fin n}, i.val / 2 ≠ j.val / 2 → σ i ≠ σ j := fun hij e => hij (by rw [σ.injective e])
  exact ⟨fun e => mate_ne hn k (σ.injective e), ne h', ne (by rw [h2]; exact h'), ne (by rw [h1]; exact h'),
    ne (by rw [h1, h2]; exact h'), fun e => mate_ne hn k' (σ.injective e)⟩

/-- The layer in terms of the gates at `σ k` and `σ k'`. -/
theorem layer_split {r : ℝ} (hr : 1 < r) (hn : Even n) (σ : Equiv.Perm (Fin n)) {k k' : Fin n} (h : ¬ SamePair k k') :
    schedKernel r ((matchLayer σ).map toGate) =
      schedKernel r (⟨σ k, σ (mate hn k), (four_sites hn σ h).ac⟩ :: ⟨σ k', σ (mate hn k'), (four_sites hn σ h).bd⟩ ::
        restGates σ k k') := by
  rw [layer_toGate, schedKernel_perm hr ((perm_split hn h).map (gateAt σ)) (pairwise_gateAt σ _ (List.nodup_finRange _))]
  simp only [schedKernel, List.map_cons, List.prod_cons, gateKernel_pairOf, restGates]

/-- The layer if the positions `k` and `k'` are paired. -/
theorem layer_matched {r : ℝ} (hr : 1 < r) (hn : Even n) (σ : Equiv.Perm (Fin n)) {k k' : Fin n} (h : SamePair k k')
    (hk : k ≠ k') :
    schedKernel r ((matchLayer σ).map toGate) =
      schedKernel r (⟨σ k, σ k', fun e => hk (σ.injective e)⟩ :: restGates σ k k') := by
  have hm := eq_mate hn h hk
  rw [layer_toGate, schedKernel_perm hr ((perm_matched hn h).map (gateAt σ))
    (pairwise_gateAt σ _ (List.nodup_finRange _))]
  simp only [schedKernel, List.map_cons, List.prod_cons, gateKernel_pairOf, restGates]
  congr 3
  exact Gate.mk.injEq _ _ _ _ _ _ ▸ ⟨rfl, congrArg σ hm.symm⟩

theorem restGates_avoids (σ : Equiv.Perm (Fin n)) (k k' j : Fin n) (hj : j.val / 2 = k.val / 2 ∨ j.val / 2 = k'.val / 2) :
    ∀ e ∈ restGates σ k k', e.Avoids (σ j) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [mem_restPairs] at hi
  exact gateAt_avoids σ (by rcases hj with h | h <;> rw [h] <;> tauto)

/-- A sum over all positions, pair by pair. -/
theorem sum_positions (hn : Even n) (f : Fin n → ℝ) :
    ∑ j, f j = ∑ i : Fin (n / 2), (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  set F : ℕ → ℝ := fun j => if h : j < n then f ⟨j, h⟩ else 0 with hF
  have h1 : ∑ j, f j = ∑ j : Fin n, F j := Finset.sum_congr rfl fun j _ => by simp [hF]
  have h2 : ∀ i : Fin (n / 2), f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩ =
      F (2 * i.val) + F (2 * i.val + 1) := fun i => by
    have := i.isLt
    simp only [hF]
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  have h3 : ∀ L : ℕ, ∑ j ∈ range (2 * L), F j = ∑ i ∈ range L, (F (2 * i) + F (2 * i + 1)) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  simp_rw [h1, h2]
  rw [Fin.sum_univ_eq_sum_range F n, Fin.sum_univ_eq_sum_range (fun i => F (2 * i) + F (2 * i + 1)) (n / 2), ← h3]
  obtain ⟨L, hL⟩ := hn
  congr 2
  omega

theorem spinSum_eq_spinOn (hn : Even n) (σ : Equiv.Perm (Fin n)) (z : Config n) :
    spinSum z = spinOn ((List.finRange (n / 2)).map (gateAt σ)) z := by
  unfold spinSum spinOn
  rw [← Equiv.sum_comp σ fun i => spin (z i), sum_positions hn, List.map_map, ← Fin.sum_univ_def]
  rfl

theorem restOf_restGates (hn : Even n) (σ : Equiv.Perm (Fin n)) {k k' : Fin n} (h : ¬ SamePair k k') :
    RestOf (restGates σ k k') (σ k) (σ (mate hn k)) (σ k') (σ (mate hn k')) where
  disj := pairwise_gateAt σ _ (nodup_restPairs k k')
  avoids e he := ⟨restGates_avoids σ k k' k (Or.inl rfl) e he,
    restGates_avoids σ k k' _ (Or.inl (mate_val_div hn k)) e he, restGates_avoids σ k k' k' (Or.inr rfl) e he,
    restGates_avoids σ k k' _ (Or.inr (mate_val_div hn k')) e he⟩
  cover z := by
    have h1 : spinOn ((List.finRange (n / 2)).map (gateAt σ)) z =
        spinOn ((pairOf hn k :: pairOf hn k' :: restPairs k k').map (gateAt σ)) z :=
      (((perm_split hn h).map (gateAt σ)).map _).sum_eq
    rw [spinSum_eq_spinOn hn σ z, h1]
    simp only [spinOn, List.map_cons, List.sum_cons, spin_pairOf, restGates]
    ring

/-! ## Moments of the number of other gates with equal labels -/

/-- The two positions of the pair `i`. -/
def posOf (i : Fin (n / 2)) : Finset (Fin n) := {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

theorem card_posOf (i : Fin (n / 2)) : (posOf (n := n) i).card = 2 := by
  unfold posOf
  rw [Finset.card_pair]
  simp

theorem mem_posOf {i : Fin (n / 2)} {j : Fin n} (h : j ∈ posOf i) : j.val / 2 = i.val := by
  simp only [posOf, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp <;> omega

theorem labProd_posOf (x : Config n) (i : Fin (n / 2)) (σ : Equiv.Perm (Fin n)) :
    labProd x (posOf i) σ = spin (x (gateAt σ i).fst) * spin (x (gateAt σ i).snd) := by
  unfold labProd posOf
  rw [Finset.prod_pair (by simp)]
  rfl

theorem labProd_union (x : Config n) {I J : Finset (Fin n)} (h : Disjoint I J) (σ : Equiv.Perm (Fin n)) :
    labProd x I σ * labProd x J σ = labProd x (I ∪ J) σ := (Finset.prod_union h).symm

theorem eqOn_restGates (σ : Equiv.Perm (Fin n)) (k k' : Fin n) (x : Config n) :
    eqOn (restGates σ k k') x = ∑ i ∈ (restPairs k k').toFinset, (1 + labProd x (posOf i) σ) := by
  rw [List.sum_toFinset _ (nodup_restPairs k k')]
  unfold eqOn restGates
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by rw [labProd_posOf]; rfl

theorem card_restPairs (hn : Even n) {k k' : Fin n} (h : ¬ SamePair k k') :
    ((restPairs k k').toFinset.card : ℝ) = ((n : ℝ) - 2 - 2) / 2 := by
  have h1 := (perm_split hn h).length_eq
  rw [List.length_finRange, List.length_cons, List.length_cons] at h1
  rw [List.toFinset_card_of_nodup (nodup_restPairs k k')]
  obtain ⟨L, hL⟩ := hn
  have h2 : n = 2 * (restPairs k k').length + 4 := by omega
  have h3 : (n : ℝ) = 2 * (restPairs k k').length + 4 := by exact_mod_cast h2
  linarith

section Moments

variable {k k' a b : Fin n} {S : ℝ}

/-- The hypotheses on a set `M` of positions in the pairs of `k` and `k'`. -/
structure MateSet (M : Finset (Fin n)) (k k' : Fin n) : Prop where
  notMem : k ∉ M ∧ k' ∉ M
  pairs : ∀ j ∈ M, j.val / 2 = k.val / 2 ∨ j.val / 2 = k'.val / 2

theorem disjoint_posOf {M : Finset (Fin n)} (hM : MateSet M k k') {i : Fin (n / 2)}
    (hi : i ∈ (restPairs k k').toFinset) : Disjoint M (posOf i) := by
  rw [List.mem_toFinset, mem_restPairs] at hi
  refine Finset.disjoint_left.2 fun j h1 h2 => ?_
  have := mem_posOf h2
  rcases hM.pairs j h1 with h | h <;> omega

theorem disjoint_posOf_posOf {i j : Fin (n / 2)} (hij : i ≠ j) : Disjoint (posOf (n := n) i) (posOf j) :=
  Finset.disjoint_left.2 fun l h1 h2 => hij (Fin.ext ((mem_posOf h1).symm.trans (mem_posOf h2)))

theorem notMem_posOf {i : Fin (n / 2)} (hi : i ∈ (restPairs k k').toFinset) : k ∉ posOf i ∧ k' ∉ posOf i := by
  rw [List.mem_toFinset, mem_restPairs] at hi
  exact ⟨fun h => hi.1 (mem_posOf h).symm, fun h => hi.2 (mem_posOf h).symm⟩

variable (hkk : k ≠ k') (x : Config n) (hS : spinSum x - spin (x a) - spin (x b) = S)
include hkk hS

theorem fibSum_mul_pair {M : Finset (Fin n)} (hM : MateSet M k k') {i : Fin (n / 2)}
    (hi : i ∈ (restPairs k k').toFinset) :
    fibSum k k' a b (fun σ => labProd x M σ * (1 + labProd x (posOf i) σ)) =
      fib k k' a b * (labelMoment ((n : ℝ) - 2) S M.card + labelMoment ((n : ℝ) - 2) S (M.card + 2)) := by
  have hd := disjoint_posOf hM hi
  obtain ⟨h1, h2⟩ := notMem_posOf hi
  have e : (fun σ => labProd x M σ * (1 + labProd x (posOf i) σ)) =
      fun σ => labProd x M σ + labProd x (M ∪ posOf i) σ := by
    funext σ
    rw [mul_add, mul_one, labProd_union x hd]
  rw [e, fibSum_add, fibSum_labProd hkk x hS M hM.notMem.1 hM.notMem.2,
    fibSum_labProd hkk x hS _ (by rw [Finset.mem_union, not_or]; exact ⟨hM.notMem.1, h1⟩)
      (by rw [Finset.mem_union, not_or]; exact ⟨hM.notMem.2, h2⟩),
    Finset.card_union_of_disjoint hd, card_posOf]
  ring

/-- The mean of a product of labels times twice the number of other gates with equal labels. -/
theorem fibSum_labProd_mul_eqOn (hn : Even n) (h : ¬ SamePair k k') {M : Finset (Fin n)} (hM : MateSet M k k') :
    fibSum k k' a b (fun σ => labProd x M σ * eqOn (restGates σ k k') x) =
      fib k k' a b * (((n : ℝ) - 2 - 2) / 2 *
        (labelMoment ((n : ℝ) - 2) S M.card + labelMoment ((n : ℝ) - 2) S (M.card + 2))) := by
  simp_rw [eqOn_restGates, Finset.mul_sum]
  rw [fibSum_sum, Finset.sum_congr rfl fun i hi => fibSum_mul_pair hkk x hS hM hi, Finset.sum_const, nsmul_eq_mul,
    card_restPairs hn h]
  ring

/-- The second moment. -/
theorem fibSum_labProd_mul_eqOn_sq (hn : Even n) (h : ¬ SamePair k k') {M : Finset (Fin n)} (hM : MateSet M k k') :
    fibSum k k' a b (fun σ => labProd x M σ * eqOn (restGates σ k k') x ^ 2) =
      fib k k' a b * (2 * (((n : ℝ) - 2 - 2) / 2) *
          (labelMoment ((n : ℝ) - 2) S M.card + labelMoment ((n : ℝ) - 2) S (M.card + 2)) +
        ((n : ℝ) - 2 - 2) / 2 * (((n : ℝ) - 2 - 2) / 2 - 1) *
          (labelMoment ((n : ℝ) - 2) S M.card + 2 * labelMoment ((n : ℝ) - 2) S (M.card + 2) +
            labelMoment ((n : ℝ) - 2) S (M.card + 4))) := by
  classical
  set P := (restPairs k k').toFinset with hP
  set m0 := labelMoment ((n : ℝ) - 2) S M.card
  set m2 := labelMoment ((n : ℝ) - 2) S (M.card + 2)
  set m4 := labelMoment ((n : ℝ) - 2) S (M.card + 4)
  have e : (fun σ => labProd x M σ * eqOn (restGates σ k k') x ^ 2) = fun σ =>
      ∑ i ∈ P, ∑ j ∈ P, labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf j) σ)) := by
    funext σ
    rw [eqOn_restGates, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hdiag : ∀ i ∈ P, fibSum k k' a b
      (fun σ => labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf i) σ))) =
        fib k k' a b * (2 * (m0 + m2)) := by
    intro i hi
    have h1 : (fun σ => labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf i) σ))) =
        fun σ => 2 * (labProd x M σ * (1 + labProd x (posOf i) σ)) := by
      funext σ
      have h2 : labProd x (posOf i) σ * labProd x (posOf i) σ = 1 := by
        unfold labProd
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ => spin_mul_self _
      linear_combination labProd x M σ * h2
    rw [h1, fibSum_const_mul, fibSum_mul_pair hkk x hS hM hi]
    ring
  have hoff : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → fibSum k k' a b
      (fun σ => labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf j) σ))) =
        fib k k' a b * (m0 + 2 * m2 + m4) := by
    intro i hi j hj hij
    obtain ⟨h3, h4⟩ := notMem_posOf hi
    have hM' : Disjoint (M ∪ posOf i) (posOf j) :=
      Finset.disjoint_union_left.2 ⟨disjoint_posOf hM hj, disjoint_posOf_posOf hij⟩
    obtain ⟨h5, h6⟩ := notMem_posOf hj
    have h1 : (fun σ => labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf j) σ))) =
        fun σ => labProd x M σ * (1 + labProd x (posOf i) σ) +
          (labProd x (M ∪ posOf j) σ + labProd x (M ∪ posOf i ∪ posOf j) σ) := by
      funext σ
      rw [← labProd_union x hM', ← labProd_union x (disjoint_posOf hM hi), ← labProd_union x (disjoint_posOf hM hj)]
      ring
    rw [h1, fibSum_add, fibSum_add, fibSum_mul_pair hkk x hS hM hi,
      fibSum_labProd hkk x hS (M ∪ posOf j) (by rw [Finset.mem_union, not_or]; exact ⟨hM.notMem.1, h5⟩)
        (by rw [Finset.mem_union, not_or]; exact ⟨hM.notMem.2, h6⟩),
      fibSum_labProd hkk x hS (M ∪ posOf i ∪ posOf j)
        (by rw [Finset.mem_union, Finset.mem_union, not_or, not_or]; exact ⟨⟨hM.notMem.1, h3⟩, h5⟩)
        (by rw [Finset.mem_union, Finset.mem_union, not_or, not_or]; exact ⟨⟨hM.notMem.2, h4⟩, h6⟩),
      Finset.card_union_of_disjoint hM', Finset.card_union_of_disjoint (disjoint_posOf hM hi),
      Finset.card_union_of_disjoint (disjoint_posOf hM hj), card_posOf, card_posOf]
    ring
  have hrow : ∀ i ∈ P, ∑ j ∈ P, fibSum k k' a b
      (fun σ => labProd x M σ * ((1 + labProd x (posOf i) σ) * (1 + labProd x (posOf j) σ))) =
        fib k k' a b * (2 * (m0 + m2)) + ((P.card : ℝ) - 1) * (fib k k' a b * (m0 + 2 * m2 + m4)) := by
    intro i hi
    rw [← Finset.add_sum_erase P _ hi, hdiag i hi,
      Finset.sum_congr rfl fun j hj => hoff i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.2 ⟨i, hi⟩),
      Nat.cast_one]
  rw [e, fibSum_sum]
  simp_rw [fibSum_sum]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hP, card_restPairs hn h]
  ring

end Moments

end StrongDesign
