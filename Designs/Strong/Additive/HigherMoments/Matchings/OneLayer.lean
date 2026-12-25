import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.KCopies.HilbertSchmidt.WindowGap
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step3RegionsToAll.TwoRegions
import RqcLean.Entropy.JensenShannon.Bounds
import RqcLean.Entropy.JensenShannon.Metric

/-!
# An independent edge against a fresh matching layer, and the gap of a random layer

A matching layer is applied to `w` as a product of idempotent-like contractions `T e`, one per edge of
`matchLayer σ`. The pair `g = (x, y)` of *positions* gives the edge `posEdge σ g = (σ x, σ y)`, which for a uniform
`g` is a uniform edge independent of the matching.

## Main results

* `matching_edge_compare`: for maps `T e` on any type, with a distance `dist` and a potential `Φ` such that
  `dist w (T e w)² ≤ Φ w − Φ (T e w)`, `T e` contracting, disjoint edges commuting and the defect `Φ w − Φ (T e w)`
  not increased by a disjoint `T f`: `n E dist(w_M, T_g w_M)² ≤ 162 E (Φ w − Φ w_M)`, for every pair of positions `g`.
  `matching_edge_compare_sum`: the same summed over all edges.
* `matching_edge_compare_qjs`: the instance for states, with the Jensen–Shannon divergence and `D(·‖E ρ)`.
* `matching_edge_compare_hs`: the instance for vectors, with the Hilbert–Schmidt norm.
* `matchLayer_gap`: under `PathGapGe q k γ`, a random matching layer has `E ‖P_M X‖² ≤ 162/(162 + γ) ‖X‖²` off the
  Haar range; `matchLayer_gap_avg`: `‖E P_M X − E X‖ ≤ 162/(162 + γ) ‖X − E X‖`.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Positions -/

/-- The edge of the sites at the positions `g` of the permutation `σ`. -/
def posEdge (σ : Equiv.Perm (Fin n)) (g : Edge n) : Edge n :=
  ⟨(σ g.1.1, σ g.1.2), fun h => g.2 (σ.injective h)⟩

theorem posEdge_mul (σ τ : Equiv.Perm (Fin n)) (g : Edge n) : posEdge (σ * τ) g = posEdge σ (posEdge τ g) := rfl

/-- The positions as a permutation of the edges. -/
def posEdgeEquiv (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := posEdge σ
  invFun := posEdge σ.symm
  left_inv g := by
    apply Subtype.ext
    simp [posEdge]
  right_inv g := by
    apply Subtype.ext
    simp [posEdge]

/-- Two distinct positions can be moved to any two others, fixing every position below `j` that they avoid. -/
theorem exists_perm_pair {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) (j : ℕ) (ha : j ≤ a.val) (hb : j ≤ b.val)
    (hx : j ≤ x.val) (hy : j ≤ y.val) :
    ∃ τ : Equiv.Perm (Fin n), τ a = x ∧ τ b = y ∧ ∀ z : Fin n, z.val < j → τ z = z := by
  have hne : ∀ z w : Fin n, z.val < j → j ≤ w.val → z ≠ w := fun z w hz hw h => by
    rw [h] at hz
    omega
  set τ1 := Equiv.swap a x with hτ1
  set b' := τ1 b with hb'
  have hb'x : x ≠ b' := by
    intro h
    have : τ1 a = τ1 b := by rw [hτ1, Equiv.swap_apply_left, ← hτ1, ← hb', ← h]
    exact hab (τ1.injective this)
  have hbj : j ≤ b'.val := by
    rw [hb', hτ1, Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨Equiv.swap b' y * τ1, ?_, ?_, fun z hz => ?_⟩
  · rw [Equiv.Perm.mul_apply, hτ1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'x hxy]
  · rw [Equiv.Perm.mul_apply, ← hb', Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, hτ1, Equiv.swap_apply_of_ne_of_ne (hne z a hz ha) (hne z x hz hx),
      Equiv.swap_apply_of_ne_of_ne (hne z b' hz hbj) (hne z y hz hy)]

/-! ## Permuting the blocks -/

/-- The position map of a permutation of the blocks `(2i, 2i + 1)`, `i < n/2`. -/
def blockFun (π : Equiv.Perm (Fin (n / 2))) (x : Fin n) : Fin n :=
  if h : x.val < 2 * (n / 2) then
    ⟨2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2, by
      have := (π ⟨x.val / 2, by omega⟩).isLt
      omega⟩
  else x

theorem blockFun_block (π : Equiv.Perm (Fin (n / 2))) (i : Fin (n / 2)) (e : ℕ) (he : e < 2) :
    blockFun π (⟨2 * i.val + e, by have := i.isLt; omega⟩ : Fin n) =
      ⟨2 * (π i).val + e, by have := (π i).isLt; omega⟩ := by
  have hi := i.isLt
  have h : 2 * i.val + e < 2 * (n / 2) := by omega
  have h2 : (⟨(2 * i.val + e) / 2, by omega⟩ : Fin (n / 2)) = i := Fin.ext (by simp only; omega)
  unfold blockFun
  rw [dite_eq_left h]
  apply Fin.ext
  simp only [h2]
  omega

theorem blockFun_blockFun (π ρ : Equiv.Perm (Fin (n / 2))) (h : ∀ i, π (ρ i) = i) (x : Fin n) :
    blockFun π (blockFun ρ x) = x := by
  by_cases hx : x.val < 2 * (n / 2)
  · have hi : x.val / 2 < n / 2 := by omega
    have e : x = ⟨2 * (⟨x.val / 2, hi⟩ : Fin (n / 2)).val + x.val % 2, by simp only; omega⟩ :=
      Fin.ext (by simp only; omega)
    conv_lhs => rw [e]
    rw [blockFun_block ρ _ _ (by omega), blockFun_block π _ _ (by omega)]
    apply Fin.ext
    simp only [h]
    omega
  · unfold blockFun
    simp [hx]

/-- The permutation of the positions given by a permutation of the blocks. -/
def blockPerm (π : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) where
  toFun := blockFun π
  invFun := blockFun π.symm
  left_inv x := blockFun_blockFun _ _ (fun i => π.symm_apply_apply i) x
  right_inv x := blockFun_blockFun _ _ (fun i => π.apply_symm_apply i) x

theorem matchGate_blockPerm (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n / 2))) (i : Fin (n / 2)) :
    matchGate (σ * blockPerm π) i = matchGate σ (π i) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact congrArg σ (blockFun_block π i 0 (by omega))
  · exact congrArg σ (blockFun_block π i 1 (by omega))

theorem not_touches_matchGate (σ : Equiv.Perm (Fin n)) {i j : Fin (n / 2)} (h : i ≠ j) :
    ¬ Touches (matchGate σ i) (matchGate σ j) := by
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold Touches matchGate
  simp only [σ.injective.eq_iff, Fin.mk.injEq]
  omega

/-! ## The general comparison -/

section Compare

variable {W : Type*} (T : Edge n → W → W)

/-- The maps of the gate list `l`, in firing order. -/
def runList (l : List (Edge n)) (w : W) : W := l.foldl (fun x e => T e x) w

/-- The state after the first `j` edges of the layer of `σ`. -/
def preState (σ : Equiv.Perm (Fin n)) (w : W) (j : ℕ) : W := runList T ((List.ofFn (matchGate σ)).take j) w

theorem preState_succ (σ : Equiv.Perm (Fin n)) (w : W) {j : ℕ} (hj : j < n / 2) :
    preState T σ w (j + 1) = T (matchGate σ ⟨j, hj⟩) (preState T σ w j) := by
  unfold preState runList
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.foldl_append]
  simp

theorem preState_top (σ : Equiv.Perm (Fin n)) (w : W) : preState T σ w (n / 2) = runList T (matchLayer σ) w := by
  unfold preState
  rw [matchLayer_eq_ofFn, List.take_of_length_le (by simp)]

theorem preState_congr (σ τ : Equiv.Perm (Fin n)) (w : W) (j : ℕ)
    (h : ∀ i : Fin (n / 2), i.val < j → matchGate σ i = matchGate τ i) : preState T σ w j = preState T τ w j := by
  unfold preState
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  rw [List.length_take] at h1
  exact h _ (lt_of_lt_of_le h1 (min_le_left _ _))

variable (dist : W → W → ℝ) (Φ : W → ℝ)

/-- **An independent edge against a fresh matching layer** (positions `g`). -/
theorem matching_edge_compare
    (hd0 : ∀ x y, 0 ≤ dist x y) (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hstep : ∀ e w, dist w (T e w) ^ 2 ≤ Φ w - Φ (T e w))
    (hcontr : ∀ e x y, dist (T e x) (T e y) ≤ dist x y)
    (hcomm : ∀ e f, ¬ Touches e f → ∀ w, T e (T f w) = T f (T e w))
    (hmono : ∀ e f, ¬ Touches e f → ∀ w, Φ (T f w) - Φ (T e (T f w)) ≤ Φ w - Φ (T e w))
    (w : W) (g : Edge n) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n),
        dist (runList T (matchLayer σ) w) (T (posEdge σ g) (runList T (matchLayer σ) w)) ^ 2 ≤
      162 * ∑ σ : Equiv.Perm (Fin n), (Φ w - Φ (runList T (matchLayer σ) w)) := by
  set m := n / 2 with hm
  set d : Edge n → W → ℝ := fun e x => Φ x - Φ (T e x) with hd
  have hdn : ∀ e x, 0 ≤ d e x := fun e x => (sq_nonneg _).trans (hstep e x)
  set a : ℕ → ℝ := fun j => if h : j < n / 2 then
    ∑ σ : Equiv.Perm (Fin n), d (matchGate σ ⟨j, h⟩) (preState T σ w j) else 0 with ha
  have haj : ∀ j (hj : j < n / 2), a j = ∑ σ : Equiv.Perm (Fin n), d (matchGate σ ⟨j, hj⟩) (preState T σ w j) :=
    fun j hj => by simp only [ha, dite_eq_left hj]
  have ha0 : ∀ j, 0 ≤ a j := by
    intro j
    simp only [ha]
    split_ifs
    · exact sum_nonneg fun σ _ => hdn _ _
    · exact le_rfl
  have hre : ∀ (τ : Equiv.Perm (Fin n)) (F : Equiv.Perm (Fin n) → ℝ), ∑ σ, F (σ * τ) = ∑ σ, F σ :=
    fun τ F => Equiv.sum_comp (Equiv.mulRight τ) F
  -- the total decrease
  have hD : ∑ j ∈ range (n / 2), a j =
      ∑ σ : Equiv.Perm (Fin n), (Φ w - Φ (runList T (matchLayer σ) w)) := by
    have h1 : ∀ σ : Equiv.Perm (Fin n), Φ w - Φ (runList T (matchLayer σ) w) =
        ∑ j ∈ range (n / 2), (Φ (preState T σ w j) - Φ (preState T σ w (j + 1))) := by
      intro σ
      rw [sum_range_sub' (fun j => Φ (preState T σ w j)), preState_top]
      simp [preState, runList]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [haj j hj']
    refine sum_congr rfl fun σ _ => ?_
    rw [preState_succ T σ w hj']
  -- the defects do not increase along the layer
  have hanti1 : ∀ j, j + 1 < n / 2 → a (j + 1) ≤ a j := by
    intro j hj
    have hj0 : j < n / 2 := by omega
    set π : Equiv.Perm (Fin (n / 2)) := Equiv.swap ⟨j, hj0⟩ ⟨j + 1, hj⟩ with hπ
    rw [haj _ hj, haj _ hj0, ← hre (blockPerm π)
      (fun σ => d (matchGate σ ⟨j, hj0⟩) (preState T σ w j))]
    refine sum_le_sum fun σ _ => ?_
    have h1 : matchGate (σ * blockPerm π) ⟨j, hj0⟩ = matchGate σ ⟨j + 1, hj⟩ := by
      rw [matchGate_blockPerm, hπ, Equiv.swap_apply_left]
    have h2 : preState T (σ * blockPerm π) w j = preState T σ w j := by
      refine preState_congr T _ _ w j fun i hi => ?_
      rw [matchGate_blockPerm, hπ, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => by have := congrArg Fin.val h; simp only at this; omega
      · exact fun h => by have := congrArg Fin.val h; simp only at this; omega
    rw [h1, h2, preState_succ T σ w hj0]
    refine hmono _ _ (not_touches_matchGate σ fun h => ?_) _
    have := congrArg Fin.val h
    simp only at this
    omega
  have hanti : ∀ j, j < n / 2 → ∀ i ≤ j, a j ≤ a i := by
    intro j hj i hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hanti1 j hj).trans (ih (by omega))
  have hcount : ∀ j, j < n / 2 → ((j : ℝ) + 1) * a j ≤ ∑ i ∈ range (n / 2), a i := by
    intro j hj
    have h1 : ∑ _i ∈ range (j + 1), a j ≤ ∑ i ∈ range (j + 1), a i :=
      sum_le_sum fun i hi => hanti j hj i (by have := mem_range.1 hi; omega)
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => ha0 i)
  -- the defect of a fresh pair of positions beyond the prefix
  have hsym : ∀ j (hj : j < n / 2) (h : Edge n), 2 * j ≤ h.1.1.val → 2 * j ≤ h.1.2.val →
      ∑ σ : Equiv.Perm (Fin n), d (posEdge σ h) (preState T σ w j) = a j := by
    intro j hj h h1 h2
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_perm_pair (n := n) (a := ⟨2 * j, by omega⟩) (b := ⟨2 * j + 1, by omega⟩)
      (x := h.1.1) (y := h.1.2) (fun e => by simp [Fin.ext_iff] at e) h.2 (2 * j) (by simp) (by simp) h1 h2
    rw [haj j hj, ← hre τ (fun σ => d (matchGate σ ⟨j, hj⟩) (preState T σ w j))]
    refine sum_congr rfl fun σ _ => ?_
    have e1 : matchGate (σ * τ) ⟨j, hj⟩ = posEdge σ h := by
      apply Subtype.ext
      exact Prod.ext (congrArg σ hτ1) (congrArg σ hτ2)
    have e2 : preState T (σ * τ) w j = preState T σ w j := by
      refine preState_congr T _ _ w j fun i hi => ?_
      apply Subtype.ext
      have hi' := i.isLt
      refine Prod.ext (congrArg σ (hτ3 ⟨2 * i.val, by omega⟩ (by simp only; omega)))
        (congrArg σ (hτ3 ⟨2 * i.val + 1, by omega⟩ (by simp only; omega)))
    rw [e1, e2]
  -- the blocks meeting `g`
  set x := g.1.1 with hx
  set y := g.1.2 with hy
  have hxy : x ≠ y := g.2
  set K : Finset (Fin (n / 2)) := univ.filter fun i => x.val / 2 = i.val ∨ y.val / 2 = i.val with hK
  set t := K.card with ht
  have ht2 : t ≤ 2 := by
    have h1 : (K.image fun i : Fin (n / 2) => i.val) ⊆ {x.val / 2, y.val / 2} := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      have := (mem_filter.1 hi).2
      simp only [mem_insert, mem_singleton]
      omega
    have h2 := card_le_card h1
    rw [card_image_of_injective _ Fin.val_injective] at h2
    exact h2.trans (card_le_two)
  have ht1 : 1 ≤ t := by
    have hxn := x.isLt
    have hyn := y.isLt
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    refine card_pos.2 ?_
    by_cases h : x.val < 2 * (n / 2)
    · exact ⟨⟨x.val / 2, by omega⟩, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
    · exact ⟨⟨y.val / 2, by omega⟩, mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩⟩
  have htm : t ≤ n / 2 := by
    have := card_le_univ K
    rwa [Fintype.card_fin] at this
  -- a permutation of the blocks moving them to the end
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin (n / 2)), ∀ i, π i ∈ K ↔ n / 2 - t ≤ i.val := by
    set S : Finset (Fin (n / 2)) := univ.filter fun i => n / 2 - t ≤ i.val with hS
    have hScard : S.card = K.card := by
      have h : S.image (fun i : Fin (n / 2) => i.val) = Ico (n / 2 - t) (n / 2) := by
        ext z
        simp only [hS, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, i.isLt⟩
        · exact fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩
      have h2 := congrArg card h
      rw [card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h2
      omega
    have hc : Fintype.card {i // i ∈ S} = Fintype.card {i // i ∈ K} := by
      rw [Fintype.card_coe, Fintype.card_coe, hScard]
    refine ⟨(Fintype.equivOfCardEq hc).extendSubtype, fun i => ?_⟩
    have hiS : i ∈ S ↔ n / 2 - t ≤ i.val := by simp [hS]
    rw [← hiS]
    constructor
    · exact fun h => by
        by_contra hi
        exact (Fintype.equivOfCardEq hc).extendSubtype_not_mem i hi h
    · exact fun h => (Fintype.equivOfCardEq hc).extendSubtype_mem i h
  set P := blockPerm π with hP
  set g' := posEdge P.symm g with hg'
  have hpos : ∀ z : Fin n, (∀ i : Fin (n / 2), z.val / 2 = i.val → i ∈ K) → 2 * (n / 2 - t) ≤ (P.symm z).val := by
    intro z hz
    by_cases h : z.val < 2 * (n / 2)
    · have hi : z.val / 2 < n / 2 := by omega
      set i : Fin (n / 2) := ⟨z.val / 2, hi⟩ with hidef
      have hiK : i ∈ K := hz i rfl
      have hge : n / 2 - t ≤ (π.symm i).val := (hπ _).1 (by rwa [π.apply_symm_apply])
      have e : z = ⟨2 * i.val + z.val % 2, by simp only [hidef]; omega⟩ := Fin.ext (by simp only [hidef]; omega)
      have hv : (P.symm z).val = 2 * (π.symm i).val + z.val % 2 := by
        show (blockFun π.symm z).val = _
        conv_lhs => rw [e]
        rw [blockFun_block π.symm i _ (by omega)]
      omega
    · have e : (P.symm z) = z := by
        show blockFun π.symm z = z
        unfold blockFun
        rw [dite_eq_right h]
      rw [e]
      omega
  have hg1 : 2 * (n / 2 - t) ≤ g'.1.1.val :=
    hpos x fun i hi => mem_filter.2 ⟨mem_univ _, Or.inl hi⟩
  have hg2 : 2 * (n / 2 - t) ≤ g'.1.2.val :=
    hpos y fun i hi => mem_filter.2 ⟨mem_univ _, Or.inr hi⟩
  set u : Equiv.Perm (Fin n) → W := fun σ => runList T (matchLayer σ) w with hu
  have huP : ∀ σ : Equiv.Perm (Fin n), u (σ * P) = u σ := by
    intro σ
    have h1 : matchLayer (σ * P) = List.ofFn (matchGate σ ∘ π) := by
      rw [matchLayer_eq_ofFn]
      congr 1
      funext i
      exact matchGate_blockPerm σ π i
    have h2 : (matchLayer (σ * P)).Perm (matchLayer σ) := by
      rw [h1, matchLayer_eq_ofFn σ]
      exact π.ofFn_comp_perm _
    refine List.Perm.foldl_eq' h2 (fun e he f hf z => ?_) w
    rw [h1, List.mem_ofFn] at he hf
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij
      rfl
    · exact hcomm _ _ (not_touches_matchGate σ fun h => hij (π.injective h).symm) z
  set G : Equiv.Perm (Fin n) → ℝ := fun σ => dist (u σ) (T (posEdge σ g') (u σ)) ^ 2 with hG
  have hsumG : ∑ σ : Equiv.Perm (Fin n), dist (u σ) (T (posEdge σ g) (u σ)) ^ 2 = ∑ σ, G σ := by
    rw [← hre P G]
    refine sum_congr rfl fun σ _ => ?_
    have e : posEdge (σ * P) g' = posEdge σ g := by
      apply Subtype.ext
      simp [hg', posEdge]
    simp only [hG, huP, e]
  -- the bound on one matching
  have hbase : ∀ σ : Equiv.Perm (Fin n), ∀ z : W,
      dist (u σ) (T (posEdge σ g') (u σ)) ≤ 2 * dist (u σ) z + dist z (T (posEdge σ g') z) := by
    intro σ z
    have h1 := htri (u σ) z (T (posEdge σ g') (u σ))
    have h2 := htri z (T (posEdge σ g') z) (T (posEdge σ g') (u σ))
    have h3 := hcontr (posEdge σ g') z (u σ)
    rw [hsymm z (u σ)] at h3
    linarith
  have hstepj : ∀ (σ : Equiv.Perm (Fin n)) (j : ℕ) (hj : j < n / 2),
      dist (preState T σ w j) (preState T σ w (j + 1)) ^ 2 ≤ d (matchGate σ ⟨j, hj⟩) (preState T σ w j) := by
    intro σ j hj
    rw [preState_succ T σ w hj]
    exact hstep _ _
  have htop : ∀ σ, u σ = preState T σ w (n / 2) := fun σ => (preState_top T σ w).symm
  have hmain : ∑ σ, G σ ≤ 27 * a (n / 2 - t) := by
    have hj0 : n / 2 - t < n / 2 := by omega
    have hfresh := hsym _ hj0 g' hg1 hg2
    rcases (show t = 1 ∨ t = 2 by omega) with h | h
    · have hlast : n / 2 - t + 1 = n / 2 := by omega
      have hb : ∀ σ, G σ ≤ 12 * d (matchGate σ ⟨n / 2 - t, hj0⟩) (preState T σ w (n / 2 - t)) +
          3 * d (posEdge σ g') (preState T σ w (n / 2 - t)) := by
        intro σ
        have h1 := hbase σ (preState T σ w (n / 2 - t))
        have h2 := hstepj σ _ hj0
        have h3 := hstep (posEdge σ g') (preState T σ w (n / 2 - t))
        rw [hlast, ← htop, hsymm] at h2
        have h4 := pow_le_pow_left₀ (hd0 _ _) h1 2
        simp only [hG, hd] at h2 ⊢
        nlinarith [sq_nonneg (2 * dist (u σ) (preState T σ w (n / 2 - t)) -
          2 * dist (preState T σ w (n / 2 - t)) (T (posEdge σ g') (preState T σ w (n / 2 - t))))]
      refine (sum_le_sum fun σ _ => hb σ).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hfresh, ← haj _ hj0]
      linarith [ha0 (n / 2 - t)]
    · have hj1 : n / 2 - t + 1 < n / 2 := by omega
      have hlast : n / 2 - t + 1 + 1 = n / 2 := by omega
      have hb : ∀ σ, G σ ≤ 12 * d (matchGate σ ⟨n / 2 - t, hj0⟩) (preState T σ w (n / 2 - t)) +
          12 * d (matchGate σ ⟨n / 2 - t + 1, hj1⟩) (preState T σ w (n / 2 - t + 1)) +
          3 * d (posEdge σ g') (preState T σ w (n / 2 - t)) := by
        intro σ
        have h1 := hbase σ (preState T σ w (n / 2 - t))
        have h2 := hstepj σ _ hj0
        have h2' := hstepj σ _ hj1
        have h3 := hstep (posEdge σ g') (preState T σ w (n / 2 - t))
        rw [hlast, ← htop] at h2'
        have htr := htri (u σ) (preState T σ w (n / 2 - t + 1)) (preState T σ w (n / 2 - t))
        rw [hsymm (u σ) (preState T σ w (n / 2 - t + 1)),
          hsymm (preState T σ w (n / 2 - t + 1)) (preState T σ w (n / 2 - t))] at htr
        set δ1 := dist (preState T σ w (n / 2 - t)) (preState T σ w (n / 2 - t + 1)) with hδ1
        set δ2 := dist (preState T σ w (n / 2 - t + 1)) (u σ) with hδ2
        set δ0 := dist (preState T σ w (n / 2 - t)) (T (posEdge σ g') (preState T σ w (n / 2 - t))) with hδ0
        have h5 : dist (u σ) (T (posEdge σ g') (u σ)) ≤ 2 * (δ1 + δ2) + δ0 := by
          have : dist (u σ) (preState T σ w (n / 2 - t)) ≤ δ1 + δ2 := by
            linarith
          linarith
        have h4 := pow_le_pow_left₀ (hd0 _ _) h5 2
        simp only [hG, hd] at h2 h2' ⊢
        nlinarith [sq_nonneg (2 * δ1 - 2 * δ2), sq_nonneg (2 * δ1 - δ0), sq_nonneg (2 * δ2 - δ0)]
      refine (sum_le_sum fun σ _ => hb σ).trans ?_
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hfresh, ← haj _ hj0, ← haj _ hj1]
      linarith [hanti1 _ hj1, ha0 (n / 2 - t)]
  have hj0 : n / 2 - t < n / 2 := by omega
  have hc := hcount _ hj0
  rw [hD] at hc
  have hnm : (n : ℝ) ≤ 6 * (((n / 2 - t : ℕ) : ℝ) + 1) := by
    have : n ≤ 6 * (n / 2 - t + 1) := by omega
    exact_mod_cast this
  rw [hsumG]
  calc (n : ℝ) * ∑ σ, G σ ≤ (n : ℝ) * (27 * a (n / 2 - t)) :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ ≤ (6 * (((n / 2 - t : ℕ) : ℝ) + 1)) * (27 * a (n / 2 - t)) :=
        mul_le_mul_of_nonneg_right hnm (mul_nonneg (by norm_num) (ha0 _))
    _ = 162 * ((((n / 2 - t : ℕ) : ℝ) + 1) * a (n / 2 - t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by norm_num)

/-- The number of ordered pairs of distinct sites. -/
theorem card_edge (n : ℕ) : (Fintype.card (Edge n) : ℝ) = n * ((n : ℝ) - 1) := by
  have h : Fintype.card (Edge n) = n * n - n := by
    rw [Fintype.card_subtype_compl]
    congr 1
    · simp
    · rw [Fintype.card_of_subtype (univ.image fun i : Fin n => (i, i))]
      · rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_univ, Fintype.card_fin]
      · rintro ⟨a, b⟩
        simp
  rw [h, Nat.cast_sub (Nat.le_mul_self n)]
  push_cast
  ring

/-- `matching_edge_compare` summed over all edges. -/
theorem matching_edge_compare_sum
    (hd0 : ∀ x y, 0 ≤ dist x y) (hsymm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hstep : ∀ e w, dist w (T e w) ^ 2 ≤ Φ w - Φ (T e w))
    (hcontr : ∀ e x y, dist (T e x) (T e y) ≤ dist x y)
    (hcomm : ∀ e f, ¬ Touches e f → ∀ w, T e (T f w) = T f (T e w))
    (hmono : ∀ e f, ¬ Touches e f → ∀ w, Φ (T f w) - Φ (T e (T f w)) ≤ Φ w - Φ (T e w))
    (w : W) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑ h : Edge n,
        dist (runList T (matchLayer σ) w) (T h (runList T (matchLayer σ) w)) ^ 2 ≤
      162 * (n * ((n : ℝ) - 1)) * ∑ σ : Equiv.Perm (Fin n), (Φ w - Φ (runList T (matchLayer σ) w)) := by
  have h1 : ∑ σ : Equiv.Perm (Fin n), ∑ h : Edge n,
        dist (runList T (matchLayer σ) w) (T h (runList T (matchLayer σ) w)) ^ 2 =
      ∑ g : Edge n, ∑ σ : Equiv.Perm (Fin n),
        dist (runList T (matchLayer σ) w) (T (posEdge σ g) (runList T (matchLayer σ) w)) ^ 2 := by
    rw [sum_comm (s := (univ : Finset (Edge n)))]
    refine sum_congr rfl fun σ _ => ?_
    exact (Equiv.sum_comp (posEdgeEquiv σ) fun h =>
      dist (runList T (matchLayer σ) w) (T h (runList T (matchLayer σ) w)) ^ 2).symm
  rw [h1, mul_sum]
  refine (sum_le_sum fun g _ => matching_edge_compare T dist Φ hd0 hsymm htri hstep hcontr hcomm hmono
    w g).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, card_edge]
  ring

end Compare

/-! ## The two instances -/

section Instances

variable {q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

theorem runList_gateCE (l : List (Edge n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    runList (fun e => ⇑(gateCE (q := q) p p' α e)) l X = chanList p p' α l X := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => exact ih _

/-- **An independent edge, for states.** `n E JS(ρ_M, E_g ρ_M) ≤ 162 E (D(ρ‖Eρ) − D(ρ_M‖Eρ))`, where
`ρ_M = chanList (matchLayer σ) ρ` and `E = haarCE`. -/
theorem matching_edge_compare_qjs {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (g : Edge n) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), Rqc.qjs (chanList p p' α (matchLayer σ) ρ)
        (gateCE p p' α (posEdge σ g) (chanList p p' α (matchLayer σ) ρ)) ≤
      162 * ∑ σ : Equiv.Perm (Fin n), (Rqc.Drel ρ (haarCE p p' α ρ) -
        Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ)) := by
  let W := {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ // X.PosDef ∧ X.trace.re = 1}
  have hE := fun e : Edge n => isCondExp_gateCE (q := q) p p' α e
  let T : Edge n → W → W := fun e X => ⟨gateCE p p' α e X.1, (hE e).posDef X.2.1, by
    rw [(hE e).trace]; exact X.2.2⟩
  let dist : W → W → ℝ := fun X Y => Real.sqrt (Rqc.qjs X.1 Y.1)
  let Φ : W → ℝ := fun X => Rqc.Drel X.1 (haarCE p p' α X.1)
  have hq0 : ∀ X Y : W, 0 ≤ Rqc.qjs X.1 Y.1 := fun X Y =>
    Rqc.qjs_nonneg_of_trace_re_eq X.2.1 Y.2.1 (by rw [X.2.2, Y.2.2])
  have hchain : ∀ (e : Edge n) (X : W), Φ X - Φ (T e X) = Rqc.Drel X.1 (gateCE p p' α e X.1) := by
    intro e X
    have h := (hE e).Drel_chain' X.1 (haarCE p p' α X.1)
    rw [gateCE_haarCE] at h
    show Rqc.Drel X.1 (haarCE p p' α X.1) -
      Rqc.Drel (gateCE p p' α e X.1) (haarCE p p' α (gateCE p p' α e X.1)) = _
    rw [haarCE_gateCE]
    linarith
  have hrun : ∀ (l : List (Edge n)) (X : W), (runList T l X).1 = chanList p p' α l X.1 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons e l ih => exact fun X => ih (T e X)
  have key := matching_edge_compare T dist Φ (fun _ _ => Real.sqrt_nonneg _)
    (fun X Y => by simp only [dist, Rqc.qjs_comm])
    (fun X Y Z => Rqc.sqrt_qjs_triangle X.2.1 Y.2.1 Z.2.1)
    (fun e X => by
      rw [hchain]
      simp only [dist]
      rw [Real.sq_sqrt (hq0 _ _)]
      have h := Rqc.two_mul_qjs_le_Drel X.2.1 (T e X).2.1 (by rw [X.2.2, (T e X).2.2])
      have h0 := hq0 X (T e X)
      change Rqc.qjs X.1 (gateCE p p' α e X.1) ≤ _
      change 2 * Rqc.qjs X.1 (gateCE p p' α e X.1) ≤ _ at h
      change 0 ≤ Rqc.qjs X.1 (gateCE p p' α e X.1) at h0
      linarith)
    (fun e X Y => Real.sqrt_le_sqrt (Rqc.qjs_map_le_of_unital (gateCE p p' α e) (hE e).posSemidef
      (hE e).trace (hE e).map_one X.2.1 Y.2.1))
    (fun e f h X => Subtype.ext (gateCE_comm p p' α h X.1))
    (fun e f h X => by
      rw [hchain, hchain]
      change Rqc.Drel (gateCE p p' α f X.1) (gateCE p p' α e (gateCE p p' α f X.1)) ≤ _
      rw [gateCE_comm p p' α h]
      exact (hE f).Drel_le X.2.1 ((hE e).posDef X.2.1))
    ⟨ρ, hρ, htr⟩ g
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr 1
    refine sum_congr rfl fun σ _ => ?_
    simp only [dist]
    rw [Real.sq_sqrt (hq0 _ _)]
    simp only [T, hrun]
  · congr 1
    refine sum_congr rfl fun σ _ => ?_
    simp only [Φ, hrun, haarCE_chanList]

/-- **An independent edge, for vectors.** `n E ‖(1 − P_g) P_M X‖² ≤ 162 E (‖X‖² − ‖P_M X‖²)`, summed over `g`. -/
theorem matching_edge_compare_hs (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑ h : Edge n,
        hsN (chanList p p' α (matchLayer σ) X - gateCE p p' α h (chanList p p' α (matchLayer σ) X)) ≤
      162 * (n * ((n : ℝ) - 1)) *
        ∑ σ : Equiv.Perm (Fin n), (hsN X - hsN (chanList p p' α (matchLayer σ) X)) := by
  have hE := fun e : Edge n => isCondExp_gateCE (q := q) p p' α e
  have key := matching_edge_compare_sum (W := Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (fun e => ⇑(gateCE (q := q) p p' α e)) (fun Y Z => hsNorm (Y - Z)) hsN
    (fun _ _ => hsNorm_nonneg _)
    (fun Y Z => by
      rw [← neg_sub Z Y]
      unfold hsNorm hsN
      rw [conjTranspose_neg, neg_mul_neg])
    (fun Y Z V => by
      have h := hsNorm_add_le (Y - Z) (Z - V)
      rwa [sub_add_sub_cancel] at h)
    (fun e Y => by
      rw [hsNorm_sq, hsN_pythagoras (hE e) Y]
      linarith)
    (fun e Y Z => by
      rw [← map_sub]
      exact Real.sqrt_le_sqrt (hsN_map_le (hE e) _))
    (fun e f h Y => gateCE_comm p p' α h Y)
    (fun e f h Y => by
      have h1 := hsN_pythagoras (hE e) Y
      have h2 := hsN_pythagoras (hE e) (gateCE p p' α f Y)
      have h3 : hsN (gateCE p p' α f Y - gateCE p p' α e (gateCE p p' α f Y)) ≤
          hsN (Y - gateCE p p' α e Y) := by
        rw [gateCE_comm p p' α h, ← map_sub]
        exact hsN_map_le (hE f) _
      linarith)
    X
  simp only [runList_gateCE, hsNorm_sq] at key
  exact key

end Instances

/-! ## The gap of a random layer -/

section Gap

variable {q p p' k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A sum over all placements of two distinct positions is a multiple of the sum over the edges. -/
theorem card_edge_mul_sum_posEdge (F : Edge n → ℝ) (g : Edge n) :
    (n : ℝ) * ((n : ℝ) - 1) * ∑ τ : Equiv.Perm (Fin n), F (posEdge τ g) =
      (n.factorial : ℝ) * ∑ h : Edge n, F h := by
  have hsame : ∀ g' : Edge n, ∑ τ : Equiv.Perm (Fin n), F (posEdge τ g') =
      ∑ τ : Equiv.Perm (Fin n), F (posEdge τ g) := by
    intro g'
    obtain ⟨ρ, h1, h2, -⟩ := exists_perm_pair (n := n) (a := g.1.1) (b := g.1.2) (x := g'.1.1) (y := g'.1.2)
      g.2 g'.2 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have e : posEdge ρ g = g' := Subtype.ext (Prod.ext h1 h2)
    rw [← e]
    exact Equiv.sum_comp (Equiv.mulRight ρ) fun τ => F (posEdge τ g)
  have h1 : ∑ g' : Edge n, ∑ τ : Equiv.Perm (Fin n), F (posEdge τ g') =
      (n.factorial : ℝ) * ∑ h : Edge n, F h := by
    rw [sum_comm]
    have : ∀ τ : Equiv.Perm (Fin n), ∑ g' : Edge n, F (posEdge τ g') = ∑ h : Edge n, F h := fun τ =>
      Equiv.sum_comp (posEdgeEquiv τ) F
    rw [sum_congr rfl fun τ _ => this τ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← h1, sum_congr rfl fun g' _ => hsame g', sum_const, card_univ, nsmul_eq_mul, card_edge]

/-- **The gap of a random matching layer.** Off the Haar range, `E ‖P_M X‖² ≤ 162/(162 + γ) ‖X‖²`. -/
theorem matchLayer_gap {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) X) ≤
      162 / (162 + γ) * ∑ _σ : Equiv.Perm (Fin n), hsN X := by
  set u : Equiv.Perm (Fin n) → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    fun σ => chanList p p' α (matchLayer σ) X with hu
  set f : Equiv.Perm (Fin n) → Edge n → ℝ := fun σ h => hsN (u σ - gateCE p p' α h (u σ)) with hf
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  set g0 : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun h => by simp [Fin.ext_iff] at h⟩ with hg0
  -- the path gap along a uniform order of the sites
  have hpath : ∀ (σ τ : Equiv.Perm (Fin n)), γ * hsN (u σ) ≤
      ∑ i : Fin (n - 1), f σ (posEdge τ (pathEdge n i)) := by
    intro σ τ
    set s : Fin n ↪ Fin n := τ.toEmbedding with hs
    have hR : ∀ x : Fin n, x ∈ (univ : Finset (Fin n)) ↔ ∃ j, s j = x := fun x => by
      simp only [mem_univ, true_iff]
      exact ⟨τ.symm x, τ.apply_symm_apply x⟩
    have h := hsGap_blockTwirl s p p' α hgap hr hpk hn
      (fun i => (parRepA p p' α).comp (gateRep (blockEdge s i))) (fun i v => rfl) (u σ)
    rw [← regionCE_eq_blockTwirl s hR p p' α, ← haarCE_eq_regionCE_univ] at h
    have h0 : haarCE p p' α (u σ) = 0 := by
      simp only [hu]
      rw [haarCE_chanList, hX]
    rw [h0, sub_zero] at h
    refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    exact hsF_eq (isCondExp_gateCE p p' α _) (u σ)
  have hedge : ∀ i : Fin (n - 1), (n : ℝ) * ((n : ℝ) - 1) *
      ∑ τ : Equiv.Perm (Fin n), ∑ σ, f σ (posEdge τ (pathEdge n i)) =
        (n.factorial : ℝ) * ∑ σ, ∑ h : Edge n, f σ h := by
    intro i
    rw [card_edge_mul_sum_posEdge (fun h => ∑ σ, f σ h) (pathEdge n i), sum_comm]
  have hcmp := matching_edge_compare_hs (q := q) (p := p) (p' := p') (α := α) X
  set S := ∑ σ, hsN (u σ) with hS
  set F := ∑ σ, ∑ h : Edge n, f σ h with hF
  set D := ∑ σ : Equiv.Perm (Fin n), (hsN X - hsN (u σ)) with hD
  have hcmp' : (n : ℝ) * F ≤ 162 * (n * ((n : ℝ) - 1)) * D := hcmp
  have hF2 : F ≤ 162 * ((n : ℝ) - 1) * D :=
    le_of_mul_le_mul_left (hcmp'.trans_eq (by ring)) hn0
  -- sum the path inequality
  have h1 : γ * ((n.factorial : ℝ) * S) ≤ ∑ i : Fin (n - 1), ∑ τ : Equiv.Perm (Fin n), ∑ σ,
      f σ (posEdge τ (pathEdge n i)) := by
    have h2 : ∑ τ : Equiv.Perm (Fin n), ∑ σ, γ * hsN (u σ) = γ * ((n.factorial : ℝ) * S) := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← hS]
      ring
    rw [← h2]
    refine (sum_le_sum fun τ _ => sum_le_sum fun σ _ => hpath σ τ).trans_eq ?_
    rw [sum_congr rfl fun τ _ => sum_comm (s := (univ : Finset (Equiv.Perm (Fin n))))
      (t := (univ : Finset (Fin (n - 1)))) (f := fun σ i => f σ (posEdge τ (pathEdge n i))), sum_comm]
  have h3 : (n : ℝ) * ((n : ℝ) - 1) * (γ * ((n.factorial : ℝ) * S)) ≤
      ((n : ℝ) - 1) * ((n.factorial : ℝ) * F) := by
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hn0.le hn1.le)).trans_eq ?_
    rw [mul_sum, sum_congr rfl fun i _ => hedge i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h4 : (n : ℝ) * (γ * S) ≤ F := by
    have : ((n : ℝ) - 1) * (n.factorial : ℝ) * ((n : ℝ) * (γ * S)) ≤
        ((n : ℝ) - 1) * (n.factorial : ℝ) * F := by
      refine le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring))
    exact le_of_mul_le_mul_left this (mul_pos hn1 hfac)
  have hD0 : 0 ≤ D := by
    refine sum_nonneg fun σ _ => ?_
    have : hsN (u σ) ≤ hsN X := by
      have key : ∀ (l : List (Edge n)) (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
          hsN (chanList p p' α l Y) ≤ hsN Y := by
        intro l
        induction l with
        | nil => exact fun _ => le_rfl
        | cons e l ih => exact fun Y => (ih _).trans (hsN_map_le (isCondExp_gateCE p p' α e) Y)
      exact key _ X
    linarith
  have h5 : γ * S ≤ 162 * D := by
    have : (n : ℝ) * (γ * S) ≤ (n : ℝ) * (162 * D) := by
      refine h4.trans (hF2.trans ?_)
      nlinarith
    exact le_of_mul_le_mul_left this hn0
  have h6 : D = (∑ _σ : Equiv.Perm (Fin n), hsN X) - S := by rw [hD, sum_sub_distrib]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  rw [h6] at h5
  linarith

/-! ### The averaged layer as an operator -/

/-- The averaged layer `X ↦ E_M P_M X`. -/
def layerAvg (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), chanList p p' α (matchLayer σ) X

theorem re_trace_conjTranspose_gateCE (e : Edge n)
    (Y X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ((gateCE p p' α e Y)ᴴ * X).trace = (Yᴴ * gateCE p p' α e X).trace := by
  have hE := isCondExp_gateCE (q := q) p p' α e
  rw [← hE.map_conjTranspose, hE.trace_mul]

/-- `⟨Y, P_l X⟩ = ⟨P_l Y, P_l X⟩` for a list of pairwise disjoint gates. -/
theorem trace_chanList_adjoint (l : List (Edge n)) (hl : l.Pairwise fun e f => ¬ Touches e f)
    (Y X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (Yᴴ * chanList p p' α l X).trace = ((chanList p p' α l Y)ᴴ * chanList p p' α l X).trace := by
  induction l generalizing X Y with
  | nil => rfl
  | cons e l ih =>
    rw [List.pairwise_cons] at hl
    have hcomm : ∀ Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
        chanList p p' α l (gateCE p p' α e Z) = gateCE p p' α e (chanList p p' α l Z) := fun Z =>
      (gateCE_comm_chanList p p' α hl.1 Z).symm ▸ rfl
    show (Yᴴ * chanList p p' α l (gateCE p p' α e X)).trace =
      ((chanList p p' α l (gateCE p p' α e Y))ᴴ * chanList p p' α l (gateCE p p' α e X)).trace
    rw [ih hl.2, hcomm, hcomm, re_trace_conjTranspose_gateCE,
      (isCondExp_gateCE (q := q) p p' α e).idem, ← re_trace_conjTranspose_gateCE]

theorem pairwise_matchLayer (σ : Equiv.Perm (Fin n)) :
    (matchLayer σ).Pairwise fun e f => ¬ Touches e f := by
  rw [matchLayer_eq_ofFn, List.pairwise_ofFn]
  exact fun i j hij => not_touches_matchGate σ hij.ne

/-- `⟨Y, E_M P_M Z⟩ = E_M ⟨P_M Y, P_M Z⟩`. -/
theorem re_trace_mul_layerAvg (Y Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    (Yᴴ * layerAvg p p' α Z).trace.re = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ((chanList p p' α (matchLayer σ) Y)ᴴ * chanList p p' α (matchLayer σ) Z).trace.re := by
  have h2 : (Yᴴ * layerAvg p p' α Z).trace = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin n),
      ((chanList p p' α (matchLayer σ) Y)ᴴ * chanList p p' α (matchLayer σ) Z).trace := by
    have e : ((n.factorial : ℂ))⁻¹ = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    unfold layerAvg
    rw [e, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum]
    exact congrArg _ (sum_congr rfl fun σ _ => trace_chanList_adjoint _ (pairwise_matchLayer σ) Y Z)
  rw [h2, Complex.re_ofReal_mul, Complex.re_sum]

theorem two_mul_re_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℝ} (hκ : 0 < κ) (Y V : Matrix ι ι ℂ) :
    2 * (Yᴴ * V).trace.re ≤ κ⁻¹ * hsN Y + κ * hsN V := by
  have h := hsN_nonneg (Y - ((κ : ℝ) : ℂ) • V)
  have hsw : (Vᴴ * Y).trace.re = (Yᴴ * V).trace.re := by
    have : (Vᴴ * Y) = (Yᴴ * V)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [this, trace_conjTranspose]
    exact Complex.conj_re _
  have hexp : hsN (Y - ((κ : ℝ) : ℂ) • V) = hsN Y - 2 * κ * (Yᴴ * V).trace.re + κ ^ 2 * hsN V := by
    unfold hsN
    rw [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul]
    simp only [trace_sub, trace_smul, Complex.sub_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hsw]
    ring
  rw [hexp] at h
  have h' := mul_nonneg (inv_nonneg.2 hκ.le) h
  have e : κ⁻¹ * (hsN Y - 2 * κ * (Yᴴ * V).trace.re + κ ^ 2 * hsN V) =
      κ⁻¹ * hsN Y - 2 * (Yᴴ * V).trace.re + κ * hsN V := by
    have := hκ.ne'
    field_simp
  linarith

theorem layerAvg_sub_haarCE (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    layerAvg p p' α X - haarCE p p' α X = layerAvg p p' α (X - haarCE p p' α X) := by
  have hfix : ∀ (l : List (Edge n)), chanList p p' α l (haarCE p p' α X) = haarCE p p' α X := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      show chanList p p' α l (gateCE p p' α e (haarCE p p' α X)) = _
      rw [gateCE_haarCE, ih]
  have h : ((n.factorial : ℂ))⁻¹ • ∑ _σ : Equiv.Perm (Fin n), haarCE p p' α X = haarCE p p' α X := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos n).ne'), one_smul]
  unfold layerAvg
  simp only [map_sub, hfix, sum_sub_distrib, smul_sub]
  rw [h]

/-- **The gap of the averaged layer**: `‖E_M P_M X − E X‖ ≤ 162/(162 + γ) ‖X − E X‖`. -/
theorem matchLayer_gap_avg {γ : ℝ} (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (layerAvg p p' α X - haarCE p p' α X) ≤ (162 / (162 + γ)) ^ 2 * hsN (X - haarCE p p' α X) := by
  have hκ0 : (0 : ℝ) < 162 / (162 + γ) := div_pos (by norm_num) (by linarith)
  have hZ0 : haarCE p p' α (X - haarCE p p' α X) = 0 := by
    rw [map_sub, (isCondExp_haarCE p p' α).idem, sub_self]
  rw [layerAvg_sub_haarCE]
  generalize X - haarCE p p' α X = Z at hZ0 ⊢
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hA0 : haarCE p p' α (layerAvg p p' α Z) = 0 := by
    unfold layerAvg
    rw [map_smul, map_sum]
    simp only [haarCE_chanList, hZ0, sum_const_zero, smul_zero]
  have h1 : hsN (layerAvg p p' α Z) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ((chanList p p' α (matchLayer σ) (layerAvg p p' α Z))ᴴ * chanList p p' α (matchLayer σ) Z).trace.re :=
    re_trace_mul_layerAvg _ _
  generalize layerAvg p p' α Z = A at h1 hA0 ⊢
  have hcard : ∀ c : ℝ, (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), c = c := by
    intro c
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hfac.ne', one_mul]
  have hg : ∀ V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α V = 0 →
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) V) ≤
        162 / (162 + γ) * hsN V := by
    intro V hV
    have h := mul_le_mul_of_nonneg_left (matchLayer_gap (α := α) hγ hgap hr hpk hn hV) (inv_nonneg.2 hfac.le)
    rwa [mul_left_comm, hcard] at h
  have h6 := mul_le_mul_of_nonneg_left (sum_le_sum fun σ (_ : σ ∈ univ) =>
    two_mul_re_trace_le hκ0 (chanList p p' α (matchLayer σ) A) (chanList p p' α (matchLayer σ) Z))
    (inv_nonneg.2 hfac.le)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h6
  have h10 := mul_le_mul_of_nonneg_left (hg A hA0) (inv_nonneg.2 hκ0.le)
  have h11 := mul_le_mul_of_nonneg_left (hg Z hZ0) hκ0.le
  rw [inv_mul_cancel_left₀ hκ0.ne'] at h10
  have e2 : 162 / (162 + γ) * (162 / (162 + γ) * hsN Z) = (162 / (162 + γ)) ^ 2 * hsN Z := by ring
  rw [e2] at h11
  have h12 : 2 * hsN A ≤ hsN A + (162 / (162 + γ)) ^ 2 * hsN Z := by
    calc 2 * hsN A = _ := by rw [h1, mul_left_comm]
      _ ≤ _ := h6
      _ = _ := by rw [mul_add, mul_left_comm, mul_left_comm (n.factorial : ℝ)⁻¹ (162 / (162 + γ))]
      _ ≤ _ := add_le_add h10 h11
  linarith

end Gap

end StrongKDesign

end
