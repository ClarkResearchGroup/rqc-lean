import PathGap.Qubit.Defs

/-!
# Averages over Clifford layers on functions of labels

The averages `edgeAvg i` and `layerAvg ℓ` of `PathGap/Qubit/Defs.lean`, and their action on the indicator functions of
the labels that are supported on a given set of sites. See Section 6 of Z. Dong and X. Fan, arXiv:2609.40164.

The inner product of two functions `f, g` of labels is `f ⬝ᵥ g = ∑ p, f p * g p`.

## Main results

* `edgeAvg_dot`, `layerAvg_dot`: the averages are symmetric; `edgeAvg_idem`, `layerAvg_idem`: they are idempotent;
* `edgeAvg_eq_self_iff`, `layerAvg_eq_self_iff`: their fixed points are the functions that are invariant under the
  transvections of the edge, or of the edges of the layer; `BlockInvariant.layerAvg_eq`;
* `labelInd I`, `siteInd I`: the indicator functions of the labels, and of the nonzero labels, supported on `I`;
  `labelInd_dot`, `siteInd_dot`: their inner products are `4 ^ |I ∩ J|` and `4 ^ |I ∩ J| - 1`;
* `edgeAvg_labelInd_of_iff`, `edgeAvg_labelInd_of_not_iff`: the average of an indicator function over an edge;
* `layerAvg_word_none`, `layerAvg_word_left`, `layerAvg_word_right`, `layerAvg_word_both`: the average of the words
  `word a b`. An end of the interval that lies in the interior of an edge moves by one site in both directions,
  with weight `2 / 5` each;
* `wordSpan n ℓ`: the span of the words whose ends lie between the blocks of the layer `ℓ`; `layerAvg_mem_wordSpan`:
  the average over the other layer maps it to the span for the other layer;
* `blockInvariant_siteInd`, `BlockInvariant.mem_span_siteInd`: the block invariant functions that vanish at `0` are the
  linear combinations of the functions `siteInd I` for unions `I` of blocks;
* `exists_wordSpan_decomp`: orthogonal decomposition of a function along `wordSpan n ℓ`, compatible with the averages;
* `centered_dot`, `layerAvg_centered`, `centered_word_full`: subtraction of the mean over the nonzero labels.
-/

open Matrix Rqc Rqc.PauliLabel

noncomputable section

namespace PathGap.Qubit

variable {n : ℕ}

/-! ## Labels of an edge -/

/-- Labels of Pauli strings on the two sites of an edge. -/
abbrev EdgeLabel := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)

/-- The restriction of a label to an edge. -/
def edgeVal (i : Fin (n - 1)) (p : PauliLabel n) : EdgeLabel := (p (siteL i), p (siteR i))

theorem siteL_ne_siteR' (i : Fin (n - 1)) : siteL i ≠ siteR i := by
  intro h; have := congrArg Fin.val h; simp [siteL, siteR] at this

@[simp] theorem setEdge_siteL (i : Fin (n - 1)) (p : PauliLabel n) (w : EdgeLabel) :
    setEdge i p w (siteL i) = w.1 := by
  simp [setEdge, Function.update_of_ne (siteL_ne_siteR' i)]

@[simp] theorem setEdge_siteR (i : Fin (n - 1)) (p : PauliLabel n) (w : EdgeLabel) :
    setEdge i p w (siteR i) = w.2 := by
  simp [setEdge]

theorem setEdge_off {i : Fin (n - 1)} (p : PauliLabel n) (w : EdgeLabel) {k : Fin n} (hL : k ≠ siteL i)
    (hR : k ≠ siteR i) : setEdge i p w k = p k := by
  simp [setEdge, Function.update_of_ne hL, Function.update_of_ne hR]

/-- Two labels are equal if they agree on an edge and off the edge. -/
theorem label_ext_edge (i : Fin (n - 1)) {p q : PauliLabel n} (h : edgeVal i p = edgeVal i q)
    (h' : ∀ k, k ≠ siteL i → k ≠ siteR i → p k = q k) : p = q := by
  funext k
  by_cases hL : k = siteL i
  · subst hL; exact congrArg Prod.fst h
  by_cases hR : k = siteR i
  · subst hR; exact congrArg Prod.snd h
  exact h' k hL hR

@[simp] theorem edgeVal_setEdge (i : Fin (n - 1)) (p : PauliLabel n) (w : EdgeLabel) :
    edgeVal i (setEdge i p w) = w := by
  simp [edgeVal]

@[simp] theorem setEdge_edgeVal (i : Fin (n - 1)) (p : PauliLabel n) : setEdge i p (edgeVal i p) = p :=
  label_ext_edge i (by simp) fun _ hL hR => setEdge_off _ _ hL hR

@[simp] theorem setEdge_setEdge (i : Fin (n - 1)) (p : PauliLabel n) (w w' : EdgeLabel) :
    setEdge i (setEdge i p w) w' = setEdge i p w' :=
  label_ext_edge i (by simp) fun _ hL hR => by simp only [setEdge_off _ _ hL hR]

/-- Exchange of the restriction to an edge with a separate label of the edge. -/
def edgeSwap (i : Fin (n - 1)) : Equiv.Perm (PauliLabel n × EdgeLabel) where
  toFun x := (setEdge i x.1 x.2, edgeVal i x.1)
  invFun x := (setEdge i x.1 x.2, edgeVal i x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem sum_edgeSwap (i : Fin (n - 1)) (F : PauliLabel n → EdgeLabel → ℝ) :
    ∑ p, ∑ w, F (setEdge i p w) (edgeVal i p) = ∑ p, ∑ w, F p w := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (edgeSwap i) fun x => F x.1 x.2

/-! ## The average over an edge -/

theorem edgeAvg_apply (i : Fin (n - 1)) (f : PauliLabel n → ℝ) (p : PauliLabel n) :
    edgeAvg i f p = if edgeVal i p = 0 then f p else (∑ w, if w = 0 then 0 else f (setEdge i p w)) / 15 := by
  simp only [edgeAvg, edgeVal, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- The average over an edge as a linear map. -/
def edgeAvgL (i : Fin (n - 1)) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) where
  toFun := edgeAvg i
  map_add' f g := by
    funext p
    simp only [edgeAvg_apply, Pi.add_apply]
    split_ifs
    · rfl
    · rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  map_smul' c f := by
    funext p
    simp only [edgeAvg_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

@[simp] theorem edgeAvgL_apply (i : Fin (n - 1)) (f : PauliLabel n → ℝ) : edgeAvgL i f = edgeAvg i f := rfl

/-- The average over an edge is symmetric. -/
theorem edgeAvg_dot (i : Fin (n - 1)) (f g : PauliLabel n → ℝ) : edgeAvg i f ⬝ᵥ g = f ⬝ᵥ edgeAvg i g := by
  have key : ∀ f g : PauliLabel n → ℝ, edgeAvg i f ⬝ᵥ g = (∑ p, if edgeVal i p = 0 then f p * g p else 0) +
      (∑ p, ∑ w : EdgeLabel, if edgeVal i p = 0 ∨ w = 0 then 0 else f (setEdge i p w) * g p) / 15 := by
    intro f g
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [edgeAvg_apply]
    by_cases h : edgeVal i p = 0
    · simp [h]
    · simp only [h, ite_false, false_or, zero_add]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  rw [key f g, dotProduct_comm f, key g f]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  · congr 1
    rw [← sum_edgeSwap i]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [edgeVal_setEdge, setEdge_setEdge, setEdge_edgeVal]
    by_cases h1 : w = 0 <;> by_cases h2 : edgeVal i p = 0 <;> simp [h1, h2, mul_comm]

theorem edgeAvg_setEdge (i : Fin (n - 1)) (f : PauliLabel n → ℝ) {p : PauliLabel n} {w : EdgeLabel}
    (hp : edgeVal i p ≠ 0) (hw : w ≠ 0) : edgeAvg i f (setEdge i p w) = edgeAvg i f p := by
  simp only [edgeAvg_apply, edgeVal_setEdge, hw, hp, ite_false, setEdge_setEdge]

theorem card_edgeLabel_ne_zero : (Finset.univ.filter fun w : EdgeLabel => w ≠ 0).card = 15 := by decide +kernel

theorem sum_edgeLabel_const (c : ℝ) : (∑ w : EdgeLabel, if w = 0 then 0 else c) = 15 * c := by
  rw [Finset.sum_congr rfl fun w _ => (ite_not (w = 0) c 0).symm, ← Finset.sum_filter, Finset.sum_const,
    card_edgeLabel_ne_zero]
  simp

/-- A function that is constant on the labels with the same nonzero restriction is fixed by the average. -/
theorem edgeAvg_eq_self_of_setEdge {i : Fin (n - 1)} {f : PauliLabel n → ℝ}
    (h : ∀ p w, edgeVal i p ≠ 0 → w ≠ 0 → f (setEdge i p w) = f p) : edgeAvg i f = f := by
  funext p
  rw [edgeAvg_apply]
  split_ifs with hp
  · rfl
  · have : (∑ w : EdgeLabel, if w = 0 then 0 else f (setEdge i p w)) = ∑ w : EdgeLabel, if w = 0 then 0 else f p :=
      Finset.sum_congr rfl fun w _ => by
        by_cases hw : w = 0
        · simp [hw]
        · simp [hw, h p w hp hw]
    rw [this, sum_edgeLabel_const]
    ring

/-- The average over an edge is idempotent. -/
theorem edgeAvg_idem (i : Fin (n - 1)) (f : PauliLabel n → ℝ) : edgeAvg i (edgeAvg i f) = edgeAvg i f :=
  edgeAvg_eq_self_of_setEdge fun _ _ hp hw => edgeAvg_setEdge i f hp hw

theorem edgeAvg_eq_self_iff_setEdge {i : Fin (n - 1)} {f : PauliLabel n → ℝ} :
    edgeAvg i f = f ↔ ∀ p w, edgeVal i p ≠ 0 → w ≠ 0 → f (setEdge i p w) = f p :=
  ⟨fun h p w hp hw => by rw [← h, edgeAvg_setEdge i f hp hw], edgeAvg_eq_self_of_setEdge⟩

/-- Edges without a common site. -/
theorem setEdge_comm {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (p : PauliLabel n) (v w : EdgeLabel) :
    setEdge i (setEdge j p w) v = setEdge j (setEdge i p v) w := by
  have hLL : siteL i ≠ siteL j := by simp only [siteL, ne_eq, Fin.mk.injEq]; omega
  have hLR : siteL i ≠ siteR j := by simp only [siteL, siteR, ne_eq, Fin.mk.injEq]; omega
  have hRL : siteR i ≠ siteL j := by simp only [siteL, siteR, ne_eq, Fin.mk.injEq]; omega
  have hRR : siteR i ≠ siteR j := by simp only [siteR, ne_eq, Fin.mk.injEq]; omega
  funext k
  by_cases h1 : k = siteL i
  · subst h1; simp [setEdge_off _ _ hLL hLR]
  by_cases h2 : k = siteR i
  · subst h2; simp [setEdge_off _ _ hRL hRR]
  rw [setEdge_off _ _ h1 h2]
  by_cases h3 : k = siteL j
  · subst h3; simp
  by_cases h4 : k = siteR j
  · subst h4; simp
  rw [setEdge_off _ _ h3 h4, setEdge_off _ _ h3 h4, setEdge_off _ _ h1 h2]

theorem edgeVal_setEdge_of_disjoint {i j : Fin (n - 1)} (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) (p : PauliLabel n)
    (w : EdgeLabel) : edgeVal i (setEdge j p w) = edgeVal i p := by
  have hLL : siteL i ≠ siteL j := by simp only [siteL, ne_eq, Fin.mk.injEq]; omega
  have hLR : siteL i ≠ siteR j := by simp only [siteL, siteR, ne_eq, Fin.mk.injEq]; omega
  have hRL : siteR i ≠ siteL j := by simp only [siteL, siteR, ne_eq, Fin.mk.injEq]; omega
  have hRR : siteR i ≠ siteR j := by simp only [siteR, ne_eq, Fin.mk.injEq]; omega
  simp only [edgeVal, setEdge_off _ _ hLL hLR, setEdge_off _ _ hRL hRR]

/-- The averages over two edges of the same layer commute. -/
theorem edgeAvg_comm {i j : Fin (n - 1)} (hij : i.1 % 2 = j.1 % 2) (f : PauliLabel n → ℝ) :
    edgeAvg i (edgeAvg j f) = edgeAvg j (edgeAvg i f) := by
  by_cases h : i = j
  · rw [h]
  have hd : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
    have : i.1 ≠ j.1 := fun e => h (Fin.ext e)
    omega
  have hd' : j.1 + 1 < i.1 ∨ i.1 + 1 < j.1 := hd.symm
  funext p
  simp only [edgeAvg_apply, edgeVal_setEdge_of_disjoint hd, edgeVal_setEdge_of_disjoint hd']
  by_cases h1 : edgeVal i p = 0 <;> by_cases h2 : edgeVal j p = 0
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ite_false]
    congr 1
    have e : ∀ (a b : EdgeLabel → EdgeLabel → ℝ), (∀ v w, a v w = b w v) →
        (∑ v : EdgeLabel, if v = 0 then (0 : ℝ) else (∑ w : EdgeLabel, if w = 0 then 0 else a v w) / 15) =
          ∑ v : EdgeLabel, if v = 0 then (0 : ℝ) else (∑ w : EdgeLabel, if w = 0 then 0 else b v w) / 15 := by
      intro a b hab
      have e1 : ∀ a : EdgeLabel → EdgeLabel → ℝ,
          (∑ v : EdgeLabel, if v = 0 then (0 : ℝ) else (∑ w : EdgeLabel, if w = 0 then 0 else a v w) / 15) =
            ∑ v : EdgeLabel, ∑ w : EdgeLabel, if v = 0 ∨ w = 0 then (0 : ℝ) else a v w / 15 := by
        intro a
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v = 0
        · simp [hv]
        · simp only [hv, ite_false, false_or, Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
      rw [e1, e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hv : v = 0 <;> by_cases hw : w = 0 <;> simp [hv, hw, hab]
    exact e _ _ fun v w => by rw [setEdge_comm hd']

/-! ### Invariance under transvections -/

/-- The symplectic form on the labels of an edge. -/
def edgeForm (v w : EdgeLabel) : ZMod 2 := v.1.1 * w.1.2 + v.1.2 * w.1.1 + (v.2.1 * w.2.2 + v.2.2 * w.2.1)

theorem edgeForm_partner : ∀ v w : EdgeLabel, v ≠ 0 → w ≠ 0 → ∃ u, edgeForm v u = 1 ∧ edgeForm u w = 1 := by
  decide +kernel

theorem sympl_of_onEdge {i : Fin (n - 1)} {r : PauliLabel n} (hr : OnEdge i r) (p : PauliLabel n) :
    sympl p r = edgeForm (edgeVal i p) (edgeVal i r) := by
  rw [sympl, ← Finset.sum_subset (Finset.subset_univ {siteL i, siteR i}), Finset.sum_pair (siteL_ne_siteR' i)]
  · rfl
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hr k hk.1 hk.2]

theorem onEdge_setEdge_zero (i : Fin (n - 1)) (w : EdgeLabel) : OnEdge i (setEdge i (0 : PauliLabel n) w) :=
  fun _ hL hR => by rw [setEdge_off _ _ hL hR]; rfl

theorem edgeVal_add (i : Fin (n - 1)) (p q : PauliLabel n) : edgeVal i (p + q) = edgeVal i p + edgeVal i q := rfl

theorem onEdge_eq_zero {i : Fin (n - 1)} {r : PauliLabel n} (hr : OnEdge i r) (h : edgeVal i r = 0) : r = 0 :=
  label_ext_edge i h fun k hL hR => hr k hL hR

theorem edgeForm_add_self : ∀ v w : EdgeLabel, edgeForm v (v + w) = edgeForm v w := by decide +kernel

theorem edgeLabel_add_self (w : EdgeLabel) : w + w = 0 := by
  revert w; decide +kernel

/-- The transvection along the difference of two labels that agree off an edge maps one to the other, if they
anticommute on the edge. -/
theorem transvection_setEdge {i : Fin (n - 1)} {p : PauliLabel n} {w : EdgeLabel}
    (h : edgeForm (edgeVal i p) w = 1) :
    transvection (setEdge i 0 (edgeVal i p + w)) p = setEdge i p w := by
  have h1 : edgeForm (edgeVal i p) (edgeVal i p + w) = 1 := by
    rw [edgeForm_add_self, h]
  rw [transvection_of_sympl_one (by rw [sympl_of_onEdge (onEdge_setEdge_zero _ _), edgeVal_setEdge, h1])]
  refine label_ext_edge i ?_ fun k hL hR => ?_
  · rw [edgeVal_add, edgeVal_setEdge, edgeVal_setEdge, ← add_assoc, edgeLabel_add_self, zero_add]
  · simp [setEdge_off _ _ hL hR]

/-- The fixed functions of the average over an edge are the functions that are invariant under its transvections. -/
theorem edgeAvg_eq_self_iff {i : Fin (n - 1)} {f : PauliLabel n → ℝ} :
    edgeAvg i f = f ↔ ∀ r, OnEdge i r → ∀ p, f (transvection r p) = f p := by
  rw [edgeAvg_eq_self_iff_setEdge]
  constructor
  · intro h r hr p
    rcases zmod_two_cases (sympl p r) with h0 | h1
    · rw [transvection_of_sympl_zero h0]
    · have hp : edgeVal i p ≠ 0 := by
        intro hp
        rw [sympl_of_onEdge hr, hp] at h1
        simp [edgeForm] at h1
      have hne : edgeVal i p + edgeVal i r ≠ 0 := by
        intro hz
        have : edgeVal i p = edgeVal i r := by
          have := congrArg (· + edgeVal i r) hz
          simpa [add_assoc, edgeLabel_add_self] using this
        rw [sympl_of_onEdge hr, this, ← sympl_of_onEdge hr, sympl_self] at h1
        exact zero_ne_one h1
      rw [transvection_of_sympl_one h1, ← h p _ hp hne]
      congr 1
      refine label_ext_edge i (by simp [edgeVal_add]) fun k hL hR => ?_
      simp [setEdge_off _ _ hL hR, hr k hL hR]
  · intro h p w hp hw
    obtain ⟨u, hu, hu'⟩ := edgeForm_partner _ _ hp hw
    have h1 := h _ (onEdge_setEdge_zero i (edgeVal i p + u)) p
    rw [transvection_setEdge hu] at h1
    have h2 := h _ (onEdge_setEdge_zero i (u + w)) (setEdge i p u)
    have h3 := transvection_setEdge (i := i) (p := setEdge i p u) (w := w) (by simpa using hu')
    rw [edgeVal_setEdge, setEdge_setEdge] at h3
    rw [h3] at h2
    rw [h2, h1]

/-! ## The average over a layer -/

/-- The average over a layer as a linear map. -/
def layerAvgL (ℓ : ℕ) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) :=
  ((List.finRange (n - 1)).filter fun i => i.1 % 2 = ℓ).foldr (fun i g => edgeAvgL i ∘ₗ g) LinearMap.id

theorem layerAvgL_apply (ℓ : ℕ) (f : PauliLabel n → ℝ) : layerAvgL ℓ f = layerAvg ℓ f := by
  simp only [layerAvgL, layerAvg]
  induction (List.finRange (n - 1)).filter fun i => i.1 % 2 = ℓ with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, LinearMap.comp_apply, ih, edgeAvgL_apply]

theorem layerAvg_add (ℓ : ℕ) (f g : PauliLabel n → ℝ) : layerAvg ℓ (f + g) = layerAvg ℓ f + layerAvg ℓ g := by
  simp only [← layerAvgL_apply, map_add]

theorem layerAvg_sub (ℓ : ℕ) (f g : PauliLabel n → ℝ) : layerAvg ℓ (f - g) = layerAvg ℓ f - layerAvg ℓ g := by
  simp only [← layerAvgL_apply, map_sub]

theorem layerAvg_smul (ℓ : ℕ) (c : ℝ) (f : PauliLabel n → ℝ) : layerAvg ℓ (c • f) = c • layerAvg ℓ f := by
  simp only [← layerAvgL_apply, map_smul]

@[simp] theorem layerAvg_zero (ℓ : ℕ) : layerAvg ℓ (0 : PauliLabel n → ℝ) = 0 := by
  simp only [← layerAvgL_apply, map_zero]

theorem layerAvg_sum {ι : Type*} (s : Finset ι) (ℓ : ℕ) (f : ι → PauliLabel n → ℝ) :
    layerAvg ℓ (∑ i ∈ s, f i) = ∑ i ∈ s, layerAvg ℓ (f i) := by
  simp only [← layerAvgL_apply, map_sum]

theorem foldr_edgeAvg_comm {ℓ : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = ℓ) {L : List (Fin (n - 1))}
    (hL : ∀ j ∈ L, j.1 % 2 = ℓ) (f : PauliLabel n → ℝ) :
    edgeAvg i (L.foldr (fun i g => edgeAvg i g) f) = L.foldr (fun i g => edgeAvg i g) (edgeAvg i f) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldr_cons]
    rw [edgeAvg_comm (by rw [hi, hL j (by simp)]), ih fun k hk => hL k (by simp [hk])]

theorem mem_layerEdges {ℓ : ℕ} {i : Fin (n - 1)} :
    i ∈ (List.finRange (n - 1)).filter (fun i => i.1 % 2 = ℓ) ↔ i.1 % 2 = ℓ := by simp

theorem edgeAvg_layerAvg_comm {ℓ : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = ℓ) (f : PauliLabel n → ℝ) :
    edgeAvg i (layerAvg ℓ f) = layerAvg ℓ (edgeAvg i f) :=
  foldr_edgeAvg_comm hi (fun _ hj => mem_layerEdges.1 hj) f

/-- The average over a layer is symmetric. -/
theorem layerAvg_dot (ℓ : ℕ) (f g : PauliLabel n → ℝ) : layerAvg ℓ f ⬝ᵥ g = f ⬝ᵥ layerAvg ℓ g := by
  have key : ∀ L : List (Fin (n - 1)), (∀ j ∈ L, j.1 % 2 = ℓ) → ∀ f g : PauliLabel n → ℝ,
      L.foldr (fun i g => edgeAvg i g) f ⬝ᵥ g = f ⬝ᵥ L.foldr (fun i g => edgeAvg i g) g := by
    intro L
    induction L with
    | nil => intro _ f g; rfl
    | cons j L ih =>
      intro hL f g
      have hL' : ∀ k ∈ L, k.1 % 2 = ℓ := fun k hk => hL k (by simp [hk])
      simp only [List.foldr_cons]
      rw [edgeAvg_dot, ih hL', foldr_edgeAvg_comm (hL j (by simp)) hL']
  exact key _ (fun _ hj => mem_layerEdges.1 hj) f g

theorem foldr_edgeAvg_absorb {ℓ : ℕ} {i : Fin (n - 1)} {L : List (Fin (n - 1))}
    (hL : ∀ j ∈ L, j.1 % 2 = ℓ) (hi : i ∈ L) (f : PauliLabel n → ℝ) :
    edgeAvg i (L.foldr (fun i g => edgeAvg i g) f) = L.foldr (fun i g => edgeAvg i g) f := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    have hL' : ∀ k ∈ L, k.1 % 2 = ℓ := fun k hk => hL k (by simp [hk])
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · rw [edgeAvg_idem]
    · rw [edgeAvg_comm (by rw [hL i hi, hL j (by simp)]), ih hL' hi']

/-- The average over an edge of the layer is absorbed by the average over the layer. -/
theorem edgeAvg_layerAvg {ℓ : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = ℓ) (f : PauliLabel n → ℝ) :
    edgeAvg i (layerAvg ℓ f) = layerAvg ℓ f :=
  foldr_edgeAvg_absorb (fun _ hj => mem_layerEdges.1 hj) (mem_layerEdges.2 hi) f

theorem layerAvg_edgeAvg {ℓ : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = ℓ) (f : PauliLabel n → ℝ) :
    layerAvg ℓ (edgeAvg i f) = layerAvg ℓ f := by
  rw [← edgeAvg_layerAvg_comm hi, edgeAvg_layerAvg hi]

theorem layerAvg_eq_self_of_edges {ℓ : ℕ} {f : PauliLabel n → ℝ}
    (h : ∀ i : Fin (n - 1), i.1 % 2 = ℓ → edgeAvg i f = f) :
    layerAvg ℓ f = f := by
  have key : ∀ L : List (Fin (n - 1)), (∀ j ∈ L, j.1 % 2 = ℓ) → L.foldr (fun i g => edgeAvg i g) f = f := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j L ih =>
      intro hL
      simp only [List.foldr_cons]
      rw [ih fun k hk => hL k (by simp [hk]), h j (hL j (by simp))]
  exact key _ fun _ hj => mem_layerEdges.1 hj

theorem layerAvg_eq_self_iff_edges {ℓ : ℕ} {f : PauliLabel n → ℝ} :
    layerAvg ℓ f = f ↔ ∀ i : Fin (n - 1), i.1 % 2 = ℓ → edgeAvg i f = f :=
  ⟨fun h i hi => by rw [← h, edgeAvg_layerAvg hi], layerAvg_eq_self_of_edges⟩

/-- The average over a layer is idempotent. -/
theorem layerAvg_idem (ℓ : ℕ) (f : PauliLabel n → ℝ) : layerAvg ℓ (layerAvg ℓ f) = layerAvg ℓ f :=
  layerAvg_eq_self_of_edges fun _ hi => edgeAvg_layerAvg hi f

/-- The fixed functions of the average over a layer are the functions that are invariant under the transvections of its
edges. -/
theorem layerAvg_eq_self_iff {ℓ : ℕ} {f : PauliLabel n → ℝ} :
    layerAvg ℓ f = f ↔ ∀ r, OnLayer ℓ r → ∀ p, f (transvection r p) = f p := by
  rw [layerAvg_eq_self_iff_edges]
  constructor
  · rintro h r ⟨i, hi, hr⟩ p
    exact edgeAvg_eq_self_iff.1 (h i hi) r hr p
  · intro h i hi
    exact edgeAvg_eq_self_iff.2 fun r hr p => h r ⟨i, hi, hr⟩ p

theorem BlockInvariant.layerAvg_eq {ℓ : ℕ} {f : PauliLabel n → ℝ} (h : BlockInvariant ℓ f) : layerAvg ℓ f = f :=
  layerAvg_eq_self_iff.2 fun r hr p => h r (Or.inl hr) p

theorem layerAvg_apply_zero (ℓ : ℕ) (f : PauliLabel n → ℝ) : layerAvg ℓ f 0 = f 0 := by
  simp only [layerAvg]
  induction (List.finRange (n - 1)).filter fun i => i.1 % 2 = ℓ with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons]
    rw [edgeAvg_apply, ite_eq_left (by rfl), ih]

@[simp] theorem layerAvg_one (ℓ : ℕ) : layerAvg ℓ (1 : PauliLabel n → ℝ) = 1 :=
  layerAvg_eq_self_iff.2 fun _ _ _ => rfl

/-- The average over a layer preserves the sum of the values. -/
theorem sum_layerAvg (ℓ : ℕ) (f : PauliLabel n → ℝ) : ∑ p, layerAvg ℓ f p = ∑ p, f p := by
  have h := layerAvg_dot ℓ f 1
  rw [layerAvg_one, dotProduct_one, dotProduct_one] at h
  exact h

/-! ## Indicator functions of sets of sites -/

/-- The indicator function of the labels supported on the set `I`, including the label `0`. -/
def labelInd (I : Finset (Fin n)) : PauliLabel n → ℝ := fun p => if ∀ k, p k ≠ 0 → k ∈ I then 1 else 0

/-- The indicator function of the nonzero labels supported on the set `I`. -/
def siteInd (I : Finset (Fin n)) : PauliLabel n → ℝ := fun p => if p ≠ 0 ∧ ∀ k, p k ≠ 0 → k ∈ I then 1 else 0

theorem labelInd_empty_apply (p : PauliLabel n) : labelInd ∅ p = if p = 0 then 1 else 0 := by
  simp [labelInd, funext_iff]

theorem siteInd_eq (I : Finset (Fin n)) : siteInd I = labelInd I - labelInd ∅ := by
  funext p
  rw [Pi.sub_apply, labelInd_empty_apply]
  by_cases h : p = 0
  · simp [h, siteInd, labelInd]
  · simp [h, siteInd, labelInd]

@[simp] theorem siteInd_empty : siteInd (∅ : Finset (Fin n)) = 0 := by rw [siteInd_eq, sub_self]

@[simp] theorem siteInd_zero (I : Finset (Fin n)) : siteInd I 0 = 0 := by simp [siteInd]

theorem labelInd_eq_prod (I : Finset (Fin n)) (p : PauliLabel n) :
    labelInd I p = ∏ k, if p k = 0 ∨ k ∈ I then (1 : ℝ) else 0 := by
  rw [labelInd]
  split_ifs with h
  · exact (Finset.prod_eq_one fun k _ => ite_eq_left (or_iff_not_imp_left.2 (h k))).symm
  · push Not at h
    obtain ⟨k, hk, hk'⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, hk'])).symm

theorem sum_labelInd (I : Finset (Fin n)) : ∑ p, labelInd I p = 4 ^ I.card := by
  simp only [labelInd_eq_prod]
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2 × ZMod 2)))
    fun k a => if a = 0 ∨ k ∈ I then (1 : ℝ) else 0
  rw [Fintype.piFinset_univ] at h
  rw [← h, ← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ I)]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp only [hk, or_true, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    norm_num
  · intro k _ hk
    simp [hk]

theorem labelInd_mul (I J : Finset (Fin n)) (p : PauliLabel n) :
    labelInd I p * labelInd J p = labelInd (I ∩ J) p := by
  simp only [labelInd, Finset.mem_inter]
  by_cases h1 : ∀ k, p k ≠ 0 → k ∈ I <;> by_cases h2 : ∀ k, p k ≠ 0 → k ∈ J
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left fun k hk => ⟨h1 k hk, h2 k hk⟩, one_mul]
  · rw [ite_eq_right h2, ite_eq_right (fun h : ∀ k, p k ≠ 0 → k ∈ I ∧ k ∈ J => h2 fun k hk => (h k hk).2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h : ∀ k, p k ≠ 0 → k ∈ I ∧ k ∈ J => h1 fun k hk => (h k hk).1), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (fun h : ∀ k, p k ≠ 0 → k ∈ I ∧ k ∈ J => h1 fun k hk => (h k hk).1), zero_mul]

theorem labelInd_dot (I J : Finset (Fin n)) : labelInd I ⬝ᵥ labelInd J = 4 ^ (I ∩ J).card := by
  simp only [dotProduct, labelInd_mul, sum_labelInd]

theorem sum_siteInd (I : Finset (Fin n)) : ∑ p, siteInd I p = 4 ^ I.card - 1 := by
  simp only [siteInd_eq, Pi.sub_apply, Finset.sum_sub_distrib, sum_labelInd, Finset.card_empty, pow_zero]

theorem siteInd_mul (I J : Finset (Fin n)) (p : PauliLabel n) : siteInd I p * siteInd J p = siteInd (I ∩ J) p := by
  by_cases h : p = 0
  · simp [h]
  · have e : ∀ K : Finset (Fin n), siteInd K p = labelInd K p := fun K => by simp [siteInd, labelInd, h]
    rw [e, e, e, labelInd_mul]

theorem siteInd_dot (I J : Finset (Fin n)) : siteInd I ⬝ᵥ siteInd J = 4 ^ (I ∩ J).card - 1 := by
  simp only [dotProduct, siteInd_mul, sum_siteInd]

/-! ### Averages of indicator functions -/

open Classical in
theorem labelInd_split (i : Fin (n - 1)) (I : Finset (Fin n)) (p : PauliLabel n) :
    labelInd I p = if (∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I) ∧
      ((edgeVal i p).1 = 0 ∨ siteL i ∈ I) ∧ ((edgeVal i p).2 = 0 ∨ siteR i ∈ I) then 1 else 0 := by
  refine if_congr ⟨fun h => ⟨fun k _ _ hk => h k hk, ?_, ?_⟩, fun h k hk => ?_⟩ rfl rfl
  · exact or_iff_not_imp_left.2 fun h' => h _ h'
  · exact or_iff_not_imp_left.2 fun h' => h _ h'
  · by_cases hL : k = siteL i
    · subst hL; exact h.2.1.resolve_left hk
    by_cases hR : k = siteR i
    · subst hR; exact h.2.2.resolve_left hk
    exact h.1 k hL hR hk

/-- An indicator function is fixed by the average over an edge that lies inside or outside the set. -/
theorem edgeAvg_labelInd_of_iff {i : Fin (n - 1)} {I : Finset (Fin n)} (h : siteL i ∈ I ↔ siteR i ∈ I) :
    edgeAvg i (labelInd I) = labelInd I := by
  refine edgeAvg_eq_self_of_setEdge fun p w hp hw => ?_
  rw [labelInd_split i, labelInd_split i I p, edgeVal_setEdge]
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · exact forall_congr' fun k => forall_congr' fun hL => forall_congr' fun hR => by rw [setEdge_off _ _ hL hR]
  · by_cases hR : siteR i ∈ I
    · simp [hR, h.2 hR]
    · have hL : siteL i ∉ I := fun hL => hR (h.1 hL)
      have e : ∀ v : EdgeLabel, (v.1 = 0 ∧ v.2 = 0) ↔ v = 0 := fun v => (Prod.ext_iff (x := v) (y := 0)).symm
      simp [hR, hL, e, hw, hp]

theorem sum_edge_left : (∑ w : EdgeLabel, if w = 0 then (0 : ℝ) else if w.2 = 0 then 1 else 0) = 3 := by
  have h : (Finset.univ.filter fun w : EdgeLabel => ¬ w = 0 ∧ w.2 = 0).card = 3 := by decide +kernel
  have h' : ∀ w : EdgeLabel, (if w = 0 then (0 : ℝ) else if w.2 = 0 then 1 else 0) =
      if ¬ w = 0 ∧ w.2 = 0 then 1 else 0 := fun w => by split_ifs <;> simp_all
  simp only [h', Finset.sum_boole, h]
  norm_num

theorem sum_edge_right : (∑ w : EdgeLabel, if w = 0 then (0 : ℝ) else if w.1 = 0 then 1 else 0) = 3 := by
  have h : (Finset.univ.filter fun w : EdgeLabel => ¬ w = 0 ∧ w.1 = 0).card = 3 := by decide +kernel
  have h' : ∀ w : EdgeLabel, (if w = 0 then (0 : ℝ) else if w.1 = 0 then 1 else 0) =
      if ¬ w = 0 ∧ w.1 = 0 then 1 else 0 := fun w => by split_ifs <;> simp_all
  simp only [h', Finset.sum_boole, h]
  norm_num

/-- The average of the indicator function of a set that contains exactly one site of the edge. -/
theorem edgeAvg_labelInd_of_not_iff {i : Fin (n - 1)} {I : Finset (Fin n)} (h : ¬ (siteL i ∈ I ↔ siteR i ∈ I)) :
    edgeAvg i (labelInd I) =
      (4 / 5 : ℝ) • labelInd (I \ {siteL i, siteR i}) + (1 / 5 : ℝ) • labelInd (I ∪ {siteL i, siteR i}) := by
  classical
  funext p
  have hoff : (∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I \ {siteL i, siteR i}) ↔
      ∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I :=
    forall_congr' fun k => forall_congr' fun hL => forall_congr' fun hR => by simp [hL, hR]
  have hoff' : (∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I ∪ {siteL i, siteR i}) ↔
      ∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I :=
    forall_congr' fun k => forall_congr' fun hL => forall_congr' fun hR => by simp [hL, hR]
  have hset : ∀ w, (∀ k, k ≠ siteL i → k ≠ siteR i → setEdge i p w k ≠ 0 → k ∈ I) ↔
      ∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I := fun w =>
    forall_congr' fun k => forall_congr' fun hL => forall_congr' fun hR => by rw [setEdge_off _ _ hL hR]
  simp only [edgeAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [labelInd_split i, hoff, hoff', hset, edgeVal_setEdge]
  by_cases hP : ∀ k, k ≠ siteL i → k ≠ siteR i → p k ≠ 0 → k ∈ I
  swap
  · simp [hP]
  have e : ∀ v : EdgeLabel, (v.1 = 0 ∧ v.2 = 0) ↔ v = 0 := fun v => (Prod.ext_iff (x := v) (y := 0)).symm
  simp only [eq_true hP, true_and]
  by_cases hp : edgeVal i p = 0
  · simp [hp]; norm_num
  · by_cases hL : siteL i ∈ I
    · have hR : siteR i ∉ I := fun hR => h ⟨fun _ => hR, fun _ => hL⟩
      simp [hp, hL, hR, e, sum_edge_left]; norm_num
    · have hR : siteR i ∈ I := by tauto
      simp [hp, hL, hR, e, sum_edge_right]; norm_num

/-! ## Words -/

/-- The sites `k` with `a ≤ k < b`. -/
def ival (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun k => a ≤ k.1 ∧ k.1 < b

@[simp] theorem mem_ival {a b : ℕ} {k : Fin n} : k ∈ ival a b ↔ a ≤ k.1 ∧ k.1 < b := by simp [ival]

theorem card_ival {a b : ℕ} (hb : b ≤ n) : (ival a b : Finset (Fin n)).card = b - a := by
  have : (ival a b : Finset (Fin n)).map Fin.valEmbedding = Finset.Ico a b := by
    ext k
    simp only [Finset.mem_map, mem_ival, Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun h => ⟨⟨k, by omega⟩, h, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

theorem ival_inter (a b a' b' : ℕ) :
    (ival a b : Finset (Fin n)) ∩ ival a' b' = ival (max a a') (min b b') := by
  ext k; simp only [Finset.mem_inter, mem_ival]; omega

theorem ival_eq_empty {a b : ℕ} (h : b ≤ a) : (ival a b : Finset (Fin n)) = ∅ := by
  ext k; simp only [mem_ival, Finset.notMem_empty, iff_false]; omega

theorem word_eq (a b : ℕ) : (word a b : PauliLabel n → ℝ) = (2 : ℝ)⁻¹ ^ (b - a) • siteInd (ival a b) := by
  funext p
  simp only [word, siteInd, mem_ival, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem word_of_le {a b : ℕ} (h : b ≤ a) : (word a b : PauliLabel n → ℝ) = 0 := by
  rw [word_eq, ival_eq_empty h, siteInd_empty, smul_zero]

@[simp] theorem word_apply_zero (a b : ℕ) : (word a b : PauliLabel n → ℝ) 0 = 0 := by simp [word]

/-- The sum of the values of a word. -/
theorem sum_word {a b : ℕ} (hb : b ≤ n) :
    ∑ p : PauliLabel n, word a b p = 2 ^ (b - a) - (2 : ℝ)⁻¹ ^ (b - a) := by
  simp only [word_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_siteInd, card_ival hb, mul_sub, mul_one]
  rw [← mul_pow]; norm_num

/-- The inner product of two words. -/
theorem word_dot {a b a' b' : ℕ} (hb : b ≤ n) :
    (word a b : PauliLabel n → ℝ) ⬝ᵥ word a' b' =
      (2 : ℝ)⁻¹ ^ (b - a) * (2 : ℝ)⁻¹ ^ (b' - a') * (4 ^ (min b b' - max a a') - 1) := by
  rw [word_eq, word_eq, smul_dotProduct, dotProduct_smul, siteInd_dot, ival_inter,
    card_ival (le_trans (min_le_left _ _) hb), smul_eq_mul, smul_eq_mul, mul_assoc]

theorem edgeAvg_siteInd_of_iff {i : Fin (n - 1)} {I : Finset (Fin n)} (h : siteL i ∈ I ↔ siteR i ∈ I) :
    edgeAvg i (siteInd I) = siteInd I := by
  rw [siteInd_eq, ← edgeAvgL_apply, map_sub, edgeAvgL_apply, edgeAvgL_apply, edgeAvg_labelInd_of_iff h,
    edgeAvg_labelInd_of_iff (by simp)]

theorem edgeAvg_siteInd_of_not_iff {i : Fin (n - 1)} {I : Finset (Fin n)} (h : ¬ (siteL i ∈ I ↔ siteR i ∈ I)) :
    edgeAvg i (siteInd I) =
      (4 / 5 : ℝ) • siteInd (I \ {siteL i, siteR i}) + (1 / 5 : ℝ) • siteInd (I ∪ {siteL i, siteR i}) := by
  simp only [siteInd_eq]
  rw [← edgeAvgL_apply, map_sub, edgeAvgL_apply, edgeAvgL_apply, edgeAvg_labelInd_of_not_iff h,
    edgeAvg_labelInd_of_iff (by simp)]
  funext p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A word is fixed by the average over an edge that contains none of its ends in the interior. -/
theorem edgeAvg_word_of_ne {i : Fin (n - 1)} {a b : ℕ} (ha : i.1 + 1 ≠ a) (hb : i.1 + 1 ≠ b) :
    edgeAvg i (word a b) = word a b := by
  rw [word_eq, ← edgeAvgL_apply, map_smul, edgeAvgL_apply, edgeAvg_siteInd_of_iff]
  simp only [mem_ival, siteL, siteR]
  omega

/-- The average over the edge that contains the left end of a word in its interior. -/
theorem edgeAvg_word_left {i : Fin (n - 1)} {b : ℕ} (hb : i.1 + 1 < b) :
    edgeAvg i (word (i.1 + 1) b) = (2 / 5 : ℝ) • (word i.1 b + word (i.1 + 2) b) := by
  have e1 : (ival (i.1 + 1) b : Finset (Fin n)) \ {siteL i, siteR i} = ival (i.1 + 2) b := by
    ext k
    simp only [Finset.mem_sdiff, mem_ival, Finset.mem_insert, Finset.mem_singleton, siteL, siteR, Fin.ext_iff]
    omega
  have e2 : (ival (i.1 + 1) b : Finset (Fin n)) ∪ {siteL i, siteR i} = ival i.1 b := by
    ext k
    simp only [Finset.mem_union, mem_ival, Finset.mem_insert, Finset.mem_singleton, siteL, siteR, Fin.ext_iff]
    omega
  rw [word_eq, ← edgeAvgL_apply, map_smul, edgeAvgL_apply, edgeAvg_siteInd_of_not_iff, e1, e2, word_eq, word_eq,
    show b - i.1 = b - (i.1 + 2) + 2 by omega, show b - (i.1 + 1) = b - (i.1 + 2) + 1 by omega]
  · funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring
  · simp only [mem_ival, siteL, siteR]
    omega

/-- The average over the edge that contains the right end of a word in its interior. -/
theorem edgeAvg_word_right {i : Fin (n - 1)} {a : ℕ} (ha : a < i.1 + 1) :
    edgeAvg i (word a (i.1 + 1)) = (2 / 5 : ℝ) • (word a i.1 + word a (i.1 + 2)) := by
  have e1 : (ival a (i.1 + 1) : Finset (Fin n)) \ {siteL i, siteR i} = ival a i.1 := by
    ext k
    simp only [Finset.mem_sdiff, mem_ival, Finset.mem_insert, Finset.mem_singleton, siteL, siteR, Fin.ext_iff]
    omega
  have e2 : (ival a (i.1 + 1) : Finset (Fin n)) ∪ {siteL i, siteR i} = ival a (i.1 + 2) := by
    ext k
    simp only [Finset.mem_union, mem_ival, Finset.mem_insert, Finset.mem_singleton, siteL, siteR, Fin.ext_iff]
    omega
  rw [word_eq, ← edgeAvgL_apply, map_smul, edgeAvgL_apply, edgeAvg_siteInd_of_not_iff, e1, e2, word_eq, word_eq,
    show i.1 + 2 - a = i.1 - a + 2 by omega, show i.1 + 1 - a = i.1 - a + 1 by omega]
  · funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring
  · simp only [mem_ival, siteL, siteR]
    omega

/-- The integer `a` lies in the interior of an edge `(a - 1, a)` of the layer `ℓ`. -/
def IsSplit (n ℓ a : ℕ) : Prop := 0 < a ∧ a < n ∧ (a - 1) % 2 = ℓ

theorem layerAvg_word_none {ℓ a b : ℕ} (ha : ¬ IsSplit n ℓ a) (hb : ¬ IsSplit n ℓ b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) = word a b := by
  refine layerAvg_eq_self_of_edges fun i hi => edgeAvg_word_of_ne ?_ ?_
  · rintro rfl; exact ha ⟨by omega, by omega, by simpa using hi⟩
  · rintro rfl; exact hb ⟨by omega, by omega, by simpa using hi⟩

theorem layerAvg_word_move_left {ℓ a b : ℕ} (ha : IsSplit n ℓ a) (hab : a < b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) =
      (2 / 5 : ℝ) • (layerAvg ℓ (word (a - 1) b) + layerAvg ℓ (word (a + 1) b)) := by
  obtain ⟨h0, h1, h2⟩ := ha
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have := edgeAvg_word_left (i := (⟨a, by omega⟩ : Fin (n - 1))) (b := b) hab
  rw [← layerAvg_edgeAvg (i := (⟨a, by omega⟩ : Fin (n - 1))) h2, this, layerAvg_smul, layerAvg_add]
  rfl

theorem layerAvg_word_move_right {ℓ a b : ℕ} (hb : IsSplit n ℓ b) (hab : a < b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) =
      (2 / 5 : ℝ) • (layerAvg ℓ (word a (b - 1)) + layerAvg ℓ (word a (b + 1))) := by
  obtain ⟨h0, h1, h2⟩ := hb
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have := edgeAvg_word_right (i := (⟨b, by omega⟩ : Fin (n - 1))) (a := a) hab
  rw [← layerAvg_edgeAvg (i := (⟨b, by omega⟩ : Fin (n - 1))) h2, this, layerAvg_smul, layerAvg_add]
  rfl

theorem not_isSplit_pred {ℓ a : ℕ} (h : IsSplit n ℓ a) : ¬ IsSplit n ℓ (a - 1) := by
  simp only [IsSplit] at *; omega

theorem not_isSplit_succ {ℓ a : ℕ} (h : IsSplit n ℓ a) : ¬ IsSplit n ℓ (a + 1) := by
  simp only [IsSplit] at *; omega

/-- The average of a word whose left end lies inside an edge of the layer. -/
theorem layerAvg_word_left {ℓ a b : ℕ} (ha : IsSplit n ℓ a) (hb : ¬ IsSplit n ℓ b) (hab : a < b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) = (2 / 5 : ℝ) • (word (a - 1) b + word (a + 1) b) := by
  rw [layerAvg_word_move_left ha hab, layerAvg_word_none (not_isSplit_pred ha) hb,
    layerAvg_word_none (not_isSplit_succ ha) hb]

/-- The average of a word whose right end lies inside an edge of the layer. -/
theorem layerAvg_word_right {ℓ a b : ℕ} (ha : ¬ IsSplit n ℓ a) (hb : IsSplit n ℓ b) (hab : a < b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) = (2 / 5 : ℝ) • (word a (b - 1) + word a (b + 1)) := by
  rw [layerAvg_word_move_right hb hab, layerAvg_word_none ha (not_isSplit_pred hb),
    layerAvg_word_none ha (not_isSplit_succ hb)]

/-- The average of a word whose two ends lie inside edges of the layer. For `b = a + 2` the third term is `0`. -/
theorem layerAvg_word_both {ℓ a b : ℕ} (ha : IsSplit n ℓ a) (hb : IsSplit n ℓ b) (hab : a < b) :
    layerAvg ℓ (word a b : PauliLabel n → ℝ) =
      (4 / 25 : ℝ) • (word (a - 1) (b - 1) + word (a - 1) (b + 1) + word (a + 1) (b - 1) + word (a + 1) (b + 1)) := by
  have hab' : a + 1 < b := by simp only [IsSplit] at *; omega
  rw [layerAvg_word_move_left ha hab, layerAvg_word_right (not_isSplit_pred ha) hb (by omega),
    layerAvg_word_right (not_isSplit_succ ha) hb hab']
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The span of the words of a layer -/

/-- The integer `a` lies between two blocks of the completed layer `ℓ`, or at an end of the chain. -/
def IsCut (n ℓ a : ℕ) : Prop := a ≤ n ∧ ¬ IsSplit n ℓ a

/-- The span of the words whose ends lie between blocks of the layer `ℓ`. -/
def wordSpan (n ℓ : ℕ) : Submodule ℝ (PauliLabel n → ℝ) :=
  Submodule.span ℝ {f | ∃ a b, IsCut n ℓ a ∧ IsCut n ℓ b ∧ f = word a b}

theorem word_mem_wordSpan {ℓ a b : ℕ} (ha : IsCut n ℓ a) (hb : IsCut n ℓ b) : word a b ∈ wordSpan n ℓ :=
  Submodule.subset_span ⟨a, b, ha, hb, rfl⟩

theorem layerAvg_word_mem {ℓ a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : layerAvg ℓ (word a b) ∈ wordSpan n ℓ := by
  have hp : ∀ {c}, IsSplit n ℓ c → IsCut n ℓ (c - 1) := fun h => ⟨by have := h.2.1; omega, not_isSplit_pred h⟩
  have hs : ∀ {c}, IsSplit n ℓ c → IsCut n ℓ (c + 1) := fun h => ⟨by have := h.2.1; omega, not_isSplit_succ h⟩
  by_cases hab : a < b
  · by_cases h1 : IsSplit n ℓ a <;> by_cases h2 : IsSplit n ℓ b
    · rw [layerAvg_word_both h1 h2 hab]
      exact Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (word_mem_wordSpan (hp h1) (hp h2))
        (word_mem_wordSpan (hp h1) (hs h2))) (word_mem_wordSpan (hs h1) (hp h2)))
        (word_mem_wordSpan (hs h1) (hs h2)))
    · rw [layerAvg_word_left h1 h2 hab]
      exact Submodule.smul_mem _ _ (add_mem (word_mem_wordSpan (hp h1) ⟨hb, h2⟩)
        (word_mem_wordSpan (hs h1) ⟨hb, h2⟩))
    · rw [layerAvg_word_right h1 h2 hab]
      exact Submodule.smul_mem _ _ (add_mem (word_mem_wordSpan ⟨ha, h1⟩ (hp h2))
        (word_mem_wordSpan ⟨ha, h1⟩ (hs h2)))
    · rw [layerAvg_word_none h1 h2]
      exact word_mem_wordSpan ⟨ha, h1⟩ ⟨hb, h2⟩
  · rw [word_of_le (by omega), layerAvg_zero]
    exact zero_mem _

/-- The average over the layer `ℓ` maps the span of the words of any layer to the span of the words of the layer
`ℓ`. -/
theorem layerAvg_mem_wordSpan {ℓ ℓ' : ℕ} {f : PauliLabel n → ℝ} (hf : f ∈ wordSpan n ℓ') :
    layerAvg ℓ f ∈ wordSpan n ℓ := by
  have h : wordSpan n ℓ' ≤ (wordSpan n ℓ).comap (layerAvgL ℓ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, layerAvgL_apply]
    exact layerAvg_word_mem ha.1 hb.1
  have := h hf
  rwa [Submodule.mem_comap, layerAvgL_apply] at this

theorem layerAvg_eq_self_of_mem_wordSpan {ℓ : ℕ} {f : PauliLabel n → ℝ} (hf : f ∈ wordSpan n ℓ) :
    layerAvg ℓ f = f := by
  have h : wordSpan n ℓ ≤ LinearMap.ker (layerAvgL ℓ - LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, layerAvgL_apply, layerAvg_word_none ha.2 hb.2]
    simp
  have := h hf
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, layerAvgL_apply, LinearMap.id_apply, sub_eq_zero] at this

theorem apply_zero_of_mem_wordSpan {ℓ : ℕ} {f : PauliLabel n → ℝ} (hf : f ∈ wordSpan n ℓ) : f 0 = 0 := by
  have h : wordSpan n ℓ ≤ LinearMap.ker (LinearMap.proj 0 : (PauliLabel n → ℝ) →ₗ[ℝ] ℝ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, -, -, rfl⟩
    simp
  exact h hf

/-! ## Block invariant functions -/

/-- The set `I` is a union of blocks of the completed layer `ℓ`: it contains both sites of an edge of the layer or none.
The sites on no edge are blocks, so there is no condition for them. -/
def IsUnion (ℓ : ℕ) (I : Finset (Fin n)) : Prop := ∀ i : Fin (n - 1), i.1 % 2 = ℓ → (siteL i ∈ I ↔ siteR i ∈ I)

theorem isUnion_ival {ℓ a b : ℕ} (ha : ¬ IsSplit n ℓ a) (hb : ¬ IsSplit n ℓ b) :
    IsUnion ℓ (ival a b : Finset (Fin n)) := by
  intro i hi
  have := i.2
  simp only [mem_ival, siteL, siteR, IsSplit] at *
  omega

theorem layerAvg_siteInd {ℓ : ℕ} {I : Finset (Fin n)} (hI : IsUnion ℓ I) : layerAvg ℓ (siteInd I) = siteInd I :=
  layerAvg_eq_self_of_edges fun i hi => edgeAvg_siteInd_of_iff (hI i hi)

theorem eq_zero_transvection_iff {r p : PauliLabel n} : PauliLabel.transvection r p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [← transvection_transvection r p, h]
    simp [PauliLabel.transvection]
  · rintro rfl; simp [PauliLabel.transvection]

/-- The indicator function of a union of blocks is block invariant. -/
theorem blockInvariant_siteInd {ℓ : ℕ} {I : Finset (Fin n)} (hI : IsUnion ℓ I) : BlockInvariant ℓ (siteInd I) := by
  rintro r (hr | ⟨k, -, hr⟩) p
  · exact layerAvg_eq_self_iff.1 (layerAvg_siteInd hI) r hr p
  · rcases zmod_two_cases (sympl p r) with h0 | h1
    · rw [transvection_of_sympl_zero h0]
    · have hpk : p k ≠ 0 := by
        intro hp
        rw [sympl, Finset.sum_eq_single k (fun j _ hj => by simp [hr j hj]) (by simp), hp] at h1
        simp at h1
      have hqk : transvection r p k ≠ 0 := by
        intro hq
        have h2 : sympl (transvection r p) r = 1 := by
          rw [transvection_of_sympl_one h1, sympl_add_left, h1, sympl_self, add_zero]
        rw [sympl, Finset.sum_eq_single k (fun j _ hj => by simp [hr j hj]) (by simp), hq] at h2
        simp at h2
      refine if_congr (and_congr (not_congr eq_zero_transvection_iff) (forall_congr' fun j => ?_)) rfl rfl
      by_cases hj : j = k
      · subst hj; simp [hpk, hqk]
      · simp [PauliLabel.transvection, hr j hj]

/-- The sites of the blocks of the layer `ℓ` on which the label `p` is not zero. -/
def blockHull (ℓ : ℕ) (p : PauliLabel n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun k => p k ≠ 0 ∨
    ∃ i : Fin (n - 1), i.1 % 2 = ℓ ∧ (k = siteL i ∨ k = siteR i) ∧ edgeVal i p ≠ 0

theorem mem_blockHull {ℓ : ℕ} {p : PauliLabel n} {k : Fin n} : k ∈ blockHull ℓ p ↔
    p k ≠ 0 ∨ ∃ i : Fin (n - 1), i.1 % 2 = ℓ ∧ (k = siteL i ∨ k = siteR i) ∧ edgeVal i p ≠ 0 := by
  simp [blockHull]

theorem edgeVal_ne_zero_iff {i : Fin (n - 1)} {p : PauliLabel n} :
    edgeVal i p ≠ 0 ↔ p (siteL i) ≠ 0 ∨ p (siteR i) ≠ 0 := by
  rw [ne_eq, Prod.ext_iff, not_and_or]; rfl

theorem mem_blockHull_edge {ℓ : ℕ} {p : PauliLabel n} {i : Fin (n - 1)} (hi : i.1 % 2 = ℓ) {k : Fin n}
    (hk : k = siteL i ∨ k = siteR i) : k ∈ blockHull ℓ p ↔ edgeVal i p ≠ 0 := by
  rw [mem_blockHull]
  constructor
  · rintro (h | ⟨j, hj, hkj, h⟩)
    · rw [edgeVal_ne_zero_iff]
      rcases hk with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · have : i = j := by
        have h1 : k.1 = i.1 ∨ k.1 = i.1 + 1 := hk.imp (congrArg Fin.val) (congrArg Fin.val)
        have h2 : k.1 = j.1 ∨ k.1 = j.1 + 1 := hkj.imp (congrArg Fin.val) (congrArg Fin.val)
        exact Fin.ext (by omega)
      rwa [this]
  · exact fun h => Or.inr ⟨i, hi, hk, h⟩

theorem mem_blockHull_idle {ℓ : ℕ} {p : PauliLabel n} {k : Fin n} (hk : IsIdle ℓ k) :
    k ∈ blockHull ℓ p ↔ p k ≠ 0 := by
  rw [mem_blockHull]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨i, hi, h, -⟩)
  · exact h
  · exact absurd h (not_or.2 (hk i hi))

theorem isUnion_blockHull (ℓ : ℕ) (p : PauliLabel n) : IsUnion ℓ (blockHull ℓ p) := fun i hi => by
  rw [mem_blockHull_edge hi (Or.inl rfl), mem_blockHull_edge hi (Or.inr rfl)]

theorem blockHull_subset_iff {ℓ : ℕ} {p : PauliLabel n} {I : Finset (Fin n)} (hI : IsUnion ℓ I) :
    blockHull ℓ p ⊆ I ↔ ∀ k, p k ≠ 0 → k ∈ I := by
  refine ⟨fun h k hk => h (mem_blockHull.2 (Or.inl hk)), fun h k hk => ?_⟩
  rcases mem_blockHull.1 hk with h' | ⟨i, hi, hk', hp⟩
  · exact h k h'
  · have h2 := hI i hi
    rcases edgeVal_ne_zero_iff.1 hp with hp | hp <;> rcases hk' with rfl | rfl
    · exact h _ hp
    · exact h2.1 (h _ hp)
    · exact h2.2 (h _ hp)
    · exact h _ hp

theorem blockHull_eq_empty_iff {ℓ : ℕ} {p : PauliLabel n} : blockHull ℓ p = ∅ ↔ p = 0 := by
  rw [← Finset.subset_empty, blockHull_subset_iff (fun i _ => by simp)]
  simp [funext_iff]

theorem siteForm_partner : ∀ v w : ZMod 2 × ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w →
    v.1 * (v + w).2 + v.2 * (v + w).1 = 1 := by decide +kernel

theorem sitePair_add : ∀ v w : ZMod 2 × ZMod 2, v + (v + w) = w := by decide +kernel

/-- A block invariant function does not change if a nonzero entry on an idle site is replaced by another one. -/
theorem BlockInvariant.update {ℓ : ℕ} {X : PauliLabel n → ℝ} (hX : BlockInvariant ℓ X) {k : Fin n} (hk : IsIdle ℓ k)
    {p : PauliLabel n} {w : ZMod 2 × ZMod 2} (hp : p k ≠ 0) (hw : w ≠ 0) : X (Function.update p k w) = X p := by
  by_cases h : p k = w
  · rw [← h, Function.update_eq_self]
  · have h1 : sympl p (Pi.single k (p k + w)) = 1 := by
      rw [sympl_single_right, siteForm_partner _ _ hp hw h]
    have h2 := hX (Pi.single k (p k + w)) (Or.inr ⟨k, hk, fun j hj => by simp [hj]⟩) p
    rw [← h2, transvection_of_sympl_one h1]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [sitePair_add]
    · simp [hj]

theorem BlockInvariant.setEdge {ℓ : ℕ} {X : PauliLabel n → ℝ} (hX : BlockInvariant ℓ X) {i : Fin (n - 1)}
    (hi : i.1 % 2 = ℓ) {p : PauliLabel n} {w : EdgeLabel} (hp : edgeVal i p ≠ 0) (hw : w ≠ 0) :
    X (PathGap.Qubit.setEdge i p w) = X p :=
  edgeAvg_eq_self_iff_setEdge.1 (layerAvg_eq_self_iff_edges.1 hX.layerAvg_eq i hi) p w hp hw

/-- A block invariant function depends only on the set of blocks on which the label is not zero. -/
theorem BlockInvariant.eq_of_blockHull_eq {ℓ : ℕ} {X : PauliLabel n → ℝ} (hX : BlockInvariant ℓ X) {p q : PauliLabel n}
    (h : blockHull ℓ p = blockHull ℓ q) : X p = X q := by
  have key : ∀ m, m ≤ n → ¬ IsSplit n ℓ m → X (fun k => if k.1 < m then q k else p k) = X p := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hs
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      by_cases hs' : IsSplit n ℓ (m - 1)
      · have hm2 : m - 2 + 1 < n := by have := hs'.1; have := hs'.2.1; omega
        have hi : (⟨m - 2, by omega⟩ : Fin (n - 1)).1 % 2 = ℓ := by
          have := hs'.2.2; simp only; omega
        rw [← ih (m - 2) (by omega) (by omega) (by simp only [IsSplit] at *; omega)]
        generalize hidef : (⟨m - 2, by omega⟩ : Fin (n - 1)) = i at hi
        have hiv : i.1 = m - 2 := by rw [← hidef]
        have hm3 : 2 ≤ m := by have := hs'.1; omega
        set p' : PauliLabel n := fun k => if k.1 < m - 2 then q k else p k with hp'
        have hval : edgeVal i p' = edgeVal i p := by
          simp only [edgeVal, hp', siteL, siteR, hiv]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have hset : (fun k : Fin n => if k.1 < m then q k else p k) = PathGap.Qubit.setEdge i p' (edgeVal i q) := by
          funext k
          by_cases hL : k = siteL i
          · subst hL
            rw [setEdge_siteL, ite_eq_left (by simp only [siteL]; omega)]; rfl
          by_cases hR : k = siteR i
          · subst hR
            rw [setEdge_siteR, ite_eq_left (by simp only [siteR]; omega)]; rfl
          rw [setEdge_off _ _ hL hR]
          have h1 : k.1 ≠ i.1 := fun e => hL (Fin.ext e)
          have h2 : k.1 ≠ i.1 + 1 := fun e => hR (Fin.ext e)
          simp only [hp']
          by_cases h3 : k.1 < m - 2
          · rw [ite_eq_left (by omega), ite_eq_left h3]
          · rw [ite_eq_right (by omega), ite_eq_right h3]
        rw [hset]
        have hpq : edgeVal i p ≠ 0 ↔ edgeVal i q ≠ 0 := by
          rw [← mem_blockHull_edge hi (Or.inl rfl), h, mem_blockHull_edge hi (Or.inl rfl)]
        by_cases hq : edgeVal i q = 0
        · have : edgeVal i p = 0 := by_contra fun h' => hpq.1 h' hq
          rw [hq, ← this, ← hval, setEdge_edgeVal]
        · exact hX.setEdge hi (by rw [hval]; exact hpq.2 hq) hq
      · rw [← ih (m - 1) (by omega) (by omega) hs']
        set k₀ : Fin n := ⟨m - 1, by omega⟩ with hk₀
        have hid : IsIdle ℓ k₀ := by
          intro i hi
          have := i.2
          simp only [IsSplit] at hs hs'
          simp only [hk₀, siteL, siteR, ne_eq, Fin.mk.injEq]
          omega
        set p' : PauliLabel n := fun k => if k.1 < m - 1 then q k else p k with hp'
        have hval : p' k₀ = p k₀ := by simp only [hp', hk₀]; rw [ite_eq_right (by omega)]
        have hset : (fun k : Fin n => if k.1 < m then q k else p k) = Function.update p' k₀ (q k₀) := by
          funext k
          by_cases hk : k = k₀
          · subst hk
            rw [Function.update_self, ite_eq_left (by simp only [hk₀]; omega)]
          rw [Function.update_of_ne hk]
          have h1 : k.1 ≠ m - 1 := fun e => hk (Fin.ext e)
          simp only [hp']
          by_cases h3 : k.1 < m - 1
          · rw [ite_eq_left (by omega), ite_eq_left h3]
          · rw [ite_eq_right (by omega), ite_eq_right h3]
        rw [hset]
        have hpq : p k₀ ≠ 0 ↔ q k₀ ≠ 0 := by
          rw [← mem_blockHull_idle hid, h, mem_blockHull_idle hid]
        by_cases hq : q k₀ = 0
        · have : p k₀ = 0 := by_contra fun h' => hpq.1 h' hq
          rw [hq, ← this, ← hval, Function.update_eq_self]
        · exact hX.update hid (by rw [hval]; exact hpq.2 hq) hq
  have h1 := key n le_rfl (by simp [IsSplit])
  rw [← h1]
  congr 1
  funext k
  rw [ite_eq_left k.2]

open Classical in
/-- The block invariant functions that vanish at `0` are linear combinations of the indicator functions of unions of
blocks. -/
theorem BlockInvariant.mem_span_siteInd {ℓ : ℕ} {X : PauliLabel n → ℝ} (hX : BlockInvariant ℓ X) (h0 : X 0 = 0) :
    X ∈ Submodule.span ℝ {f | ∃ I : Finset (Fin n), IsUnion ℓ I ∧ f = siteInd I} := by
  set U := Submodule.span ℝ {f : PauliLabel n → ℝ | ∃ I : Finset (Fin n), IsUnion ℓ I ∧ f = siteInd I}
  -- the indicator function of the labels with a given nonempty set of blocks
  have key : ∀ I : Finset (Fin n), IsUnion ℓ I → I ≠ ∅ → (fun p => if blockHull ℓ p = I then (1 : ℝ) else 0) ∈ U := by
    intro I
    induction I using Finset.strongInduction with
    | _ I ih =>
      intro hI hne
      have h1 : (fun p => if blockHull ℓ p = I then (1 : ℝ) else 0) = siteInd I -
          ∑ J ∈ I.ssubsets.filter fun J => IsUnion ℓ J ∧ J ≠ ∅, fun p => if blockHull ℓ p = J then (1 : ℝ) else 0 := by
        funext p
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_ite_eq]
        simp only [Finset.mem_filter, Finset.mem_ssubsets, isUnion_blockHull, true_and, siteInd,
          ← blockHull_subset_iff hI, ne_eq, blockHull_eq_empty_iff]
        by_cases hp : p = 0
        · subst hp
          have : blockHull ℓ (0 : PauliLabel n) = ∅ := blockHull_eq_empty_iff.2 rfl
          simp [this, hne.symm]
        · by_cases hs : blockHull ℓ p ⊆ I
          · by_cases he : blockHull ℓ p = I
            · simp [he, hp]
            · simp [he, hp, hs, hs.ssubset_of_ne he]
          · have he : blockHull ℓ p ≠ I := fun e => hs e.subset
            have hs' : ¬ blockHull ℓ p ⊂ I := fun h => hs h.subset
            simp [he, hs, hs']
      rw [h1]
      refine sub_mem (Submodule.subset_span ⟨I, hI, rfl⟩) (sum_mem fun J hJ => ?_)
      rw [Finset.mem_filter, Finset.mem_ssubsets] at hJ
      exact ih J hJ.1 hJ.2.1 hJ.2.2
  have hg : ∃ g : Finset (Fin n) → ℝ, ∀ p, X p = g (blockHull ℓ p) := by
    refine ⟨fun I => if h : ∃ q : PauliLabel n, blockHull ℓ q = I then X h.choose else 0, fun p => ?_⟩
    have h : ∃ q : PauliLabel n, blockHull ℓ q = blockHull ℓ p := ⟨p, rfl⟩
    simp only [h, dite_true]
    exact (hX.eq_of_blockHull_eq h.choose_spec).symm
  obtain ⟨g, hg⟩ := hg
  have h2 : X = ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => IsUnion ℓ I ∧ I ≠ ∅,
      g I • fun p => if blockHull ℓ p = I then (1 : ℝ) else 0 := by
    funext p
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnion_blockHull, ne_eq, blockHull_eq_empty_iff]
    by_cases hp : p = 0
    · simp [hp, h0]
    · simp [hp, hg p]
  rw [h2]
  exact sum_mem fun I hI => Submodule.smul_mem _ _
    (key I (Finset.mem_filter.1 hI).2.1 (Finset.mem_filter.1 hI).2.2)

/-! ## Orthogonal decomposition along the span of the words -/

/-- Orthogonal decomposition of a function of labels along a subspace. -/
theorem exists_orthogonal_decomp (U : Submodule ℝ (PauliLabel n → ℝ)) (X : PauliLabel n → ℝ) :
    ∃ Y ∈ U, ∀ f ∈ U, (X - Y) ⬝ᵥ f = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (PauliLabel n → ℝ)).symm
  let U' : Submodule ℝ (EuclideanSpace ℝ (PauliLabel n)) := U.map e.toLinearMap
  obtain ⟨y, hy, h⟩ := (Submodule.mem_map.1 (U'.starProjection_apply_mem (e X)) :
    ∃ y ∈ U, e y = U'.starProjection (e X))
  refine ⟨y, hy, fun f hf => ?_⟩
  have h1 := U'.starProjection_inner_eq_zero (e X) (e f) (Submodule.mem_map_of_mem hf)
  rw [← h] at h1
  change inner ℝ (e X - e y) (e f) = 0 at h1
  rw [← map_sub, EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [e, dotProduct_comm] using h1

/-- A function `X` that is fixed by the average over the layer `ℓ` is the sum of `Y` in the span of the words of this
layer and a function orthogonal to the span that is also fixed by the average. The averages over the other layer of
the two parts are orthogonal. -/
theorem exists_wordSpan_decomp {ℓ ℓ' : ℕ} {X : PauliLabel n → ℝ} (hX : layerAvg ℓ X = X) :
    ∃ Y ∈ wordSpan n ℓ, layerAvg ℓ (X - Y) = X - Y ∧ (∀ f ∈ wordSpan n ℓ, (X - Y) ⬝ᵥ f = 0) ∧
      (∀ f ∈ wordSpan n ℓ, layerAvg ℓ' (X - Y) ⬝ᵥ layerAvg ℓ' f = 0) := by
  obtain ⟨Y, hY, h⟩ := exists_orthogonal_decomp (wordSpan n ℓ) X
  have h1 : layerAvg ℓ (X - Y) = X - Y := by rw [layerAvg_sub, hX, layerAvg_eq_self_of_mem_wordSpan hY]
  refine ⟨Y, hY, h1, h, fun f hf => ?_⟩
  rw [layerAvg_dot, layerAvg_idem, ← h1, layerAvg_dot]
  exact h _ (layerAvg_mem_wordSpan (layerAvg_mem_wordSpan hf))

/-! ## Centred functions -/

@[simp] theorem centered_apply_zero (X : PauliLabel n → ℝ) : centered X 0 = 0 := by simp [centered]

theorem siteInd_univ_apply (p : PauliLabel n) : siteInd Finset.univ p = if p = 0 then 0 else 1 := by
  by_cases h : p = 0 <;> simp [siteInd, h]

theorem centered_eq {X : PauliLabel n → ℝ} (hX : X 0 = 0) :
    centered X = X - ((∑ q, X q) / numLabels n) • siteInd Finset.univ := by
  funext p
  rw [Pi.sub_apply, Pi.smul_apply, siteInd_univ_apply, smul_eq_mul, centered]
  by_cases h : p = 0
  · simp [h, hX]
  · simp [h]

theorem centered_add (X Y : PauliLabel n → ℝ) : centered (X + Y) = centered X + centered Y := by
  funext p
  simp only [centered, Pi.add_apply, Finset.sum_add_distrib]
  split_ifs
  · simp
  · ring

theorem centered_smul (c : ℝ) (X : PauliLabel n → ℝ) : centered (c • X) = c • centered X := by
  funext p
  simp only [centered, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs
  · simp
  · ring

/-- Centring as a linear map. -/
def centeredL (n : ℕ) : (PauliLabel n → ℝ) →ₗ[ℝ] (PauliLabel n → ℝ) where
  toFun := centered
  map_add' := centered_add
  map_smul' := centered_smul

@[simp] theorem centeredL_apply (X : PauliLabel n → ℝ) : centeredL n X = centered X := rfl

theorem numLabels_pos (hn : 1 ≤ n) : 0 < numLabels n := by
  have : (1 : ℝ) < 4 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  rw [numLabels]; linarith

theorem sum_siteInd_univ : ∑ p : PauliLabel n, siteInd Finset.univ p = numLabels n := by
  rw [sum_siteInd, Finset.card_univ, Fintype.card_fin, numLabels]

theorem siteInd_univ_dot {X : PauliLabel n → ℝ} (hX : X 0 = 0) : siteInd Finset.univ ⬝ᵥ X = ∑ p, X p := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [siteInd_univ_apply]
  by_cases h : p = 0
  · simp [h, hX]
  · simp [h]

theorem sum_centered (hn : 1 ≤ n) {X : PauliLabel n → ℝ} (hX : X 0 = 0) : ∑ p, centered X p = 0 := by
  rw [centered_eq hX]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_siteInd_univ]
  rw [div_mul_cancel₀ _ (numLabels_pos hn).ne', sub_self]

theorem centered_dot {X Y : PauliLabel n → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    centered X ⬝ᵥ Y = X ⬝ᵥ Y - (∑ p, X p) * (∑ p, Y p) / numLabels n := by
  rw [centered_eq hX, sub_dotProduct, smul_dotProduct, siteInd_univ_dot hY, smul_eq_mul, div_mul_eq_mul_div]

theorem centered_dot_centered (hn : 1 ≤ n) {X Y : PauliLabel n → ℝ} (hX : X 0 = 0) (hY : Y 0 = 0) :
    centered X ⬝ᵥ centered Y = X ⬝ᵥ Y - (∑ p, X p) * (∑ p, Y p) / numLabels n := by
  rw [centered_dot hX (centered_apply_zero Y), sum_centered hn hY, mul_zero, zero_div, sub_zero, dotProduct_comm,
    centered_dot hY hX, dotProduct_comm, mul_comm (∑ p, Y p)]

theorem ival_zero_self : (ival 0 n : Finset (Fin n)) = Finset.univ := by
  ext k; simp

theorem layerAvg_siteInd_univ (ℓ : ℕ) : layerAvg ℓ (siteInd (Finset.univ : Finset (Fin n))) = siteInd Finset.univ :=
  layerAvg_siteInd fun i _ => by simp

/-- Centring commutes with the averages. -/
theorem layerAvg_centered (ℓ : ℕ) {X : PauliLabel n → ℝ} (hX : X 0 = 0) :
    layerAvg ℓ (centered X) = centered (layerAvg ℓ X) := by
  rw [centered_eq hX, centered_eq (by rw [layerAvg_apply_zero, hX]), layerAvg_sub, layerAvg_smul,
    layerAvg_siteInd_univ, sum_layerAvg]

theorem centered_word_full (hn : 1 ≤ n) : centered (word 0 n : PauliLabel n → ℝ) = 0 := by
  rw [word_eq, centered_smul, ival_zero_self, centered_eq (siteInd_zero _), sum_siteInd_univ,
    div_self (numLabels_pos hn).ne', one_smul, sub_self, smul_zero]

end PathGap.Qubit

end
