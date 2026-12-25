import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Step2GatesToRegion.ParityLayers
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# Relative-error `k`-designs: one gate between two blocks

Let `A` and `B` be disjoint sets of sites, joined by a gate `e` with one end in each. On matrices that are fixed by the
Haar twirls of `A` and of `B` and killed by the twirl of `A ∪ B`, the twirl of the single gate `e` contracts the
Hilbert-Schmidt norm by the factor `c`, if `c` bounds the norm of the product of the two gate layers on a path of
`|A| + |B|` sites, minus the twirl of the path (`PathGap.BrickworkBound`).

* `pathPair_exists_order`: the sites of `A ∪ B` can be ordered as a path in which `e` is the only edge between `A`
  and `B`.
* **`hsN_gateCE_le_of_brickworkBound`**: the contraction of the squared norm by `c ^ 2`, for blocks of any sizes.

**Proof idea.** Order the sites as `A` without the end of `e`, then the two ends of `e`, then the rest of `B`. A gate on
a path edge inside `A` or inside `B` does nothing, because the matrix is fixed by the twirl of that block. So one of the
two layers of the path does nothing, and the other one acts exactly as `e`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The sites of `A ∪ B` can be ordered as a path in which `e` is one of the edges and every other edge has both ends in
`A` or both ends in `B`. -/
theorem pathPair_exists_order {n : ℕ} {A B : Finset (Fin n)} {e : Edge n} (hAB : Disjoint A B)
    (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    ∃ (b : ℕ) (s : Fin b ↪ Fin n) (a : Fin (b - 1)), (∀ x, x ∈ A ∪ B ↔ ∃ j, s j = x) ∧
      blockEdge s a = e ∧ ∀ i, i ≠ a →
        ((blockEdge s i).1.1 ∈ A ∧ (blockEdge s i).1.2 ∈ A) ∨
          ((blockEdge s i).1.1 ∈ B ∧ (blockEdge s i).1.2 ∈ B) := by
  set LA := (A.erase e.1.1).toList with hLA
  set LB := (B.erase e.1.2).toList with hLB
  have mA : ∀ x, x ∈ LA ↔ x ≠ e.1.1 ∧ x ∈ A := fun x => by simp [hLA]
  have mB : ∀ x, x ∈ LB ↔ x ≠ e.1.2 ∧ x ∈ B := fun x => by simp [hLB]
  have hd : ∀ x, x ∈ A → x ∈ B → False := fun x hx hy => Finset.disjoint_left.1 hAB hx hy
  set P := LA ++ [e.1.1] with hP
  set Q := e.1.2 :: LB with hQ
  have hPA : ∀ x, x ∈ P ↔ x ∈ A := fun x => by
    rw [hP, List.mem_append, mA, List.mem_singleton]
    by_cases hx : x = e.1.1
    · simp [hx, h₁]
    · simp [hx]
  have hQB : ∀ x, x ∈ Q ↔ x ∈ B := fun x => by
    rw [hQ, List.mem_cons, mB]
    by_cases hx : x = e.1.2
    · simp [hx, h₂]
    · simp [hx]
  have hPn : P.Nodup := by
    rw [hP, List.nodup_append]
    refine ⟨Finset.nodup_toList _, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    exact ((mA x).1 hx).1 (hxy.trans (List.mem_singleton.1 hy))
  have hQn : Q.Nodup := List.nodup_cons.2 ⟨fun h => ((mB _).1 h).1 rfl, Finset.nodup_toList _⟩
  have hn : (P ++ Q).Nodup := List.nodup_append.2 ⟨hPn, hQn, fun x hx y hy hxy =>
    hd x ((hPA x).1 hx) (hxy ▸ (hQB y).1 hy)⟩
  have hPl : P.length = LA.length + 1 := by simp [hP]
  have hQl : Q.length = LB.length + 1 := by simp [hQ]
  have hl : (P ++ Q).length = LA.length + 1 + (LB.length + 1) := by rw [List.length_append, hPl, hQl]
  have gA : ∀ (j : ℕ) (hj : j < (P ++ Q).length), j ≤ LA.length → (P ++ Q)[j] ∈ A := fun j hj hja => by
    rw [List.getElem_append_left (by omega)]
    exact (hPA _).1 (List.getElem_mem _)
  have gB : ∀ (j : ℕ) (hj : j < (P ++ Q).length), LA.length < j → (P ++ Q)[j] ∈ B := fun j hj hja => by
    rw [List.getElem_append_right (by omega)]
    exact (hQB _).1 (List.getElem_mem _)
  refine ⟨(P ++ Q).length, ⟨(P ++ Q).get, List.nodup_iff_injective_get.1 hn⟩, ⟨LA.length, by omega⟩,
    fun x => ?_, ?_, fun i hi => ?_⟩
  · rw [Finset.mem_union, ← hPA, ← hQB, ← List.mem_append, List.mem_iff_get]
    rfl
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change (P ++ Q)[LA.length]'(by omega) = e.1.1
      simp [hP]
    · change (P ++ Q)[LA.length + 1]'(by omega) = e.1.2
      simp [hP, hQ]
  · have hi' : (i : ℕ) ≠ LA.length := fun h => hi (Fin.ext h)
    have hib := i.2
    rcases lt_or_gt_of_ne hi' with h | h
    · exact Or.inl ⟨gA i (by omega) h.le, gA (i + 1) (by omega) h⟩
    · exact Or.inr ⟨gB i (by omega) h, gB (i + 1) (by omega) (by omega)⟩

/-- Let `re ⟨A, B⟩ = ‖Z‖²`. If `‖A‖² ≤ κ ‖Z‖²`, then `‖Z‖² ≤ κ ‖B‖²`. -/
theorem hsN_le_of_re_trace_eq {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 ≤ κ) {A B Z : Matrix ι ι ℂ}
    (h : (Aᴴ * B).trace.re = hsN Z) (hA : hsN A ≤ κ * hsN Z) : hsN Z ≤ κ * hsN B := by
  rcases (hsN_nonneg Z).eq_or_lt with hZ | hZ
  · rw [← hZ]
    exact mul_nonneg hκ (hsN_nonneg B)
  · have h1 : hsN Z ≤ hsNorm A * hsNorm B := h ▸ (le_abs_self _).trans (abs_re_trace_le A B)
    have h2 : hsN Z ^ 2 ≤ hsN A * hsN B := by
      rw [← hsNorm_sq A, ← hsNorm_sq B, ← mul_pow]
      exact pow_le_pow_left₀ hZ.le h1 2
    have h3 := mul_le_mul_of_nonneg_right hA (hsN_nonneg B)
    refine le_of_mul_le_mul_left ?_ hZ
    linarith only [h2, h3]

/-- **One gate between two blocks.** Let `c` bound the norm of the two gate layers on a path of `|A| + |B|` sites, minus
the twirl of the path. If the gate `e` joins the disjoint blocks `A` and `B`, then the twirl of `e` contracts the
squared Hilbert-Schmidt norm by the factor `c ^ 2` on matrices that are fixed by the twirls of `A` and `B` and killed by
the twirl of `A ∪ B`. -/
theorem hsN_gateCE_le_of_brickworkBound {n q t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] {A B : Finset (Fin n)}
    {e : Edge n} {c : ℝ} (hAB : Disjoint A B) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B)
    (h : PathGap.BrickworkBound q (t + 0) (A.card + B.card) c)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hA : regionCE t 0 α A V = V)
    (hB : regionCE t 0 α B V = V) (h0 : regionCE t 0 α (A ∪ B) V = 0) :
    hsN (gateCE t 0 α e V) ≤ c ^ 2 * hsN V := by
  obtain ⟨b, s, a, hs, hsa, hin⟩ := pathPair_exists_order hAB h₁ h₂
  have hb : A.card + B.card = b := by
    have hU : A ∪ B = Finset.univ.map s := Finset.ext fun x => by simp [hs x]
    rw [← Finset.card_union_of_disjoint hAB, hU, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hb] at h
  have hblock := hsN_parityLayers_sub_blockTwirl_le (p := t) (p' := 0) (α := α) s h
  rw [← regionCE_eq_blockTwirl s hs t 0 α] at hblock
  have hfix : ∀ i, i ≠ a → gateCE t 0 α (blockEdge s i) V = V := fun i hi => by
    rcases hin i hi with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rw [← hA, gateCE_regionCE t 0 α _ h₃ h₄]
    · rw [← hB, gateCE_regionCE t 0 α _ h₃ h₄]
  have hother : ∀ r, a.1 % 2 ≠ r → ∀ f ∈ (parityIdx b r).reverse.map (blockEdge s), gateCE t 0 α f V = V := by
    intro r hr f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    exact hfix i fun h => hr (by rw [← h]; exact mem_parityIdx.1 (List.mem_reverse.1 hi))
  have hsame : ∀ r, a.1 % 2 = r →
      chanList t 0 α ((parityIdx b r).reverse.map (blockEdge s)) V = gateCE t 0 α e V := by
    intro r hr
    refine chanList_eq_gateCE_of_fixed (pairwise_parityLayer_reverse s r)
      (List.mem_map.2 ⟨a, List.mem_reverse.2 (mem_parityIdx.2 hr), hsa⟩) fun f hf hfe => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact hfix i fun h => hfe (by rw [h, hsa])
  rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha
  · have h2 := hblock V
    rwa [chanList_eq_self_of_fixed (hother 1 (by omega)), hsame 0 ha, h0, sub_zero] at h2
  · have hG := isCondExp_gateCE (n := n) (q := q) t 0 α e
    have hw1 : chanList t 0 α ((parityIdx b 1).reverse.map (blockEdge s)) (gateCE t 0 α e V) = gateCE t 0 α e V := by
      rw [← hsame 1 ha]
      exact chanList_chanList_of_subset (pairwise_parityLayer_reverse s 1) (fun _ he => he) V
    have hw0 : regionCE t 0 α (A ∪ B) (gateCE t 0 α e V) = 0 := by
      rw [hG.comp_eq_of_comp_eq (isCondExp_regionCE t 0 α (A ∪ B))
        (gateCE_regionCE t 0 α e (Finset.mem_union_left _ h₁) (Finset.mem_union_right _ h₂)) V, h0]
    have h2 := hblock (gateCE t 0 α e V)
    rw [hw1, hw0, sub_zero] at h2
    refine hsN_le_of_re_trace_eq (sq_nonneg c) (congrArg Complex.re ?_) h2
    rw [trace_chanList_mul_of_fixed (hother 0 (by omega))]
    rw [← hG.map_conjTranspose, hG.trace_mul, hG.trace_mul, hG.idem]

end StrongKDesign

end
