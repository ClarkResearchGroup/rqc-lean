import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import RqcLean.Matrix.Projections.CommutingFamilies

/-!
# Two layers of gates: deleting gates and splitting into blocks

Let `O = ∏ o k` and `E = ∏ e m` be two layers of gates. The gates are orthogonal projections, and gates of the same layer
commute. This file bounds an eigenvector of `O E O` by means of operators that live on disjoint blocks of gates.
Products of gates are products over lists. Since the gates of a layer are commuting projections, such a product depends
only on the set of members of the list (`list_prod_eq_of_mem_iff`), not on the order or on repetitions.

## Main results

* `conj_list_prod_le_of_subset`: deleting gates of `E` can only increase `O E O`;
* `sandwich o e l l'`: the operator `(∏_{k ∈ l} o k) (∏_{m ∈ l'} e m) (∏_{k ∈ l} o k)`;
* `sandwich_eq_prod_blocks_mul`: if the gates `e m` that are kept are divided into blocks, and a gate `o k` commutes with
  the kept gates of every block that does not contain it, then `O E O` is the product of the operators of the blocks and
  of the gates `o k` outside all blocks; `sandwich_filter_eq` is the same for blocks given by functions
  `gate ↦ Option block`;
* `sandwich_le_prod_blocks`: deleting the gates outside the blocks gives `O E O ≤ ∏ᵢ (operator of block i)`;
* `sum_mul_list_prod_le`: if `D i T i ≤ a Q i` and `T i ≤ 1 - (1 - g) Q i`, then `(∑ᵢ D i) ∏ᵢ T i ≤ a / (1 - g)`; the
  bound does not depend on the number of blocks;
* `eigenvector_le_of_mul_le`: if `0 ≤ T ≤ R`, `0 ≤ D`, `D` commutes with `R`, `D R ≤ B` and `T x = λ x`, then
  `λ ⟪x, D x⟫ ≤ B ‖x‖²`;
* **`eigenvector_sum_blocks_le`**: if `O E O x = λ x`, then `λ ∑ᵢ ⟪x, D i x⟫ ≤ a / (1 - g) ‖x‖²`;
* **`hs_eigenvector_sum_blocks_le`**: the same for linear maps on matrices, with the pairing `re tr(Xᴴ Y)`.
-/

open Matrix

noncomputable section

namespace Rqc

/-! ## Products of commuting idempotents over lists -/

section Monoid

variable {M : Type*} [Monoid M] {κ κ' β : Type*}

/-- An element that commutes with every `f k`, `k ∈ l`, commutes with their product. -/
theorem commute_list_map_prod {x : M} {f : κ → M} {l : List κ} (h : ∀ k ∈ l, Commute x (f k)) :
    Commute x (l.map f).prod :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact h k hk

/-- The product of commuting idempotents absorbs each of its factors. -/
theorem mul_list_prod_of_mem {f : κ → M} {l : List κ} (hp : ∀ k ∈ l, IsIdempotentElem (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) {k : κ} (hk : k ∈ l) :
    f k * (l.map f).prod = (l.map f).prod := by
  induction l with
  | nil => exact absurd hk List.not_mem_nil
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hk with h | h
    · rw [h, ← mul_assoc, (hp m List.mem_cons_self).eq]
    · rw [← mul_assoc, (hc k hk m List.mem_cons_self).eq, mul_assoc,
        ih (fun j hj => hp j (List.mem_cons_of_mem m hj))
          (fun i hi j hj => hc i (List.mem_cons_of_mem m hi) j (List.mem_cons_of_mem m hj)) h]

/-- The product of commuting idempotents absorbs the product over every list of its factors. -/
theorem list_prod_mul_of_subset {f : κ → M} {l l' : List κ} (hp : ∀ k ∈ l, IsIdempotentElem (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) (hsub : ∀ k ∈ l', k ∈ l) :
    (l'.map f).prod * (l.map f).prod = (l.map f).prod := by
  induction l' with
  | nil => rw [List.map_nil, List.prod_nil, one_mul]
  | cons m l' ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih fun k hk => hsub k (List.mem_cons_of_mem m hk),
      mul_list_prod_of_mem hp hc (hsub m List.mem_cons_self)]

/-- The product of commuting idempotents over a list depends only on the set of members of the list. -/
theorem list_prod_eq_of_mem_iff {f : κ → M} {l l' : List κ} (hp : ∀ k ∈ l, IsIdempotentElem (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) (h : ∀ k, k ∈ l ↔ k ∈ l') :
    (l.map f).prod = (l'.map f).prod := by
  have h1 := list_prod_mul_of_subset hp hc fun k hk => (h k).2 hk
  have h2 := list_prod_mul_of_subset (l := l') (l' := l) (fun k hk => hp k ((h k).2 hk))
    (fun k hk m hm => hc k ((h k).2 hk) m ((h m).2 hm)) fun k hk => (h k).1 hk
  have h3 : Commute (l.map f).prod (l'.map f).prod := commute_list_map_prod fun k hk =>
    (commute_list_map_prod fun m hm => hc k ((h k).2 hk) m hm).symm
  rw [← h1, ← h3.eq, h2]

/-- The product over a concatenation of lists is the product of the products. -/
theorem list_prod_map_flatMap (f : κ → M) (b : β → List κ) (l : List β) :
    ((l.flatMap b).map f).prod = (l.map fun i => ((b i).map f).prod).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

/-! ## The operator of two layers -/

/-- The operator `(∏_{k ∈ l} o k) (∏_{m ∈ l'} e m) (∏_{k ∈ l} o k)` of two layers of gates. -/
def sandwich (o : κ → M) (e : κ' → M) (l : List κ) (l' : List κ') : M :=
  (l.map o).prod * (l'.map e).prod * (l.map o).prod

/-- An element that commutes with all gates commutes with the operator of the two layers. -/
theorem commute_sandwich {x : M} {o : κ → M} {e : κ' → M} {l : List κ} {l' : List κ'}
    (ho : ∀ k ∈ l, Commute x (o k)) (he : ∀ m ∈ l', Commute x (e m)) : Commute x (sandwich o e l l') :=
  ((commute_list_map_prod ho).mul_right (commute_list_map_prod he)).mul_right (commute_list_map_prod ho)

/-- The operators of different blocks commute. -/
theorem commute_sandwich_blocks {o : κ → M} {e : κ' → M} {lo : List κ} {le : List κ'}
    {bo : β → List κ} {be : β → List κ'} (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m))
    (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m)) (hbo : ∀ i, ∀ k ∈ bo i, k ∈ lo)
    (hbe : ∀ i, ∀ m ∈ be i, m ∈ le) (hdisj : ∀ i j, i ≠ j → ∀ k ∈ bo i, k ∉ bo j)
    (hoe : ∀ j, ∀ k ∈ lo, k ∉ bo j → ∀ m ∈ be j, Commute (o k) (e m)) (i j : β) :
    Commute (sandwich o e (bo i) (be i)) (sandwich o e (bo j) (be j)) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  · refine commute_sandwich (fun k hk => (commute_sandwich (fun m hm => ?_) fun m hm => ?_).symm)
      fun k hk => (commute_sandwich (fun m hm => ?_) fun m hm => ?_).symm
    · exact hoo k (hbo j k hk) m (hbo i m hm)
    · exact hoe i k (hbo j k hk) (hdisj j i hij.symm k hk) m hm
    · exact (hoe j m (hbo i m hm) (hdisj i j hij m hm) k hk).symm
    · exact hee k (hbe j k hk) m (hbe i m hm)

/-- If `P i` commutes with every `P j`, and with `E j` for `j ≠ i`, then `(∏ P i) (∏ E i) (∏ P i) = ∏ (P i E i P i)`. -/
theorem prod_mul_prod_mul_prod_eq {P E : β → M} {l : List β} (hl : l.Nodup) (hPP : ∀ i j, Commute (P i) (P j))
    (hPE : ∀ i j, i ≠ j → Commute (P i) (E j)) :
    (l.map P).prod * (l.map E).prod * (l.map P).prod = (l.map fun i => P i * E i * P i).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, mul_one]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hne : ∀ j ∈ l, i ≠ j := fun j hj h => hl.1 (h ▸ hj)
    have h1 : Commute (E i) (l.map P).prod := commute_list_map_prod fun j hj => (hPE j i (hne j hj).symm).symm
    have h2 : Commute (P i) (l.map E).prod := commute_list_map_prod fun j hj => hPE i j (hne j hj)
    have h3 : Commute (P i) (l.map P).prod := commute_list_map_prod fun j _ => hPP i j
    simp only [List.map_cons, List.prod_cons]
    rw [← ih hl.2]
    generalize (l.map P).prod = p at *
    generalize (l.map E).prod = q at *
    calc P i * p * (E i * q) * (P i * p) = P i * (p * E i) * (q * P i) * p := by simp only [mul_assoc]
      _ = P i * (E i * p) * (P i * q) * p := by rw [h1.eq, h2.eq]
      _ = P i * E i * (p * P i) * q * p := by simp only [mul_assoc]
      _ = P i * E i * (P i * p) * q * p := by rw [h3.eq]
      _ = P i * E i * P i * (p * q * p) := by simp only [mul_assoc]

/-- **Splitting two layers into blocks.** Let the gates `o k`, `k ∈ lo`, be commuting idempotents, and so the gates `e m`,
`m ∈ le`. Block `i` consists of the gates `o k` with `k ∈ bo i` and the gates `e m` with `m ∈ be i`. Every `e m` belongs
to a block, every `o k` belongs to a block or to the list `ro` of remaining gates, and no `o k` belongs to two blocks. If
`o k` commutes with `e m` whenever `m` is in a block that does not contain `k`, then `O E O` is the product of the
operators of the blocks and of the remaining gates. -/
theorem sandwich_eq_prod_blocks_mul [Fintype β] {o : κ → M} {e : κ' → M} {lo ro : List κ} {le : List κ'}
    {bo : β → List κ} {be : β → List κ'}
    (ho : ∀ k ∈ lo, IsIdempotentElem (o k)) (he : ∀ m ∈ le, IsIdempotentElem (e m))
    (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m)) (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m))
    (hlo : ∀ k, k ∈ lo ↔ (∃ i, k ∈ bo i) ∨ k ∈ ro) (hle : ∀ m, m ∈ le ↔ ∃ i, m ∈ be i)
    (hro : ∀ k ∈ ro, ∀ i, k ∉ bo i) (hdisj : ∀ i j, i ≠ j → ∀ k ∈ bo i, k ∉ bo j)
    (hoe : ∀ j, ∀ k ∈ lo, k ∉ bo j → ∀ m ∈ be j, Commute (o k) (e m)) :
    sandwich o e lo le =
      ((Finset.univ : Finset β).toList.map fun i => sandwich o e (bo i) (be i)).prod * (ro.map o).prod := by
  have hbo : ∀ i, ∀ k ∈ bo i, k ∈ lo := fun i k hk => (hlo k).2 (Or.inl ⟨i, hk⟩)
  have hrl : ∀ k ∈ ro, k ∈ lo := fun k hk => (hlo k).2 (Or.inr hk)
  have eO : (lo.map o).prod =
      ((Finset.univ : Finset β).toList.map fun i => ((bo i).map o).prod).prod * (ro.map o).prod := by
    rw [← list_prod_map_flatMap, ← List.prod_append, ← List.map_append]
    exact list_prod_eq_of_mem_iff ho hoo fun k => by simp [hlo k]
  have eE : (le.map e).prod = ((Finset.univ : Finset β).toList.map fun i => ((be i).map e).prod).prod := by
    rw [← list_prod_map_flatMap]
    exact list_prod_eq_of_mem_iff he hee fun m => by simp [hle m]
  have h1 : Commute (ro.map o).prod ((Finset.univ : Finset β).toList.map fun i => ((bo i).map o).prod).prod :=
    commute_list_map_prod fun i _ => commute_list_map_prod fun k hk =>
      (commute_list_map_prod fun m hm => hoo k (hbo i k hk) m (hrl m hm)).symm
  have h2 : Commute (ro.map o).prod ((Finset.univ : Finset β).toList.map fun i => ((be i).map e).prod).prod :=
    commute_list_map_prod fun i _ => commute_list_map_prod fun m hm =>
      (commute_list_map_prod fun k hk => (hoe i k (hrl k hk) (hro k hk i) m hm).symm).symm
  have h3 : (ro.map o).prod * (ro.map o).prod = (ro.map o).prod :=
    list_prod_mul_of_subset (fun k hk => ho k (hrl k hk)) (fun k hk m hm => hoo k (hrl k hk) m (hrl m hm))
      fun _ hk => hk
  have h4 := prod_mul_prod_mul_prod_eq (P := fun i => ((bo i).map o).prod) (E := fun i => ((be i).map e).prod)
    (Finset.nodup_toList (Finset.univ : Finset β))
    (fun i j => commute_list_map_prod fun m hm => (commute_list_map_prod fun k hk =>
      hoo m (hbo j m hm) k (hbo i k hk)).symm)
    (fun i j hij => commute_list_map_prod fun m hm => (commute_list_map_prod fun k hk =>
      (hoe j k (hbo i k hk) (hdisj i j hij k hk) m hm).symm).symm)
  unfold sandwich
  rw [← h4, eO, eE]
  generalize ((Finset.univ : Finset β).toList.map fun i => ((bo i).map o).prod).prod = p at *
  generalize ((Finset.univ : Finset β).toList.map fun i => ((be i).map e).prod).prod = q at *
  generalize (ro.map o).prod = r at *
  calc p * r * q * (p * r) = p * (r * q) * (p * r) := by simp only [mul_assoc]
    _ = p * (q * r) * (p * r) := by rw [h2.eq]
    _ = p * q * (r * p) * r := by simp only [mul_assoc]
    _ = p * q * (p * r) * r := by rw [h1.eq]
    _ = p * q * p * (r * r) := by simp only [mul_assoc]
    _ = p * q * p * r := by rw [h3]

/-- **Splitting two layers into blocks, with functions that assign a block to each gate.** `ao k = some i` means that
`o k` belongs to block `i`, and `ao k = none` that it belongs to no block. `ae m = some i` means that `e m` is kept and
belongs to block `i`, and `ae m = none` that it is deleted. If `o k` commutes with the kept gates of every block to which it
does not belong, then the operator of the two layers with the kept gates is the product of the operators of the blocks and
of the gates `o k` that belong to no block. -/
theorem sandwich_filter_eq [Fintype β] [DecidableEq β] {o : κ → M} {e : κ' → M} {lo : List κ} {le : List κ'}
    {ao : κ → Option β} {ae : κ' → Option β}
    (ho : ∀ k ∈ lo, IsIdempotentElem (o k)) (he : ∀ m ∈ le, IsIdempotentElem (e m))
    (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m)) (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m))
    (hoe : ∀ k ∈ lo, ∀ m ∈ le, ae m ≠ none → ao k ≠ ae m → Commute (o k) (e m)) :
    sandwich o e lo (le.filter fun m => ae m ≠ none) =
      ((Finset.univ : Finset β).toList.map fun i =>
        sandwich o e (lo.filter fun k => ao k = some i) (le.filter fun m => ae m = some i)).prod *
      ((lo.filter fun k => ao k = none).map o).prod := by
  refine sandwich_eq_prod_blocks_mul (bo := fun i => lo.filter fun k => ao k = some i)
    (be := fun i => le.filter fun m => ae m = some i) ho (fun m hm => he m (List.mem_filter.1 hm).1) hoo
    (fun k hk m hm => hee k (List.mem_filter.1 hk).1 m (List.mem_filter.1 hm).1) (fun k => ?_) (fun m => ?_)
    (fun k hk i hi => ?_) (fun i j hij k hi hj => ?_) (fun j k hk hj m hm => ?_)
  · rcases h : ao k with _ | i <;> simp [h]
  · rcases h : ae m with _ | i <;> simp [h]
  · simp only [List.mem_filter, decide_eq_true_eq] at hk hi
    rw [hk.2] at hi
    exact absurd hi.2 (by simp)
  · simp only [List.mem_filter, decide_eq_true_eq] at hi hj
    exact hij (Option.some.inj (hi.2.symm.trans hj.2))
  · simp only [List.mem_filter, decide_eq_true_eq, not_and] at hj hm
    exact hoe k hk m hm.1 (by rw [hm.2]; simp) (by rw [hm.2]; exact hj hk)

end Monoid

/-! ## Inequalities between commuting operators -/

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {κ κ' β : Type*}

omit [PartialOrder A] [StarOrderedRing A] in
/-- A real multiple of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_real_smul (c : ℝ) {x : A} (hx : IsSelfAdjoint x) : IsSelfAdjoint (c • x) :=
  (IsSelfAdjoint.all c).smul hx

/-- An inequality may be multiplied by a nonnegative element that commutes with both sides. -/
theorem mul_le_mul_right_of_commute {a b c : A} (hab : a ≤ b) (hc : 0 ≤ c) (ha : Commute a c) (hb : Commute b c) :
    a * c ≤ b * c := by
  rw [← sub_nonneg, ← sub_mul]
  exact Commute.mul_nonneg (sub_nonneg.2 hab) hc (hb.sub_left ha)

/-- The product of two commuting elements between `0` and `1` is at most the second one. -/
theorem mul_le_right_of_commute {a b : A} (ha : a ≤ 1) (hb : 0 ≤ b) (h : Commute a b) : a * b ≤ b :=
  (mul_le_mul_right_of_commute ha hb h (Commute.one_left b)).trans_eq (one_mul b)

/-- An orthogonal projection is at most `1`. -/
theorem isStarProjection_le_one {p : A} (hp : IsStarProjection p) : p ≤ 1 := sub_nonneg.1 hp.one_sub.nonneg

/-- A product of commuting nonnegative elements is nonnegative. -/
theorem list_prod_nonneg_of_commute {f : κ → A} {l : List κ} (h0 : ∀ k ∈ l, 0 ≤ f k)
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) : 0 ≤ (l.map f).prod := by
  induction l with
  | nil => exact (IsStarProjection.one A).nonneg
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons]
    exact Commute.mul_nonneg (h0 k List.mem_cons_self) (ih (fun m hm => h0 m (List.mem_cons_of_mem k hm))
      fun i hi j hj => hc i (List.mem_cons_of_mem k hi) j (List.mem_cons_of_mem k hj))
      (commute_list_map_prod fun m hm => hc k List.mem_cons_self m (List.mem_cons_of_mem k hm))

/-- A product of commuting orthogonal projections is at most `1`. -/
theorem list_prod_le_one_of_commute {f : κ → A} {l : List κ} (hp : ∀ k ∈ l, IsStarProjection (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) : (l.map f).prod ≤ 1 := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih =>
    have hp' : ∀ m ∈ l, IsStarProjection (f m) := fun m hm => hp m (List.mem_cons_of_mem k hm)
    have hc' : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (f j) := fun i hi j hj =>
      hc i (List.mem_cons_of_mem k hi) j (List.mem_cons_of_mem k hj)
    rw [List.map_cons, List.prod_cons]
    exact (mul_le_right_of_commute (isStarProjection_le_one (hp k List.mem_cons_self))
      (list_prod_nonneg_of_commute (fun m hm => (hp' m hm).nonneg) hc')
      (commute_list_map_prod fun m hm => hc k List.mem_cons_self m (List.mem_cons_of_mem k hm))).trans (ih hp' hc')

/-- A product of commuting orthogonal projections can only increase if some of the factors are deleted. -/
theorem list_prod_le_of_subset {f : κ → A} {l l' : List κ} (hp : ∀ k ∈ l, IsStarProjection (f k))
    (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m)) (hsub : ∀ k ∈ l', k ∈ l) :
    (l.map f).prod ≤ (l'.map f).prod := by
  have h : Commute (l.map f).prod (l'.map f).prod := commute_list_map_prod fun k hk =>
    (commute_list_map_prod fun m hm => hc k (hsub k hk) m hm).symm
  rw [← list_prod_mul_of_subset (fun k hk => (hp k hk).isIdempotentElem) hc hsub, ← h.eq]
  exact mul_le_right_of_commute (list_prod_le_one_of_commute hp hc)
    (list_prod_nonneg_of_commute (fun k hk => (hp k (hsub k hk)).nonneg)
      fun k hk m hm => hc k (hsub k hk) m (hsub m hm)) h

/-- **Deleting gates.** Let `O` be self-adjoint and let the `f k`, `k ∈ l`, be commuting orthogonal projections. If every
member of `l'` is in `l`, then `O (∏_{k ∈ l} f k) O ≤ O (∏_{k ∈ l'} f k) O`. -/
theorem conj_list_prod_le_of_subset {O : A} (hO : IsSelfAdjoint O) {f : κ → A} {l l' : List κ}
    (hp : ∀ k ∈ l, IsStarProjection (f k)) (hc : ∀ k ∈ l, ∀ m ∈ l, Commute (f k) (f m))
    (hsub : ∀ k ∈ l', k ∈ l) : O * (l.map f).prod * O ≤ O * (l'.map f).prod * O :=
  hO.conjugate_le_conjugate (list_prod_le_of_subset hp hc hsub)

/-- The operator of two layers of commuting orthogonal projections is nonnegative. -/
theorem sandwich_nonneg {o : κ → A} {e : κ' → A} {lo : List κ} {le : List κ'}
    (ho : ∀ k ∈ lo, IsStarProjection (o k)) (he : ∀ m ∈ le, IsStarProjection (e m))
    (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m)) (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m)) :
    0 ≤ sandwich o e lo le :=
  conjugate_nonneg_of_nonneg (list_prod_nonneg_of_commute (fun m hm => (he m hm).nonneg) hee)
    (list_prod_nonneg_of_commute (fun k hk => (ho k hk).nonneg) hoo)

/-- **Two layers are at most the product of the blocks.** Let the gates `o k`, `k ∈ lo`, be commuting orthogonal
projections, and so the gates `e m`, `m ∈ le`. Let `bo i ⊆ lo` and `be i ⊆ le` be the gates of block `i`, where no `o k`
belongs to two blocks, and let `o k` commute with `e m` whenever `m` is in a block that does not contain `k`. Then
`O E O ≤ ∏ᵢ (operator of block i)`. The gates `e m` outside all blocks are arbitrary. -/
theorem sandwich_le_prod_blocks [Fintype β] {o : κ → A} {e : κ' → A} {lo : List κ} {le : List κ'}
    {bo : β → List κ} {be : β → List κ'}
    (ho : ∀ k ∈ lo, IsStarProjection (o k)) (he : ∀ m ∈ le, IsStarProjection (e m))
    (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m)) (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m))
    (hbo : ∀ i, ∀ k ∈ bo i, k ∈ lo) (hbe : ∀ i, ∀ m ∈ be i, m ∈ le)
    (hdisj : ∀ i j, i ≠ j → ∀ k ∈ bo i, k ∉ bo j)
    (hoe : ∀ j, ∀ k ∈ lo, k ∉ bo j → ∀ m ∈ be j, Commute (o k) (e m)) :
    sandwich o e lo le ≤ ((Finset.univ : Finset β).toList.map fun i => sandwich o e (bo i) (be i)).prod := by
  classical
  have hro : ∀ k, k ∈ lo.filter (fun k => ∀ i, k ∉ bo i) ↔ k ∈ lo ∧ ∀ i, k ∉ bo i := fun k => by
    rw [List.mem_filter, decide_eq_true_eq]
  have hkept : ∀ m ∈ (Finset.univ : Finset β).toList.flatMap be, m ∈ le := fun m hm => by
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hm
    exact hbe i m hi
  have h1 : sandwich o e lo le ≤ sandwich o e lo ((Finset.univ : Finset β).toList.flatMap be) :=
    conj_list_prod_le_of_subset
      (list_prod_nonneg_of_commute (fun k hk => (ho k hk).nonneg) hoo).isSelfAdjoint he hee hkept
  have h2 := sandwich_eq_prod_blocks_mul (o := o) (e := e) (lo := lo) (ro := lo.filter fun k => ∀ i, k ∉ bo i)
    (le := (Finset.univ : Finset β).toList.flatMap be) (bo := bo) (be := be)
    (fun k hk => (ho k hk).isIdempotentElem) (fun m hm => (he m (hkept m hm)).isIdempotentElem) hoo
    (fun k hk m hm => hee k (hkept k hk) m (hkept m hm))
    (fun k => by
      rw [hro]
      refine ⟨fun hk => ?_, fun hk => hk.elim (fun ⟨i, hi⟩ => hbo i k hi) fun h => h.1⟩
      by_cases h : ∃ i, k ∈ bo i
      · exact Or.inl h
      · exact Or.inr ⟨hk, not_exists.1 h⟩)
    (fun m => by simp) (fun k hk => ((hro k).1 hk).2) hdisj hoe
  have h3 : Commute (((lo.filter fun k => ∀ i, k ∉ bo i).map o).prod)
      ((Finset.univ : Finset β).toList.map fun i => sandwich o e (bo i) (be i)).prod :=
    commute_list_map_prod fun i _ => (commute_list_map_prod fun k hk =>
      (commute_sandwich (fun m hm => hoo k ((hro k).1 hk).1 m (hbo i m hm))
        fun m hm => hoe i k ((hro k).1 hk).1 (((hro k).1 hk).2 i) m hm).symm).symm
  refine h1.trans ?_
  rw [h2, ← h3.eq]
  refine mul_le_right_of_commute (list_prod_le_one_of_commute (fun k hk => ho k ((hro k).1 hk).1)
    fun k hk m hm => hoo k ((hro k).1 hk).1 m ((hro m).1 hm).1) (list_prod_nonneg_of_commute (fun i _ => ?_)
      fun i _ j _ => commute_sandwich_blocks hoo hee hbo hbe hdisj hoe i j) h3
  exact sandwich_nonneg (fun k hk => ho k (hbo i k hk)) (fun m hm => he m (hbe i m hm))
    (fun k hk m hm => hoo k (hbo i k hk) m (hbo i m hm)) fun k hk m hm => hee k (hbe i k hk) m (hbe i m hm)

/-! ## The bound on the sum over the blocks -/

/-- **A bound that does not depend on the number of blocks.** Let `0 ≤ T i`, `0 ≤ Q i ≤ 1`, `D i T i ≤ a Q i` and
`T i ≤ 1 - (1 - g) Q i` with `a ≥ 0` and `0 ≤ g < 1`. Assume that the `T i` commute with all `T j`, `D j` and `Q j`, and
that the `Q i` commute with each other. Then `(∑ᵢ D i) ∏ᵢ T i ≤ a / (1 - g)`. -/
theorem sum_mul_list_prod_le {D T Q : β → A} {a g : ℝ} (ha : 0 ≤ a) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hT : ∀ i, 0 ≤ T i) (hQ0 : ∀ i, 0 ≤ Q i) (hQ1 : ∀ i, Q i ≤ 1) (hDT : ∀ i, D i * T i ≤ a • Q i)
    (hTG : ∀ i, T i ≤ 1 - (1 - g) • Q i) (cTT : ∀ i j, Commute (T i) (T j)) (cDT : ∀ i j, Commute (D i) (T j))
    (cQT : ∀ i j, Commute (Q i) (T j)) (cQQ : ∀ i j, Commute (Q i) (Q j)) (l : List β) :
    (l.map D).sum * (l.map T).prod ≤ (a / (1 - g)) • (1 : A) := by
  have hg : 0 < 1 - g := sub_pos.2 hg1
  obtain ⟨G, hG⟩ : ∃ G : β → A, ∀ i, G i = 1 - (1 - g) • Q i := ⟨_, fun _ => rfl⟩
  have cGx : ∀ (x : A) (i : β), Commute (Q i) x → Commute (G i) x := fun x i h => by
    rw [hG]
    exact (Commute.one_left x).sub_left (h.smul_left _)
  have hG0 : ∀ i, 0 ≤ G i := fun i => by
    rw [hG, sub_nonneg]
    calc (1 - g) • Q i ≤ (1 : ℝ) • Q i := smul_le_smul_of_nonneg_right (by linarith only [hg0]) (hQ0 i)
      _ ≤ 1 := by rw [one_smul]; exact hQ1 i
  have hG1 : ∀ i, G i ≤ 1 := fun i => by
    rw [hG]
    exact sub_le_self _ (smul_nonneg hg.le (hQ0 i))
  have hTG' : ∀ i, T i ≤ G i := fun i => (hTG i).trans_eq (hG i).symm
  have cGT : ∀ i j, Commute (G i) (T j) := fun i j => cGx _ i (cQT i j)
  have cQG : ∀ i j, Commute (Q i) (G j) := fun i j => (cGx _ j (cQQ j i)).symm
  have cGG : ∀ i j, Commute (G i) (G j) := fun i j => cGx _ i (cQG i j)
  have key : 0 ≤ (l.map T).prod ∧ (l.map T).prod ≤ (l.map G).prod ∧ (l.map G).prod ≤ 1 ∧
      (1 - g) • ((l.map D).sum * (l.map T).prod) ≤ a • (1 - (l.map G).prod) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, zero_mul, smul_zero, sub_self]
      exact ⟨(IsStarProjection.one A).nonneg, le_rfl, le_rfl, le_rfl⟩
    | cons i l ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have cT : ∀ x : A, (∀ j, Commute x (T j)) → Commute x (l.map T).prod := fun x h =>
        commute_list_map_prod fun j _ => h j
      have cG : ∀ x : A, (∀ j, Commute x (G j)) → Commute x (l.map G).prod := fun x h =>
        commute_list_map_prod fun j _ => h j
      have cS : Commute (l.map D).sum (T i) := Commute.list_sum_left _ _ fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        exact cDT j i
      have c1 : Commute (T i) (l.map T).prod := cT _ (cTT i)
      have c2 : Commute (G i) (l.map T).prod := cT _ (cGT i)
      have c3 : Commute (Q i) (l.map T).prod := cT _ (cQT i)
      have c4 : Commute (D i) (l.map T).prod := cT _ (cDT i)
      have c5 : Commute (T i) (l.map G).prod := cG _ fun j => (cGT j i).symm
      have c6 : Commute (G i) (l.map G).prod := cG _ (cGG i)
      have c7 : Commute (Q i) (l.map G).prod := cG _ (cQG i)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      generalize (l.map D).sum = S at *
      generalize (l.map T).prod = R at *
      generalize (l.map G).prod = W at *
      refine ⟨Commute.mul_nonneg (hT i) h0 c1, ?_, ?_, ?_⟩
      · refine (mul_le_mul_right_of_commute (hTG' i) h0 c1 c2).trans ?_
        rw [c2.eq, c6.eq]
        exact mul_le_mul_right_of_commute h1 (hG0 i) c2.symm c6.symm
      · exact (mul_le_right_of_commute (hG1 i) (h0.trans h1) c6).trans h2
      · have e1 : (D i + S) * (T i * R) = D i * T i * R + S * R * T i := by
          rw [add_mul, ← mul_assoc, mul_assoc S R, c1.eq]
        have b1 : D i * T i * R ≤ a • (Q i * W) := by
          refine (mul_le_mul_right_of_commute (hDT i) h0 (c4.mul_left c1) (c3.smul_left a)).trans ?_
          rw [smul_mul_assoc]
          refine smul_le_smul_of_nonneg_left ?_ ha
          rw [c3.eq, c7.eq]
          exact mul_le_mul_right_of_commute h1 (hQ0 i) c3.symm c7.symm
        have b2 : (1 - g) • (S * R) * T i ≤ a • (1 - W) * T i :=
          mul_le_mul_right_of_commute h3 (hT i) ((cS.mul_left c1.symm).smul_left _)
            (((Commute.one_left _).sub_left c5.symm).smul_left _)
        have b3 : a • (1 - W) * T i ≤ a • (1 - W) * G i := by
          rw [smul_mul_assoc, smul_mul_assoc]
          refine smul_le_smul_of_nonneg_left ?_ ha
          rw [← ((Commute.one_right (T i)).sub_right c5).eq, ← ((Commute.one_right (G i)).sub_right c6).eq]
          exact mul_le_mul_right_of_commute (hTG' i) (sub_nonneg.2 h2) ((Commute.one_right _).sub_right c5)
            ((Commute.one_right _).sub_right c6)
        have b4 : 0 ≤ a • ((1 - G i) * (1 - W)) := smul_nonneg ha
          (Commute.mul_nonneg (sub_nonneg.2 (hG1 i)) (sub_nonneg.2 h2)
            ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right c6)))
        have e2 : a • (1 - G i * W) =
            (1 - g) • (a • (Q i * W)) + a • (1 - W) * G i + a • ((1 - G i) * (1 - W)) := by
          have h : (1 - g) • Q i = 1 - G i := by rw [hG, sub_sub_cancel]
          rw [smul_comm (1 - g) a, ← smul_mul_assoc (1 - g), h, smul_mul_assoc a (1 - W), ← smul_add, ← smul_add,
            sub_mul 1 W, ← c6.eq]
          congr 1
          noncomm_ring
        rw [e1, smul_add, ← smul_mul_assoc (1 - g) (S * R), e2]
        exact (add_le_add (smul_le_smul_of_nonneg_left b1 hg.le) (b2.trans b3)).trans (le_add_of_nonneg_right b4)
  obtain ⟨h0, h1, -, h3⟩ := key
  have h4 : (1 - g) • ((l.map D).sum * (l.map T).prod) ≤ a • (1 : A) :=
    h3.trans (smul_le_smul_of_nonneg_left (sub_le_self _ (h0.trans h1)) ha)
  have h5 := smul_le_smul_of_nonneg_left h4 (inv_nonneg.2 hg.le)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hg.ne', one_smul, inv_mul_eq_div] at h5

end CStar

/-! ## Eigenvectors -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {κ κ' β : Type*}

omit [CompleteSpace H] in
/-- `S ≤ T` implies `re ⟪x, S x⟫ ≤ re ⟪x, T x⟫`. -/
theorem re_inner_le_of_le {S T : H →L[ℂ] H} (h : S ≤ T) (x : H) : (inner ℂ x (S x)).re ≤ (inner ℂ x (T x)).re := by
  have h1 : 0 ≤ (inner ℂ x ((T - S) x)).re := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right x
  rw [_root_.sub_apply, inner_sub_right, Complex.sub_re] at h1
  linarith only [h1]

omit [CompleteSpace H] in
/-- A nonnegative operator can be moved to the other side of the inner product. -/
theorem inner_apply_left_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x y : H) : inner ℂ (T x) y = inner ℂ x (T y) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).isSymmetric x y

/-- **The eigenvector argument.** Let `0 ≤ T ≤ R` and `0 ≤ D`, let `D` commute with `R`, and let `D R ≤ B`. If
`T x = λ x`, then `λ ⟪x, D x⟫ ≤ B ‖x‖²`. -/
theorem eigenvector_le_of_mul_le {T R D : H →L[ℂ] H} {B lam : ℝ} (hT : 0 ≤ T) (hTR : T ≤ R) (hD : 0 ≤ D)
    (hDR : Commute D R) (hB : D * R ≤ B • (1 : H →L[ℂ] H)) {x : H} (hx : T x = (lam : ℂ) • x) :
    lam * (inner ℂ x (D x)).re ≤ B * ‖x‖ ^ 2 := by
  -- `D R D ≤ B D`
  have h1 : D * R * D ≤ B • D := by
    have h := mul_le_mul_right_of_commute hB hD ((Commute.refl D).mul_left hDR.symm)
      ((Commute.one_left D).smul_left B)
    rwa [smul_mul_assoc, one_mul] at h
  have h2 : (inner ℂ (D x) (T (D x))).re ≤ B * (inner ℂ x (D x)).re := by
    refine (re_inner_le_of_le hTR (D x)).trans ?_
    have h := re_inner_le_of_le h1 x
    have e1 : inner ℂ x ((D * R * D) x) = inner ℂ (D x) (R (D x)) := (inner_apply_left_of_nonneg hD _ _).symm
    have e2 : (inner ℂ x ((B • D) x)).re = B * (inner ℂ x (D x)).re := by
      have e : (B • D) x = (B : ℂ) • D x := rfl
      rw [e, inner_smul_right, Complex.re_ofReal_mul]
    rwa [e1, e2] at h
  have hm : 0 ≤ (inner ℂ x (D x)).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hD).re_inner_nonneg_right x
  have hxx : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rcases (sq_nonneg ‖x‖).eq_or_lt with hn | hn
  · have hx0 : x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hn.symm)
    simp [hx0]
  rcases hm.eq_or_lt with hm0 | hm0
  · -- `⟪x, D x⟫ = 0`, and `0 ≤ D R ≤ B`
    have h := re_inner_le_of_le ((Commute.mul_nonneg hD (hT.trans hTR) hDR).trans hB) x
    have e : (B • (1 : H →L[ℂ] H)) x = (B : ℂ) • x := rfl
    rw [_root_.zero_apply, inner_zero_right, Complex.zero_re, e, inner_smul_right, Complex.re_ofReal_mul, hxx] at h
    rwa [← hm0, mul_zero]
  -- the form of `T` at `⟪x, D x⟫ x - ‖x‖² D x`
  have h3 : 0 ≤ (inner ℂ (((inner ℂ x (D x)).re : ℂ) • x - ((‖x‖ ^ 2 : ℝ) : ℂ) • D x)
      (T (((inner ℂ x (D x)).re : ℂ) • x - ((‖x‖ ^ 2 : ℝ) : ℂ) • D x))).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).re_inner_nonneg_right _
  have e3 : inner ℂ x (T (D x)) = (lam : ℂ) * inner ℂ x (D x) := by
    rw [← inner_apply_left_of_nonneg hT, hx, inner_smul_left, Complex.conj_ofReal]
  have e4 : (inner ℂ (D x) x).re = (inner ℂ x (D x)).re := by rw [inner_apply_left_of_nonneg hD]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hx, e3,
    Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hxx, e4] at h3
  generalize (inner ℂ x (D x)).re = m at *
  generalize ‖x‖ ^ 2 = n at *
  have h4 : n * m * (lam * m) ≤ n * m * (B * n) := by
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hn.le hn.le)
    linarith only [h3, h5]
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Eigenvectors of two layers of gates, and operators on blocks.** Let the gates `o k`, `k ∈ lo`, be commuting
orthogonal projections, and so the gates `e m`, `m ∈ le`. Let `bo i ⊆ lo` and `be i ⊆ le` be the gates of block `i`, where
no `o k` belongs to two blocks, and let `o k` commute with `e m` whenever `m` is in a block that does not contain `k`. Write
`T i` for the operator `O E O` of block `i`. Let `D i ≥ 0` and `0 ≤ Q i ≤ 1` commute with all gates of the blocks, let the
`Q i` commute with each other, and let `D i T i ≤ a Q i` and `T i ≤ 1 - (1 - g) Q i`, with `a ≥ 0`, `0 ≤ g < 1`. If
`O E O x = λ x`, then `λ ∑ᵢ ⟪x, D i x⟫ ≤ a / (1 - g) ‖x‖²`. -/
theorem eigenvector_sum_blocks_le [Fintype β] {o : κ → H →L[ℂ] H} {e : κ' → H →L[ℂ] H} {lo : List κ} {le : List κ'}
    {bo : β → List κ} {be : β → List κ'}
    (ho : ∀ k ∈ lo, IsStarProjection (o k)) (he : ∀ m ∈ le, IsStarProjection (e m))
    (hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (o k) (o m)) (hee : ∀ k ∈ le, ∀ m ∈ le, Commute (e k) (e m))
    (hbo : ∀ i, ∀ k ∈ bo i, k ∈ lo) (hbe : ∀ i, ∀ m ∈ be i, m ∈ le)
    (hdisj : ∀ i j, i ≠ j → ∀ k ∈ bo i, k ∉ bo j)
    (hoe : ∀ j, ∀ k ∈ lo, k ∉ bo j → ∀ m ∈ be j, Commute (o k) (e m))
    {D Q : β → H →L[ℂ] H} (hD : ∀ i, 0 ≤ D i) (hQ0 : ∀ i, 0 ≤ Q i) (hQ1 : ∀ i, Q i ≤ 1)
    (hDo : ∀ i j, ∀ k ∈ bo j, Commute (D i) (o k)) (hDe : ∀ i j, ∀ m ∈ be j, Commute (D i) (e m))
    (hQo : ∀ i j, ∀ k ∈ bo j, Commute (Q i) (o k)) (hQe : ∀ i j, ∀ m ∈ be j, Commute (Q i) (e m))
    (hQQ : ∀ i j, Commute (Q i) (Q j)) {a g : ℝ} (ha : 0 ≤ a) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hDT : ∀ i, D i * sandwich o e (bo i) (be i) ≤ a • Q i)
    (hTG : ∀ i, sandwich o e (bo i) (be i) ≤ 1 - (1 - g) • Q i)
    {lam : ℝ} {x : H} (hx : sandwich o e lo le x = (lam : ℂ) • x) :
    lam * ∑ i, (inner ℂ x (D i x)).re ≤ a / (1 - g) * ‖x‖ ^ 2 := by
  have cDT : ∀ i j, Commute (D i) (sandwich o e (bo j) (be j)) := fun i j => commute_sandwich (hDo i j) (hDe i j)
  have hsum : ((Finset.univ : Finset β).toList.map D).sum = ∑ i, D i := Finset.sum_map_toList _ _
  have hB := sum_mul_list_prod_le (T := fun i => sandwich o e (bo i) (be i)) ha hg0 hg1
    (fun i => sandwich_nonneg (fun k hk => ho k (hbo i k hk)) (fun m hm => he m (hbe i m hm))
      (fun k hk m hm => hoo k (hbo i k hk) m (hbo i m hm)) fun k hk m hm => hee k (hbe i k hk) m (hbe i m hm))
    hQ0 hQ1 hDT hTG (commute_sandwich_blocks hoo hee hbo hbe hdisj hoe) cDT
    (fun i j => commute_sandwich (hQo i j) (hQe i j)) hQQ (Finset.univ : Finset β).toList
  rw [hsum] at hB
  have h := eigenvector_le_of_mul_le (sandwich_nonneg ho he hoo hee)
    (sandwich_le_prod_blocks ho he hoo hee hbo hbe hdisj hoe) (Finset.sum_nonneg fun i _ => hD i)
    (commute_list_map_prod fun j _ => Commute.sum_left _ _ _ fun i _ => cDT i j) hB hx
  rwa [_root_.sum_apply, inner_sum, Complex.re_sum] at h

end Hilbert

/-! ## Linear maps on matrices -/

section Matrix

variable {ι : Type*} [Fintype ι] {κ κ' β : Type*}

/-- A linear map on matrices as a continuous linear operator on `EuclideanSpace ℂ (ι × ι)`. -/
def hsCLM (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap (hsOp E)

theorem hsCLM_vecE (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : hsCLM E (vecE X) = vecE (E X) :=
  hsOp_vecE E X

omit [Fintype ι] in
/-- Two operators on `EuclideanSpace ℂ (ι × ι)` are equal if they agree on all matrices. -/
theorem clm_ext_vecE {S T : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)}
    (h : ∀ X : Matrix ι ι ℂ, S (vecE X) = T (vecE X)) : S = T :=
  ContinuousLinearMap.ext fun x => by
    obtain ⟨X, rfl⟩ := vecE.surjective x
    exact h X

theorem hsCLM_comp (E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : hsCLM (E ∘ₗ F) = hsCLM E * hsCLM F :=
  clm_ext_vecE fun X => by
    change hsCLM (E ∘ₗ F) (vecE X) = hsCLM E (hsCLM F (vecE X))
    rw [hsCLM_vecE, hsCLM_vecE, hsCLM_vecE, LinearMap.comp_apply]

theorem hsCLM_listComp (E : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l : List κ) :
    hsCLM (listComp E l) = (l.map fun i => hsCLM (E i)).prod := by
  induction l with
  | nil => exact clm_ext_vecE fun X => hsCLM_vecE _ X
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← hsCLM_comp]
    rfl

/-- Linear maps on matrices that commute pointwise give commuting operators. -/
theorem commute_hsCLM {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : ∀ X, E (F X) = F (E X)) :
    Commute (hsCLM E) (hsCLM F) :=
  clm_ext_vecE fun X => by
    rw [← hsCLM_comp, ← hsCLM_comp, hsCLM_vecE, hsCLM_vecE, LinearMap.comp_apply, LinearMap.comp_apply, h]

/-- A linear map on matrices that is symmetric for `tr(Xᴴ Y)` gives a self-adjoint operator. -/
theorem isSelfAdjoint_hsCLM {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : ∀ X Y, ((E X)ᴴ * Y).trace = (Xᴴ * E Y).trace) : IsSelfAdjoint (hsCLM E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  obtain ⟨X, rfl⟩ := vecE.surjective x
  obtain ⟨Y, rfl⟩ := vecE.surjective y
  change inner ℂ (hsCLM E (vecE X)) (vecE Y) = inner ℂ (vecE X) (hsCLM E (vecE Y))
  rw [hsCLM_vecE, hsCLM_vecE, inner_vecE, inner_vecE, hE]

/-- A Hilbert–Schmidt projection gives an orthogonal projection. -/
theorem IsHSProjection.isStarProjection_hsCLM {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) :
    IsStarProjection (hsCLM E) where
  isIdempotentElem := clm_ext_vecE fun X => by
    rw [← hsCLM_comp, hsCLM_vecE, hsCLM_vecE, LinearMap.comp_apply, hE.idem]
  isSelfAdjoint := isSelfAdjoint_hsCLM hE.trace_symm

/-- Self-adjoint operators on `EuclideanSpace ℂ (ι × ι)` are compared through their quadratic forms on matrices. -/
theorem clm_le_of_vecE {S T : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T)
    (h : ∀ X : Matrix ι ι ℂ, (inner ℂ (vecE X) (S (vecE X))).re ≤ (inner ℂ (vecE X) (T (vecE X))).re) : S ≤ T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hT.sub hS, fun x => ?_⟩
  obtain ⟨X, rfl⟩ := vecE.surjective x
  have e : (T - S).reApplyInnerSelf (vecE X) = (inner ℂ (vecE X) ((T - S) (vecE X))).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [e, _root_.sub_apply, inner_sub_right, Complex.sub_re]
  linarith only [h X]

/-- The operator of two layers acts on matrices as the composition of the layers. -/
theorem sandwich_hsCLM_vecE (O : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (E : κ' → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (l : List κ) (l' : List κ') (Y : Matrix ι ι ℂ) :
    sandwich (fun k => hsCLM (O k)) (fun m => hsCLM (E m)) l l' (vecE Y) =
      vecE (listComp O l (listComp E l' (listComp O l Y))) := by
  unfold sandwich
  rw [← hsCLM_listComp, ← hsCLM_listComp, ← hsCLM_comp, ← hsCLM_comp, hsCLM_vecE]
  rfl

/-- The quadratic form of `c (1 - F)` on matrices. -/
theorem re_inner_smul_one_sub_hsCLM (c : ℝ) (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (Y : Matrix ι ι ℂ) :
    (inner ℂ (vecE Y) ((c • (1 - hsCLM F)) (vecE Y))).re = c * (hsRe Y Y - hsRe Y (F Y)) := by
  have e : (c • (1 - hsCLM F)) (vecE Y) = (c : ℂ) • (vecE Y - hsCLM F (vecE Y)) := rfl
  rw [e, inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re, hsCLM_vecE, re_inner_vecE,
    re_inner_vecE]

/-- `⟨Y, S Y⟩ ≤ a ⟨Y, Y - F Y⟩` for all matrices `Y` gives `S ≤ a (1 - F)`. -/
theorem clm_le_smul_one_sub {S : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)} (hS : IsSelfAdjoint S)
    {F L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : IsHSProjection F) (hL : ∀ Y, S (vecE Y) = vecE (L Y)) {a : ℝ}
    (h : ∀ Y, hsRe Y (L Y) ≤ a * hsRe Y (Y - F Y)) : S ≤ a • (1 - hsCLM F) := by
  refine clm_le_of_vecE hS (isSelfAdjoint_real_smul a hF.isStarProjection_hsCLM.one_sub.isSelfAdjoint) fun Y => ?_
  have e : hsRe Y (Y - F Y) = hsRe Y Y - hsRe Y (F Y) := by
    rw [← re_inner_vecE, map_sub, inner_sub_right, Complex.sub_re, re_inner_vecE, re_inner_vecE]
  rw [hL, re_inner_vecE, re_inner_smul_one_sub_hsCLM, ← e]
  exact h Y

/-- `⟨Y, S Y⟩ ≤ g ⟨Y, Y⟩ + (1 - g) ⟨Y, F Y⟩` for all matrices `Y` gives `S ≤ 1 - (1 - g) (1 - F)`. -/
theorem clm_le_one_sub_smul {S : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)} (hS : IsSelfAdjoint S)
    {F L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : IsHSProjection F) (hL : ∀ Y, S (vecE Y) = vecE (L Y)) {g : ℝ}
    (h : ∀ Y, hsRe Y (L Y) ≤ g * hsRe Y Y + (1 - g) * hsRe Y (F Y)) : S ≤ 1 - (1 - g) • (1 - hsCLM F) := by
  refine clm_le_of_vecE hS ((IsSelfAdjoint.one _).sub
    (isSelfAdjoint_real_smul (1 - g) hF.isStarProjection_hsCLM.one_sub.isSelfAdjoint)) fun Y => ?_
  rw [hL, re_inner_vecE, _root_.sub_apply, inner_sub_right, Complex.sub_re, re_inner_smul_one_sub_hsCLM,
    one_apply_eq_self, re_inner_vecE]
  linarith only [h Y]

/-- A symmetric linear map on matrices with a nonnegative quadratic form gives a nonnegative operator. -/
theorem hsCLM_nonneg {D : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hD : ∀ X Y, ((D X)ᴴ * Y).trace = (Xᴴ * D Y).trace)
    (hD0 : ∀ X, 0 ≤ hsRe X (D X)) : 0 ≤ hsCLM D :=
  clm_le_of_vecE (IsSelfAdjoint.of_nonneg le_rfl) (isSelfAdjoint_hsCLM hD) fun Y => by
    rw [_root_.zero_apply, inner_zero_right, Complex.zero_re, hsCLM_vecE, re_inner_vecE]
    exact hD0 Y

/-- **Eigenvectors of two layers of gates, for linear maps on matrices.** Let the maps `O k`, `k ∈ lo`, be commuting
Hilbert–Schmidt projections, and so the `E m`, `m ∈ le`. Let `bo i ⊆ lo` and `be i ⊆ le` be the gates of block `i`, where no
`O k` belongs to two blocks, and let `O k` commute with `E m` whenever `m` is in a block that does not contain `k`. Write
`T i` for the composition `O E O` over the gates of block `i`. Let `D i` be symmetric and nonnegative and let `F i` be
Hilbert–Schmidt projections, which commute with each other; let `D i` and `F i` commute with all gates of the blocks. If
`⟨X, D i T i X⟩ ≤ a ⟨X, X - F i X⟩` and `⟨X, T i X⟩ ≤ g ⟨X, X⟩ + (1 - g) ⟨X, F i X⟩` for all `X`, with `a ≥ 0` and
`0 ≤ g < 1`, then `O E O X = λ X` implies `λ ∑ᵢ ⟨X, D i X⟩ ≤ a / (1 - g) ⟨X, X⟩`. -/
theorem hs_eigenvector_sum_blocks_le [Fintype β] {O : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {E : κ' → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {lo : List κ} {le : List κ'} {bo : β → List κ} {be : β → List κ'}
    (hO : ∀ k ∈ lo, IsHSProjection (O k)) (hE : ∀ m ∈ le, IsHSProjection (E m))
    (hOO : ∀ k ∈ lo, ∀ m ∈ lo, ∀ X, O k (O m X) = O m (O k X))
    (hEE : ∀ k ∈ le, ∀ m ∈ le, ∀ X, E k (E m X) = E m (E k X))
    (hbo : ∀ i, ∀ k ∈ bo i, k ∈ lo) (hbe : ∀ i, ∀ m ∈ be i, m ∈ le)
    (hdisj : ∀ i j, i ≠ j → ∀ k ∈ bo i, k ∉ bo j)
    (hOE : ∀ j, ∀ k ∈ lo, k ∉ bo j → ∀ m ∈ be j, ∀ X, O k (E m X) = E m (O k X))
    {D F : β → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hD : ∀ i X Y, ((D i X)ᴴ * Y).trace = (Xᴴ * D i Y).trace) (hD0 : ∀ i X, 0 ≤ hsRe X (D i X))
    (hF : ∀ i, IsHSProjection (F i))
    (hDO : ∀ i j, ∀ k ∈ bo j, ∀ X, D i (O k X) = O k (D i X))
    (hDE : ∀ i j, ∀ m ∈ be j, ∀ X, D i (E m X) = E m (D i X))
    (hFO : ∀ i j, ∀ k ∈ bo j, ∀ X, F i (O k X) = O k (F i X))
    (hFE : ∀ i j, ∀ m ∈ be j, ∀ X, F i (E m X) = E m (F i X))
    (hFF : ∀ i j X, F i (F j X) = F j (F i X)) {a g : ℝ} (ha : 0 ≤ a) (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hDT : ∀ i X, hsRe X (D i (listComp O (bo i) (listComp E (be i) (listComp O (bo i) X)))) ≤
      a * hsRe X (X - F i X))
    (hT : ∀ i X, hsRe X (listComp O (bo i) (listComp E (be i) (listComp O (bo i) X))) ≤
      g * hsRe X X + (1 - g) * hsRe X (F i X))
    {lam : ℝ} {X : Matrix ι ι ℂ}
    (hX : listComp O lo (listComp E le (listComp O lo X)) = (lam : ℂ) • X) :
    lam * ∑ i, hsRe X (D i X) ≤ a / (1 - g) * hsRe X X := by
  have ho : ∀ k ∈ lo, IsStarProjection (hsCLM (O k)) := fun k hk => (hO k hk).isStarProjection_hsCLM
  have he : ∀ m ∈ le, IsStarProjection (hsCLM (E m)) := fun m hm => (hE m hm).isStarProjection_hsCLM
  have hoo : ∀ k ∈ lo, ∀ m ∈ lo, Commute (hsCLM (O k)) (hsCLM (O m)) := fun k hk m hm =>
    commute_hsCLM (hOO k hk m hm)
  have hee : ∀ k ∈ le, ∀ m ∈ le, Commute (hsCLM (E k)) (hsCLM (E m)) := fun k hk m hm =>
    commute_hsCLM (hEE k hk m hm)
  have hDnn : ∀ i, 0 ≤ hsCLM (D i) := fun i => hsCLM_nonneg (hD i) (hD0 i)
  have hTnn : ∀ i, 0 ≤ sandwich (fun k => hsCLM (O k)) (fun m => hsCLM (E m)) (bo i) (be i) := fun i =>
    sandwich_nonneg (fun k hk => ho k (hbo i k hk)) (fun m hm => he m (hbe i m hm))
      (fun k hk m hm => hoo k (hbo i k hk) m (hbo i m hm)) fun k hk m hm => hee k (hbe i k hk) m (hbe i m hm)
  have hQ : ∀ i, IsStarProjection (1 - hsCLM (F i)) := fun i => (hF i).isStarProjection_hsCLM.one_sub
  have hDo : ∀ i j, ∀ k ∈ bo j, Commute (hsCLM (D i)) (hsCLM (O k)) := fun i j k hk =>
    commute_hsCLM (hDO i j k hk)
  have hDe : ∀ i j, ∀ m ∈ be j, Commute (hsCLM (D i)) (hsCLM (E m)) := fun i j m hm =>
    commute_hsCLM (hDE i j m hm)
  have hT1 : ∀ i, hsCLM (D i) * sandwich (fun k => hsCLM (O k)) (fun m => hsCLM (E m)) (bo i) (be i) ≤
      a • (1 - hsCLM (F i)) := fun i =>
    clm_le_smul_one_sub (L := D i ∘ₗ listComp O (bo i) ∘ₗ listComp E (be i) ∘ₗ listComp O (bo i))
      (((hDnn i).isSelfAdjoint.commute_iff (hTnn i).isSelfAdjoint).1 (commute_sandwich (hDo i i) (hDe i i))) (hF i)
      (fun Y => (congrArg (hsCLM (D i)) (sandwich_hsCLM_vecE O E _ _ Y)).trans (hsCLM_vecE _ _)) (hDT i)
  have hT2 : ∀ i, sandwich (fun k => hsCLM (O k)) (fun m => hsCLM (E m)) (bo i) (be i) ≤
      1 - (1 - g) • (1 - hsCLM (F i)) := fun i =>
    clm_le_one_sub_smul (L := listComp O (bo i) ∘ₗ listComp E (be i) ∘ₗ listComp O (bo i))
      (hTnn i).isSelfAdjoint (hF i) (fun Y => sandwich_hsCLM_vecE O E _ _ Y) (hT i)
  have hx : sandwich (fun k => hsCLM (O k)) (fun m => hsCLM (E m)) lo le (vecE X) = (lam : ℂ) • vecE X := by
    rw [sandwich_hsCLM_vecE, hX, map_smul]
  have h := eigenvector_sum_blocks_le ho he hoo hee hbo hbe hdisj
    (fun j k hk hj m hm => commute_hsCLM (hOE j k hk hj m hm)) hDnn (fun i => (hQ i).nonneg)
    (fun i => isStarProjection_le_one (hQ i)) hDo hDe
    (fun i j k hk => (Commute.one_left _).sub_left (commute_hsCLM (hFO i j k hk)))
    (fun i j m hm => (Commute.one_left _).sub_left (commute_hsCLM (hFE i j m hm)))
    (fun i j => (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (commute_hsCLM (hFF i j))))
    ha hg0 hg1 hT1 hT2 hx
  simpa only [hsCLM_vecE, re_inner_vecE, norm_sq_vecE] using h

end Matrix

end Rqc

end
