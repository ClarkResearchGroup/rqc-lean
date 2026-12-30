import Designs.Graphs.BlockFamily
import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.RegionMarginal
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Trees
import RqcLean.Entropy.Factorization.AdditiveGluing

/-!
# The root of a tree of gates forgets every input

`TreeDefect q t s x` (`Trees.lean`): after a binary tree of gates of depth `s` its root is within relative entropy `x` of the
maximally mixed state, for every input, also given any other sites and any reference.

## Main result

* **`exists_treeDefect`**: for every `x > 0` there is a depth `s` with `TreeDefect q t s x`. It depends on `q`, `t`, `x` only.

## Proof

The best `x` does not increase with `s` (`TreeDefect.succ`). Let `y` be its limit. A tree of depth `s + m` is a set of `m + 1`
trees with roots `i = j₀, j₁, …, j_m` followed by the gates `(i, j₁), …, (i, j_m)`. If the root still has relative entropy
about `y` at the end, then these `m` gates produce almost no entropy. So the state is almost invariant under each of them
(`sum_qjs_chanList_le_vnEntropy`), hence under the twirl of all `m + 1` roots (`Drel_regionCE_le_sum_qjs`), and one site of
a large twirled region is almost maximally mixed (`RegionMarginal`). So `y` is small. This is `star_step`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

variable {n q t : ℕ}

/-! ## The bookkeeping of the entropies

`H l A` is the entropy after `l` gates of the star, if the roots with an index in `A` (and all other sites of the
trees) are depolarized. The index `0` is the root `i`, and gate number `l` acts on the roots `0` and `l + 1`. -/

theorem sum_two_pow_sub (m : ℕ) : ∑ l : Fin m, (2 : ℝ) ^ (m - l.val) = 2 ^ (m + 1) - 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ l : Fin m, (2 : ℝ) ^ (m + 1 - l.succ.val) = 2 ^ (m - l.val) := fun l => by
      have e : m + 1 - l.succ.val = m - l.val := by
        rw [Fin.val_succ]
        omega
      rw [e]
    have h2 : (2 : ℝ) ^ (m + 1 - (0 : Fin (m + 1)).val) = 2 ^ (m + 1) := by simp
    rw [Fin.sum_univ_succ, h2, Finset.sum_congr rfl fun l _ => h1 l, ih]
    ring

theorem star_arith {m : ℕ} (H : ℕ → Finset (Fin (m + 1)) → ℝ) {y δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ (a : Fin (m + 1)) (A B : Finset (Fin (m + 1))), A ⊆ B → a ∉ B →
      H m (insert a B) - H m B ≤ H m (insert a A) - H m A)
    (h2 : ∀ (a : Fin (m + 1)) (A : Finset (Fin (m + 1))), a ∉ A → H 0 (insert a A) - H 0 A ≤ y + δ)
    (h2' : ∀ (l : Fin m) (A : Finset (Fin (m + 1))), l.succ ∉ A →
      H l.val (insert l.succ A) - H l.val A ≤ y + δ)
    (h3 : ∀ (l : Fin m) (A : Finset (Fin (m + 1))), 0 ∉ A → l.succ ∉ A →
      2 * (H (l.val + 1) (insert 0 (insert l.succ A)) - H (l.val + 1) (insert l.succ A)) ≤
        H l.val (insert 0 (insert l.succ A)) - H l.val A)
    (h4 : ∀ (l : Fin m) (A : Finset (Fin (m + 1))), 0 ∈ A → l.succ ∈ A → H (l.val + 1) A = H l.val A)
    (h5 : ∀ (l : Fin m) (A : Finset (Fin (m + 1))), 0 ∉ A → l.succ ∉ A →
      H (l.val + 1) (insert 0 A) = H (l.val + 1) (insert l.succ A))
    (hy : y - δ ≤ H m Finset.univ - H m (Finset.univ.erase 0)) :
    H m ∅ - H 0 ∅ ≤ ((m : ℝ) + 1 + 2 ^ (m + 2)) * δ := by
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin (m + 1)), U = Finset.univ := ⟨_, rfl⟩
  have hmU : ∀ a, a ∈ U := fun a => by
    rw [hU]
    exact Finset.mem_univ a
  rw [← hU] at hy
  have hs0 : ∀ l : Fin m, l.succ ≠ 0 := fun l => Fin.succ_ne_zero l
  have i0 : insert 0 (U.erase 0) = U := Finset.insert_erase (hmU 0)
  have i1 : ∀ l : Fin m, insert l.succ ((U.erase 0).erase l.succ) = U.erase 0 := fun l =>
    Finset.insert_erase (Finset.mem_erase.2 ⟨hs0 l, hmU _⟩)
  have i2 : ∀ l : Fin m, insert 0 ((U.erase 0).erase l.succ) = U.erase l.succ := fun l => by
    rw [Finset.erase_right_comm]
    exact Finset.insert_erase (Finset.mem_erase.2 ⟨(hs0 l).symm, hmU _⟩)
  have n0 : ∀ l : Fin m, 0 ∉ (U.erase 0).erase l.succ := fun l h =>
    Finset.notMem_erase 0 U (Finset.mem_of_mem_erase h)
  have n1 : ∀ l : Fin m, l.succ ∉ (U.erase 0).erase l.succ := fun l => Finset.notMem_erase _ _
  -- the defect of the root `0` along the star
  have hx : ∀ l : Fin m, 2 * (H (l.val + 1) U - H (l.val + 1) (U.erase 0)) ≤
      (y + δ) + (H l.val U - H l.val (U.erase 0)) := fun l => by
    have a1 := h3 l _ (n0 l) (n1 l)
    have a2 := h2' l _ (n1 l)
    rw [i1 l, i0] at a1
    rw [i1 l] at a2
    linarith only [a1, a2]
  have hdown : ∀ k l, k + l = m → y + δ - 2 ^ (k + 1) * δ ≤ H l U - H l (U.erase 0) := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have hl' : l = m := by omega
      have e : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
      rw [hl', e]
      linarith only [hy]
    | succ k ih =>
      intro l hl
      have a1 := ih (l + 1) (by omega)
      have a2 : 2 * (H (l + 1) U - H (l + 1) (U.erase 0)) ≤ (y + δ) + (H l U - H l (U.erase 0)) :=
        hx ⟨l, by omega⟩
      have e : (2 : ℝ) ^ (k + 1 + 1) * δ = 2 * (2 ^ (k + 1) * δ) := by ring
      rw [e]
      linarith only [a1, a2]
  -- the entropy of all roots together does not change
  have hconst : ∀ l, l ≤ m → H l U = H 0 U := by
    intro l
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih =>
      intro hl
      have a1 : H (l + 1) U = H l U := h4 ⟨l, by omega⟩ U (hmU _) (hmU _)
      exact a1.trans (ih (by omega))
  -- a partner keeps the defect that it has after its gate
  have hlate : ∀ (l : Fin m) (d : ℕ), l.val + 1 + d ≤ m →
      H (l.val + 1 + d) (U.erase l.succ) = H (l.val + 1) (U.erase l.succ) := by
    intro l d
    induction d with
    | zero => exact fun _ => rfl
    | succ d ih =>
      intro hd
      have hlt : l.val + 1 + d < m := by omega
      have hne : (⟨l.val + 1 + d, hlt⟩ : Fin m).succ ≠ l.succ := fun h => by
        have h' : l.val + 1 + d + 1 = l.val + 1 := congrArg Fin.val h
        omega
      have a1 : H (l.val + 1 + d + 1) (U.erase l.succ) = H (l.val + 1 + d) (U.erase l.succ) :=
        h4 ⟨l.val + 1 + d, hlt⟩ (U.erase l.succ) (Finset.mem_erase.2 ⟨(hs0 l).symm, hmU _⟩)
          (Finset.mem_erase.2 ⟨hne, hmU _⟩)
      exact a1.trans (ih (by omega))
  have hpart : ∀ l : Fin m, H m U - H m (U.erase l.succ) =
      H (l.val + 1) U - H (l.val + 1) (U.erase 0) := fun l => by
    have hl := l.isLt
    have a1 := h5 l _ (n0 l) (n1 l)
    rw [i2 l, i1 l] at a1
    have a2 := hlate l (m - (l.val + 1)) (by omega)
    have a3 : l.val + 1 + (m - (l.val + 1)) = m := by omega
    rw [a3] at a2
    have a4 := hconst m le_rfl
    have a5 := hconst (l.val + 1) hl
    linarith only [a1, a2, a4, a5]
  -- superadditivity at the end, subadditivity at the start
  have hlow : ∀ A : Finset (Fin (m + 1)), ∑ a ∈ A, (H m U - H m (U.erase a)) ≤ H m A - H m ∅ := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      have a1 := h1 a A (U.erase a)
        (fun b hb => Finset.mem_erase.2 ⟨fun h => ha (by rw [← h]; exact hb), hmU b⟩) (Finset.notMem_erase a U)
      rw [Finset.insert_erase (hmU a)] at a1
      rw [Finset.sum_insert ha]
      linarith only [a1, ih]
  have hup : ∀ A : Finset (Fin (m + 1)), H 0 A - H 0 ∅ ≤ (A.card : ℝ) * (y + δ) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      have a1 := h2 a A ha
      have e : ((A.card + 1 : ℕ) : ℝ) * (y + δ) = (A.card : ℝ) * (y + δ) + (y + δ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.card_insert_of_notMem ha, e]
      linarith only [a1, ih]
  have b1 := hlow U
  rw [hU, Fin.sum_univ_succ, ← hU] at b1
  have b2 : ∑ l : Fin m, (y + δ - 2 ^ (m - l.val) * δ) ≤ ∑ l : Fin m, (H m U - H m (U.erase l.succ)) := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hl := l.isLt
    have a1 := hdown (m - (l.val + 1)) (l.val + 1) (by omega)
    have e : m - (l.val + 1) + 1 = m - l.val := by omega
    rw [e] at a1
    rw [hpart l]
    exact a1
  have b3 : ∑ l : Fin m, (y + δ - 2 ^ (m - l.val) * δ) = (m : ℝ) * (y + δ) - (2 ^ (m + 1) - 2) * δ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      sum_two_pow_sub m]
  have hcU : (U.card : ℝ) = (m : ℝ) + 1 := by
    rw [hU, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have b4 := hup U
  rw [hcU] at b4
  have b5 := hconst m le_rfl
  have b6 : (0 : ℝ) ≤ (m : ℝ) * δ := by positivity
  have b7 : (0 : ℝ) ≤ 2 ^ (m + 1) * δ := by positivity
  have e1 : ((m : ℝ) + 1 + 2 ^ (m + 2)) * δ = (m : ℝ) * δ + δ + 2 * (2 ^ (m + 1) * δ) := by ring
  have e2 : ((m : ℝ) + 1) * (y + δ) = (m : ℝ) * (y + δ) + (y + δ) := by ring
  have e3 : ((2 : ℝ) ^ (m + 1) - 2) * δ = 2 ^ (m + 1) * δ - 2 * δ := by ring
  rw [b3, e3] at b2
  rw [e2] at b4
  rw [e1]
  linarith only [b1, b2, b4, b5, b6, b7, hδ, hy]

/-! ## The star -/

/-- The trees and the gates of `IsTree.exists_star`: `m + 1` trees with roots `j a` on the disjoint sets `R a` with union
`S`, and gates `g l` on `j 0` and `j (l + 1)`. -/
structure StarData (s : ℕ) (S : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) (L : Fin (m + 1) → List (Edge n))
    (R : Fin (m + 1) → Finset (Fin n)) (g : Fin m → Edge n) : Prop where
  tree : ∀ a, ∃ d, IsTree (s + d) (j a) (L a) (R a)
  disj : ∀ a b, a ≠ b → Disjoint (R a) (R b)
  union : Finset.univ.biUnion R = S
  gate : ∀ l : Fin m, (g l).1 = (j 0, j l.succ) ∨ (g l).1 = (j l.succ, j 0)

/-- The sites of `W` and the roots with an index in `A`. -/
def rootSites (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) (A : Finset (Fin (m + 1))) : Finset (Fin n) :=
  W ∪ A.image j

theorem rootSites_insert (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) (a : Fin (m + 1))
    (A : Finset (Fin (m + 1))) : rootSites W j (insert a A) = insert (j a) (rootSites W j A) := by
  unfold rootSites
  rw [Finset.image_insert, Finset.union_insert]

theorem rootSites_empty (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) : rootSites W j ∅ = W := by
  unfold rootSites
  rw [Finset.image_empty, Finset.union_empty]

theorem subset_rootSites (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) (A : Finset (Fin (m + 1))) :
    W ⊆ rootSites W j A := fun _ hx => Finset.mem_union_left _ hx

theorem mem_rootSites (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) {A : Finset (Fin (m + 1))}
    {a : Fin (m + 1)} (ha : a ∈ A) : j a ∈ rootSites W j A :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem j ha)

theorem rootSites_mono (W : Finset (Fin n)) {m : ℕ} (j : Fin (m + 1) → Fin n) {A B : Finset (Fin (m + 1))}
    (h : A ⊆ B) : rootSites W j A ⊆ rootSites W j B := fun x hx => by
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_union_left _ hx
  · obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hx
    rw [← hax]
    exact mem_rootSites W j (h ha)

theorem notMem_rootSites {W : Finset (Fin n)} {m : ℕ} {j : Fin (m + 1) → Fin n} (hW : ∀ a, j a ∉ W)
    (hj : Function.Injective j) {A : Finset (Fin (m + 1))} {a : Fin (m + 1)} (ha : a ∉ A) : j a ∉ rootSites W j A := by
  intro h
  rcases Finset.mem_union.1 h with h | h
  · exact hW a h
  · obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 h
    exact ha (by rw [← hj hba]; exact hb)

/-- The state after the first `l` gates of the star. -/
def starState (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] {m : ℕ} (g : Fin m → Edge n)
    (ω : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : ℕ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  chanList t 0 α ((List.ofFn g).take l) ω

section StarState

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (g : Fin m → Edge n)
  (ω : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)

theorem starState_zero : starState t α g ω 0 = ω := by
  unfold starState
  rw [List.take_zero, chanList_nil]

theorem getElem_ofFn_val {β : Type*} {m : ℕ} (f : Fin m → β) (l : Fin m) (h : l.val < (List.ofFn f).length) :
    (List.ofFn f)[l.val] = f l := by
  simp

theorem starState_succ (l : Fin m) : starState t α g ω (l.val + 1) = gateCE t 0 α (g l) (starState t α g ω l.val) := by
  have hl : l.val < (List.ofFn g).length := by
    rw [List.length_ofFn]
    exact l.isLt
  unfold starState
  rw [List.take_succ_eq_append_getElem hl, chanList_append, getElem_ofFn_val g l hl, chanList_cons, chanList_nil]

theorem starState_last : starState t α g ω m = chanList t 0 α (List.ofFn g) ω := by
  unfold starState
  have h : (List.ofFn g).length ≤ m := (List.length_ofFn (f := g)).le
  rw [List.take_of_length_le h]

end StarState

namespace StarData

variable {s m : ℕ} {S V : Finset (Fin n)} {j : Fin (m + 1) → Fin n} {L : Fin (m + 1) → List (Edge n)}
  {R : Fin (m + 1) → Finset (Fin n)} {g : Fin m → Edge n}

theorem root_mem (D : StarData s S j L R g) (a : Fin (m + 1)) : j a ∈ R a :=
  (D.tree a).elim fun _ h => h.root_mem

theorem mem_of_mem (D : StarData s S j L R g) {a : Fin (m + 1)} {e : Edge n} (he : e ∈ L a) :
    e.1.1 ∈ R a ∧ e.1.2 ∈ R a :=
  (D.tree a).elim fun _ h => h.mem_of_mem he

theorem eq_of_mem (D : StarData s S j L R g) {a b : Fin (m + 1)} {x : Fin n} (ha : x ∈ R a) (hb : x ∈ R b) : a = b :=
  Classical.byContradiction fun h => Finset.disjoint_left.1 (D.disj a b h) ha hb

theorem injective (D : StarData s S j L R g) : Function.Injective j := fun a b h =>
  D.eq_of_mem (D.root_mem a) (by rw [h]; exact D.root_mem b)

theorem subset (D : StarData s S j L R g) (a : Fin (m + 1)) : R a ⊆ S := by
  rw [← D.union]
  exact Finset.subset_biUnion_of_mem R (Finset.mem_univ a)

theorem root_notMem (a : Fin (m + 1)) : j a ∉ V \ Finset.univ.image j := fun h =>
  (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem j (Finset.mem_univ a))

/-- The other sites of every tree are depolarized. -/
theorem erase_subset (D : StarData s S j L R g) (hS : S.erase (j 0) ⊆ V) (a : Fin (m + 1)) :
    (R a).erase (j a) ⊆ V \ Finset.univ.image j := fun x hx => by
  obtain ⟨hxj, hxR⟩ := Finset.mem_erase.1 hx
  have key : ∀ b, x ≠ j b := fun b h => by
    have h0 : a = b := D.eq_of_mem hxR (by rw [h]; exact D.root_mem b)
    exact hxj (by rw [h0]; exact h)
  refine Finset.mem_sdiff.2 ⟨hS (Finset.mem_erase.2 ⟨key 0, D.subset a hxR⟩), fun h => ?_⟩
  obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h
  exact key b hb.symm

theorem root_mem_of_ne (D : StarData s S j L R g) (hS : S.erase (j 0) ⊆ V) {b : Fin (m + 1)} (hb : b ≠ 0) :
    j b ∈ V :=
  hS (Finset.mem_erase.2 ⟨fun h => hb (D.injective h), D.subset b (D.root_mem b)⟩)

theorem rootSites_univ (D : StarData s S j L R g) (hS : S.erase (j 0) ⊆ V) :
    rootSites (V \ Finset.univ.image j) j Finset.univ = insert (j 0) V := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hx).1
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hx
      rw [← hb]
      by_cases h0 : b = 0
      · rw [h0]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (D.root_mem_of_ne hS h0)
  · intro hx
    by_cases hx' : x ∈ Finset.univ.image j
    · exact Finset.mem_union_right _ hx'
    · rcases Finset.mem_insert.1 hx with hx | hx
      · exact absurd (by rw [hx]; exact Finset.mem_image_of_mem j (Finset.mem_univ 0)) hx'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)

theorem rootSites_erase (D : StarData s S j L R g) (hi : j 0 ∉ V) (hS : S.erase (j 0) ⊆ V) :
    rootSites (V \ Finset.univ.image j) j (Finset.univ.erase 0) = V := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).1
    · obtain ⟨b, hb0, hb⟩ := Finset.mem_image.1 hx
      rw [← hb]
      exact D.root_mem_of_ne hS (Finset.mem_erase.1 hb0).1
  · intro hx
    by_cases hx' : x ∈ Finset.univ.image j
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hx'
      have h0 : b ≠ 0 := fun h => hi (by rw [← h, hb]; exact hx)
      rw [← hb]
      exact mem_rootSites _ j (Finset.mem_erase.2 ⟨h0, Finset.mem_univ b⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)

variable {α : Type} [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}

/-- Before the first gate of the star on the root `j a`, the gates of the tree of `j a` can be the last gates. -/
theorem exists_tree_last (D : StarData s S j L R g) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (a : Fin (m + 1)) (l : ℕ)
    (hl : l ≤ m) (h : ∀ k : Fin m, k.val < l → a ≠ 0 ∧ a ≠ k.succ) :
    ∃ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, X.PosDef ∧ X.trace.re = 1 ∧
      starState t α g (chanList t 0 α (List.ofFn L).flatten ρ) l = chanList t 0 α (L a) X := by
  induction l with
  | zero =>
    obtain ⟨P, Q, h1, h2⟩ := exists_flatten_ofFn_split L a
    have hcomm : chanList (q := q) t 0 α (L a ++ Q) = chanList (q := q) t 0 α (Q ++ L a) := by
      refine chanList_append_comm t 0 α fun e he f hf => ?_
      obtain ⟨b, hb, hf⟩ := h2 f hf
      exact not_touches_of_disjoint (D.disj a b hb.symm) (D.mem_of_mem he) (D.mem_of_mem hf)
    refine ⟨chanList t 0 α Q (chanList t 0 α P ρ), posDef_chanList t 0 α Q (posDef_chanList t 0 α P hρ), ?_, ?_⟩
    · rw [trace_chanList, trace_chanList]
      exact htr
    · rw [starState_zero, h1, List.append_assoc, chanList_append t 0 α P (L a ++ Q) ρ, hcomm, chanList_append]
  | succ l ih =>
    have hl' : l < m := hl
    obtain ⟨X, hX, hXt, e⟩ := ih (by omega) fun k hk => h k (by omega)
    have h3 : a ≠ 0 ∧ a ≠ (⟨l, hl'⟩ : Fin m).succ := h ⟨l, hl'⟩ (Nat.lt_succ_self l)
    have hE := isCondExp_gateCE (q := q) t 0 α (g ⟨l, hl'⟩)
    have hnt : ∀ f ∈ L a, ¬ Touches (g ⟨l, hl'⟩) f := fun f hf =>
      not_touches_of_disjoint (Finset.disjoint_union_left.2 ⟨D.disj 0 a h3.1.symm, D.disj _ a h3.2.symm⟩)
        (edge_mem (D.gate ⟨l, hl'⟩) (Finset.mem_union_left _ (D.root_mem 0))
          (Finset.mem_union_right _ (D.root_mem _))) (D.mem_of_mem hf)
    refine ⟨gateCE t 0 α (g ⟨l, hl'⟩) X, hE.posDef hX, ?_, ?_⟩
    · rw [hE.trace]
      exact hXt
    · rw [gateCE_comm_chanList t 0 α hnt, ← e]
      exact starState_succ g (chanList t 0 α (List.ofFn L).flatten ρ) ⟨l, hl'⟩

/-- **The star produces little entropy** if the root still has a defect of at least `y - δ` at the end. -/
theorem ent_sub_le (D : StarData s S j L R g) (hq : 1 ≤ q) {y δ : ℝ} (hδ : 0 ≤ δ) (hs : TreeDefect q t s (y + δ))
    (hi : j 0 ∉ V) (hS : S.erase (j 0) ⊆ V) (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hy : y - δ ≤ Rqc.vnEntropy (depol (insert (j 0) V)
        (chanList t 0 α (List.ofFn g) (chanList t 0 α (List.ofFn L).flatten ρ))) -
      Rqc.vnEntropy (depol V (chanList t 0 α (List.ofFn g) (chanList t 0 α (List.ofFn L).flatten ρ)))) :
    Rqc.vnEntropy (depol (V \ Finset.univ.image j)
        (chanList t 0 α (List.ofFn g) (chanList t 0 α (List.ofFn L).flatten ρ))) -
      Rqc.vnEntropy (depol (V \ Finset.univ.image j) (chanList t 0 α (List.ofFn L).flatten ρ)) ≤
      ((m : ℝ) + 1 + 2 ^ (m + 2)) * δ := by
  have eU := D.rootSites_univ hS
  have eE := D.rootSites_erase hi hS
  have hRW := D.erase_subset hS
  have hjW : ∀ a, j a ∉ V \ Finset.univ.image j := fun a => root_notMem a
  obtain ⟨W, hW⟩ : ∃ W, W = V \ Finset.univ.image j := ⟨_, rfl⟩
  rw [← hW] at eU eE ⊢
  rw [← hW] at hRW hjW
  have hω : (chanList t 0 α (List.ofFn L).flatten ρ).PosDef := posDef_chanList t 0 α _ hρ
  have htω : (chanList t 0 α (List.ofFn L).flatten ρ).trace.re = 1 := by
    rw [trace_chanList]
    exact htr
  have hlast : ∀ (a : Fin (m + 1)) (l : ℕ), l ≤ m → (∀ k : Fin m, k.val < l → a ≠ 0 ∧ a ≠ k.succ) →
      ∃ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, X.PosDef ∧ X.trace.re = 1 ∧
        starState t α g (chanList t 0 α (List.ofFn L).flatten ρ) l = chanList t 0 α (L a) X :=
    fun a l hl h => D.exists_tree_last hρ htr a l hl h
  obtain ⟨ω, hωe⟩ : ∃ ω, ω = chanList t 0 α (List.ofFn L).flatten ρ := ⟨_, rfl⟩
  rw [← hωe] at hω htω hy ⊢
  simp only [← hωe] at hlast
  have hpd : ∀ l, (starState t α g ω l).PosDef := fun l => posDef_chanList t 0 α _ hω
  have htl : ∀ l, (starState t α g ω l).trace.re = 1 := fun l => by
    unfold starState
    rw [trace_chanList]
    exact htω
  have em := starState_last g ω
  have hinj := D.injective
  -- the defect of a root before its first gate
  have hdef : ∀ (a : Fin (m + 1)) (l : ℕ), l ≤ m → (∀ k : Fin m, k.val < l → a ≠ 0 ∧ a ≠ k.succ) →
      ∀ A : Finset (Fin (m + 1)), a ∉ A →
        Rqc.vnEntropy (depol (rootSites W j (insert a A)) (starState t α g ω l)) -
          Rqc.vnEntropy (depol (rootSites W j A) (starState t α g ω l)) ≤ y + δ := by
    intro a l hl h A ha
    obtain ⟨X, hX, hXt, e⟩ := hlast a l hl h
    obtain ⟨d, hd⟩ := D.tree a
    have h5 := (hs.add hq d).ent_le hq hd (notMem_rootSites hjW hinj ha)
      ((hRW a).trans (subset_rootSites W j A)) hX hXt
    rw [rootSites_insert W j a A, e]
    exact h5
  have key := star_arith (m := m) (fun l A => Rqc.vnEntropy (depol (rootSites W j A) (starState t α g ω l))) (y := y) hδ
    (fun a A B hAB ha => by
      have h := ent_insert_anti hq (rootSites_mono W j hAB) (notMem_rootSites hjW hinj ha) (hpd m) (htl m)
      rw [← rootSites_insert W j a B, ← rootSites_insert W j a A] at h
      exact h)
    (fun a A ha => hdef a 0 (Nat.zero_le m) (fun k hk => absurd hk (Nat.not_lt_zero _)) A ha)
    (fun l A hA => hdef l.succ l.val l.isLt.le (fun k hk => ⟨Fin.succ_ne_zero l, fun h => by
      have h' : l.val + 1 = k.val + 1 := congrArg Fin.val h
      omega⟩) A hA)
    (fun l A h0 hl => by
      have hne : j 0 ≠ j l.succ := fun h => Fin.succ_ne_zero l (hinj h).symm
      have h := two_mul_ent_gate_le hq hne (notMem_rootSites hjW hinj h0) (notMem_rootSites hjW hinj hl) (D.gate l)
        (hpd l.val) (htl l.val)
      rw [← starState_succ g ω l, ← rootSites_insert W j l.succ A, ← rootSites_insert W j 0 (insert l.succ A)] at h
      exact h)
    (fun l A h0 hl => by
      have h := edge_mem (D.gate l) (mem_rootSites W j h0) (mem_rootSites W j hl)
      have h' : depol (rootSites W j A) (starState t α g ω (l.val + 1)) =
          depol (rootSites W j A) (starState t α g ω l.val) := by
        rw [starState_succ g ω l, depol_gateCE_of_mem hq h.1 h.2]
      exact congrArg Rqc.vnEntropy h')
    (fun l A h0 hl => by
      have h := vnEntropy_gate_swap (notMem_rootSites hjW hinj h0) (notMem_rootSites hjW hinj hl) (D.gate l)
        (starState t α g ω l.val)
      rw [← starState_succ g ω l, ← rootSites_insert W j l.succ A, ← rootSites_insert W j 0 A] at h
      exact h)
    (by
      show y - δ ≤ Rqc.vnEntropy (depol (rootSites W j Finset.univ) (starState t α g ω m)) -
        Rqc.vnEntropy (depol (rootSites W j (Finset.univ.erase 0)) (starState t α g ω m))
      rw [eU, eE, em]
      exact hy)
  have key' : Rqc.vnEntropy (depol (rootSites W j ∅) (starState t α g ω m)) -
      Rqc.vnEntropy (depol (rootSites W j ∅) (starState t α g ω 0)) ≤ ((m : ℝ) + 1 + 2 ^ (m + 2)) * δ := key
  rw [rootSites_empty, em, starState_zero] at key'
  exact key'

/-- The edges of the star, for the bound on the twirl of all roots. -/
theorem sum_edgeQJS_le (D : StarData s S j L R g) {σ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    ∑ z ∈ (Finset.univ.image fun l : Fin m => j l.succ).image (fun w => s(j 0, w)),
        edgeQJS t 0 α (chanList t 0 α (List.ofFn g) σ) z ≤
      2 * (m : ℝ) ^ 2 * (Rqc.vnEntropy (chanList t 0 α (List.ofFn g) σ) - Rqc.vnEntropy σ) := by
  have h := sum_qjs_chanList_le_vnEntropy (List.ofFn g) hσ htr
  have hlen : (List.ofFn g).length = m := List.length_ofFn
  have hterm : ∀ l : Fin m, gateSeq (q := q) t 0 α (List.ofFn g) l.val = gateCE t 0 α (g l) := fun l => by
    have hl : l.val < (List.ofFn g).length := by
      rw [hlen]
      exact l.isLt
    rw [gateSeq_of_lt t 0 α hl, getElem_ofFn_val g l hl]
  rw [hlen, Finset.sum_range] at h
  refine le_trans (le_of_eq ?_) h
  have i1 : ∀ a b : Fin m, j a.succ = j b.succ → a = b := fun a b hab => Fin.succ_injective _ (D.injective hab)
  have s1 : ∑ z ∈ (Finset.univ.image fun l : Fin m => j l.succ).image (fun w => s(j 0, w)),
      edgeQJS t 0 α (chanList t 0 α (List.ofFn g) σ) z =
      ∑ w ∈ (Finset.univ.image fun l : Fin m => j l.succ),
        edgeQJS t 0 α (chanList t 0 α (List.ofFn g) σ) s(j 0, w) :=
    Finset.sum_image fun a _ b _ hab => Sym2.congr_right.1 hab
  have s2 : ∑ w ∈ (Finset.univ.image fun l : Fin m => j l.succ),
      edgeQJS t 0 α (chanList t 0 α (List.ofFn g) σ) s(j 0, w) =
      ∑ l : Fin m, edgeQJS t 0 α (chanList t 0 α (List.ofFn g) σ) s(j 0, j l.succ) :=
    Finset.sum_image fun a _ b _ hab => i1 a b hab
  rw [s1, s2]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : s(j 0, j l.succ) = edgeSym (g l) := by
    show s(j 0, j l.succ) = s((g l).1.1, (g l).1.2)
    rcases D.gate l with h1 | h1
    · have e1 : (g l).1.1 = j 0 := congrArg Prod.fst h1
      have e2 : (g l).1.2 = j l.succ := congrArg Prod.snd h1
      rw [e1, e2]
    · have e1 : (g l).1.1 = j l.succ := congrArg Prod.fst h1
      have e2 : (g l).1.2 = j 0 := congrArg Prod.snd h1
      rw [e1, e2]
      exact Sym2.eq_swap
  rw [hterm l, e]
  unfold edgeQJS
  rw [edgeCE_edgeSym]

theorem insert_image_succ (j : Fin (m + 1) → Fin n) :
    insert (j 0) (Finset.univ.image fun l : Fin m => j l.succ) = Finset.univ.image j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]
      exact Finset.mem_image_of_mem j (Finset.mem_univ 0)
    · obtain ⟨l, _, hl⟩ := Finset.mem_image.1 hx
      rw [← hl]
      exact Finset.mem_image_of_mem j (Finset.mem_univ l.succ)
  · intro hx
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hx
    rw [← ha]
    rcases Fin.eq_zero_or_eq_succ a with h0 | ⟨l, h0⟩
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · rw [h0]
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ l, rfl⟩)

/-- After the star the state is almost invariant under the twirl of all roots. -/
theorem Drel_regionCE_le (D : StarData s S j L R g) (hq : 2 ≤ q) (ht : 1 ≤ t) (hm : 1 ≤ m)
    {σ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel (chanList t 0 α (List.ofFn g) σ)
        (regionCE t 0 α (Finset.univ.image j) (chanList t 0 α (List.ofFn g) σ)) ≤
      locC q (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * t * (m + 1) *
        (2 * (m : ℝ) ^ 2 * (Rqc.vnEntropy (chanList t 0 α (List.ofFn g) σ) - Rqc.vnEntropy σ)) := by
  have hq1 : 1 ≤ q := by omega
  have hTne : (Finset.univ.image fun l : Fin m => j l.succ).Nonempty :=
    ⟨j (⟨0, hm⟩ : Fin m).succ, Finset.mem_image.2 ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩⟩
  have hne : ∀ w ∈ (Finset.univ.image fun l : Fin m => j l.succ), j 0 ≠ w := fun w hw h => by
    obtain ⟨l, _, hl⟩ := Finset.mem_image.1 hw
    exact Fin.succ_ne_zero l (D.injective (hl.trans h.symm))
  have hconn := connOn_star hTne hne
  rw [insert_image_succ j] at hconn
  have hcard : (Finset.univ.image j).card = m + 1 := by
    rw [Finset.card_image_of_injective _ D.injective, Finset.card_univ, Fintype.card_fin]
  have hτ : (chanList t 0 α (List.ofFn g) σ).PosDef := posDef_chanList t 0 α _ hσ
  have h1 := Drel_regionCE_le_sum_qjs t 0 α hq1 (pathGapGe_value_pos hq) (pathGapGe_value hq t) (by omega) (by omega)
    hconn (hTne.image _) hτ
  have hcard' : ((Finset.univ.image j).card : ℝ) = (m : ℝ) + 1 := by
    rw [hcard, Nat.cast_add, Nat.cast_one]
  rw [hcard'] at h1
  have h0 : 0 ≤ locC q (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * t * ((m : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (locC_nonneg hq1 _) (Nat.cast_nonneg t)) (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left (D.sum_edgeQJS_le hσ htr) h0)

end StarData

/-- A gate list off `W` commutes with the depolarization of `W`. -/
theorem depol_chanList_of_disjoint {α : Type} [Fintype α] [DecidableEq α] {W : Finset (Fin n)} {l : List (Edge n)}
    (h : ∀ e ∈ l, e.1.1 ∉ W ∧ e.1.2 ∉ W) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    depol W (chanList t 0 α l X) = chanList t 0 α l (depol W X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have he := h e (List.mem_cons_self ..)
    rw [chanList_cons, chanList_cons, ih (fun f hf => h f (List.mem_cons_of_mem _ hf)),
      depol_gateCE_of_disjoint he.1 he.2]

/-- The constant of `star_step`: the cost of a connected set of `m + 1` sites, times the constant of the entropy production of
`m` gates with a common site, times the number of errors `δ`. -/
def starK (q t m : ℕ) : ℝ :=
  locC q (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * t * (m + 1) * (2 * (m : ℝ) ^ 2) * (m + 1 + 2 ^ (m + 2))

/-- **A root that still remembers its input after `m` more gates is almost forgotten.** Let `y + δ` bound the defect at depth
`s`, and let a tree of depth `s + m` have a state with defect at least `y - δ`. Then `y - δ ≤ starK δ + log (1 + κ)`. -/
theorem star_step (hq : 2 ≤ q) (ht : 1 ≤ t) {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 < κ) (hR : RegionMarginal q t m κ) {s : ℕ}
    {y δ : ℝ} (hδ : 0 ≤ δ) (hs : TreeDefect q t s (y + δ)) {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)}
    (hT : IsTree (s + m) i ℓ S) {V : Finset (Fin n)} (hi : i ∉ V) (hS : S.erase i ⊆ V) {α : Type} [Fintype α]
    [DecidableEq α] {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1)
    (hy : y - δ ≤ Rqc.Drel (depol V (chanList t 0 α ℓ ρ)) (depol (insert i V) (chanList t 0 α ℓ ρ))) :
    y - δ ≤ starK q t m * δ + Real.log (1 + κ) := by
  obtain ⟨j, L, R, g, hj0, hL0, hL, hdis, hU, hg, hc⟩ := hT.exists_star
  subst hj0
  have hq1 : 1 ≤ q := by omega
  have D : StarData s S j L R g := by
    refine ⟨fun a => ?_, hdis, hU, hg⟩
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · exact ⟨0, hL0⟩
    · exact ⟨b.val, hL b⟩
  have hω : (chanList t 0 α (List.ofFn L).flatten ρ).PosDef := posDef_chanList t 0 α _ hρ
  have htω : (chanList t 0 α (List.ofFn L).flatten ρ).trace.re = 1 := by
    rw [trace_chanList]
    exact htr
  have hy1 := hy
  rw [Drel_depol_eq hq1 (Finset.subset_insert (j 0) V) (posDef_chanList t 0 α ℓ hρ)
    (by rw [trace_chanList]; exact htr), hc q t α ρ] at hy1
  have hS1 := D.ent_sub_le hq1 hδ hs hi hS hρ htr hy1
  have eU := D.rootSites_univ hS
  have eE := D.rootSites_erase hi hS
  have hjW : ∀ a, j a ∉ V \ Finset.univ.image j := fun a => StarData.root_notMem a
  rw [hc q t α ρ] at hy
  obtain ⟨W, hW⟩ : ∃ W, W = V \ Finset.univ.image j := ⟨_, rfl⟩
  rw [← hW] at eU eE hS1 hjW
  obtain ⟨ω, hωe⟩ : ∃ ω, ω = chanList t 0 α (List.ofFn L).flatten ρ := ⟨_, rfl⟩
  rw [← hωe] at hω htω hy hS1
  -- the state with all other sites depolarized
  have hWE := isCondExp_depol (t := t) (α := α) hq1 W
  have hσ : (depol W ω).PosDef := hWE.posDef hω
  have htσ : (depol W ω).trace.re = 1 := by
    rw [hWE.trace]
    exact htω
  have hcom : depol W (chanList t 0 α (List.ofFn g) ω) = chanList t 0 α (List.ofFn g) (depol W ω) := by
    refine depol_chanList_of_disjoint (fun e he => ?_) ω
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 he
    exact edge_notMem (D.gate l) (hjW 0) (hjW l.succ)
  have h1 := D.Drel_regionCE_le hq ht hm hσ htσ
  rw [← hcom] at h1
  have hτ : (depol W (chanList t 0 α (List.ofFn g) ω)).PosDef := hWE.posDef (posDef_chanList t 0 α _ hω)
  have htτ : (depol W (chanList t 0 α (List.ofFn g) ω)).trace.re = 1 := by
    rw [hWE.trace, trace_chanList]
    exact htω
  -- the two depolarizations of the roots
  have hUcard : (Finset.univ.image j).card = m + 1 := by
    rw [Finset.card_image_of_injective _ D.injective, Finset.card_univ, Fintype.card_fin]
  have d1 : depol (Finset.univ.image j) (depol W (chanList t 0 α (List.ofFn g) ω)) =
      depol (insert (j 0) V) (chanList t 0 α (List.ofFn g) ω) := by
    have e : Finset.univ.image j ∪ W = insert (j 0) V := by
      rw [Finset.union_comm]
      exact eU
    rw [depol_depol hq1, e]
  have d2 : depol ((Finset.univ.image j).erase (j 0)) (depol W (chanList t 0 α (List.ofFn g) ω)) =
      depol V (chanList t 0 α (List.ofFn g) ω) := by
    have e : (Finset.univ.image j).erase (j 0) ∪ W = V := by
      rw [Finset.union_comm, ← Finset.image_erase D.injective]
      exact eE
    rw [depol_depol hq1, e]
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = depol W (chanList t 0 α (List.ofFn g) ω) := ⟨_, rfl⟩
  rw [← hτe] at h1 hτ htτ d1 d2 hS1
  have hP := isCondExp_depol (t := t) (α := α) hq1 ((Finset.univ.image j).erase (j 0))
  have hEτ : (regionCE t 0 α (Finset.univ.image j) τ).PosDef :=
    (isCondExp_regionCE (q := q) t 0 α (Finset.univ.image j)).posDef hτ
  have h2 := hP.Drel_le hτ hEτ
  have hle := hR n α (Finset.univ.image j) (j 0) (Finset.mem_image_of_mem j (Finset.mem_univ 0)) hUcard τ
    hτ.posSemidef
  have h3 := Rqc.Drel_le_Drel_add_log_of_le (hP.posDef hτ).posSemidef (by rw [hP.trace]; exact htτ) (hP.posDef hEτ)
    (by linarith only [hκ] : (0 : ℝ) < 1 + κ) hle
  rw [d1, d2] at h3
  rw [d2] at h2
  -- the constant
  have h0 : 0 ≤ locC q (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * t * ((m : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (locC_nonneg hq1 _) (Nat.cast_nonneg t)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2)) h0
  have e5 : locC q (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * t * ((m : ℝ) + 1) *
      (2 * (m : ℝ) ^ 2 * (((m : ℝ) + 1 + 2 ^ (m + 2)) * δ)) = starK q t m * δ := by
    unfold starK
    ring
  rw [e5] at h4
  have h5 := h1.trans h4
  linarith only [hy, h2, h3, h5]

theorem starK_nonneg (hq : 1 ≤ q) (t m : ℕ) : 0 ≤ starK q t m := by
  unfold starK
  have h := locC_nonneg hq (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1))
  have h1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ (m : ℝ) + 1 + 2 ^ (m + 2) := by positivity
  have h3 : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h (Nat.cast_nonneg t)) h1) h3) h2

/-- **The root of a deep tree forgets every input.** -/
theorem exists_treeDefect (hq : 2 ≤ q) (t : ℕ) {x : ℝ} (hx : 0 < x) : ∃ s : ℕ, TreeDefect q t s x := by
  have hq1 : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht
  · refine ⟨0, (treeDefect_zero hq1 t).mono ?_⟩
    rw [ht0, Nat.cast_zero, mul_zero, zero_mul]
    exact hx.le
  by_contra hno
  -- the infimum of the defects of all depths
  have hne : {z : ℝ | ∃ s, TreeDefect q t s z}.Nonempty := ⟨_, 0, treeDefect_zero hq1 t⟩
  have hlb : ∀ z ∈ {z : ℝ | ∃ s, TreeDefect q t s z}, x ≤ z := by
    rintro z ⟨s, hs⟩
    by_contra hz
    exact hno ⟨s, hs.mono (not_le.1 hz).le⟩
  have hbdd : BddBelow {z : ℝ | ∃ s, TreeDefect q t s z} := ⟨x, hlb⟩
  obtain ⟨y, hye⟩ : ∃ y, y = sInf {z : ℝ | ∃ s, TreeDefect q t s z} := ⟨_, rfl⟩
  have hxy : x ≤ y := by
    rw [hye]
    exact le_csInf hne hlb
  have hexp : 0 < Real.exp (x / 2) - 1 := by
    have h := Real.add_one_le_exp (x / 2)
    linarith only [h, hx]
  obtain ⟨m, hm, hR⟩ := exists_regionMarginal hq t hexp
  have hlog : Real.log (1 + (Real.exp (x / 2) - 1)) = x / 2 := by
    have e : 1 + (Real.exp (x / 2) - 1) = Real.exp (x / 2) := by ring
    rw [e, Real.log_exp]
  have hK := starK_nonneg (q := q) hq1 t m
  have hK1 : 0 < starK q t m + 1 := by linarith only [hK]
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = x / 4 / (starK q t m + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδe]
    exact div_pos (div_pos hx (by norm_num)) hK1
  have hKδ : starK q t m * δ + δ = x / 4 := by
    have e : starK q t m * δ + δ = δ * (starK q t m + 1) := by ring
    rw [e, hδe]
    exact div_mul_cancel₀ _ hK1.ne'
  obtain ⟨z, ⟨s, hs⟩, hz⟩ := exists_lt_of_csInf_lt hne
    (show sInf {z : ℝ | ∃ s, TreeDefect q t s z} < y + δ by rw [← hye]; linarith only [hδ])
  have hsy : TreeDefect q t s (y + δ) := hs.mono hz.le
  have hbad : TreeDefect q t (s + m) (y - δ) := by
    intro n i ℓ S hT V hi hS α _ _ ρ hρ htr
    by_contra hlt
    have h := star_step hq ht hm hexp hR hδ.le hsy hT hi hS hρ htr (not_le.1 hlt).le
    rw [hlog] at h
    linarith only [h, hKδ, hxy, hx]
  have h := csInf_le hbdd (show y - δ ∈ {z : ℝ | ∃ s, TreeDefect q t s z} from ⟨s + m, hbad⟩)
  rw [← hye] at h
  linarith only [h, hδ]

end StrongKDesign.MatchWeak

end
