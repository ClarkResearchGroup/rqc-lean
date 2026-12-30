import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step1EntropyGrows.Production
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.Depolarize

/-!
# Binary trees of gates, and the relative entropy of the root

`IsTree s i ℓ S`: the gate list `ℓ` is a binary tree of depth `s` with root `i` on the `2^s` sites `S`. Two trees of depth
`s` with disjoint sites are joined by a gate on their roots, and the root of the new tree is one of them.

`TreeDefect q t s x`: after such a circuit the site `i` is within relative entropy `x` of the maximally mixed state, for every
input, also given any sites off `S` and any reference.

## Main results

* `IsTree.exists_star`: a tree of depth `s + m` is a set of `m + 1` trees followed by `m` gates with the common site `i`;
* `two_mul_ent_gate_le`: a gate shares the defect of its two sites;
* `TreeDefect.succ`: one more level does not increase the defect;
* `sum_qjs_chanList_le_vnEntropy`: gates that produce little entropy hardly change the final state.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchWeak

open StrongDesign

/-- The gate list `ℓ` is a binary tree of depth `s` with root `i` and set of sites `S`. -/
inductive IsTree {n : ℕ} : ℕ → Fin n → List (Edge n) → Finset (Fin n) → Prop
  | leaf (i : Fin n) : IsTree 0 i [] {i}
  | node {s : ℕ} {i j : Fin n} {ℓ ℓ' : List (Edge n)} {S S' : Finset (Fin n)} (e : Edge n)
      (he : e.1 = (i, j) ∨ e.1 = (j, i)) (h : IsTree s i ℓ S) (h' : IsTree s j ℓ' S') (hd : Disjoint S S') :
      IsTree (s + 1) i (ℓ ++ ℓ' ++ [e]) (S ∪ S')

/-- The root of every tree of depth `s` is within relative entropy `x` of the maximally mixed state. The sites off
`insert i V` are part of the reference. -/
def TreeDefect (q t s : ℕ) (x : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (ℓ : List (Edge n)) (S : Finset (Fin n)), IsTree s i ℓ S →
    ∀ V : Finset (Fin n), i ∉ V → S.erase i ⊆ V → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
        Rqc.Drel (depol V (chanList t 0 α ℓ ρ)) (depol (insert i V) (chanList t 0 α ℓ ρ)) ≤ x

variable {n q t : ℕ}

/-! ## Trees -/

/-- Both sites of an edge between two sites of `V` are in `V`. -/
theorem edge_mem {V : Finset (Fin n)} {i j : Fin n} {e : Edge n} (he : e.1 = (i, j) ∨ e.1 = (j, i)) (hi : i ∈ V)
    (hj : j ∈ V) : e.1.1 ∈ V ∧ e.1.2 ∈ V := by
  rcases he with he | he
  · have e1 : e.1.1 = i := congrArg Prod.fst he
    have e2 : e.1.2 = j := congrArg Prod.snd he
    rw [e1, e2]
    exact ⟨hi, hj⟩
  · have e1 : e.1.1 = j := congrArg Prod.fst he
    have e2 : e.1.2 = i := congrArg Prod.snd he
    rw [e1, e2]
    exact ⟨hj, hi⟩

theorem edge_notMem {V : Finset (Fin n)} {i j : Fin n} {e : Edge n} (he : e.1 = (i, j) ∨ e.1 = (j, i)) (hi : i ∉ V)
    (hj : j ∉ V) : e.1.1 ∉ V ∧ e.1.2 ∉ V := by
  rcases he with he | he
  · have e1 : e.1.1 = i := congrArg Prod.fst he
    have e2 : e.1.2 = j := congrArg Prod.snd he
    rw [e1, e2]
    exact ⟨hi, hj⟩
  · have e1 : e.1.1 = j := congrArg Prod.fst he
    have e2 : e.1.2 = i := congrArg Prod.snd he
    rw [e1, e2]
    exact ⟨hj, hi⟩

/-- Edges inside disjoint sets have no common site. -/
theorem not_touches_of_disjoint {e f : Edge n} {S S' : Finset (Fin n)} (hd : Disjoint S S')
    (he : e.1.1 ∈ S ∧ e.1.2 ∈ S) (hf : f.1.1 ∈ S' ∧ f.1.2 ∈ S') : ¬ Touches e f := by
  have h : ∀ x ∈ S, ∀ y ∈ S', x ≠ y := fun x hx y hy hxy =>
    Finset.disjoint_left.1 hd hx (by rw [hxy]; exact hy)
  exact not_touches_iff.2 ⟨h _ he.1 _ hf.1, h _ he.1 _ hf.2, h _ he.2 _ hf.1, h _ he.2 _ hf.2⟩

theorem IsTree.root_mem {s : ℕ} {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)} (h : IsTree s i ℓ S) : i ∈ S := by
  induction h with
  | leaf i => exact Finset.mem_singleton_self i
  | node e he h h' hd ih ih' => exact Finset.mem_union_left _ ih

theorem IsTree.mem_of_mem {s : ℕ} {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)} (h : IsTree s i ℓ S) {e : Edge n}
    (he : e ∈ ℓ) : e.1.1 ∈ S ∧ e.1.2 ∈ S := by
  revert he
  induction h with
  | leaf i => exact fun he => absurd he List.not_mem_nil
  | node f hf h h' hd ih ih' =>
    intro he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact ⟨Finset.mem_union_left _ (ih he).1, Finset.mem_union_left _ (ih he).2⟩
      · exact ⟨Finset.mem_union_right _ (ih' he).1, Finset.mem_union_right _ (ih' he).2⟩
    · have h0 : e = f := List.mem_singleton.1 he
      rw [h0]
      exact edge_mem hf (Finset.mem_union_left _ h.root_mem) (Finset.mem_union_right _ h'.root_mem)

/-- The last gate of a tree and its two subtrees. -/
theorem IsTree.exists_node {s : ℕ} {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)} (h : IsTree (s + 1) i ℓ S) :
    ∃ (j : Fin n) (ℓ₁ ℓ₂ : List (Edge n)) (S₁ S₂ : Finset (Fin n)) (e : Edge n), (e.1 = (i, j) ∨ e.1 = (j, i)) ∧
      IsTree s i ℓ₁ S₁ ∧ IsTree s j ℓ₂ S₂ ∧ Disjoint S₁ S₂ ∧ ℓ = ℓ₁ ++ ℓ₂ ++ [e] ∧ S = S₁ ∪ S₂ := by
  cases h with
  | node e he h h' hd => exact ⟨_, _, _, _, _, e, he, h, h', hd, rfl, rfl⟩

/-! ## Finite sequences with one more value at the end -/

theorem exists_snoc {β : Type*} {m : ℕ} (f : Fin m → β) (b : β) :
    ∃ g : Fin (m + 1) → β, (∀ a : Fin m, g a.castSucc = f a) ∧ g (Fin.last m) = b :=
  ⟨Fin.snoc (α := fun _ => β) f b, fun a => by simp only [Fin.snoc_castSucc], by simp only [Fin.snoc_last]⟩

theorem eq_castSucc_or_last {m : ℕ} (a : Fin (m + 1)) : (∃ b : Fin m, a = b.castSucc) ∨ a = Fin.last m := by
  induction a using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast b => exact Or.inl ⟨b, rfl⟩

/-- **A tree as a star of trees.** A tree of depth `s + m` is the trees of `m + 1` roots `j 0 = i, …, j m` on disjoint sets of
sites, followed by the gates `(i, j 1), …, (i, j m)`. -/
theorem IsTree.exists_star {s m : ℕ} {i : Fin n} {ℓ : List (Edge n)} {S : Finset (Fin n)} (h : IsTree (s + m) i ℓ S) :
    ∃ (j : Fin (m + 1) → Fin n) (L : Fin (m + 1) → List (Edge n)) (R : Fin (m + 1) → Finset (Fin n))
      (g : Fin m → Edge n), j 0 = i ∧ IsTree s i (L 0) (R 0) ∧ (∀ l : Fin m, IsTree (s + l) (j l.succ) (L l.succ) (R l.succ)) ∧
      (∀ a b, a ≠ b → Disjoint (R a) (R b)) ∧ (Finset.univ.biUnion R = S) ∧
      (∀ l : Fin m, (g l).1 = (i, j l.succ) ∨ (g l).1 = (j l.succ, i)) ∧
      ∀ (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ),
        chanList t 0 α ℓ X = chanList t 0 α (List.ofFn g) (chanList t 0 α (List.ofFn L).flatten X) := by
  induction m generalizing i ℓ S with
  | zero =>
    refine ⟨fun _ => i, fun _ => ℓ, fun _ => S, fun l => l.elim0, rfl, h, fun l => l.elim0, ?_, ?_,
      fun l => l.elim0, ?_⟩
    · intro a b hab
      have ha := a.isLt
      have hb := b.isLt
      have h0 : a = b := Fin.ext (by omega)
      exact absurd h0 hab
    · ext x
      constructor
      · intro hx
        obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.1 hx
        exact hx
      · intro hx
        exact Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hx⟩
    · intro q t α _ _ X
      have h1 : (List.ofFn (fun _ : Fin (0 + 1) => ℓ)).flatten = ℓ := by
        rw [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [h1, List.ofFn_zero, chanList_nil]
  | succ m ih =>
    have h' : IsTree (s + m + 1) i ℓ S := h
    obtain ⟨j', ℓ₁, ℓ₂, S₁, S₂, e, he, h1, h2, hd, hℓ, hSe⟩ := h'.exists_node
    obtain ⟨j, L, R, g, hj0, hL0, hL, hR, hU, hg, hc⟩ := ih h1
    have hsub : ∀ a, R a ⊆ S₁ := fun a => by
      rw [← hU]
      exact Finset.subset_biUnion_of_mem R (Finset.mem_univ a)
    have hroot : ∀ a, j a ∈ R a := fun a => by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      · rw [hj0]
        exact hL0.root_mem
      · exact (hL b).root_mem
    obtain ⟨J, hJ, hJl⟩ := exists_snoc j j'
    obtain ⟨LL, hLL, hLLl⟩ := exists_snoc L ℓ₂
    obtain ⟨RR, hRR, hRRl⟩ := exists_snoc R S₂
    obtain ⟨G, hG, hGl⟩ := exists_snoc g e
    have h0 : (0 : Fin (m + 1 + 1)) = Fin.castSucc 0 := rfl
    have e1 : ∀ b : Fin m, (b.castSucc : Fin (m + 1)).succ = b.succ.castSucc := fun b => Fin.ext rfl
    have e2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    refine ⟨J, LL, RR, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, hJ, hj0]
    · rw [h0, hLL, hRR]
      exact hL0
    · intro l
      rcases eq_castSucc_or_last l with ⟨b, rfl⟩ | rfl
      · rw [e1, hJ, hLL, hRR]
        exact hL b
      · rw [e2, hJl, hLLl, hRRl]
        exact h2
    · intro a b hab
      rcases eq_castSucc_or_last a with ⟨a', rfl⟩ | rfl
      · rcases eq_castSucc_or_last b with ⟨b', rfl⟩ | rfl
        · rw [hRR a', hRR b']
          exact hR a' b' fun h => hab (by rw [h])
        · rw [hRR a', hRRl]
          exact hd.mono_left (hsub a')
      · rcases eq_castSucc_or_last b with ⟨b', rfl⟩ | rfl
        · rw [hRR b', hRRl]
          exact (hd.mono_left (hsub b')).symm
        · exact absurd rfl hab
    · rw [hSe]
      ext x
      constructor
      · intro hx
        obtain ⟨a, _, hx⟩ := Finset.mem_biUnion.1 hx
        rcases eq_castSucc_or_last a with ⟨a', rfl⟩ | rfl
        · rw [hRR a'] at hx
          exact Finset.mem_union_left _ (hsub a' hx)
        · rw [hRRl] at hx
          exact Finset.mem_union_right _ hx
      · intro hx
        rcases Finset.mem_union.1 hx with hx | hx
        · rw [← hU] at hx
          obtain ⟨a', _, hx⟩ := Finset.mem_biUnion.1 hx
          exact Finset.mem_biUnion.2 ⟨a'.castSucc, Finset.mem_univ _, by rw [hRR a']; exact hx⟩
        · exact Finset.mem_biUnion.2 ⟨Fin.last _, Finset.mem_univ _, by rw [hRRl]; exact hx⟩
    · intro l
      rcases eq_castSucc_or_last l with ⟨b, rfl⟩ | rfl
      · rw [e1, hG, hJ]
        exact hg b
      · rw [e2, hGl, hJl]
        exact he
    · intro q t α _ _ X
      have hG1 : List.ofFn G = List.ofFn g ++ [e] := by
        rw [List.ofFn_succ', List.concat_eq_append, hGl]
        simp only [hG]
      have hL1 : (List.ofFn LL).flatten = (List.ofFn L).flatten ++ ℓ₂ := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton, hLLl]
        simp only [hLL]
      have hcomm : chanList (q := q) t 0 α (List.ofFn g ++ ℓ₂) = chanList (q := q) t 0 α (ℓ₂ ++ List.ofFn g) := by
        refine chanList_append_comm t 0 α fun e' he' f hf => ?_
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 he'
        have hi1 : i ∈ S₁ := h1.root_mem
        exact not_touches_of_disjoint hd (edge_mem (hg l) hi1 (hsub _ (hroot l.succ))) (h2.mem_of_mem hf)
      have k1 : chanList t 0 α (ℓ₁ ++ ℓ₂ ++ [e]) X =
          chanList t 0 α [e] (chanList t 0 α ℓ₂ (chanList t 0 α ℓ₁ X)) := by
        rw [chanList_append, chanList_append]
      have k2 : chanList t 0 α (List.ofFn g ++ [e]) (chanList t 0 α ((List.ofFn L).flatten ++ ℓ₂) X) =
          chanList t 0 α [e] (chanList t 0 α (List.ofFn g) (chanList t 0 α ℓ₂
            (chanList t 0 α (List.ofFn L).flatten X))) := by
        rw [chanList_append, chanList_append]
      have k3 : chanList t 0 α ℓ₂ (chanList t 0 α (List.ofFn g) (chanList t 0 α (List.ofFn L).flatten X)) =
          chanList t 0 α (List.ofFn g) (chanList t 0 α ℓ₂ (chanList t 0 α (List.ofFn L).flatten X)) := by
        have h3 := LinearMap.congr_fun hcomm (chanList t 0 α (List.ofFn L).flatten X)
        rw [chanList_append, chanList_append] at h3
        exact h3
      rw [hℓ, hG1, hL1, k1, k2, hc q t α X, k3]

/-- The list `L a` inside the concatenation of the lists `L b`. -/
theorem exists_flatten_ofFn_split {β : Type*} {m : ℕ} (L : Fin m → List β) (a : Fin m) :
    ∃ P Q : List β, (List.ofFn L).flatten = P ++ L a ++ Q ∧ ∀ e ∈ Q, ∃ b, b ≠ a ∧ e ∈ L b := by
  induction m with
  | zero => exact a.elim0
  | succ m ih =>
    have h0 : (List.ofFn L).flatten = L 0 ++ (List.ofFn fun i => L i.succ).flatten := by
      rw [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · refine ⟨[], (List.ofFn fun i => L i.succ).flatten, by rw [h0, List.nil_append], fun e he => ?_⟩
      obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hl
      exact ⟨b.succ, Fin.succ_ne_zero b, he⟩
    · obtain ⟨P, Q, h1, h2⟩ := ih (fun i => L i.succ) a'
      refine ⟨L 0 ++ P, Q, by rw [h0, h1]; simp only [List.append_assoc], fun e he => ?_⟩
      obtain ⟨b, hb, he⟩ := h2 e he
      exact ⟨b.succ, fun h => hb (Fin.succ_injective _ h), he⟩

/-! ## Entropies -/

/-- **Strong subadditivity.** The relative entropy of a site to the maximally mixed state does not increase if more sites are
depolarized. -/
theorem Drel_depol_insert_anti (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] {V W : Finset (Fin n)} (h : V ⊆ W)
    {i : Fin n} (_hi : i ∉ W) {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel (depol W ρ) (depol (insert i W) ρ) ≤ Rqc.Drel (depol V ρ) (depol (insert i V) ρ) := by
  have e1 : depol W (depol V ρ) = depol W ρ := by rw [depol_depol hq, Finset.union_eq_left.2 h]
  have e2 : depol W (depol (insert i V) ρ) = depol (insert i W) ρ := by
    rw [depol_depol hq, Finset.union_insert, Finset.union_eq_left.2 h]
  have h1 := (isCondExp_depol (t := t) (α := α) hq W).Drel_le ((isCondExp_depol (t := t) (α := α) hq V).posDef hρ)
    ((isCondExp_depol (t := t) (α := α) hq (insert i V)).posDef hρ)
  rwa [e1, e2] at h1

theorem Drel_depol_eq (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] {V W : Finset (Fin n)} (h : V ⊆ W)
    {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel (depol V ρ) (depol W ρ) = Rqc.vnEntropy (depol W ρ) - Rqc.vnEntropy (depol V ρ) := by
  have e1 : depol W (depol V ρ) = depol W ρ := by rw [depol_depol hq, Finset.union_eq_left.2 h]
  have hV := isCondExp_depol (t := t) (α := α) hq V
  have h1 := (isCondExp_depol (t := t) (α := α) hq W).Drel_eq_vnEntropy_sub' (hV.posDef hρ).posSemidef
    (by rw [hV.trace]; exact htr)
  rwa [e1] at h1

/-- Strong subadditivity, for the entropies. -/
theorem ent_insert_anti (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] {V W : Finset (Fin n)} (h : V ⊆ W)
    {i : Fin n} (hi : i ∉ W) {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.vnEntropy (depol (insert i W) ρ) - Rqc.vnEntropy (depol W ρ) ≤
      Rqc.vnEntropy (depol (insert i V) ρ) - Rqc.vnEntropy (depol V ρ) := by
  have h1 := Drel_depol_insert_anti hq h hi hρ
  rwa [Drel_depol_eq hq (Finset.subset_insert i W) hρ htr, Drel_depol_eq hq (Finset.subset_insert i V) hρ htr] at h1

/-- A conditional expectation does not decrease the entropy. -/
theorem vnEntropy_le_condExp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.vnEntropy ρ ≤ Rqc.vnEntropy (E ρ) := by
  have h1 := hE.Drel_eq_vnEntropy_sub' hρ.posSemidef htr
  have h2 : 0 ≤ Rqc.Drel ρ (E ρ) := Rqc.Drel_nonneg_of_trace_re_eq hρ (hE.posDef hρ) (by rw [hE.trace])
  linarith only [h1, h2]

/-- After a gate on `(i, j)` the two sites have the same entropies. -/
theorem vnEntropy_gate_swap {α : Type} [Fintype α] [DecidableEq α] {W : Finset (Fin n)} {i j : Fin n} (hi : i ∉ W)
    (hj : j ∉ W) {e : Edge n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    (σ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    Rqc.vnEntropy (depol (insert i W) (gateCE t 0 α e σ)) = Rqc.vnEntropy (depol (insert j W) (gateCE t 0 α e σ)) := by
  have h := edge_notMem he hi hj
  have h1 := vnEntropy_depol_swap (V := W) h.1 h.2 σ
  rcases he with he | he
  · have e1 : e.1.1 = i := congrArg Prod.fst he
    have e2 : e.1.2 = j := congrArg Prod.snd he
    rw [e1, e2] at h1
    exact h1
  · have e1 : e.1.1 = j := congrArg Prod.fst he
    have e2 : e.1.2 = i := congrArg Prod.snd he
    rw [e1, e2] at h1
    exact h1.symm

/-- **A gate shares the defect of its two sites.** After the gate, twice the defect of `i`, with `j` depolarized, is at most
the defect of the pair before the gate. -/
theorem two_mul_ent_gate_le (hq : 1 ≤ q) {α : Type} [Fintype α] [DecidableEq α] {W : Finset (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hi : i ∉ W) (hj : j ∉ W) {e : Edge n} (he : e.1 = (i, j) ∨ e.1 = (j, i))
    {σ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    2 * (Rqc.vnEntropy (depol (insert i (insert j W)) (gateCE t 0 α e σ)) -
        Rqc.vnEntropy (depol (insert j W) (gateCE t 0 α e σ))) ≤
      Rqc.vnEntropy (depol (insert i (insert j W)) σ) - Rqc.vnEntropy (depol W σ) := by
  have hE := isCondExp_gateCE (q := q) t 0 α e
  have hω : (gateCE t 0 α e σ).PosDef := hE.posDef hσ
  have htrω : (gateCE t 0 α e σ).trace.re = 1 := by
    rw [hE.trace]
    exact htr
  have hW := isCondExp_depol (t := t) (α := α) hq W
  have m1 := edge_mem (V := insert i (insert j W)) he (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m2 := edge_notMem he hi hj
  have a1 : depol (insert i (insert j W)) (gateCE t 0 α e σ) = depol (insert i (insert j W)) σ :=
    depol_gateCE_of_mem hq m1.1 m1.2 σ
  have a2 : depol W (gateCE t 0 α e σ) = gateCE t 0 α e (depol W σ) := depol_gateCE_of_disjoint m2.1 m2.2 σ
  have a3 : Rqc.vnEntropy (depol W σ) ≤ Rqc.vnEntropy (gateCE t 0 α e (depol W σ)) :=
    vnEntropy_le_condExp hE (hW.posDef hσ) (by rw [hW.trace]; exact htr)
  have a4 := vnEntropy_gate_swap hi hj he σ
  have hj' : j ∉ insert i W := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hij h.symm
    · exact hj h
  have a5 := ent_insert_anti hq (Finset.subset_insert i W) hj' hω htrω
  rw [Finset.insert_comm j i W, a1, a2, a4] at a5
  rw [a1]
  linarith only [a3, a5]

theorem treeDefect_zero (hq : 1 ≤ q) (t : ℕ) : TreeDefect q t 0 (2 * t * Real.log q) := by
  intro n i ℓ S hT V _ _ α _ _ ρ hρ htr
  have hℓ : ℓ = [] := by
    cases hT
    rfl
  have hV := isCondExp_depol (t := t) (α := α) hq V
  have hσ : (depol V ρ).PosDef := hV.posDef hρ
  have e : depol (insert i V) ρ = depol {i} (depol V ρ) := by rw [depol_depol hq, ← Finset.insert_eq]
  have hr : (0 : ℝ) < (q : ℝ) ^ (2 * t) := pow_pos (Nat.cast_pos.2 (by omega)) _
  rw [hℓ, chanList_nil, e]
  have h1 := Rqc.Drel_le_log hσ ((isCondExp_depol (t := t) (α := α) hq {i}).posDef hσ)
    (by rw [hV.trace]; exact htr) hr (posSemidef_index_depol hq i hσ.posSemidef)
  refine h1.trans (le_of_eq ?_)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

theorem TreeDefect.mono {s : ℕ} {x y : ℝ} (h : TreeDefect q t s x) (hxy : x ≤ y) : TreeDefect q t s y :=
  fun n i ℓ S hT V hi hS α _ _ ρ hρ htr => (h n i ℓ S hT V hi hS α ρ hρ htr).trans hxy

/-- The defect as a difference of entropies. -/
theorem TreeDefect.ent_le (hq : 1 ≤ q) {s : ℕ} {x : ℝ} (h : TreeDefect q t s x) {i : Fin n} {ℓ : List (Edge n)}
    {S : Finset (Fin n)} (hT : IsTree s i ℓ S) {V : Finset (Fin n)} (hi : i ∉ V) (hS : S.erase i ⊆ V) {α : Type}
    [Fintype α] [DecidableEq α] {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.vnEntropy (depol (insert i V) (chanList t 0 α ℓ ρ)) - Rqc.vnEntropy (depol V (chanList t 0 α ℓ ρ)) ≤ x := by
  have h1 := h n i ℓ S hT V hi hS α ρ hρ htr
  rwa [Drel_depol_eq hq (Finset.subset_insert i V) (posDef_chanList t 0 α ℓ hρ)
    (by rw [trace_chanList]; exact htr)] at h1

/-- One more level does not increase the defect. -/
theorem TreeDefect.succ (hq : 1 ≤ q) {s : ℕ} {x : ℝ} (h : TreeDefect q t s x) : TreeDefect q t (s + 1) x := by
  intro n i ℓ S hT V hi hS α _ _ ρ hρ htr
  obtain ⟨j, ℓ₁, ℓ₂, S₁, S₂, e, he, h1, h2, hd, rfl, rfl⟩ := hT.exists_node
  have hdj := Finset.disjoint_left.1 hd
  have hiS : i ∈ S₁ := h1.root_mem
  have hjS : j ∈ S₂ := h2.root_mem
  have hij : i ≠ j := fun h0 => hdj hiS (by rw [h0]; exact hjS)
  have hjV : j ∈ V := hS (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_union_right _ hjS⟩)
  have hVW : insert j (V.erase j) = V := Finset.insert_erase hjV
  have hiW : i ∉ V.erase j := fun h0 => hi (Finset.mem_of_mem_erase h0)
  have hjW : j ∉ V.erase j := Finset.notMem_erase j V
  have hS1 : S₁.erase i ⊆ V.erase j := fun x hx => by
    obtain ⟨hxi, hx1⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2 ⟨fun h0 => hdj hx1 (by rw [h0]; exact hjS),
      hS (Finset.mem_erase.2 ⟨hxi, Finset.mem_union_left _ hx1⟩)⟩
  have hS2 : S₂.erase j ⊆ insert i (V.erase j) := fun x hx => by
    obtain ⟨hxj, hx2⟩ := Finset.mem_erase.1 hx
    have hxi : x ≠ i := fun h0 => hdj hiS (by rw [← h0]; exact hx2)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxj,
      hS (Finset.mem_erase.2 ⟨hxi, Finset.mem_union_right _ hx2⟩)⟩)
  have hj' : j ∉ insert i (V.erase j) := fun h0 => by
    rcases Finset.mem_insert.1 h0 with h0 | h0
    · exact hij h0.symm
    · exact hjW h0
  have e0 : chanList t 0 α (ℓ₁ ++ ℓ₂ ++ [e]) ρ = gateCE t 0 α e (chanList t 0 α (ℓ₁ ++ ℓ₂) ρ) := by
    rw [chanList_append t 0 α (ℓ₁ ++ ℓ₂) [e] ρ, chanList_cons, chanList_nil]
  have e1 : chanList t 0 α (ℓ₁ ++ ℓ₂) ρ = chanList t 0 α ℓ₂ (chanList t 0 α ℓ₁ ρ) := chanList_append t 0 α ℓ₁ ℓ₂ ρ
  have hcomm : chanList (q := q) t 0 α (ℓ₁ ++ ℓ₂) = chanList (q := q) t 0 α (ℓ₂ ++ ℓ₁) :=
    chanList_append_comm t 0 α fun e' he' f hf =>
      not_touches_of_disjoint hd (h1.mem_of_mem he') (h2.mem_of_mem hf)
  have e2 : chanList t 0 α (ℓ₁ ++ ℓ₂) ρ = chanList t 0 α ℓ₁ (chanList t 0 α ℓ₂ ρ) := by
    rw [hcomm, chanList_append]
  have b1 := h.ent_le hq h1 hiW hS1 (posDef_chanList t 0 α ℓ₂ hρ) (by rw [trace_chanList]; exact htr)
  have b2 := h.ent_le hq h2 hj' hS2 (posDef_chanList t 0 α ℓ₁ hρ) (by rw [trace_chanList]; exact htr)
  have b3 := two_mul_ent_gate_le hq hij hiW hjW he (posDef_chanList t 0 α (ℓ₁ ++ ℓ₂) hρ)
    (by rw [trace_chanList]; exact htr)
  rw [← e2] at b1
  rw [← e1, Finset.insert_comm j i, hVW] at b2
  rw [hVW, ← e0] at b3
  rw [Drel_depol_eq hq (Finset.subset_insert i V) (posDef_chanList t 0 α (ℓ₁ ++ ℓ₂ ++ [e]) hρ)
    (by rw [trace_chanList]; exact htr)]
  linarith only [b1, b2, b3]

theorem TreeDefect.add (hq : 1 ≤ q) {s : ℕ} {x : ℝ} (h : TreeDefect q t s x) (d : ℕ) : TreeDefect q t (s + d) x := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.succ hq

/-- **The entropy produced by a list of gates** bounds the sum of the Jensen–Shannon divergences of its gates at the end. The
gates need not connect all sites. -/
theorem sum_qjs_chanList_le_vnEntropy {α : Type*} [Fintype α] [DecidableEq α] (B : List (Edge n))
    {ρ : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i ∈ Finset.range B.length, Rqc.qjs (chanList t 0 α B ρ) (gateSeq t 0 α B i (chanList t 0 α B ρ)) ≤
      2 * (B.length : ℝ) ^ 2 * (Rqc.vnEntropy (chanList t 0 α B ρ) - Rqc.vnEntropy ρ) := by
  have hc : ∀ i, (sweepNonComm (gateSeq (q := q) t 0 α B) B.length i).card ≤ B.length := fun i =>
    (Finset.card_le_card fun _ hj => Finset.mem_range.2 (mem_sweepNonComm.1 hj).1).trans_eq (Finset.card_range _)
  rw [← sweepState_gateSeq t 0 α B ρ]
  exact sum_qjs_sweep_le_vnEntropy_of_overlap _ (fun j _ => isCondExp_gateSeq t 0 α B j)
    (fun i _ => (Finset.card_filter_le _ _).trans (hc i)) (fun j _ => (Finset.card_filter_le _ _).trans (hc j)) hρ htr

end StrongKDesign.MatchWeak

end
