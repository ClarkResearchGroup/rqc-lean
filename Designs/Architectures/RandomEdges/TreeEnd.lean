import Architectures.RandomEdges.TreeCompl
import Architectures.RandomEdges.TreeAbsorb

/-!
# Head and tail of the fill time of the tree

Setting of `Architectures/RandomEdges/TreeCompl.lean` and `Architectures/RandomEdges/TreeAbsorb.lean`:
`T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`. The chain is the full chain: words of own gates of the root
(law `ownW q root par root`, `E = #(ownEdges root par root) = 2 (n - 1)`).

## Main definitions (namespace `StrongDesign`)

* `headSite par ht x`: the site seeded from `x`: `x` if `1 ≤ ht x`, `par x` if `x` is a leaf.

## Main results

* `IsDaryTree.tail_le` (**tail**): under the hypotheses of `IsDaryTree.compl_all_le` for the root, with
  `τ₂ = τ₁ + H R W` and `L = τ₂ + A`, the probability that the root is established by `τ₁` and the configuration
  at step `L` is not `univ` is at most `P(persistEv) + n (19/20) ^ R + n absorbRho q n ^ A`.
  `IsDaryTree.tail_le_explicit`: the same with `IsDaryTree.persistEv_le` substituted.
* `IsDaryTree.absorb_tail_le`: the Markov step at `τ`: off `persistEv`, if every star is established by `τ`, the
  configuration at `τ + A` is `univ` except with probability `n absorbRho q n ^ A`.
* `IsDaryTree.wordProb_estBy_head` (**head, inner site**): from any start containing `x`, `x` (level `j`) is
  established by step `M` with probability at least `π₀ - exp (-(δ² ρ M / 2))`, where `π₀` bounds the seed
  probability of `x` in its own chain within `ℓ₀ ≤ (1 - δ) ρ M` gates.
* `IsDaryTree.hit_head_le`: from `{x}` with `x` a leaf, `par x` is in the chain at some step `≤ t` with
  probability at least `coefP q (1 - (1 - 1/(n-1)) ^ t)`.
* `IsDaryTree.wordProb_estBy_head_leaf` (**head, leaf**): from `{x}` with `x` a leaf, `par x` is established by
  step `t + M` with probability at least `coefP q (1 - (1 - 1/(n-1)) ^ t) (π₀ - exp (-(δ² ρ M / 2)))`.
* `IsDaryTree.wordProb_estBy_head_ge` (**head, unified**): with seed probability `≥ 3/5`,
  `exp (-(δ² ρ M / 2)) ≤ 1/100` and `(1 - 1/(n-1)) ^ t ≤ 1/100`, `headSite par ht x` is established by step
  `t + M` from `{x}` with probability at least `23/50` (`4/5 · 99/100 · 59/100 ≥ 23/50`).
* Helpers: `pathOf_succ_head`, `wordProb_estBy_extend_head`, `IsDaryTree.sum_ownW_head`,
  `IsDaryTree.not_conflict_head`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Helpers -/

/-- One more gate along the path. -/
theorem pathOf_succ_head {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D : Finset (Fin n)) {s : ℕ}
    (hs : s < L) :
    pathOf root par z γ D (s + 1) =
      stepIn (darySub par z) (pathOf root par z γ D s) (γ ⟨s, hs⟩).1.1 (γ ⟨s, hs⟩).1.2 := by
  rw [pathOf_eq_take_emb, pathOf_eq_take_emb, List.take_add_one, runIn_append]
  have h : (List.ofFn fun t => (γ t).1)[s]? = some (γ ⟨s, hs⟩).1 := by
    simp [hs]
  rw [h]
  rfl

/-- Establishment by step `a` only depends on the first `a` letters: longer words do not lose probability. -/
theorem wordProb_estBy_extend_head {q : ℕ} (hπ1 : ∑ g, ownW q root par root g = 1) (j : ℕ) (y : Fin n)
    (D : Finset (Fin n)) {a L : ℕ} (haL : a ≤ L) :
    Rqc.wordProb (ownW q root par root) a {γ | estBy root par d j y (pathOf root par root γ D) a} ≤
      Rqc.wordProb (ownW q root par root) L {γ | estBy root par d j y (pathOf root par root γ D) a} := by
  have hπ0 := ownW_nonneg q root par root
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le haL
  unfold Rqc.wordProb
  rw [Rqc.wordEx_append]
  calc _ = Rqc.wordEx (ownW q root par root) a (fun ω => Rqc.wordEx (ownW q root par root) b
          (fun _ => ({γ | estBy root par d j y (pathOf root par root γ D) a} :
            Set (Fin a → OwnGate root par root)).indicator (fun _ => (1 : ℝ)) ω)) := by
        simp only [Rqc.wordEx_const hπ1]
    _ ≤ _ := by
        refine Rqc.wordEx_mono hπ0 fun ω => Rqc.wordEx_mono hπ0 fun ω' => indicator_le_compl fun h => ?_
        exact estBy_emb root par d (fun u hu => ⟨u, hu, by rw [pathOf_append_le_suffix ω ω' D hu]⟩) j y h

namespace IsDaryTree

/-! ## Tail: from an established root to the all-active configuration -/

/-- **Markov step of the tail.** Off `persistEv`, if every star is established by step `τ`, the configuration at
step `τ + A` is `univ` except with probability `n absorbRho q n ^ A`. -/
theorem absorb_tail_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hd : 4 ≤ d)
    (D₀ : Finset (Fin n)) (τ A : ℕ) :
    Rqc.wordProb (ownW q root par root) (τ + A)
      {γ | γ ∉ persistEv root par ht d root D₀ (τ + A) ∧
        (∀ y ∈ starsOf par ht root, estBy root par d 1 y (pathOf root par root γ D₀) τ) ∧
        pathOf root par root γ D₀ (τ + A) ≠ Finset.univ} ≤ n * absorbRho q n ^ A := by
  have hπ0 := ownW_nonneg q root par root
  have hπ1 := T.sum_ownW hn q root
  unfold Rqc.wordProb
  rw [Rqc.wordEx_append]
  calc _ ≤ Rqc.wordEx (ownW q root par root) τ (fun _ => (n : ℝ) * absorbRho q n ^ A) := by
        refine Rqc.wordEx_mono hπ0 fun ω => ?_
        refine le_trans ?_ (T.absorb_le hn hq hd (pathOf root par root ω D₀ τ) A)
        refine Rqc.wordEx_mono hπ0 fun ω' => indicator_le_compl ?_
        rintro ⟨hp, hest, hne⟩
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun s hs y hy => ?_, ?_⟩
        · obtain ⟨hyr, hy1⟩ := mem_starsOf.1 hy
          have h := T.wkAt_of_estBy hp (Nat.le_add_right τ s) (Nat.add_le_add_left hs τ) 1 y hyr hy1 (hest y hy)
          rw [pathOf_append_suffix] at h
          simp only [wkAt] at h
          omega
        · rw [← pathOf_append_suffix ω ω' D₀ A]
          exact hne
    _ = _ := Rqc.wordEx_const hπ1 τ _

/-- **Tail.** Under the hypotheses of `compl_all_le` for the root, with `τ₂ = τ₁ + H R W` and `L = τ₂ + A`: the
probability that the root is established by `τ₁` and the configuration at step `L` is not `univ` is at most
`P(persistEv) + n (19/20) ^ R + n absorbRho q n ^ A`. -/
theorem tail_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {ℓ : ℕ → ℕ} {M W : ℕ} {δ : ℝ} (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, c ≠ root → 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 25)
    (D₀ : Finset (Fin n)) (τ₁ R A : ℕ) :
    Rqc.wordProb (ownW q root par root) (τ₁ + H * R * W + A)
      {γ | estBy root par d H root (pathOf root par root γ D₀) τ₁ ∧
        pathOf root par root γ D₀ (τ₁ + H * R * W + A) ≠ Finset.univ} ≤
      Rqc.wordProb (ownW q root par root) (τ₁ + H * R * W + A)
          (persistEv root par ht d root D₀ (τ₁ + H * R * W + A)) +
        n * (19 / 20) ^ R + n * absorbRho q n ^ A := by
  have hπ0 := ownW_nonneg q root par root
  have hH : ht root = H := T.ht_root
  have hsub : {γ : Fin (τ₁ + H * R * W + A) → OwnGate root par root |
      estBy root par d H root (pathOf root par root γ D₀) τ₁ ∧
        pathOf root par root γ D₀ (τ₁ + H * R * W + A) ≠ Finset.univ} ⊆
      persistEv root par ht d root D₀ (τ₁ + H * R * W + A) ∪
        {γ | estBy root par d (ht root) root (pathOf root par root γ D₀) τ₁ ∧
          γ ∉ persistEv root par ht d root D₀ (τ₁ + H * R * W + A) ∧
          ∃ x ∈ darySub par root, 1 ≤ ht x ∧
            ¬ estBy root par d (ht x) x (pathOf root par root γ D₀) (τ₁ + ht root * R * W)} ∪
      {γ | γ ∉ persistEv root par ht d root D₀ (τ₁ + H * R * W + A) ∧
        (∀ y ∈ starsOf par ht root, estBy root par d 1 y (pathOf root par root γ D₀) (τ₁ + H * R * W)) ∧
        pathOf root par root γ D₀ (τ₁ + H * R * W + A) ≠ Finset.univ} := by
    rintro γ ⟨hr, hne⟩
    by_cases hp : γ ∈ persistEv root par ht d root D₀ (τ₁ + H * R * W + A)
    · exact Or.inl (Or.inl hp)
    by_cases hall : ∀ x, 1 ≤ ht x → estBy root par d (ht x) x (pathOf root par root γ D₀) (τ₁ + H * R * W)
    · refine Or.inr ⟨hp, fun y hy => ?_, hne⟩
      have hy1 := (mem_starsOf.1 hy).2
      have h := hall y (by omega)
      rwa [hy1] at h
    · push Not at hall
      obtain ⟨x, hx1, hnx⟩ := hall
      refine Or.inl (Or.inr ⟨by rw [hH]; exact hr, hp, x, by rw [T.darySub_root]; exact mem_univ x, hx1, ?_⟩)
      rw [hH]
      exact hnx
  have hC := T.compl_all_le hn hq (r := root) hB hW hδ0 hδ1 (fun c _ => hseed c) D₀ τ₁ R
    (τ₁ + H * R * W + A) (by rw [hH]; exact Nat.le_add_right _ _)
  have hG := T.absorb_tail_le hn hq (by have := hB.1; omega) D₀ (τ₁ + H * R * W) A
  refine (wordProb_mono_compl hπ0 hsub).trans ?_
  refine (Rqc.wordProb_union_le hπ0 _ _).trans ?_
  exact add_le_add ((Rqc.wordProb_union_le hπ0 _ _).trans (add_le_add le_rfl hC)) hG

/-- **Tail, explicit.** `tail_le` with `persistEv_le` substituted. -/
theorem tail_le_explicit (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {ℓ : ℕ → ℕ} {M W : ℕ} {δ : ℝ} (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, c ≠ root → 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 25)
    (D₀ : Finset (Fin n)) (τ₁ R A : ℕ) :
    Rqc.wordProb (ownW q root par root) (τ₁ + H * R * W + A)
      {γ | estBy root par d H root (pathOf root par root γ D₀) τ₁ ∧
        pathOf root par root γ D₀ (τ₁ + H * R * W + A) ≠ Finset.univ} ≤
      #(starsOf par ht root) *
          (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * ((τ₁ + H * R * W + A : ℕ) : ℝ) /
            (#(ownEdges root par root) * 2 ^ (d / 2 + 1))) +
        n * (19 / 20) ^ R + n * absorbRho q n ^ A := by
  have h1 := T.tail_le hn hq hB hW hδ0 hδ1 hseed D₀ τ₁ R A
  have h2 := T.persistEv_le hn hq root (τ₁ + H * R * W + A) D₀
  linarith

/-! ## Head: from a single seed to an established site -/

/-- **Head, inner site.** From any start containing `x`, `x` (level `j`) is established by step `M` in the full
chain with probability at least `π₀ - exp (-(δ² ρ M / 2))`, `ρ = #(ownEdges x) / E`, if `π₀` bounds the probability
that a seed of `x` establishes `x` in its own chain within `ℓ₀ ≤ (1 - δ) ρ M` gates. -/
theorem wordProb_estBy_head (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {x : Fin n} (j : ℕ)
    {D₀ : Finset (Fin n)} (hx : x ∈ D₀) {ℓ₀ M L : ℕ} (hℓM : ℓ₀ ≤ M) (hML : M ≤ L) {δ π₀ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hℓ : (ℓ₀ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par root)) * M)
    (hπ : π₀ ≤ Rqc.wordProb (ownW q root par x) ℓ₀ {γ' | estBy root par d j x (pathOf root par x γ' {x}) ℓ₀}) :
    π₀ - Real.exp (-(δ ^ 2 * ((#(ownEdges root par x) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤
      Rqc.wordProb (ownW q root par root) L {γ | estBy root par d j x (pathOf root par root γ D₀) M} :=
  (sub_le_sub_right hπ _).trans
    (T.wordProb_estBy_single_emb hn q (by rw [T.darySub_root]; exact mem_univ x) j hx hℓM hML hδ0 hδ1 hℓ)

/-- The gates on the two ordered edges owned by `x ≠ root` with coin `β` have total mass `coinW q β / (n - 1)`. -/
theorem sum_ownW_head (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {x : Fin n} (hx : x ≠ root)
    (β : Bool) :
    ∑ g ∈ (univ : Finset (OwnGate root par root)).filter
        (fun g => g.1.1 ∈ treeEdgesIn root par {x} ∧ g.1.2 = β), ownW q root par root g =
      coinW q β / ((n : ℝ) - 1) := by
  set Ex := treeEdgesIn root par {x} with hEx
  set c : ℝ := (#(ownEdges root par root) : ℝ) with hc
  rw [sum_filter]
  have h1 : ∀ g : OwnGate root par root, (if g.1.1 ∈ Ex ∧ g.1.2 = β then ownW q root par root g else 0) =
      (fun p : Edge n × Bool => if p.1 ∈ Ex ∧ p.2 = β then coinW q p.2 / c else 0) g.1 := fun g => rfl
  rw [Finset.sum_congr rfl fun g _ => h1 g]
  refine (sum_subtype_gate (ownEdges root par root)
    (fun p : Edge n × Bool => if p.1 ∈ Ex ∧ p.2 = β then coinW q p.2 / c else 0)).trans ?_
  have h2 : ∀ e : Edge n, (∑ β' : Bool, (if e ∈ Ex ∧ β' = β then coinW q β' / c else 0)) =
      if e ∈ Ex then coinW q β / c else 0 := by
    intro e
    by_cases he : e ∈ Ex <;> cases β <;> simp [he]
  simp only [h2]
  have hsubE : Ex ⊆ ownEdges root par root := by
    intro e he
    obtain ⟨y, -, hy⟩ := mem_treeEdgesIn.1 he
    exact mem_treeEdgesIn.2 ⟨y, by rw [T.darySub_root]; exact mem_univ y, hy⟩
  rw [sum_ite_mem, inter_eq_right.2 hsubE, sum_const]
  have hcard : #Ex = 2 := by
    rw [hEx, T.card_treeEdgesIn, erase_eq_of_notMem (by simpa using hx.symm), card_singleton]
  have hE : #(ownEdges root par root) = 2 * (n - 1) := T.card_treeEdgesIn_root
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [hcard, hc, hE, nsmul_eq_mul]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  field_simp

/-- From `{x}` with `x` a leaf, a gate on an own edge of the root that is not owned by `x` is not a conflict. -/
theorem not_conflict_head (T : IsDaryTree d H root par ht) {x : Fin n} (hx0 : ht x = 0) {e : Edge n}
    (he : e ∈ ownEdges root par root) (hex : e ∉ treeEdgesIn root par {x}) : ¬ IsConflict {x} e := by
  obtain ⟨y, -, hy0, hy⟩ := mem_treeEdgesIn.1 he
  have hown : ¬ IsOwner root par e x := fun h => hex (mem_treeEdgesIn.2 ⟨x, mem_singleton_self x, h⟩)
  have hpar : par y ≠ x := by
    intro h
    have := T.ht_par y hy0
    rw [h] at this
    omega
  unfold IsConflict
  simp only [mem_singleton]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hyx : y = x := h3.symm.trans h1
      exact hown ⟨by rw [← hyx]; exact hy0, Or.inl ⟨h1, by rw [← hyx]; exact h4⟩⟩
    · exact hpar (h4.symm.trans h1)
  · rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hpar (h4.symm.trans h2)
    · have hyx : y = x := h3.symm.trans h2
      exact hown ⟨by rw [← hyx]; exact hy0, Or.inr ⟨h2, by rw [← hyx]; exact h4⟩⟩

/-- **Hitting the parent of a leaf.** From `{x}` with `x` a leaf, `par x` is in the chain at some step `≤ t` with
probability at least `coefP q (1 - (1 - 1/(n-1)) ^ t)`: until the first gate on the edge of `x` the configuration
is `{x}`, and that gate is `true` with probability `coefP q`. -/
theorem hit_head_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (hH : 1 ≤ H) {x : Fin n}
    (hx0 : ht x = 0) (t : ℕ) :
    coefP q * (1 - (1 - 1 / ((n : ℝ) - 1)) ^ t) ≤
      Rqc.wordProb (ownW q root par root) t {γ | ∃ s ≤ t, par x ∈ pathOf root par root γ {x} s} := by
  have hπ0 := ownW_nonneg q root par root
  have hπ1 := T.sum_ownW hn q root
  have hxr : x ≠ root := by
    intro h
    rw [h, T.ht_root] at hx0
    omega
  have hpx : par x ≠ x := T.par_ne_self hxr
  have hS : darySub par root = univ := T.darySub_root
  set Ex := treeEdgesIn root par {x} with hEx
  set A : Finset (OwnGate root par root) := univ.filter (fun g => g.1.1 ∈ Ex ∧ g.1.2 = true) with hA
  set B : Finset (OwnGate root par root) := univ.filter (fun g => g.1.1 ∈ Ex ∧ g.1.2 = false) with hB
  have hAB : Disjoint A B := by
    rw [hA, hB, disjoint_filter]
    intro g _ h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  have ha : ∑ g ∈ A, ownW q root par root g = coefP q / ((n : ℝ) - 1) := by
    rw [hA, T.sum_ownW_head hn q hxr true]
    rfl
  have hb : ∑ g ∈ B, ownW q root par root g = (1 - coefP q) / ((n : ℝ) - 1) := by
    rw [hB, T.sum_ownW_head hn q hxr false]
    rfl
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hab : 0 < ∑ g ∈ A, ownW q root par root g + ∑ g ∈ B, ownW q root par root g := by
    rw [ha, hb, ← add_div, add_sub_cancel]
    positivity
  have hfirst := Rqc.wordProb_firstIn hπ1 hAB hab t
  rw [ha, hb] at hfirst
  have e1 : coefP q / ((n : ℝ) - 1) / (coefP q / ((n : ℝ) - 1) + (1 - coefP q) / ((n : ℝ) - 1)) = coefP q := by
    rw [← add_div, add_sub_cancel, div_div_div_cancel_right₀ hn1.ne', div_one]
  have e2 : 1 - coefP q / ((n : ℝ) - 1) - (1 - coefP q) / ((n : ℝ) - 1) = 1 - 1 / ((n : ℝ) - 1) := by
    rw [sub_sub, ← add_div, add_sub_cancel]
  rw [e1, e2] at hfirst
  rw [← hfirst]
  refine wordProb_mono_compl hπ0 ?_
  intro γ hγ
  obtain ⟨k, hkA, hbef⟩ := hγ
  have hkt := k.2
  have hstay : ∀ s, s ≤ (k : ℕ) → pathOf root par root γ {x} s = {x} := by
    intro s
    induction s with
    | zero => intro _; exact pathOf_zero_compl γ {x}
    | succ s ih =>
      intro hs
      have hsL : s < t := by omega
      rw [pathOf_succ_head γ {x} hsL, ih (by omega)]
      have hg := hbef ⟨s, hsL⟩ (by rw [Fin.lt_def]; simp only; omega)
      have hex : (γ ⟨s, hsL⟩).1.1 ∉ Ex := by
        intro hmem
        apply hg
        rw [mem_union]
        cases hβ : (γ ⟨s, hsL⟩).1.2
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, hmem, hβ⟩)
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, hmem, hβ⟩)
      have hc := T.not_conflict_head hx0 (γ ⟨s, hsL⟩).2 hex
      rw [stepIn, Coins.step_of_not_conflict hc, hS, inter_univ]
  have hk : (γ ⟨k, hkt⟩).1.1 ∈ Ex ∧ (γ ⟨k, hkt⟩).1.2 = true := (mem_filter.1 hkA).2
  refine ⟨k + 1, hkt, ?_⟩
  rw [pathOf_succ_head γ {x} hkt, hstay k le_rfl]
  obtain ⟨y, hy, hown⟩ := mem_treeEdgesIn.1 hk.1
  rw [mem_singleton] at hy
  subst hy
  obtain ⟨-, hown⟩ := hown
  have hconf : IsConflict {y} (γ ⟨k, hkt⟩).1.1 := by
    unfold IsConflict
    simp only [mem_singleton]
    rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h2]; exact hpx⟩
    · exact Or.inr ⟨by rw [h2]; exact hpx, h1⟩
  rw [stepIn, hk.2, Coins.step_true hconf, hS, inter_univ]
  rcases hown with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2]
    simp
  · rw [h2]
    simp

/-- **Head, leaf.** From `{x}` with `x` a leaf, `par x` is established by step `t + M` with probability at least
`coefP q (1 - (1 - 1/(n-1)) ^ t) (π₀ - exp (-(δ² ρ M / 2)))`, `ρ = #(ownEdges (par x)) / E`. -/
theorem wordProb_estBy_head_leaf (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (hH : 1 ≤ H)
    {x : Fin n} (hx0 : ht x = 0) {ℓ₀ M : ℕ} (hℓM : ℓ₀ ≤ M) {δ π₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ₀ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M)
    (hπ : π₀ ≤ Rqc.wordProb (ownW q root par (par x)) ℓ₀
      {γ' | estBy root par d 1 (par x) (pathOf root par (par x) γ' {par x}) ℓ₀})
    (t L : ℕ) (hL : t + M ≤ L) :
    coefP q * (1 - (1 - 1 / ((n : ℝ) - 1)) ^ t) *
        (π₀ - Real.exp (-(δ ^ 2 * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M / 2))) ≤
      Rqc.wordProb (ownW q root par root) L
        {γ | estBy root par d 1 (par x) (pathOf root par root γ {x}) (t + M)} := by
  have hπ0 := ownW_nonneg q root par root
  have hπ1 := T.sum_ownW hn q root
  have hhit := T.hit_head_le hn q hH hx0 t
  have hext := wordProb_estBy_extend_head (d := d) hπ1 1 (par x) {x} hL
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hinv0 : 0 ≤ 1 / ((n : ℝ) - 1) := by positivity
  have hinv1 : 1 / ((n : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
  have hpow : 0 ≤ 1 - (1 - 1 / ((n : ℝ) - 1)) ^ t :=
    sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have hcoef : 0 ≤ coefP q * (1 - (1 - 1 / ((n : ℝ) - 1)) ^ t) := mul_nonneg (Coins.coefP_nonneg q) hpow
  by_cases hκ : 0 ≤ π₀ -
      Real.exp (-(δ ^ 2 * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M / 2))
  · have hκ' : ∀ D : Finset (Fin n), par x ∈ D → ∀ L', M ≤ L' →
        π₀ - Real.exp (-(δ ^ 2 * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤
          Rqc.wordProb (ownW q root par root) L'
            {γ | estBy root par d 1 (par x) (pathOf root par root γ D) L'} := by
      intro D hD L' hL'
      refine (T.wordProb_estBy_head hn q 1 hD hℓM hL' hδ0 hδ1 hℓ hπ).trans ?_
      exact wordProb_mono_compl hπ0 fun γ h => estBy_mono root par d _ hL' 1 (par x) h
    have hc := T.compl_hit_le hn q (r := root) (c := par x) 1 M hκ hκ' t {x} (t + M) le_rfl
    calc _ ≤ (π₀ - Real.exp
            (-(δ ^ 2 * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M / 2))) *
          Rqc.wordProb (ownW q root par root) t {γ | ∃ s ≤ t, par x ∈ pathOf root par root γ {x} s} := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hhit hκ
      _ ≤ _ := hc
      _ ≤ _ := hext
  · exact (mul_nonpos_of_nonneg_of_nonpos hcoef (le_of_lt (not_le.1 hκ))).trans (Rqc.wordProb_nonneg hπ0 _)

end IsDaryTree

/-- The site seeded from `x`: `x` itself if `1 ≤ ht x`, its parent if `x` is a leaf. -/
def headSite (par : Fin n → Fin n) (ht : Fin n → ℕ) (x : Fin n) : Fin n := if 1 ≤ ht x then x else par x

/-- **Head, unified.** If a seed of `x₀ = headSite par ht x` establishes `x₀` in its own chain within `ℓ₀` gates
with probability at least `3/5`, `exp (-(δ² ρ M / 2)) ≤ 1/100` and `(1 - 1/(n-1)) ^ t ≤ 1/100`, then from `{x}` the
full chain establishes `x₀` by step `t + M` with probability at least `23/50`. -/
theorem IsDaryTree.wordProb_estBy_head_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hH : 1 ≤ H) (x : Fin n) {ℓ₀ M t L : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hℓM : ℓ₀ ≤ M)
    (hℓ : (ℓ₀ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par (headSite par ht x)) : ℝ) / #(ownEdges root par root)) * M)
    (hπ : 3 / 5 ≤ Rqc.wordProb (ownW q root par (headSite par ht x)) ℓ₀
      {γ' | estBy root par d (ht (headSite par ht x)) (headSite par ht x)
        (pathOf root par (headSite par ht x) γ' {headSite par ht x}) ℓ₀})
    (hexp : Real.exp (-(δ ^ 2 * ((#(ownEdges root par (headSite par ht x)) : ℝ) / #(ownEdges root par root)) * M
      / 2)) ≤ 1 / 100)
    (htt : (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100) (hL : t + M ≤ L) :
    23 / 50 ≤ Rqc.wordProb (ownW q root par root) L
      {γ | estBy root par d (ht (headSite par ht x)) (headSite par ht x) (pathOf root par root γ {x}) (t + M)} := by
  have hπ0 := ownW_nonneg q root par root
  by_cases h1 : 1 ≤ ht x
  · have hs : headSite par ht x = x := ite_eq_left h1
    rw [hs] at hℓ hπ hexp ⊢
    have h := T.wordProb_estBy_head hn q (ht x) (mem_singleton_self x) hℓM (le_trans (Nat.le_add_left M t) hL)
      hδ0 hδ1 hℓ hπ
    have hmono : Rqc.wordProb (ownW q root par root) L
          {γ | estBy root par d (ht x) x (pathOf root par root γ {x}) M} ≤
        Rqc.wordProb (ownW q root par root) L
          {γ | estBy root par d (ht x) x (pathOf root par root γ {x}) (t + M)} :=
      wordProb_mono_compl hπ0 fun γ h => estBy_mono root par d _ (Nat.le_add_left M t) _ x h
    linarith
  · have hx0 : ht x = 0 := by omega
    have hs : headSite par ht x = par x := ite_eq_right h1
    have hxr : x ≠ root := by
      intro h
      rw [h, T.ht_root] at hx0
      omega
    have hp1 : ht (par x) = 1 := by rw [T.ht_par x hxr, hx0]
    rw [hs] at hℓ hπ hexp ⊢
    rw [hp1] at hπ ⊢
    have h := T.wordProb_estBy_head_leaf hn q hH hx0 hℓM hδ0 hδ1 hℓ hπ t L hL
    have hc := coefP_ge q hq
    have hpow : 99 / 100 ≤ 1 - (1 - 1 / ((n : ℝ) - 1)) ^ t := by linarith
    have hk : 59 / 100 ≤ 3 / 5 - Real.exp
        (-(δ ^ 2 * ((#(ownEdges root par (par x)) : ℝ) / #(ownEdges root par root)) * M / 2)) := by linarith
    refine le_trans ?_ h
    calc (23 / 50 : ℝ) ≤ 4 / 5 * (99 / 100) * (59 / 100) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul hc hpow (by norm_num) (Coins.coefP_nonneg q)) hk (by norm_num)
          (mul_nonneg (Coins.coefP_nonneg q) (by linarith))

end StrongDesign
