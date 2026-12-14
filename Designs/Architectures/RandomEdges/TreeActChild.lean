import Architectures.RandomEdges.TreeActStep

/-!
# Activity of a site: many children are active at a fixed step

Setting of `Architectures/RandomEdges/TreeActStep.lean`. Second step of the activity lemma
(`Notes/13_12_tree_upper_bound_proof.tex`, Lemma 7 and Section 10): by the interleaving theorem
`IsDaryTree.wordEx_ownW_ilv`, an own-gate word of `z` is a class pattern together with independent class words;
inside the chain of `z`, a child `c` runs on its class word at its own clock (`IsDaryTree.localRun_child_subset_ilv`).

## Main definitions (namespace `StrongDesign`)

* `patW root par z`: the law of the class pattern at `z` (`classRho`).
* `childCls hG k`: the class at `z` of a child `k ∈ G₀` (for `G₀ ⊆ daryChildren z`); `actWords hG D₀ pat t k`: the
  class words of `k` on which `k` is active after `prefCount pat k t` of its own gates, from `D₀ ∩ darySub k`.

## Main results

* `IsDaryTree.sum_patW`, `prefCount_eq_letterCount`.
* `IsDaryTree.wordProb_prefCount_lt_le` (the clock of a child, Chernoff): the probability that fewer than `N`
  of the first `t` pattern letters have the class of the child `c` is at most
  `exp (-(δ² (E_c / E_z) t / 2))` when `N ≤ (1 - δ) (E_c / E_z) t`.
* `IsDaryTree.wordProb_low_le` (Hoeffding over the children): let every `c ∈ G₀` be inactive at its own clock `m'`
  with probability at most `θ` whenever `N c ≤ m'`, and let the clock of `c` at step `t` be below `N c` with
  probability at most `ε`. If `K ≤ (1 - θ - δ) #G₀`, the probability that fewer than `K` children of `z` are active
  after `t` own gates of `z` is at most `#G₀ ε + exp (-(2 δ² #G₀))`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## The class pattern -/

/-- The law of the class pattern at `z`. -/
def patW (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (o : OwnClass root par z) : ℝ :=
  classRho root par z o.1

theorem patW_nonneg (z : Fin n) (o : OwnClass root par z) : 0 ≤ patW root par z o :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem IsDaryTree.sum_patW (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (z : Fin n) :
    ∑ o, patW root par z o = 1 := by
  have h := T.sum_ownW hn 0 z
  rw [← (T.classToOwn_bijective z).sum_comp] at h
  simp only [ownW_classToOwn] at h
  rw [Fintype.sum_sigma] at h
  simp only [← mul_sum, T.sum_classW, mul_one] at h
  exact h

theorem classW_nonneg (q : ℕ) (z : Fin n) (o : Option (Fin n)) (g : ClassGate root par z o) :
    0 ≤ classW q root par z o g :=
  div_nonneg (coinW_nonneg q _) (Nat.cast_nonneg _)

theorem prefCount_eq_letterCount {ι : Type*} [Fintype ι] [DecidableEq ι] {L t : ℕ} (c : Fin L → ι) (i : ι)
    (ht : t ≤ L) : prefCount c i t = Rqc.letterCount {i} (wordTake c t ht) := by
  unfold prefCount Rqc.letterCount
  symm
  refine card_bij (fun v _ => Fin.castLE ht v) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, mem_singleton, wordTake] at hv ⊢
    exact ⟨v.2, hv⟩
  · intro v _ v' _ h
    exact Fin.castLE_injective ht h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨⟨u, hu.1⟩, ?_, Fin.ext rfl⟩
    have hcast : Fin.castLE ht ⟨u, hu.1⟩ = u := Fin.ext rfl
    simp only [mem_filter, mem_univ, true_and, mem_singleton, wordTake, hcast]
    exact hu.2

/-- **The clock of a child (Chernoff).** If `N ≤ (1 - δ) (E_c / E_z) t`, the probability that fewer than `N` of
the first `t` letters of the class pattern at `z` have the class of the child `c` is at most
`exp (-(δ² (E_c / E_z) t / 2))`. -/
theorem IsDaryTree.wordProb_prefCount_lt_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {z c : Fin n}
    (hc : c ∈ daryChildren root par z) {L t : ℕ} (htL : t ≤ L) {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * t) :
    Rqc.wordProb (patW root par z) L {pat | prefCount pat ⟨some c, hc⟩ t < N} ≤
      Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * t / 2)) := by
  classical
  have hπ0 := patW_nonneg (root := root) (par := par) z
  have hπ1 := T.sum_patW hn z
  have hA : ∑ x ∈ ({⟨some c, hc⟩} : Finset (OwnClass root par z)), patW root par z x =
      (#(ownEdges root par c) : ℝ) / #(ownEdges root par z) := by
    rw [sum_singleton]
    rfl
  have hset : {pat : Fin L → OwnClass root par z | prefCount pat ⟨some c, hc⟩ t < N} =
      {pat | Rqc.letterCount {(⟨some c, hc⟩ : OwnClass root par z)} (wordTake pat t htL) < N} := by
    ext pat
    simp only [Set.mem_ofPred_eq, prefCount_eq_letterCount pat _ htL]
  rw [hset]
  have h := wordProb_wordTake hπ1 htL
    (fun ω => Rqc.letterCount {(⟨some c, hc⟩ : OwnClass root par z)} ω < N)
  beta_reduce at h
  rw [h]
  refine (wordProb_mono_set hπ0 ?_).trans
    ((Rqc.wordProb_letterCount_le hπ0 hπ1 {⟨some c, hc⟩} t hδ0 hδ1).trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hA]
    have : (Rqc.letterCount {(⟨some c, hc⟩ : OwnClass root par z)} ω : ℝ) < N := by exact_mod_cast hω
    linarith
  · rw [hA]

/-! ## Hoeffding over the children -/

/-- The class at `z` of a child `k ∈ G₀`. -/
def childCls {z : Fin n} {G₀ : Finset (Fin n)} (hG : G₀ ⊆ daryChildren root par z) (k : {c // c ∈ G₀}) :
    OwnClass root par z :=
  ⟨some k.1, hG k.2⟩

theorem childCls_injective {z : Fin n} {G₀ : Finset (Fin n)} (hG : G₀ ⊆ daryChildren root par z) :
    Function.Injective (childCls (root := root) (par := par) hG) := by
  intro k k' h
  have h' : some k.1 = some k'.1 := congrArg Subtype.val h
  exact Subtype.ext (Option.some_injective _ h')

/-- The class words of the child `k` on which `k` is active after `prefCount pat k t` own gates of `k`, started
from `D₀ ∩ darySub k`. -/
def actWords (root : Fin n) (par : Fin n → Fin n) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L : ℕ} (pat : Fin L → OwnClass root par z) (t : ℕ)
    (k : {c // c ∈ G₀}) : Finset (Fin L → ClassGate root par z (childCls hG k).1) :=
  univ.filter fun x => k.1 ∈ localRun root par k.1
    (wordTake x (prefCount pat (childCls hG k) t) (prefCount_le pat _ t)) (D₀ ∩ darySub par k.1)

theorem IsDaryTree.sum_classWords (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} (L : ℕ)
    (i : OwnClass root par z) : ∑ x : Fin L → ClassGate root par z i.1, ∏ u, classW q root par z i.1 (x u) = 1 :=
  Rqc.sum_wordW (T.sum_classW q i) L

/-- If `k` is inactive at its clock with probability at most `θ`, the words of `actWords` have weight at least
`1 - θ`. -/
theorem IsDaryTree.le_sum_actWords (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L : ℕ} (pat : Fin L → OwnClass root par z) (t : ℕ)
    (k : {c // c ∈ G₀}) {θ : ℝ}
    (h : Rqc.wordProb (classW q root par z (childCls hG k).1) L
      {x | k.1 ∉ localRun root par k.1 (wordTake x (prefCount pat (childCls hG k) t) (prefCount_le pat _ t))
        (D₀ ∩ darySub par k.1)} ≤ θ) :
    1 - θ ≤ ∑ x ∈ actWords root par hG D₀ pat t k, ∏ u, classW q root par z (childCls hG k).1 (x u) := by
  classical
  have h2 : ∑ x ∈ actWords root par hG D₀ pat t k, ∏ u, classW q root par z (childCls hG k).1 (x u) +
      Rqc.wordProb (classW q root par z (childCls hG k).1) L
        {x | k.1 ∉ localRun root par k.1 (wordTake x (prefCount pat (childCls hG k) t) (prefCount_le pat _ t))
          (D₀ ∩ darySub par k.1)} = 1 := by
    rw [← T.sum_classWords q L (childCls hG k)]
    unfold Rqc.wordProb Rqc.wordEx Rqc.wordW actWords
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : k.1 ∈ localRun root par k.1 (wordTake x (prefCount pat (childCls hG k) t)
        (prefCount_le pat _ t)) (D₀ ∩ darySub par k.1)
    · simp [h]
    · simp [h]
  linarith

/-- The children `k ∈ G₀` whose class word is in `actWords` are active in the chain of `z` after `t` gates. -/
theorem IsDaryTree.card_actWords_le (T : IsDaryTree d H root par ht) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L t : ℕ} (htL : t ≤ L)
    (pat : Fin L → OwnClass root par z) (γ : ∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1) :
    #{k : {c // c ∈ G₀} | γ (childCls hG k) ∈ actWords root par hG D₀ pat t k} ≤
      starAct root par z
        (localRun root par z (wordTake (fun u => classToOwn root par z (Rqc.ilv pat γ u)) t htL) D₀) := by
  classical
  unfold starAct
  refine card_le_card_of_injOn (fun k => k.1) ?_ ?_
  · intro k hk
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hk ⊢
    unfold actWords at hk
    simp only [mem_filter, mem_univ, true_and] at hk
    refine ⟨hG k.2, ?_⟩
    exact T.localRun_child_subset_ilv (hG k.2) pat γ htL inter_subset_right inter_subset_left hk
  · intro k _ k' _ h
    exact Subtype.ext h

/-- The indicator that at most `(1 - θ - δ) #G₀` class words of the children in `G₀` are in `actWords`. -/
def lowF (root : Fin n) (par : Fin n → Fin n) {z : Fin n} {G₀ : Finset (Fin n)} (hG : G₀ ⊆ daryChildren root par z)
    (D₀ : Finset (Fin n)) {L : ℕ} (pat : Fin L → OwnClass root par z) (t : ℕ) (θ δ : ℝ)
    (η : ∀ k : {c // c ∈ G₀}, Fin L → ClassGate root par z (childCls hG k).1) : ℝ :=
  if ((#{k | η k ∈ actWords root par hG D₀ pat t k} : ℕ) : ℝ) ≤
    (1 - θ - δ) * Fintype.card {c // c ∈ G₀} then 1 else 0

/-- **Hoeffding for a good pattern.** -/
theorem IsDaryTree.sum_lowF_le (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L : ℕ} (pat : Fin L → OwnClass root par z) (t : ℕ)
    {θ δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ)
    (hρ : ∀ k : {c // c ∈ G₀},
      1 - θ ≤ ∑ x ∈ actWords root par hG D₀ pat t k, ∏ u, classW q root par z (childCls hG k).1 (x u)) :
    ∑ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
        (∏ i, ∏ u, classW q root par z i.1 (γ i u)) * lowF root par hG D₀ pat t θ δ (fun k => γ (childCls hG k)) ≤
      Real.exp (-(2 * δ ^ 2 * #G₀)) := by
  rw [Rqc.sum_prod_comp_injective (β := fun i : OwnClass root par z => Fin L → ClassGate root par z i.1)
    (fun i x => ∏ u, classW q root par z i.1 (x u)) (T.sum_classWords q L) (childCls_injective hG)
    (lowF root par hG D₀ pat t θ δ), ← Fintype.card_coe G₀]
  exact Rqc.prod_hoeffding_lower (Ω := fun k : {c // c ∈ G₀} => Fin L → ClassGate root par z (childCls hG k).1)
    (ρ := 1 - θ) (δ := δ) (fun k x => ∏ u, classW q root par z (childCls hG k).1 (x u))
    (fun k x => prod_nonneg fun u _ => classW_nonneg q z _ (x u)) (fun k => T.sum_classWords q L _)
    (actWords root par hG D₀ pat t) (by linarith) (by linarith) hρ hδ

/-- On the event of fewer than `K ≤ (1 - θ - δ) #G₀` active children, `lowF = 1`. -/
theorem IsDaryTree.ind_le_lowF (T : IsDaryTree d H root par ht) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L t : ℕ} (htL : t ≤ L) {K : ℕ} {θ δ : ℝ}
    (hK : (K : ℝ) ≤ (1 - θ - δ) * #G₀) (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1) :
    ({γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} :
        Set (Fin L → OwnGate root par z)).indicator (fun _ => (1 : ℝ))
        (fun u => classToOwn root par z (Rqc.ilv pat γ u)) ≤
      lowF root par hG D₀ pat t θ δ (fun k => γ (childCls hG k)) := by
  classical
  have hF0 : 0 ≤ lowF root par hG D₀ pat t θ δ (fun k => γ (childCls hG k)) := by
    unfold lowF
    split_ifs <;> norm_num
  by_cases hγ : starAct root par z
      (localRun root par z (wordTake (fun u => classToOwn root par z (Rqc.ilv pat γ u)) t htL) D₀) < K
  · rw [Set.indicator_of_mem (show (fun u => classToOwn root par z (Rqc.ilv pat γ u)) ∈
      ({γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} :
        Set (Fin L → OwnGate root par z)) from hγ)]
    have hc := T.card_actWords_le hG D₀ htL pat γ
    have h1 : #{k : {c // c ∈ G₀} | γ (childCls hG k) ∈ actWords root par hG D₀ pat t k} ≤ K := by omega
    have h2 : ((#{k : {c // c ∈ G₀} | γ (childCls hG k) ∈ actWords root par hG D₀ pat t k} : ℕ) : ℝ) ≤
        (1 - θ - δ) * Fintype.card {c // c ∈ G₀} := by
      rw [Fintype.card_coe]
      have : ((#{k : {c // c ∈ G₀} | γ (childCls hG k) ∈ actWords root par hG D₀ pat t k} : ℕ) : ℝ) ≤ K := by
        exact_mod_cast h1
      linarith
    simp only [lowF]
    split_ifs
    exact le_rfl
  · rw [Set.indicator_of_notMem (show (fun u => classToOwn root par z (Rqc.ilv pat γ u)) ∉
      ({γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} :
        Set (Fin L → OwnGate root par z)) from hγ)]
    exact hF0

/-- The bound for one pattern: `1` if the pattern is bad, the Hoeffding bound if it is good. -/
theorem IsDaryTree.sum_pattern_le (T : IsDaryTree d H root par ht) (q : ℕ) {z : Fin n} {G₀ : Finset (Fin n)}
    (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L t : ℕ} (htL : t ≤ L)
    (N : Fin n → ℕ) {K : ℕ} {θ δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ)
    (hK : (K : ℝ) ≤ (1 - θ - δ) * #G₀)
    (hIH : ∀ (k : {c // c ∈ G₀}) (m' : ℕ) (hm' : m' ≤ L), N k.1 ≤ m' →
      Rqc.wordProb (classW q root par z (childCls hG k).1) L
        {x | k.1 ∉ localRun root par k.1 (wordTake x m' hm') (D₀ ∩ darySub par k.1)} ≤ θ)
    (pat : Fin L → OwnClass root par z) :
    ∑ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
        (∏ i, ∏ u, classW q root par z i.1 (γ i u)) *
          ({γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} :
            Set (Fin L → OwnGate root par z)).indicator (fun _ => (1 : ℝ))
            (fun u => classToOwn root par z (Rqc.ilv pat γ u)) ≤
      ({pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c} :
          Set (Fin L → OwnClass root par z)).indicator (fun _ => (1 : ℝ)) pat +
        Real.exp (-(2 * δ ^ 2 * #G₀)) := by
  classical
  have hEx0 : 0 ≤ Real.exp (-(2 * δ ^ 2 * #G₀)) := (Real.exp_pos _).le
  have hw0 : ∀ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
      0 ≤ ∏ i, ∏ u, classW q root par z i.1 (γ i u) :=
    fun γ => prod_nonneg fun i _ => prod_nonneg fun u _ => classW_nonneg q z _ _
  by_cases hpat : ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c
  · rw [Set.indicator_of_mem (show pat ∈ ({pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z,
      prefCount pat ⟨some c, hc⟩ t < N c} : Set (Fin L → OwnClass root par z)) from hpat)]
    calc _ ≤ ∑ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
          (∏ i, ∏ u, classW q root par z i.1 (γ i u)) * 1 :=
        sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
          (Set.indicator_le_self' (fun _ _ => zero_le_one) _) (hw0 γ)
      _ = 1 := by
        simp only [mul_one]
        exact Rqc.sum_pi_prod_eq_one (β := fun i : OwnClass root par z => Fin L → ClassGate root par z i.1)
          (fun i x => ∏ u, classW q root par z i.1 (x u)) (T.sum_classWords q L)
      _ ≤ 1 + Real.exp (-(2 * δ ^ 2 * #G₀)) := le_add_of_nonneg_right hEx0
  · rw [Set.indicator_of_notMem (show pat ∉ ({pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z,
      prefCount pat ⟨some c, hc⟩ t < N c} : Set (Fin L → OwnClass root par z)) from hpat), zero_add]
    have hρ : ∀ k : {c // c ∈ G₀},
        1 - θ ≤ ∑ x ∈ actWords root par hG D₀ pat t k, ∏ u, classW q root par z (childCls hG k).1 (x u) := by
      intro k
      have hN : N k.1 ≤ prefCount pat (childCls hG k) t := by
        by_contra hlt
        exact hpat ⟨k.1, k.2, hG k.2, not_le.1 hlt⟩
      exact T.le_sum_actWords q hG D₀ pat t k (hIH k _ (prefCount_le pat _ t) hN)
    calc _ ≤ ∑ γ : (∀ i : OwnClass root par z, Fin L → ClassGate root par z i.1),
          (∏ i, ∏ u, classW q root par z i.1 (γ i u)) * lowF root par hG D₀ pat t θ δ (fun k => γ (childCls hG k)) :=
        sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (T.ind_le_lowF hG D₀ htL hK pat γ) (hw0 γ)
      _ ≤ _ := T.sum_lowF_le q hG D₀ pat t hθ0 hθ1 hδ hρ

theorem sum_mul_mul_left {β : Type*} [Fintype β] (a : ℝ) (f g : β → ℝ) :
    ∑ x, a * f x * g x = a * ∑ x, f x * g x := by
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- **Many active children at a fixed step.** Let `G₀ ⊆ daryChildren z`. Suppose that each `k ∈ G₀` is inactive
after `m'` of its own gates, from `D₀ ∩ darySub k`, with probability at most `θ` whenever `N k ≤ m'`, and that the
clock of each `c ∈ G₀` after `t` gates of `z` is below `N c` with probability at most `ε`. If
`K ≤ (1 - θ - δ) #G₀`, the probability that fewer than `K` children of `z` are active after `t` own gates of `z` is
at most `#G₀ ε + exp (-(2 δ² #G₀))`. -/
theorem IsDaryTree.wordProb_low_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {z : Fin n}
    {G₀ : Finset (Fin n)} (hG : G₀ ⊆ daryChildren root par z) (D₀ : Finset (Fin n)) {L t : ℕ} (htL : t ≤ L)
    (N : Fin n → ℕ) {K : ℕ} {θ δ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ)
    (hK : (K : ℝ) ≤ (1 - θ - δ) * #G₀)
    (hIH : ∀ (k : {c // c ∈ G₀}) (m' : ℕ) (hm' : m' ≤ L), N k.1 ≤ m' →
      Rqc.wordProb (classW q root par z (childCls hG k).1) L
        {x | k.1 ∉ localRun root par k.1 (wordTake x m' hm') (D₀ ∩ darySub par k.1)} ≤ θ)
    (hpat : ∀ c (hc : c ∈ daryChildren root par z), c ∈ G₀ →
      Rqc.wordProb (patW root par z) L {pat | prefCount pat ⟨some c, hc⟩ t < N c} ≤ ε) :
    Rqc.wordProb (ownW q root par z) L
        {γ | starAct root par z (localRun root par z (wordTake γ t htL) D₀) < K} ≤
      #G₀ * ε + Real.exp (-(2 * δ ^ 2 * #G₀)) := by
  classical
  have hA1 : ∑ pat : Fin L → OwnClass root par z, ∏ u, classRho root par z (pat u).1 = 1 :=
    Rqc.sum_wordW (T.sum_patW hn z) L
  have hPB : Rqc.wordProb (patW root par z) L
      {pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c} ≤ #G₀ * ε := by
    refine wordProb_exists_le (patW_nonneg z) G₀
      (fun c pat => ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c) ?_
    intro c hcG
    have hset : {pat : Fin L → OwnClass root par z |
        ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c} =
        {pat | prefCount pat ⟨some c, hG hcG⟩ t < N c} := by
      ext pat
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hG hcG, h⟩⟩
    rw [hset]
    exact hpat c (hG hcG) hcG
  unfold Rqc.wordProb
  rw [T.wordEx_ownW_ilv q z L]
  calc _ ≤ ∑ pat : Fin L → OwnClass root par z, (∏ u, classRho root par z (pat u).1) *
        (({pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c} :
          Set (Fin L → OwnClass root par z)).indicator (fun _ => (1 : ℝ)) pat +
          Real.exp (-(2 * δ ^ 2 * #G₀))) := by
        refine sum_le_sum fun pat _ => ?_
        have h0 : 0 ≤ ∏ u, classRho root par z (pat u).1 := prod_nonneg fun u _ => patW_nonneg z (pat u)
        rw [sum_mul_mul_left]
        exact mul_le_mul_of_nonneg_left (T.sum_pattern_le q hG D₀ htL N hθ0 hθ1 hδ hK hIH pat) h0
    _ = Rqc.wordProb (patW root par z) L
          {pat | ∃ c ∈ G₀, ∃ hc : c ∈ daryChildren root par z, prefCount pat ⟨some c, hc⟩ t < N c} +
        Real.exp (-(2 * δ ^ 2 * #G₀)) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hA1, one_mul]
        rfl
    _ ≤ #G₀ * ε + Real.exp (-(2 * δ ^ 2 * #G₀)) := add_le_add hPB le_rfl

end StrongDesign
