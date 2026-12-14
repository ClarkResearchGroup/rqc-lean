import Architectures.RandomEdges.TreeEnd
import Architectures.RandomEdges.TreeClimb

/-!
# Fill time of the full chain of the tree, with abstract time budgets

Setting of `Architectures/RandomEdges/TreeEnd.lean` and `Architectures/RandomEdges/TreeClimb.lean`:
`T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`, `1 ≤ H`. The chain is the full chain (own gates of the root,
law `ownW q root par root`, `E = #(ownEdges root par root)`), started from a single site `{x}`.

With the step counts `S = N ((H + 1) E) + M`, `τ₁ = t + M + H S`, `L = τ₁ + H R W + A` and
`η = 50 (1 - 9/100 σ) ^ N + exp (-2 (3/100)² d) + d exp (-(δ² ρ₀ M / 2))`:

## Main results (namespace `StrongDesign`)

* `IsDaryTree.fillChain_ge` (**fill**): the configuration at step `L` is `univ` with probability at least
  `23/50 - (H η + 2 P(persistEv) + n (19/20) ^ R + n absorbRho q n ^ A)`.
  Proof: the head (`IsDaryTree.wordProb_estBy_head_ge`) establishes `x₀ = headSite par ht x` by step `t + M`;
  off `persistEv` the climb (`IsDaryTree.climb_le`) establishes the root by step `τ₁`; the tail
  (`IsDaryTree.tail_le`) fills the tree by step `L`.
* `IsDaryTree.fillChain_ge_explicit`: the same with `IsDaryTree.persistEv_le` substituted.
* `IsDaryTree.fillChain_two_fifths`: if `H η ≤ 3/100`, the persistence bound is at most `1/200`,
  `n (19/20) ^ R ≤ 1/100` and `n absorbRho q n ^ A ≤ 1/100`, the configuration at step `L` is `univ` with
  probability at least `2/5`.
* `IsDaryTree.fillChain_annVoter_two_fifths`: the same for the matrix chain,
  `2/5 ≤ (annVoter q (treeW root par) ^ L) {x} univ`.
* Helpers: `IsDaryTree.one_le_ht_headSite_fillChain`, `IsDaryTree.wordProb_univ_eq_annVoter_fillChain` (the
  fill probability of the chain of the root is the matrix entry `(annVoter q (treeW root par) ^ L) {x} univ`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

namespace IsDaryTree

/-- The head site has height at least `1` (`1 ≤ H`). -/
theorem one_le_ht_headSite_fillChain (T : IsDaryTree d H root par ht) (hH : 1 ≤ H) (x : Fin n) :
    1 ≤ ht (headSite par ht x) := by
  unfold headSite
  split_ifs with h1
  · exact h1
  · have hxr : x ≠ root := by
      intro h
      rw [h, T.ht_root] at h1
      omega
    rw [T.ht_par x hxr]
    omega

/-- **Fill.** Chain of the root from `{x}`, `E = #(ownEdges root par root)`, `S = N ((H + 1) E) + M`,
`τ₁ = t + M + H S`, `L = τ₁ + H R W + A`: the configuration at step `L` is `univ` with probability at least
`23/50 - (H η + 2 P(persistEv) + n (19/20) ^ R + n absorbRho q n ^ A)`. -/
theorem fillChain_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H)
    {ℓ : ℕ → ℕ} {t M N R W A τ₁ L : ℕ} {δ ρ₀ : ℝ}
    (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hcoef : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        ρ₀ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 100)
    (htt : (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100)
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W)
    (hτ₁ : τ₁ = t + M + H * (N * ((H + 1) * #(ownEdges root par root)) + M))
    (hL : L = τ₁ + H * R * W + A) (x : Fin n) :
    23 / 50 - (H * (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) +
        2 * Rqc.wordProb (ownW q root par root) L (persistEv root par ht d root {x} L) +
        n * (19 / 20) ^ R + n * absorbRho q n ^ A) ≤
      Rqc.wordProb (ownW q root par root) L {γ | pathOf root par root γ {x} L = Finset.univ} := by
  subst hL
  have hπ0 := ownW_nonneg q root par root
  set E := #(ownEdges root par root) with hE
  set S := N * ((H + 1) * E) + M with hS
  set x₀ := headSite par ht x with hx₀def
  have hx₀ : 1 ≤ ht x₀ := T.one_le_ht_headSite_fillChain hH x
  have hx₀H : ht x₀ ≤ H := T.ht_le x₀
  obtain ⟨hπx, hℓMx, hℓx, -, hexpx⟩ := hseed x₀ hx₀
  -- the four bounds
  have hhead := T.wordProb_estBy_head_ge hn hq hH x (L := τ₁ + H * R * W + A) hδ0 hδ1 hℓMx hℓx hπx hexpx htt
    (by omega)
  have hclimbL : t + M + (H - ht x₀) * S ≤ τ₁ + H * R * W + A := by
    have : (H - ht x₀) * S ≤ H * S := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hclimb := T.climb_le hn hq (actBig_mono_compl hB (Nat.mul_le_mul_right _ (by omega))) hcoef hδ0 hδ1
    (fun c _ hc => (hseed c hc).1) (fun c _ hc => (hseed c hc).2.2.1) (fun c _ hc => (hseed c hc).2.2.2.1)
    hx₀ {x} (t + M) (τ₁ + H * R * W + A) hclimbL
  have htail := T.tail_le hn hq hB hW hδ0 hδ1
    (fun c _ hc => ⟨(hseed c hc).1, (hseed c hc).2.1, (hseed c hc).2.2.1,
      (hseed c hc).2.2.2.2.trans (by norm_num)⟩) {x} τ₁ R A
  -- the containment
  have hsub : {γ : Fin (τ₁ + H * R * W + A) → OwnGate root par root |
      estBy root par d (ht x₀) x₀ (pathOf root par root γ {x}) (t + M)} ⊆
      (persistEv root par ht d root {x} (τ₁ + H * R * W + A) ∪
        {γ | estBy root par d (ht x₀) x₀ (pathOf root par root γ {x}) (t + M) ∧
          γ ∉ persistEv root par ht d root {x} (τ₁ + H * R * W + A) ∧
          ¬ estBy root par d H root (pathOf root par root γ {x}) (t + M + (H - ht x₀) * S)}) ∪
      ({γ | estBy root par d H root (pathOf root par root γ {x}) τ₁ ∧
          pathOf root par root γ {x} (τ₁ + H * R * W + A) ≠ Finset.univ} ∪
        {γ | pathOf root par root γ {x} (τ₁ + H * R * W + A) = Finset.univ}) := by
    intro γ hγ
    by_cases hp : γ ∈ persistEv root par ht d root {x} (τ₁ + H * R * W + A)
    · exact Or.inl (Or.inl hp)
    by_cases hr : estBy root par d H root (pathOf root par root γ {x}) (t + M + (H - ht x₀) * S)
    · have hr' : estBy root par d H root (pathOf root par root γ {x}) τ₁ :=
        estBy_mono root par d _ (by
          have : (H - ht x₀) * S ≤ H * S := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          rw [hτ₁]; omega) H root hr
      by_cases hu : pathOf root par root γ {x} (τ₁ + H * R * W + A) = Finset.univ
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inl ⟨hr', hu⟩)
    · exact Or.inl (Or.inr ⟨hγ, hp, hr⟩)
  have hsum := (wordProb_mono_compl hπ0 hsub).trans ((Rqc.wordProb_union_le hπ0 _ _).trans
    (add_le_add (Rqc.wordProb_union_le hπ0 _ _) (Rqc.wordProb_union_le hπ0 _ _)))
  have hK : ((H - ht x₀ : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H (ht x₀)
  have hη0 : 0 ≤ 50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
      d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2)) := by
    have hσ := seedSigma_le_one q d hq
    have h1 : 0 ≤ (1 - 9 / 100 * seedSigma q d) ^ N := pow_nonneg (by linarith) N
    have h2 := Real.exp_nonneg (-(2 * (3 / 100) ^ 2 * (d : ℝ)))
    have h3 := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Real.exp_nonneg (-(δ ^ 2 * ρ₀ * M / 2)))
    linarith
  have hclimb' := hclimb.trans (mul_le_mul_of_nonneg_right hK hη0)
  linarith

/-- **Fill, explicit.** `fillChain_ge` with `persistEv_le` substituted. -/
theorem fillChain_ge_explicit (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H)
    {ℓ : ℕ → ℕ} {t M N R W A τ₁ L : ℕ} {δ ρ₀ : ℝ}
    (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hcoef : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        ρ₀ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 100)
    (htt : (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100)
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W)
    (hτ₁ : τ₁ = t + M + H * (N * ((H + 1) * #(ownEdges root par root)) + M))
    (hL : L = τ₁ + H * R * W + A) (x : Fin n) :
    23 / 50 - (H * (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) +
        2 * (#(starsOf par ht root) *
          (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par root) * 2 ^ (d / 2 + 1)))) +
        n * (19 / 20) ^ R + n * absorbRho q n ^ A) ≤
      Rqc.wordProb (ownW q root par root) L {γ | pathOf root par root γ {x} L = Finset.univ} := by
  have h1 := T.fillChain_ge hn hq hH hB hcoef hδ0 hδ1 hseed htt hW hτ₁ hL x
  have h2 := T.persistEv_le hn hq root L {x}
  linarith

/-- **Fill with probability `2/5`.** Under the hypotheses of `fillChain_ge`, if `H η ≤ 3/100`, the persistence
bound of `persistEv_le` is at most `1/200`, `n (19/20) ^ R ≤ 1/100` and `n absorbRho q n ^ A ≤ 1/100`, the
configuration at step `L` is `univ` with probability at least `2/5`. -/
theorem fillChain_two_fifths (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hH : 1 ≤ H)
    {ℓ : ℕ → ℕ} {t M N R W A τ₁ L : ℕ} {δ ρ₀ : ℝ}
    (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hcoef : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        ρ₀ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 100)
    (htt : (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100)
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W)
    (hτ₁ : τ₁ = t + M + H * (N * ((H + 1) * #(ownEdges root par root)) + M))
    (hL : L = τ₁ + H * R * W + A)
    (hη : H * (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) ≤ 3 / 100)
    (hP : #(starsOf par ht root) *
          (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par root) * 2 ^ (d / 2 + 1))) ≤ 1 / 200)
    (hR : n * (19 / 20 : ℝ) ^ R ≤ 1 / 100) (hA : n * absorbRho q n ^ A ≤ 1 / 100) (x : Fin n) :
    2 / 5 ≤ Rqc.wordProb (ownW q root par root) L {γ | pathOf root par root γ {x} L = Finset.univ} := by
  have h := T.fillChain_ge_explicit hn hq hH hB hcoef hδ0 hδ1 hseed htt hW hτ₁ hL x
  linarith

/-- The probability that the chain of the root fills the tree by step `L` from `{x}` is the matrix entry
`(annVoter q (treeW root par) ^ L) {x} univ`. -/
theorem wordProb_univ_eq_annVoter_fillChain (T : IsDaryTree d H root par ht) (q L : ℕ) (x : Fin n) :
    Rqc.wordProb (ownW q root par root) L {γ | pathOf root par root γ {x} L = Finset.univ} =
      (annVoter q (treeW root par) ^ L) {x} Finset.univ := by
  have h2 : ∑ D, (annVoter q (treeW root par) ^ L) {x} D * (if D = Finset.univ then (1 : ℝ) else 0) =
      (annVoter q (treeW root par) ^ L) {x} Finset.univ := by
    simp
  rw [← h2, ← wordEx_runG q (treeW root par) L {x} (fun D => if D = Finset.univ then (1 : ℝ) else 0),
    T.wordEx_runG_root q L {x} (fun D => if D = Finset.univ then (1 : ℝ) else 0)]
  unfold Rqc.wordProb
  congr 1
  funext γ
  have hp : pathOf root par root γ {x} L = localRun root par root γ {x} := pathOf_eq γ {x} le_rfl
  by_cases h : localRun root par root γ {x} = Finset.univ
  · rw [ite_eq_left h]
    exact Set.indicator_of_mem (f := fun _ => (1 : ℝ))
      (show γ ∈ {γ : Fin L → OwnGate root par root | pathOf root par root γ {x} L = Finset.univ} from hp.trans h)
  · rw [ite_eq_right h]
    exact Set.indicator_of_notMem (f := fun _ => (1 : ℝ))
      (show γ ∉ {γ : Fin L → OwnGate root par root | pathOf root par root γ {x} L = Finset.univ} from
        fun hm => h (hp.symm.trans hm))

/-- **Fill with probability `2/5`, matrix chain.** Under the hypotheses of `fillChain_two_fifths`,
`2/5 ≤ (annVoter q (treeW root par) ^ L) {x} univ`. -/
theorem fillChain_annVoter_two_fifths (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hH : 1 ≤ H) {ℓ : ℕ → ℕ} {t M N R W A τ₁ L : ℕ} {δ ρ₀ : ℝ}
    (hB : ActBig n d ((H + 2) * #(ownEdges root par root)))
    (hcoef : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c, 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M ∧
        ρ₀ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root) ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M / 2)) ≤ 1 / 100)
    (htt : (1 - 1 / ((n : ℝ) - 1)) ^ t ≤ 1 / 100)
    (hW : (H + 2) * #(ownEdges root par root) + M ≤ W)
    (hτ₁ : τ₁ = t + M + H * (N * ((H + 1) * #(ownEdges root par root)) + M))
    (hL : L = τ₁ + H * R * W + A)
    (hη : H * (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) ≤ 3 / 100)
    (hP : #(starsOf par ht root) *
          (1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par root) * 2 ^ (d / 2 + 1))) ≤ 1 / 200)
    (hR : n * (19 / 20 : ℝ) ^ R ≤ 1 / 100) (hA : n * absorbRho q n ^ A ≤ 1 / 100) (x : Fin n) :
    2 / 5 ≤ (annVoter q (treeW root par) ^ L) {x} Finset.univ := by
  rw [← T.wordProb_univ_eq_annVoter_fillChain q L x]
  exact T.fillChain_two_fifths hn hq hH hB hcoef hδ0 hδ1 hseed htt hW hτ₁ hL hη hP hR hA x

end IsDaryTree

end StrongDesign
