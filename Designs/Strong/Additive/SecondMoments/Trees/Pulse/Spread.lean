import Designs.Strong.Additive.SecondMoments.Trees.Pulse.SpreadSkip
import Designs.Strong.Additive.SecondMoments.Trees.Chain.Embed
import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Main

/-!
# Spreading: from a weakly good descendant to an established site

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Chain/Embed.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`, the chain of a site `r` (own-gate words of `r`, `E_r = #(ownEdges root par r)`), a site `z ∈ darySub par r` of
height `k = j₀ + m ≥ 2` and a descendant `w₀` of height `j₀ ≥ 1` with `par^[m] w₀ = z`; windows of `Ω = (j₀ + 2) E_r`
gates.

The proof works in the interleaved model for the family `T.embChildren hz` of the children of `z`: a class pattern
`pat` of length `L` and independent class words of length `L + ℓ` (so that an attempt block of `ℓ` letters always
fits). The attempt of a class starts at the first step `≤ K` at which its site is active (`attemptTime`); it is the
skip block of `ℓ` letters of its class word (`attemptBlock`).

## Main definitions (namespace `StrongDesign`)

* `spreadSite F o`, `spreadPath r F pat γ D₀` (the chain of `r` along the real-time word of the long class words),
  `attemptTime`, `attemptBlock`, `attemptOk` (the attempt establishes the site along its own chain),
  `attemptSet` (the successful own-gate words), `spreadSeedEv` (the event of `IsDaryTree.seed_count_le`, on words
  of any length).

## Main results

* `IsDaryTree.wordEx_spread`: the own-gate law of `r` in the interleaved model with long class words.
* `IsDaryTree.estBy_attempt` (pathwise): an active class with a successful attempt and a fast clock is established
  along the chain of `r`.
* `IsDaryTree.estBy_spread_of_count` (pathwise): fewer than `d / 50` never-active children, more than `57/100 d`
  successful attempts and fast clocks give `estBy k z`.
* `IsDaryTree.attempt_few_le` (Hoeffding over the independent attempts), `IsDaryTree.wordProb_seed_spread`.
* `IsDaryTree.spread_le_sum`, `IsDaryTree.spread_le` (**spread lemma**): over own-gate words of `r` of length
  `L = N Ω + M`, from any start `D₀`,
  `P(w₀ weakly good at every window start i Ω, i < N, and ¬ estBy k z by step L) ≤
    50 (1 - 9/100 σ^m)^N + exp(-(2 (3/100)² d)) + ∑_c exp(-(δ² ρ_c M / 2))`, `ρ_c = #(ownEdges c) / E_r`,
  if every child `c` of `z` is established by a seed within `ℓ` own gates with probability at least `3/5` and
  `ℓ ≤ (1 - δ) ρ_c M`; `spread_le` has the last term `d exp(-(δ² ρ M / 2))` for `ρ ≤ ρ_c`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Elementary facts -/

/-- The path of a chain at step `s` depends only on the letters before `s`. -/
theorem pathOf_congr_spread {z : Fin n} {L : ℕ} {ω ω' : Fin L → OwnGate root par z} (D₀ : Finset (Fin n))
    {T s : ℕ} (h : ∀ t : Fin L, (t : ℕ) < T → ω t = ω' t) (hs : s ≤ T) :
    pathOf root par z ω D₀ s = pathOf root par z ω' D₀ s := by
  rw [pathOf_eq_take_emb, pathOf_eq_take_emb]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.length_take, List.length_ofFn] at h1
    simp only [List.getElem_take, List.getElem_ofFn]
    rw [h ⟨k, by omega⟩ (by simp; omega)]

theorem classCount_add_le_spread {ι : Type*} [DecidableEq ι] {L : ℕ} (c : Fin L → ι) (ℓ : ℕ) (i : ι) :
    Rqc.classCount c i + ℓ ≤ L + ℓ := by
  have : Rqc.classCount c i ≤ L := (card_filter_le _ _).trans (by simp)
  omega

/-- Two nonnegative weights, a pointwise bound by three terms. -/
theorem sum_sum_le_three_spread {α β : Type*} [Fintype α] [Fintype β] (W : α → ℝ) (V : β → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hV : ∀ b, 0 ≤ V b) (f g₁ g₂ : α → β → ℝ) (g₃ : α → ℝ)
    (h : ∀ a b, f a b ≤ g₁ a b + g₂ a b + g₃ a) :
    ∑ a, W a * ∑ b, V b * f a b ≤
      (∑ a, W a * ∑ b, V b * g₁ a b) + (∑ a, W a * ∑ b, V b * g₂ a b) + (∑ a, W a * g₃ a) * ∑ b, V b := by
  have hrow : ∀ a, W a * ∑ b, V b * f a b ≤
      W a * ∑ b, V b * g₁ a b + W a * ∑ b, V b * g₂ a b + W a * g₃ a * ∑ b, V b := by
    intro a
    have h1 : ∑ b, V b * f a b ≤ ∑ b, V b * g₁ a b + ∑ b, V b * g₂ a b + g₃ a * ∑ b, V b := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      have := mul_le_mul_of_nonneg_left (h a b) (hV b)
      linarith
    calc W a * ∑ b, V b * f a b ≤ W a * (∑ b, V b * g₁ a b + ∑ b, V b * g₂ a b + g₃ a * ∑ b, V b) :=
          mul_le_mul_of_nonneg_left h1 (hW a)
      _ = _ := by ring
  calc _ ≤ ∑ a, (W a * ∑ b, V b * g₁ a b + W a * ∑ b, V b * g₂ a b + W a * g₃ a * ∑ b, V b) :=
        sum_le_sum fun a _ => hrow a
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← sum_mul]

/-! ## The interleaved model with long class words -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The site of a class: `F.x i` for `some i`, `r` for `none`. -/
def spreadSite {r : Fin n} (F : SubFamily par r I) (o : SubClass root par r F) : Fin n :=
  o.1.elim r F.x

/-- The chain of `r` from `D₀` along the real-time word of the pattern `pat` and the long class words `γ`. -/
def spreadPath (r : Fin n) (F : SubFamily par r I) {L ℓ : ℕ} (pat : Fin L → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1) (D₀ : Finset (Fin n)) :
    ℕ → Finset (Fin n) :=
  pathOf root par r (embWord root par r F pat (spreadTrunc L (Nat.le_add_right L ℓ) γ)) D₀

/-- The attempt time of a class: the first step `s ≤ K` at which its site is in the configuration (`K` if none). -/
def attemptTime (r : Fin n) (F : SubFamily par r I) {L ℓ : ℕ} (pat : Fin L → SubClass root par r F)
    (D₀ : Finset (Fin n)) (K : ℕ) (o : SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1) : ℕ :=
  spreadHit (spreadSite F o) (spreadPath r F pat γ D₀) K

/-- The attempt of a class: the `ℓ` letters of its class word following those read before its attempt time. -/
def attemptBlock (r : Fin n) (F : SubFamily par r I) {L ℓ : ℕ} (pat : Fin L → SubClass root par r F)
    (D₀ : Finset (Fin n)) (K : ℕ) (γ : ∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1)
    (o : SubClass root par r F) : Fin ℓ → SubGate root par r F o.1 :=
  Rqc.skipBlock (β := fun o : SubClass root par r F => SubGate root par r F o.1) (N := fun _ => L + ℓ)
    (ℓ := fun _ => ℓ) pat (fun o => classCount_add_le_spread pat ℓ o) o
    (attemptTime r F pat D₀ K o γ) (γ o)

/-- The attempt of `F.x i` establishes it (height `j`) along its own chain from `{F.x i}`. -/
def attemptOk (root : Fin n) (par : Fin n → Fin n) (d j : ℕ) (r : Fin n) (F : SubFamily par r I) {L ℓ : ℕ}
    (pat : Fin L → SubClass root par r F) (D₀ : Finset (Fin n)) (K : ℕ)
    (γ : ∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1) (i : I) : Prop :=
  estBy root par d j (F.x i)
    (pathOf root par (F.x i) (IsDaryTree.embCast F i (attemptBlock r F pat D₀ K γ (subSome F i)))
    {F.x i}) ℓ

open Classical in
/-- The own-gate words of `c` of length `ℓ` along which `c` is established (height `j`) from `{c}`. -/
def attemptSet (root : Fin n) (par : Fin n → Fin n) (d j : ℕ) (c : Fin n) (ℓ : ℕ) :
    Finset (Fin ℓ → OwnGate root par c) :=
  univ.filter fun γ' => estBy root par d j c (pathOf root par c γ' {c}) ℓ

open Classical in
/-- The event of `IsDaryTree.seed_count_le`, on words of any length. -/
def spreadSeedEv (root : Fin n) (par : Fin n → Fin n) (d : ℕ) (r z : Fin n) (Good : Finset (Fin n) → Prop)
    (Ω N : ℕ) (D₀ : Finset (Fin n)) {L : ℕ} : Set (Fin L → OwnGate root par r) :=
  {γ | (∀ i < N, Good (pathOf root par r γ D₀ (i * Ω))) ∧
    d ≤ 50 * #((daryChildren root par z).filter fun c =>
      ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s)}

theorem mem_attemptSet {j ℓ : ℕ} {c : Fin n} (y : Fin ℓ → OwnGate root par c) :
    y ∈ attemptSet root par d j c ℓ ↔ estBy root par d j c (pathOf root par c y {c}) ℓ := by
  classical
  unfold attemptSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem sum_attemptSet_eq (q : ℕ) (c : Fin n) (j ℓ : ℕ) :
    ∑ y ∈ attemptSet root par d j c ℓ, Rqc.wordW (ownW q root par c) y =
      Rqc.wordProb (ownW q root par c) ℓ {γ' | estBy root par d j c (pathOf root par c γ' {c}) ℓ} := by
  classical
  unfold attemptSet Rqc.wordProb Rqc.wordEx
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : estBy root par d j c (pathOf root par c y {c}) ℓ <;> simp [hy]

/-- **Stopping property** of the attempt time: it is a stopping rule of the real-time word. -/
theorem attemptTime_congr {r : Fin n} (F : SubFamily par r I) {L ℓ : ℕ} (pat : Fin L → SubClass root par r F)
    (D₀ : Finset (Fin n)) (K : ℕ) (o : SubClass root par r F)
    (γ γ' : ∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1)
    (h : ∀ t : Fin L, (t : ℕ) < attemptTime r F pat D₀ K o γ →
      Rqc.rtWord (N := fun _ => L + ℓ) pat
          (fun j => (Nat.le_add_right _ _).trans (classCount_add_le_spread pat ℓ j)) γ t =
        Rqc.rtWord (N := fun _ => L + ℓ) pat
          (fun j => (Nat.le_add_right _ _).trans (classCount_add_le_spread pat ℓ j)) γ' t) :
    attemptTime r F pat D₀ K o γ' = attemptTime r F pat D₀ K o γ := by
  refine spreadHit_congr fun s hs => ?_
  exact pathOf_congr_spread D₀ (fun t ht => congrArg (subToOwn root par r F) (h t ht).symm) hs

namespace IsDaryTree

/-- **Interleaving with long class words.** An own-gate word of `r` of length `L` is the real-time word of an
i.i.d. class pattern (law `subRho`) and independent i.i.d. class words of length `L + ℓ` (laws `subW`). -/
theorem wordEx_spread (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r : Fin n}
    (F : SubFamily par r I) (L ℓ : ℕ) (G : (Fin L → OwnGate root par r) → ℝ) :
    Rqc.wordEx (ownW q root par r) L G =
      ∑ pat : Fin L → SubClass root par r F, (∏ t, subRho root par r F (pat t).1) *
        ∑ γ : (∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1),
          (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) *
            G (embWord root par r F pat (spreadTrunc L (Nat.le_add_right L ℓ) γ)) := by
  rw [T.wordEx_ownW_sub_ilv hn q F L]
  refine sum_congr rfl fun pat _ => ?_
  have h := sum_trunc_spread (fun o : SubClass root par r F => subW q root par r F o.1)
    (fun o => T.sum_subW hn q F o) (Nat.le_add_right L ℓ) (fun γ => G (embWord root par r F pat γ))
  rw [h, mul_sum]
  exact sum_congr rfl fun γ _ => mul_assoc _ _ _

/-- **One attempt, pathwise.** If the site of class `i` is active at some step `≤ K`, its attempt succeeds and its
clock gains at least `ℓ` over `(K, K + M]`, then `F.x i` is established by step `K + M` along the chain of `r`. -/
theorem estBy_attempt (T : IsDaryTree d H root par ht) {r : Fin n} (F : SubFamily par r I) (i : I)
    {K M ℓ : ℕ} (pat : Fin (K + M) → SubClass root par r F)
    (γ : ∀ o : SubClass root par r F, Fin (K + M + ℓ) → SubGate root par r F o.1) (D₀ : Finset (Fin n))
    (j : ℕ) (hact : ∃ s ≤ K, F.x i ∈ spreadPath r F pat γ D₀ s)
    (hsucc : attemptOk root par d j r F pat D₀ K γ i)
    (hclk : prefCount pat (subSome F i) K + ℓ ≤ prefCount pat (subSome F i) (K + M)) :
    estBy root par d j (F.x i) (spreadPath r F pat γ D₀) (K + M) := by
  have hτK : attemptTime r F pat D₀ K (subSome F i) γ ≤ K := spreadHit_le _ _ _
  have hmem : F.x i ∈ spreadPath r F pat γ D₀ (attemptTime r F pat D₀ K (subSome F i) γ) :=
    spreadHit_mem hact
  have hmono := prefCount_mono_emb pat (subSome F i) hτK
  have hL := prefCount_le pat (subSome F i) (K + M)
  have hm : prefCount pat (subSome F i) (attemptTime r F pat D₀ K (subSome F i) γ) + ℓ ≤ K + M := by omega
  have hblk : embCast F i (attemptBlock r F pat D₀ K γ (subSome F i)) =
      embCast F i (Rqc.blockAt (spreadTrunc (K + M) (Nat.le_add_right _ ℓ) γ (subSome F i))
        (prefCount pat (subSome F i) (attemptTime r F pat D₀ K (subSome F i) γ)) hm) := rfl
  unfold attemptOk at hsucc
  rw [hblk] at hsucc
  refine estBy_emb root par d (fun u hu => ?_) j (F.x i) hsucc
  obtain ⟨s, -, hs, -, hsub⟩ := T.localRun_blockAt_restart_emb F i pat
    (spreadTrunc (K + M) (Nat.le_add_right _ ℓ) γ) (τ := attemptTime r F pat D₀ K (subSome F i) γ)
    (t := K + M) (by omega) le_rfl hm hu (by omega) (D := {F.x i}) (D₀ := D₀)
    (singleton_subset_iff.2 (mem_darySub_self _)) (singleton_subset_iff.2 hmem)
  refine ⟨s, hs, ?_⟩
  rw [pathOf_eq _ _ hu]
  exact hsub

open Classical in
/-- **Counting, pathwise.** For the children of `z` (height `j + 2`): if fewer than `d / 50` children are inactive at
every step `≤ K`, more than `57/100 d` attempts succeed and every clock gains at least `ℓ` over `(K, K + M]`, then `z`
is established by step `K + M` along the chain of `r`. -/
theorem estBy_spread_of_count (T : IsDaryTree d H root par ht) {r z : Fin n} (hzr : z ∈ darySub par r)
    (hz1 : 1 ≤ ht z) {K M ℓ j : ℕ} (pat : Fin (K + M) → SubClass root par r (T.embChildren hzr))
    (γ : ∀ o : SubClass root par r (T.embChildren hzr), Fin (K + M + ℓ) →
      SubGate root par r (T.embChildren hzr) o.1) (D₀ : Finset (Fin n))
    (hnever : 50 * #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
      ¬ ∃ s ≤ K, c.1 ∈ spreadPath r (T.embChildren hzr) pat γ D₀ s) < d)
    (hsucc : 57 * d < 100 * #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
      attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ K γ c))
    (hclk : ∀ c : {c // c ∈ daryChildren root par z},
      prefCount pat (subSome (T.embChildren hzr) c) K + ℓ ≤ prefCount pat (subSome (T.embChildren hzr) c) (K + M)) :
    estBy root par d (j + 2) z (spreadPath r (T.embChildren hzr) pat γ D₀) (K + M) := by
  obtain ⟨A, hA⟩ : ∃ A : Finset {c // c ∈ daryChildren root par z}, A = univ.filter fun c =>
      ∃ s ≤ K, c.1 ∈ spreadPath r (T.embChildren hzr) pat γ D₀ s := ⟨_, rfl⟩
  generalize hB : (univ.filter fun c : {c // c ∈ daryChildren root par z} =>
    attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ K γ c) = B at hsucc
  have hAB : ∀ c ∈ A ∩ B,
      estBy root par d (j + 1) c.1 (spreadPath r (T.embChildren hzr) pat γ D₀) (K + M) := by
    intro c hc
    rw [mem_inter, hA, ← hB, mem_filter, mem_filter] at hc
    exact T.estBy_attempt (T.embChildren hzr) c pat γ D₀ (j + 1) hc.1.2 hc.2.2 (hclk c)
  have hcard : #(A ∩ B) ≤ #((daryChildren root par z).filter fun c =>
      estBy root par d (j + 1) c (spreadPath r (T.embChildren hzr) pat γ D₀) (K + M)) := by
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hx
    exact mem_filter.2 ⟨c.2, hAB c hc⟩
  have hd : Fintype.card {c // c ∈ daryChildren root par z} = d := by
    rw [Fintype.card_coe, T.card_daryChildren hz1]
  have h1 : #A + #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
      ¬ ∃ s ≤ K, c.1 ∈ spreadPath r (T.embChildren hzr) pat γ D₀ s) = d := by
    rw [hA, card_filter_add_card_filter_not, card_univ, hd]
  have h2 : #(A ∪ B) ≤ d := hd ▸ card_le_univ _
  have h3 := card_union_add_card_inter A B
  show 11 * d ≤ 20 * #((daryChildren root par z).filter fun c =>
    estBy root par d (j + 1) c (spreadPath r (T.embChildren hzr) pat γ D₀) (K + M))
  omega

open Classical in
/-- **Few successful attempts (Hoeffding).** If every `F.x i` is established within `ℓ` own gates from `{F.x i}`
with probability at least `π`, then for every pattern, under the law of the long class words, the probability that
at most `(π - δ) #I` attempts succeed is at most `exp (-(2 δ² #I))`. -/
theorem attempt_few_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r : Fin n}
    (F : SubFamily par r I) {L ℓ : ℕ} (pat : Fin L → SubClass root par r F) (D₀ : Finset (Fin n)) (K j : ℕ)
    {π δ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hδ : 0 ≤ δ)
    (hE : ∀ i, π ≤ Rqc.wordProb (ownW q root par (F.x i)) ℓ
      {γ' | estBy root par d j (F.x i) (pathOf root par (F.x i) γ' {F.x i}) ℓ}) :
    ∑ γ : (∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1),
        (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) *
          (if (#(univ.filter fun i => attemptOk root par d j r F pat D₀ K γ i) : ℝ) ≤
            (π - δ) * Fintype.card I then 1 else 0) ≤
      Real.exp (-(2 * δ ^ 2 * Fintype.card I)) := by
  obtain ⟨G', hG'⟩ : ∃ G' : (∀ i : I, Fin ℓ → OwnGate root par (F.x i)) → ℝ, G' = fun η =>
      if (#(univ.filter fun i => η i ∈ attemptSet root par d j (F.x i) ℓ) : ℝ) ≤
        (π - δ) * Fintype.card I then 1 else 0 := ⟨_, rfl⟩
  have hcnt : ∀ γ : (∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1),
      #(univ.filter fun i => attemptOk root par d j r F pat D₀ K γ i) =
        #(univ.filter fun i => IsDaryTree.embCast F i (attemptBlock r F pat D₀ K γ (subSome F i)) ∈
          attemptSet root par d j (F.x i) ℓ) := by
    intro γ
    congr 1
    exact filter_congr fun i _ => (mem_attemptSet _).symm
  have hjoint := sum_skipBlock_joint_spread (fun o : SubClass root par r F => subW q root par r F o.1)
    (fun o => T.sum_subW hn q F o) pat (fun _ => ℓ) (N := fun _ => L + ℓ)
    (fun o => classCount_add_le_spread pat ℓ o) (fun o γ => attemptTime r F pat D₀ K o γ)
    (fun o γ γ' h => attemptTime_congr F pat D₀ K o γ γ' h)
    (fun x => G' (fun i => IsDaryTree.embCast F i (x (subSome F i))))
  have hinj : Function.Injective (subSome (root := root) F) :=
    fun i i' h => Option.some_injective _ (congrArg Subtype.val h)
  have hmarg := Rqc.sum_prod_comp_injective
    (β := fun o : SubClass root par r F => Fin ℓ → SubGate root par r F o.1)
    (fun o x => Rqc.wordW (subW q root par r F o.1) x) (fun o => Rqc.sum_wordW (T.sum_subW hn q F o) ℓ)
    hinj (fun η => G' (fun i => IsDaryTree.embCast F i (η i)))
  have hρ : ∀ i, π ≤ ∑ y ∈ attemptSet root par d j (F.x i) ℓ, Rqc.wordW (ownW q root par (F.x i)) y :=
    fun i => (hE i).trans (le_of_eq (sum_attemptSet_eq q (F.x i) j ℓ).symm)
  have hH := Rqc.prod_hoeffding_lower (Ω := fun i : I => Fin ℓ → OwnGate root par (F.x i))
    (fun i y => Rqc.wordW (ownW q root par (F.x i)) y)
    (fun i y => Rqc.wordW_nonneg (ownW_nonneg q root par (F.x i)) y)
    (fun i => Rqc.sum_wordW (T.sum_ownW hn q (F.x i)) ℓ)
    (fun i => attemptSet root par d j (F.x i) ℓ) hπ0 hπ1 hρ hδ
  calc _ = ∑ γ : (∀ o : SubClass root par r F, Fin (L + ℓ) → SubGate root par r F o.1),
        (∏ o, ∏ t, subW q root par r F o.1 (γ o t)) *
          G' (fun i => IsDaryTree.embCast F i (attemptBlock r F pat D₀ K γ (subSome F i))) := by
        refine sum_congr rfl fun γ _ => ?_
        simp only [hG']
        rw [hcnt γ]
    _ = _ := hjoint
    _ = _ := hmarg
    _ = ∑ x : (∀ i : I, Fin ℓ → OwnGate root par (F.x i)),
        (∏ i, Rqc.wordW (ownW q root par (F.x i)) (x i)) * G' x := rfl
    _ ≤ _ := by
        simp only [hG']
        exact hH

/-- **Seeding on longer words.** The seed event of `seed_count_le` only looks at the first `N Ω` gates. -/
theorem wordProb_seed_spread (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ : Fin n} {m j₀ : ℕ} (hj : 1 ≤ j₀) (hw₀ : ht w₀ = j₀) (hz : par^[m] w₀ = z) (hzh : ht z = j₀ + m)
    (hzr : z ∈ darySub par r) (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20) (D₀ : Finset (Fin n)) (N M : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * ((j₀ + 2) * #(ownEdges root par r)) + M)
        (spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) ((j₀ + 2) * #(ownEdges root par r)) N D₀) ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N := by
  classical
  set Ω := (j₀ + 2) * #(ownEdges root par r) with hΩ
  have hπ1 := T.sum_ownW hn q r
  have key : ∀ (ω : Fin (N * Ω) → OwnGate root par r) (ω' : Fin M → OwnGate root par r),
      Fin.append ω ω' ∈ spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀ ↔
        ω ∈ spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀ := by
    intro ω ω'
    have hpa : ∀ s ≤ N * Ω, pathOf root par r (Fin.append ω ω') D₀ s = pathOf root par r ω D₀ s :=
      fun s hs => seed_pathOf_append_left ω ω' D₀ hs
    have hw : ∀ i < N, i * Ω ≤ N * Ω := fun i hi => Nat.mul_le_mul_right Ω hi.le
    have hw' : ∀ i < N, (i + 1) * Ω ≤ N * Ω := fun i hi => Nat.mul_le_mul_right Ω hi
    have hfil : ((daryChildren root par z).filter fun c =>
          ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r (Fin.append ω ω') D₀ s) =
        (daryChildren root par z).filter fun c =>
          ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r ω D₀ s :=
      filter_congr fun c _ => forall₂_congr fun i hi => forall_congr' fun s => imp_congr_right fun _ =>
        imp_congr_right fun h2 => by rw [hpa s (h2.trans (hw' i hi))]
    unfold spreadSeedEv
    simp only [Set.mem_ofPred_eq]
    rw [hfil]
    exact and_congr (forall₂_congr fun i hi => by rw [hpa _ (hw i hi)]) Iff.rfl
  refine le_trans (le_of_eq ?_) (T.seed_count_le hn hq hj hw₀ hz hzh hzr hB hseed D₀ N)
  unfold Rqc.wordProb
  rw [Rqc.wordEx_append]
  refine congrArg (Rqc.wordEx _ _) (funext fun ω => ?_)
  have hc : (fun ω' : Fin M → OwnGate root par r =>
      (spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀).indicator (fun _ => (1 : ℝ))
        (Fin.append ω ω')) = fun _ =>
      (spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω'
    by_cases h : ω ∈ spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((key ω ω').2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((key ω ω').1 h'))]
  rw [hc, Rqc.wordEx_const hπ1]
  rfl

open Classical in
/-- **The pointwise bound.** In the interleaved model with long class words, the indicator of the target event is
at most the indicator of the seed event, plus the indicator of few successful attempts, plus the number of slow
clocks. -/
theorem spread_indicator_le (T : IsDaryTree d H root par ht) {r z : Fin n} (hzr : z ∈ darySub par r)
    (hz1 : 1 ≤ ht z) (Good : Finset (Fin n) → Prop) {N Ω M ℓ j : ℕ}
    (pat : Fin (N * Ω + M) → SubClass root par r (T.embChildren hzr))
    (γ : ∀ o : SubClass root par r (T.embChildren hzr), Fin (N * Ω + M + ℓ) →
      SubGate root par r (T.embChildren hzr) o.1) (D₀ : Finset (Fin n)) :
    ({ω | (∀ i < N, Good (pathOf root par r ω D₀ (i * Ω))) ∧
        ¬ estBy root par d (j + 2) z (pathOf root par r ω D₀) (N * Ω + M)} :
        Set (Fin (N * Ω + M) → OwnGate root par r)).indicator (fun _ => (1 : ℝ))
        (embWord root par r (T.embChildren hzr) pat (spreadTrunc _ (Nat.le_add_right _ ℓ) γ)) ≤
      (spreadSeedEv root par d r z Good Ω N D₀).indicator (fun _ => (1 : ℝ))
          (embWord root par r (T.embChildren hzr) pat (spreadTrunc _ (Nat.le_add_right _ ℓ) γ)) +
        (if (#(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
            attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ (N * Ω) γ c) : ℝ) ≤
          (3 / 5 - 3 / 100) * Fintype.card {c // c ∈ daryChildren root par z} then 1 else 0) +
        ∑ c : {c // c ∈ daryChildren root par z},
          ({p | prefCount p (subSome (T.embChildren hzr) c) (N * Ω + M) <
              prefCount p (subSome (T.embChildren hzr) c) (N * Ω) + ℓ} :
            Set (Fin (N * Ω + M) → SubClass root par r (T.embChildren hzr))).indicator (fun _ => (1 : ℝ)) pat := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = embWord root par r (T.embChildren hzr) pat (spreadTrunc _ (Nat.le_add_right _ ℓ) γ) :=
    ⟨_, rfl⟩
  rw [← hω]
  have hd : Fintype.card {c // c ∈ daryChildren root par z} = d := by
    rw [Fintype.card_coe, T.card_daryChildren hz1]
  have i1 := Set.indicator_nonneg (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (s := spreadSeedEv root par d r z Good Ω N D₀) ω
  have i3 : ∀ c : {c // c ∈ daryChildren root par z}, 0 ≤
      ({p | prefCount p (subSome (T.embChildren hzr) c) (N * Ω + M) <
          prefCount p (subSome (T.embChildren hzr) c) (N * Ω) + ℓ} :
        Set (Fin (N * Ω + M) → SubClass root par r (T.embChildren hzr))).indicator (fun _ => (1 : ℝ)) pat :=
    fun c => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have i3s := sum_nonneg fun c (_ : c ∈ univ) => i3 c
  by_cases hA : ω ∈ ({ω | (∀ i < N, Good (pathOf root par r ω D₀ (i * Ω))) ∧
      ¬ estBy root par d (j + 2) z (pathOf root par r ω D₀) (N * Ω + M)} :
      Set (Fin (N * Ω + M) → OwnGate root par r))
  · rw [Set.indicator_of_mem hA]
    by_cases h1 : ω ∈ spreadSeedEv root par d r z Good Ω N D₀
    · rw [Set.indicator_of_mem h1]
      split_ifs <;> linarith
    by_cases h2 : (#(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
        attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ (N * Ω) γ c) : ℝ) ≤
        (3 / 5 - 3 / 100) * Fintype.card {c // c ∈ daryChildren root par z}
    · rw [ite_eq_left h2]
      linarith
    by_cases h3 : ∃ c : {c // c ∈ daryChildren root par z}, pat ∈
        ({p | prefCount p (subSome (T.embChildren hzr) c) (N * Ω + M) <
          prefCount p (subSome (T.embChildren hzr) c) (N * Ω) + ℓ} :
          Set (Fin (N * Ω + M) → SubClass root par r (T.embChildren hzr)))
    · obtain ⟨c, hc⟩ := h3
      have := single_le_sum (fun c (_ : c ∈ univ) => i3 c) (mem_univ c)
      rw [Set.indicator_of_mem hc] at this
      rw [ite_eq_right h2]
      linarith
    exfalso
    simp only [not_exists] at h3
    subst hω
    have hw : ¬ d ≤ 50 * #((daryChildren root par z).filter fun c =>
        ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ spreadPath r (T.embChildren hzr) pat γ D₀ s) :=
      fun h => h1 ⟨hA.1, h⟩
    have hsub : #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
        ¬ ∃ s ≤ N * Ω, c.1 ∈ spreadPath r (T.embChildren hzr) pat γ D₀ s) ≤
        #((daryChildren root par z).filter fun c =>
          ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ spreadPath r (T.embChildren hzr) pat γ D₀ s) := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := mem_map.1 hx
      rw [mem_filter] at hc
      exact mem_filter.2 ⟨c.2, fun i hi s _ hs hcs =>
        hc.2 ⟨s, hs.trans (Nat.mul_le_mul_right Ω hi), hcs⟩⟩
    have hnever := lt_of_le_of_lt (Nat.mul_le_mul_left 50 hsub) (not_le.1 hw)
    have hsucc : 57 * d < 100 * #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
        attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ (N * Ω) γ c) := by
      rw [hd] at h2
      have h2' := not_le.1 h2
      have : ((57 * d : ℕ) : ℝ) < ((100 * #(univ.filter fun c : {c // c ∈ daryChildren root par z} =>
          attemptOk root par d (j + 1) r (T.embChildren hzr) pat D₀ (N * Ω) γ c) : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hclk : ∀ c : {c // c ∈ daryChildren root par z},
        prefCount pat (subSome (T.embChildren hzr) c) (N * Ω) + ℓ ≤
          prefCount pat (subSome (T.embChildren hzr) c) (N * Ω + M) := by
      intro c
      have := h3 c
      simp only [Set.mem_ofPred_eq, not_lt] at this
      exact this
    exact hA.2 (T.estBy_spread_of_count hzr hz1 pat γ D₀ hnever hsucc hclk)
  · rw [Set.indicator_of_notMem hA]
    split_ifs <;> linarith

/-- **Spread lemma.** Let `z ∈ darySub r` have height `k = j₀ + m` (`m, j₀ ≥ 1`) and the descendant `w₀` height `j₀`
with `par^[m] w₀ = z`; `Ω = (j₀ + 2) E_r`. Under `ActBig n d Ω` and the seeding condition, if every child `c` of `z`
is established (height `k - 1`) along its own chain from `{c}` within `ℓ` gates with probability at least `3/5`, and
`ℓ ≤ (1 - δ) ρ_c M` with `ρ_c = #(ownEdges c) / E_r`, then over own-gate words of `r` of length `N Ω + M`, from any
start `D₀`, the probability that `w₀` is weakly good at every window start `i Ω`, `i < N`, and `z` is not established
by step `N Ω + M` is at most `50 (1 - 9/100 σ^m)^N + exp(-(2 (3/100)² d)) + ∑_c exp(-(δ² ρ_c M / 2))`. -/
theorem spread_le_sum (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hw₀ : ht w₀ = j₀) (hz : par^[m] w₀ = z)
    (hzh : ht z = j₀ + m) (hk : k = j₀ + m) (hzr : z ∈ darySub par r)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par r) (N * ((j₀ + 2) * #(ownEdges root par r)) + M)
        {γ | (∀ i < N, wkAt root par d 1 2 j₀ w₀
            (pathOf root par r γ D₀ (i * ((j₀ + 2) * #(ownEdges root par r))))) ∧
          ¬ estBy root par d k z (pathOf root par r γ D₀) (N * ((j₀ + 2) * #(ownEdges root par r)) + M)} ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        ∑ c ∈ daryChildren root par z,
          Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hz1 : 1 ≤ ht z := by omega
  set Ω := (j₀ + 2) * #(ownEdges root par r) with hΩ
  set F := T.embChildren hzr with hF
  have hd : Fintype.card {c // c ∈ daryChildren root par z} = d := by
    rw [Fintype.card_coe, T.card_daryChildren hz1]
  have hW0 : ∀ pat : Fin (N * Ω + M) → SubClass root par r F, 0 ≤ ∏ t, subRho root par r F (pat t).1 :=
    fun pat => prod_nonneg fun t _ => subRho_nonneg F _
  have hW1 : ∑ pat : Fin (N * Ω + M) → SubClass root par r F, ∏ t, subRho root par r F (pat t).1 = 1 :=
    Rqc.sum_wordW (T.sum_embPatW hn F) _
  have hV0 : ∀ γ : (∀ o : SubClass root par r F, Fin (N * Ω + M + ℓ) → SubGate root par r F o.1),
      0 ≤ ∏ o, ∏ t, subW q root par r F o.1 (γ o t) :=
    fun γ => prod_nonneg fun o _ => prod_nonneg fun t _ => subW_nonneg q F _ _
  have hV1 : ∑ γ : (∀ o : SubClass root par r F, Fin (N * Ω + M + ℓ) → SubGate root par r F o.1),
      ∏ o, ∏ t, subW q root par r F o.1 (γ o t) = 1 :=
    Rqc.sum_pi_prod_eq_one (β := fun o : SubClass root par r F => Fin (N * Ω + M + ℓ) → SubGate root par r F o.1)
      (fun o v => ∏ t, subW q root par r F o.1 (v t)) fun o => Rqc.sum_wordW (T.sum_subW hn q F o) _
  unfold Rqc.wordProb
  rw [T.wordEx_spread hn q F _ ℓ]
  refine (sum_sum_le_three_spread _ _ hW0 hV0 _ _ _ _
    (fun pat γ => T.spread_indicator_le hzr hz1 (wkAt root par d 1 2 j₀ w₀) (j := j) pat γ D₀)).trans ?_
  rw [hV1, mul_one]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (T.wordEx_spread hn q F _ ℓ ((spreadSeedEv root par d r z (wkAt root par d 1 2 j₀ w₀) Ω N D₀).indicator
      fun _ => (1 : ℝ))).symm.trans_le (T.wordProb_seed_spread hn hq hj hw₀ hz hzh hzr hB hseed D₀ N M)
  · have hfew := fun pat : Fin (N * Ω + M) → SubClass root par r F =>
      T.attempt_few_le hn q F pat D₀ (N * Ω) (j + 1) (π := 3 / 5) (δ := 3 / 100) (by norm_num) (by norm_num)
        (by norm_num) (fun c => hE c.1 c.2)
    calc _ ≤ ∑ pat : Fin (N * Ω + M) → SubClass root par r F,
          (∏ t, subRho root par r F (pat t).1) * Real.exp (-(2 * (3 / 100) ^ 2 * d)) := by
          refine sum_le_sum fun pat _ => mul_le_mul_of_nonneg_left ?_ (hW0 pat)
          have h := hfew pat
          rw [hd] at h
          rw [hd]
          exact h
      _ = _ := by rw [← sum_mul, hW1, one_mul]
  · calc _ = ∑ c : {c // c ∈ daryChildren root par z},
          Rqc.wordProb (embPatW root par r F) (N * Ω + M)
            {p | prefCount p (subSome F c) (N * Ω + M) < prefCount p (subSome F c) (N * Ω) + ℓ} := by
          simp_rw [mul_sum]
          rw [sum_comm]
          rfl
      _ ≤ ∑ c : {c // c ∈ daryChildren root par z},
          Real.exp (-(δ ^ 2 * ((#(ownEdges root par c.1) : ℝ) / #(ownEdges root par r)) * M / 2)) :=
          sum_le_sum fun c _ => T.wordProb_prefCount_add_lt_emb hn F c le_rfl hδ0 hδ1 (hM c.1 c.2)
      _ = _ := sum_coe_sort (daryChildren root par z)
          (fun c => Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)))

/-- **Spread lemma, common rate.** `spread_le_sum` with `ρ ≤ #(ownEdges c) / E_r` for every child `c` of `z`: the
last term is at most `d exp(-(δ² ρ M / 2))`. -/
theorem spread_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hw₀ : ht w₀ = j₀) (hz : par^[m] w₀ = z)
    (hzh : ht z = j₀ + m) (hk : k = j₀ + m) (hzr : z ∈ darySub par r)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par r))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par r) (N * ((j₀ + 2) * #(ownEdges root par r)) + M)
        {γ | (∀ i < N, wkAt root par d 1 2 j₀ w₀
            (pathOf root par r γ D₀ (i * ((j₀ + 2) * #(ownEdges root par r))))) ∧
          ¬ estBy root par d k z (pathOf root par r γ D₀) (N * ((j₀ + 2) * #(ownEdges root par r)) + M)} ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        d * Real.exp (-(δ ^ 2 * ρ * M / 2)) := by
  refine (T.spread_le_sum hn hq hm hj hw₀ hz hzh hk hzr hB hseed hδ0 hδ1 hE hM D₀).trans
    (add_le_add le_rfl ?_)
  have hz1 : 1 ≤ ht z := by omega
  calc _ ≤ ∑ _c ∈ daryChildren root par z, Real.exp (-(δ ^ 2 * ρ * M / 2)) := by
        refine sum_le_sum fun c hc => Real.exp_le_exp.2 ?_
        have h1 : 0 ≤ δ ^ 2 * (M : ℝ) / 2 := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hρ c hc) h1
        nlinarith
    _ = _ := by rw [sum_const, T.card_daryChildren hz1, nsmul_eq_mul]

end IsDaryTree

end StrongDesign
