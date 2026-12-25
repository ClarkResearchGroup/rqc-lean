import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Spread
import Designs.Strong.Additive.SecondMoments.Trees.Fill.Compl

/-!
# One step of the recursion

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Spread.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`, the chain of a site `r` (own-gate words of `r`, law `ownW q root par r`),
`Ω = (j₀ + 2) #(ownEdges root par r)`, and the bound of the spread lemma
`B = 50 (1 - 9/100 σ^m)^N + exp(-(2 (3/100)² d)) + d exp(-(δ² ρ M / 2))` (`σ = seedSigma q d`).

## Main results (namespace `StrongDesign`)

* `IsDaryTree.spread_some_oneStep` (**spread from some established descendant**): over words of any length
  `L ≥ s₁ + N Ω + M`, the probability that some descendant `w` of `z` at distance `m` (height `j₀`) is established
  by step `s₁`, the word avoids `persistEv`, and `z` is not established by step `s₁ + N Ω + M`, is at most `B`.
  There is no union bound over the descendants: one of them is chosen as a function of the first `s₁` gates, and
  the spread lemma `IsDaryTree.spread_le` is applied to the rest of the word.
* `IsDaryTree.oneStep_ge_of_le` (**one step**, `r = z`, start `{z}`): if the descent establishes some descendant by
  step `s₁` with probability at least `π₁`, then for every word length `L ≥ s₁ + N Ω + M`:
  `π₁ - P(persistEv z {z} L) - B ≤ P(z established by step L)`.
  `IsDaryTree.oneStep_ge` is the case `L = s₁ + N Ω + M`, `IsDaryTree.oneStep_ge_persist` the same with the
  bound of `IsDaryTree.persistEv_le` in place of `P(persistEv)`.
* `IsDaryTree.oneStep_three_fifths`: if `31/50 - 1/200 ≤ π₁`, the persistence bound is at most `1/200` and
  `B ≤ 1/100`, then `3/5 ≤ P(z established by step L)` for `L = s₁ + N Ω + M`;
  `IsDaryTree.oneStep_three_fifths_extend`: the same for words of any length `L' ≥ L`, established by step `L'`.
* Helpers: `mem_darySub_of_iterate_oneStep`, `estBy_append_iff_oneStep`, `wordProb_prefix_le_oneStep` (an event of
  the first `a` letters has the same probability in longer words), `oneStep_bound_nonneg`,
  `IsDaryTree.oneStep_extend` (`P(established by L)` is monotone in the word length `L`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Helpers -/

theorem mem_darySub_of_iterate_oneStep {r : Fin n} :
    ∀ (m : ℕ) (w : Fin n), par^[m] w ∈ darySub par r → w ∈ darySub par r
  | 0, _, h => h
  | m + 1, w, h => mem_darySub_of_par_mem
      (mem_darySub_of_iterate_oneStep m (par w) (by rwa [Function.iterate_succ_apply] at h))

open Classical in
/-- Establishment by a step `s ≤ a` along a concatenated word is establishment along its first part. -/
theorem estBy_append_iff_oneStep {z : Fin n} {a b : ℕ} (γ₁ : Fin a → OwnGate root par z)
    (γ₂ : Fin b → OwnGate root par z) (D₀ : Finset (Fin n)) {s : ℕ} (hs : s ≤ a) (j : ℕ) (x : Fin n) :
    estBy root par d j x (pathOf root par z (Fin.append γ₁ γ₂) D₀) s ↔
      estBy root par d j x (pathOf root par z γ₁ D₀) s :=
  ⟨estBy_emb root par d (fun u hu => ⟨u, hu, (pathOf_append_le_suffix γ₁ γ₂ D₀ (hu.trans hs)).subset⟩) j x,
    estBy_emb root par d
      (fun u hu => ⟨u, hu, (pathOf_append_le_suffix γ₁ γ₂ D₀ (hu.trans hs)).symm.subset⟩) j x⟩

/-- **Prefix events.** If `ω ∈ A` forces `ω ++ ω' ∈ S`, then `P_a(A) ≤ P_{a + b}(S)`. -/
theorem wordProb_prefix_le_oneStep {α : Type*} [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) {a b : ℕ} (A : Set (Fin a → α)) (S : Set (Fin (a + b) → α))
    (h : ∀ ω ω', ω ∈ A → Fin.append ω ω' ∈ S) : Rqc.wordProb π a A ≤ Rqc.wordProb π (a + b) S := by
  unfold Rqc.wordProb
  rw [Rqc.wordEx_append]
  refine Rqc.wordEx_mono hπ0 fun ω => ?_
  calc A.indicator (fun _ => (1 : ℝ)) ω = Rqc.wordEx π b (fun _ => A.indicator (fun _ => (1 : ℝ)) ω) :=
        (Rqc.wordEx_const hπ1 b _).symm
    _ ≤ _ := Rqc.wordEx_mono hπ0 fun ω' => indicator_le_compl (h ω ω')

theorem oneStep_bound_nonneg {q : ℕ} (hq : 2 ≤ q) (m N M : ℕ) (δ ρ : ℝ) :
    0 ≤ 50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
      d * Real.exp (-(δ ^ 2 * ρ * M / 2)) := by
  have hσ := seedSigma_nonneg q d hq
  have hσ1 := seedSigma_le_one q d hq
  have hp : seedSigma q d ^ m ≤ 1 := pow_le_one₀ hσ hσ1
  have h0 : 0 ≤ 1 - 9 / 100 * seedSigma q d ^ m := by nlinarith
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg h0 N)) (Real.exp_pos _).le)
    (mul_nonneg (Nat.cast_nonneg d) (Real.exp_pos _).le)

namespace IsDaryTree

/-- `P(x established by step L)`, over words of length `L`, is monotone in `L`. -/
theorem oneStep_extend (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (z : Fin n) (D₀ : Finset (Fin n))
    (j : ℕ) (x : Fin n) {L L' : ℕ} (hLL : L ≤ L') :
    Rqc.wordProb (ownW q root par z) L {γ | estBy root par d j x (pathOf root par z γ D₀) L} ≤
      Rqc.wordProb (ownW q root par z) L' {γ | estBy root par d j x (pathOf root par z γ D₀) L'} := by
  obtain ⟨b, rfl⟩ : ∃ b, L' = L + b := ⟨L' - L, by omega⟩
  exact wordProb_prefix_le_oneStep (ownW_nonneg q root par z) (T.sum_ownW hn q z) _ _ fun ω ω' h =>
    estBy_mono root par d _ (Nat.le_add_right L b) j x ((estBy_append_iff_oneStep ω ω' D₀ le_rfl j x).2 h)

/-! ## (S1) Spread from some established descendant -/

/-- **(S1) Spread from some established descendant.** No union bound over the descendants `w`: one is chosen as a
function of the first `s₁` gates and `spread_le` is applied to the following `N Ω + M` gates. -/
theorem spread_some_oneStep (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hzr : z ∈ darySub par r)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par r))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (D₀ : Finset (Fin n)) (s₁ L : ℕ) (hL : s₁ + N * ((j₀ + 2) * #(ownEdges root par r)) + M ≤ L) :
    Rqc.wordProb (ownW q root par r) L
      {γ | (∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par r γ D₀) s₁)
        ∧ γ ∉ persistEv root par ht d r D₀ L
        ∧ ¬ estBy root par d k z (pathOf root par r γ D₀) (s₁ + N * ((j₀ + 2) * #(ownEdges root par r)) + M)} ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        d * Real.exp (-(δ ^ 2 * ρ * M / 2)) := by
  classical
  have hπ0 := ownW_nonneg q root par r
  have hπ1 := T.sum_ownW hn q r
  set Ω := (j₀ + 2) * #(ownEdges root par r) with hΩ
  obtain ⟨b, rfl⟩ : ∃ b, L = s₁ + ((N * Ω + M) + b) := ⟨L - (s₁ + (N * Ω + M)), by omega⟩
  refine wordProb_le_of_mid_compl hπ0 hπ1 _
    (fun ω => if h : ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par r ω D₀) s₁ then
      {γ₂ | (∀ i < N, wkAt root par d 1 2 j₀ h.choose (pathOf root par r γ₂ (pathOf root par r ω D₀ s₁) (i * Ω)))
        ∧ ¬ estBy root par d k z (pathOf root par r γ₂ (pathOf root par r ω D₀ s₁)) (N * Ω + M)} else ∅)
    ?_ ?_
  · rintro ω ω₂ ω₃ ⟨⟨w, hw, hwz, hest⟩, hγ, hnot⟩
    have hex0 : ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par r ω D₀) s₁ :=
      ⟨w, hw, hwz, (estBy_append_iff_oneStep ω _ D₀ le_rfl _ _).1 hest⟩
    split_ifs
    obtain ⟨hw0, hwz0, hest0⟩ := hex0.choose_spec
    refine ⟨fun i hi => ?_, fun hz => hnot ?_⟩
    · have hsub : hex0.choose ∈ darySub par r := mem_darySub_of_iterate_oneStep m _ (by rw [hwz0]; exact hzr)
      have hest' := (estBy_append_iff_oneStep ω (Fin.append ω₂ ω₃) D₀ le_rfl j₀ hex0.choose).2 hest0
      have hle : i * Ω ≤ N * Ω + M := le_trans (Nat.mul_le_mul_right Ω hi.le) (Nat.le_add_right _ _)
      have h1 := T.wkAt_of_estBy hγ (s := s₁) (s'' := s₁ + i * Ω) (Nat.le_add_right _ _) (by omega) j₀
        hex0.choose hsub hw0 hest'
      rwa [pathOf_append_suffix, pathOf_append_le_suffix _ _ _ hle] at h1
    · have h1 : estBy root par d k z
          (fun u => pathOf root par r (Fin.append ω (Fin.append ω₂ ω₃)) D₀ (s₁ + u)) (N * Ω + M) :=
        estBy_emb root par d (fun u hu => ⟨u, hu,
          ((pathOf_append_suffix ω _ D₀ u).trans (pathOf_append_le_suffix ω₂ ω₃ _ hu)).symm.subset⟩) k z hz
      rw [show s₁ + N * Ω + M = s₁ + (N * Ω + M) from Nat.add_assoc _ _ _]
      exact estBy_shift root par d _ s₁ (N * Ω + M) k z h1
  · intro ω
    split_ifs with h
    · exact T.spread_le hn hq hm hj h.choose_spec.1 h.choose_spec.2.1 hzh hk hzr hB hseed hδ0 hδ1 hρ hE hM _
    · have h0 : Rqc.wordProb (ownW q root par r) (N * Ω + M) ∅ = 0 := by
        unfold Rqc.wordProb Rqc.wordEx
        simp
      rw [h0]
      exact oneStep_bound_nonneg hq m N M δ ρ

/-! ## (S2) One step -/

/-- **(S2) One step**, any word length `L ≥ s₁ + N Ω + M`. -/
theorem oneStep_ge_of_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M)
    (s₁ L : ℕ) (hL : s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M ≤ L) {π₁ : ℝ}
    (hDesc : π₁ ≤ Rqc.wordProb (ownW q root par z) s₁
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁}) :
    π₁ - Rqc.wordProb (ownW q root par z) L (persistEv root par ht d z {z} L)
        - (50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ * M / 2))) ≤
      Rqc.wordProb (ownW q root par z) L {γ | estBy root par d k z (pathOf root par z γ {z}) L} := by
  classical
  have hπ0 := ownW_nonneg q root par z
  have hπ1 := T.sum_ownW hn q z
  have hS1 := T.spread_some_oneStep hn hq hm hj hzh hk (mem_darySub_self z) hB hseed hδ0 hδ1 hρ hE hM {z} s₁ L hL
  have h1 : π₁ ≤ Rqc.wordProb (ownW q root par z) L
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁} := by
    refine hDesc.trans ?_
    obtain ⟨b, rfl⟩ : ∃ b, L = s₁ + b := ⟨L - s₁, by omega⟩
    exact wordProb_prefix_le_oneStep hπ0 hπ1 _ _ fun ω ω' ⟨w, hw, hwz, he⟩ =>
      ⟨w, hw, hwz, (estBy_append_iff_oneStep ω ω' _ le_rfl _ _).2 he⟩
  have h2 : {γ : Fin L → OwnGate root par z |
        ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁} ⊆
      persistEv root par ht d z {z} L ∪
        ({γ | (∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁)
          ∧ γ ∉ persistEv root par ht d z {z} L
          ∧ ¬ estBy root par d k z (pathOf root par z γ {z})
            (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)} ∪
        {γ | estBy root par d k z (pathOf root par z γ {z}) L}) := by
    intro γ hγ
    by_cases hp : γ ∈ persistEv root par ht d z {z} L
    · exact Or.inl hp
    by_cases he : estBy root par d k z (pathOf root par z γ {z}) L
    · exact Or.inr (Or.inr he)
    exact Or.inr (Or.inl ⟨hγ, hp, fun h => he (estBy_mono root par d _ hL k z h)⟩)
  have h3 := (wordProb_mono_compl hπ0 h2).trans
    ((Rqc.wordProb_union_le hπ0 _ _).trans (add_le_add le_rfl (Rqc.wordProb_union_le hπ0 _ _)))
  linarith

/-- **(S2) One step**, as specified: word length `L = s₁ + N Ω + M`. -/
theorem oneStep_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M)
    (s₁ : ℕ) {π₁ : ℝ}
    (hDesc : π₁ ≤ Rqc.wordProb (ownW q root par z) s₁
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁}) :
    π₁ - Rqc.wordProb (ownW q root par z) (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)
          (persistEv root par ht d z {z} (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M))
        - (50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ * M / 2))) ≤
      Rqc.wordProb (ownW q root par z) (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)
        {γ | estBy root par d k z (pathOf root par z γ {z})
          (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)} :=
  T.oneStep_ge_of_le hn hq hm hj hzh hk hB hseed hδ0 hδ1 hρ hE hM s₁ _ le_rfl hDesc

/-- **(S2) One step** with the bound of `persistEv_le` in place of the persistence probability. -/
theorem oneStep_ge_persist (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M)
    (s₁ : ℕ) {π₁ : ℝ}
    (hDesc : π₁ ≤ Rqc.wordProb (ownW q root par z) s₁
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁}) :
    π₁ - #(starsOf par ht z) * (1 / 2 ^ (d / 20) +
          2 * (1 - coefP q) * ((s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M : ℕ) : ℝ) /
            (#(ownEdges root par z) * 2 ^ (d / 2 + 1)))
        - (50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ * M / 2))) ≤
      Rqc.wordProb (ownW q root par z) (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)
        {γ | estBy root par d k z (pathOf root par z γ {z})
          (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)} := by
  have h1 := T.oneStep_ge (N := N) hn hq hm hj hzh hk hB hseed hδ0 hδ1 hρ hE hM s₁ hDesc
  have h2 := T.persistEv_le hn hq z (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M) {z}
  linarith

/-- **One step, `3/5`.** If `31/50 - 1/200 ≤ π₁`, the persistence bound is at most `1/200` and the spread bound at
most `1/100`, then `z` is established by step `L = s₁ + N Ω + M` with probability at least `3/5`. -/
theorem oneStep_three_fifths (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M)
    (s₁ : ℕ) {π₁ : ℝ}
    (hDesc : π₁ ≤ Rqc.wordProb (ownW q root par z) s₁
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁})
    (hπ : 31 / 50 - 1 / 200 ≤ π₁)
    (hP : #(starsOf par ht z) * (1 / 2 ^ (d / 20) +
          2 * (1 - coefP q) * ((s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M : ℕ) : ℝ) /
            (#(ownEdges root par z) * 2 ^ (d / 2 + 1))) ≤ 1 / 200)
    (hbr : 50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ * M / 2)) ≤ 1 / 100) :
    (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)
        {γ | estBy root par d k z (pathOf root par z γ {z})
          (s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M)} := by
  have h1 := T.oneStep_ge_persist (N := N) hn hq hm hj hzh hk hB hseed hδ0 hδ1 hρ hE hM s₁ hDesc
  linarith

/-- **One step, `3/5`, later steps.** `oneStep_three_fifths` for words of any length `L' ≥ s₁ + N Ω + M`, `z`
established by step `L'`. -/
theorem oneStep_three_fifths_extend (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {z : Fin n} {m j₀ k : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j₀) (hzh : ht z = j₀ + m) (hk : k = j₀ + m)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par z)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    {N ℓ M : ℕ} {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hE : ∀ c ∈ daryChildren root par z, (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (k - 1) c (pathOf root par c γ' {c}) ℓ})
    (hM : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M)
    (s₁ : ℕ) {π₁ : ℝ}
    (hDesc : π₁ ≤ Rqc.wordProb (ownW q root par z) s₁
      {γ | ∃ w, ht w = j₀ ∧ par^[m] w = z ∧ estBy root par d j₀ w (pathOf root par z γ {z}) s₁})
    (hπ : 31 / 50 - 1 / 200 ≤ π₁)
    (hP : #(starsOf par ht z) * (1 / 2 ^ (d / 20) +
          2 * (1 - coefP q) * ((s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M : ℕ) : ℝ) /
            (#(ownEdges root par z) * 2 ^ (d / 2 + 1))) ≤ 1 / 200)
    (hbr : 50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ * M / 2)) ≤ 1 / 100)
    {L' : ℕ} (hL' : s₁ + N * ((j₀ + 2) * #(ownEdges root par z)) + M ≤ L') :
    (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par z) L'
        {γ | estBy root par d k z (pathOf root par z γ {z}) L'} :=
  (T.oneStep_three_fifths hn hq hm hj hzh hk hB hseed hδ0 hδ1 hρ hE hM s₁ hDesc hπ hP hbr).trans
    (T.oneStep_extend hn q z {z} k z hL')

end IsDaryTree

end StrongDesign
