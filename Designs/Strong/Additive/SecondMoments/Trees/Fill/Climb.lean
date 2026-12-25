import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Spread
import Designs.Strong.Additive.SecondMoments.Trees.Fill.Compl

/-!
# Climb to the root

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Spread.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`,
`2 ≤ q`.

## Main results (namespace `StrongDesign`)

* `IsDaryTree.climb_after_le` (**(K1) after an established descendant**): in the chain of `r` from any start `D₀`,
  with the hypotheses of `IsDaryTree.spread_le` and `Ω = (j₀ + 2) E_r`: over words of any length
  `L ≥ s₁ + N Ω + M`, the probability that `w₀` is established by step `s₁`, the path avoids `persistEv`, and `z`
  is not established by step `s₁ + N Ω + M` is at most the bound of `IsDaryTree.spread_le`.
* `IsDaryTree.climb_le` (**(K2) climb**): in the chain of the root, with `E = #(ownEdges root par root)`,
  `S = N ((H + 1) E) + M` and `η = 50 (1 - 9/100 σ) ^ N + exp(-2 (3/100)² d) + d exp(-(δ² ρ₀ M / 2))`: if a site
  `x₀` of height `≥ 1` is established by step `a₀` and the path avoids `persistEv`, then the root is established by
  step `a₀ + (H - ht x₀) S` except with probability `(H - ht x₀) η`.
* Helper: `mem_darySub_climb_trans`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem mem_darySub_climb_trans {x y z : Fin n} (hx : x ∈ darySub par y) (hy : y ∈ darySub par z) :
    x ∈ darySub par z := by
  obtain ⟨a, ha⟩ := mem_darySub.1 hx
  obtain ⟨b, hb⟩ := mem_darySub.1 hy
  exact mem_darySub.2 ⟨b + a, by rw [Function.iterate_add_apply, ha, hb]⟩

namespace IsDaryTree

/-- **(K1) After an established descendant.** Hypotheses of `IsDaryTree.spread_le`, `Ω = (j₀ + 2) E_r`. For every
start `D₀`, every `s₁` and every word length `L ≥ s₁ + N Ω + M`: the probability that `w₀` is established by step
`s₁`, the path avoids `persistEv`, and `z` is not established by step `s₁ + N Ω + M` is at most the bound of
`IsDaryTree.spread_le`. -/
theorem climb_after_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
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
    (D₀ : Finset (Fin n)) (s₁ L : ℕ) (hL : s₁ + (N * ((j₀ + 2) * #(ownEdges root par r)) + M) ≤ L) :
    Rqc.wordProb (ownW q root par r) L
        {γ | estBy root par d j₀ w₀ (pathOf root par r γ D₀) s₁ ∧ γ ∉ persistEv root par ht d r D₀ L ∧
          ¬ estBy root par d k z (pathOf root par r γ D₀)
            (s₁ + (N * ((j₀ + 2) * #(ownEdges root par r)) + M))} ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        d * Real.exp (-(δ ^ 2 * ρ * M / 2)) := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  have hw₀r : w₀ ∈ darySub par r := mem_darySub_climb_trans (mem_darySub.2 ⟨m, hz⟩) hzr
  set Ω := (j₀ + 2) * #(ownEdges root par r) with hΩ
  obtain ⟨b, rfl⟩ : ∃ b, L = s₁ + ((N * Ω + M) + b) := ⟨L - (s₁ + (N * Ω + M)), by omega⟩
  refine wordProb_le_of_mid_compl hπ0 hπ1 _
    (fun ω => {γ | (∀ i < N, wkAt root par d 1 2 j₀ w₀ (pathOf root par r γ (pathOf root par r ω D₀ s₁) (i * Ω))) ∧
      ¬ estBy root par d k z (pathOf root par r γ (pathOf root par r ω D₀ s₁)) (N * Ω + M)}) ?_
    (fun ω => T.spread_le hn hq hm hj hw₀ hz hzh hk hzr hB hseed hδ0 hδ1 hρ hE hM _)
  intro ω ω₂ ω₃ h
  obtain ⟨h1, hp, h2⟩ := h
  have hsuf : ∀ s, pathOf root par r (Fin.append ω (Fin.append ω₂ ω₃)) D₀ (s₁ + s) =
      pathOf root par r (Fin.append ω₂ ω₃) (pathOf root par r ω D₀ s₁) s :=
    fun s => pathOf_append_suffix ω _ D₀ s
  refine ⟨fun i hi => ?_, fun he => h2 ?_⟩
  · have hiN : i * Ω ≤ N * Ω + M := le_trans (Nat.mul_le_mul_right Ω hi.le) (Nat.le_add_right _ _)
    have := T.wkAt_of_estBy hp (Nat.le_add_right s₁ (i * Ω)) (by omega) j₀ w₀ hw₀r hw₀ h1
    rwa [hsuf, pathOf_append_le_suffix ω₂ ω₃ _ hiN] at this
  · have he' : estBy root par d k z
        (fun u => pathOf root par r (Fin.append ω (Fin.append ω₂ ω₃)) D₀ (s₁ + u)) (N * Ω + M) := by
      simp only [hsuf]
      exact estBy_emb root par d
        (fun u hu => ⟨u, hu, (pathOf_append_le_suffix ω₂ ω₃ _ hu).symm.subset⟩) _ z he
    exact estBy_shift root par d _ s₁ (N * Ω + M) k z he'

/-- The bad event of level `i` of the climb from `x₀`: `par^[i] x₀` is established by step `a₀ + i S`, the path
avoids `persistEv`, and `par^[i + 1] x₀` is not established by step `a₀ + (i + 1) S` (chain of the root). -/
def climbBadEv (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) (x₀ : Fin n) (a₀ S i : ℕ)
    (D₀ : Finset (Fin n)) (L : ℕ) : Set (Fin L → OwnGate root par root) :=
  {γ | estBy root par d (ht x₀ + i) (par^[i] x₀) (pathOf root par root γ D₀) (a₀ + i * S) ∧
    γ ∉ persistEv root par ht d root D₀ L ∧
    ¬ estBy root par d (ht x₀ + i + 1) (par^[i + 1] x₀) (pathOf root par root γ D₀) (a₀ + (i + 1) * S)}

/-- **(K2) Climb.** Chain of the root, `E = #(ownEdges root par root)`, `S = N ((H + 1) E) + M`. If `x₀` (height
`≥ 1`) is established by step `a₀` and the path avoids `persistEv`, the root is established by step
`a₀ + (H - ht x₀) S` except with probability `(H - ht x₀) η`. -/
theorem climb_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hB : ActBig n d ((H + 1) * #(ownEdges root par root)))
    (hseed : Real.exp (-((1 - coefP q) * d)) ≤ 1 / 20)
    {ℓ : ℕ → ℕ} {N M : ℕ} {δ ρ₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hE : ∀ c, c ≠ root → 1 ≤ ht c → (3 / 5 : ℝ) ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
      {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))})
    (hM : ∀ c, c ≠ root → 1 ≤ ht c →
      (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par root)) * M)
    (hρ : ∀ c, c ≠ root → 1 ≤ ht c → ρ₀ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par root))
    {x₀ : Fin n} (hx₀ : 1 ≤ ht x₀) (D₀ : Finset (Fin n)) (a₀ L : ℕ)
    (hL : a₀ + (H - ht x₀) * (N * ((H + 1) * #(ownEdges root par root)) + M) ≤ L) :
    Rqc.wordProb (ownW q root par root) L
        {γ | estBy root par d (ht x₀) x₀ (pathOf root par root γ D₀) a₀ ∧
          γ ∉ persistEv root par ht d root D₀ L ∧
          ¬ estBy root par d H root (pathOf root par root γ D₀)
            (a₀ + (H - ht x₀) * (N * ((H + 1) * #(ownEdges root par root)) + M))} ≤
      ((H - ht x₀ : ℕ) : ℝ) * (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) := by
  classical
  have hπ0 : ∀ x, 0 ≤ ownW q root par root x := ownW_nonneg q root par root
  set E := #(ownEdges root par root) with hEdef
  set S := N * ((H + 1) * E) + M with hS
  have hxH := T.ht_le x₀
  obtain ⟨k₀, hk₀, hk₀r⟩ := T.exists_ht_add_eq x₀
  have hk₀K : H - ht x₀ = k₀ := by omega
  rw [hk₀K] at hL ⊢
  have hhti : ∀ i, i ≤ k₀ → ht (par^[i] x₀) = ht x₀ + i := by
    intro i hi
    rw [T.ht_iterate]
    omega
  -- containment in the union of the level events
  have hsub : {γ : Fin L → OwnGate root par root | estBy root par d (ht x₀) x₀ (pathOf root par root γ D₀) a₀ ∧
        γ ∉ persistEv root par ht d root D₀ L ∧
        ¬ estBy root par d H root (pathOf root par root γ D₀) (a₀ + k₀ * S)} ⊆
      ⋃ i ∈ range k₀, climbBadEv root par ht d x₀ a₀ S i D₀ L := by
    rintro γ ⟨h0, hp, hne⟩
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, mem_range] at hcon
    have key : ∀ i, i ≤ k₀ →
        estBy root par d (ht x₀ + i) (par^[i] x₀) (pathOf root par root γ D₀) (a₀ + i * S) := by
      intro i
      induction i with
      | zero => intro _; simpa using h0
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        by_contra hn'
        exact hcon i (by omega) (show _ ∧ _ ∧ _ from ⟨hprev, hp, by simpa [add_assoc] using hn'⟩)
    have := key k₀ le_rfl
    rw [hk₀, hk₀r] at this
    exact hne this
  have hbad : ∀ i ∈ range k₀, Rqc.wordProb (ownW q root par root) L (climbBadEv root par ht d x₀ a₀ S i D₀ L) ≤
      50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
        d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2)) := by
    intro i hi
    rw [mem_range] at hi
    set j₀ := ht x₀ + i with hj₀
    have hw₀ : ht (par^[i] x₀) = j₀ := hhti i hi.le
    have hz : par^[1] (par^[i] x₀) = par^[i + 1] x₀ := by
      rw [← Function.iterate_add_apply, add_comm]
    have hzh : ht (par^[i + 1] x₀) = j₀ + 1 := by rw [hhti (i + 1) hi]; omega
    have hzr : par^[i + 1] x₀ ∈ darySub par root := by rw [T.darySub_root]; exact mem_univ _
    have hj2 : j₀ + 2 ≤ H + 1 := by omega
    have hB' : ActBig n d ((j₀ + 2) * E) := actBig_mono_compl hB (Nat.mul_le_mul_right E hj2)
    have hseed' : ((1 : ℕ) : ℝ) * Real.exp (-((1 - coefP q) * d / ((1 : ℕ) : ℝ))) ≤ 1 / 20 := by
      simpa using hseed
    have hch : ∀ c ∈ daryChildren root par (par^[i + 1] x₀), c ≠ root ∧ ht c = j₀ := by
      intro c hc
      refine ⟨(mem_daryChildren.1 hc).1, ?_⟩
      have := T.ht_child hc
      omega
    have hρ' : ∀ c ∈ daryChildren root par (par^[i + 1] x₀), ρ₀ ≤ (#(ownEdges root par c) : ℝ) / E := by
      intro c hc
      obtain ⟨hcr, hcj⟩ := hch c hc
      exact hρ c hcr (by omega)
    have hE' : ∀ c ∈ daryChildren root par (par^[i + 1] x₀), (3 / 5 : ℝ) ≤
        Rqc.wordProb (ownW q root par c) (ℓ j₀)
          {γ' | estBy root par d (j₀ + 1 - 1) c (pathOf root par c γ' {c}) (ℓ j₀)} := by
      intro c hc
      obtain ⟨hcr, hcj⟩ := hch c hc
      have := hE c hcr (by omega)
      rw [hcj] at this
      simpa using this
    have hM' : ∀ c ∈ daryChildren root par (par^[i + 1] x₀),
        (ℓ j₀ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / E) * M := by
      intro c hc
      obtain ⟨hcr, hcj⟩ := hch c hc
      have := hM c hcr (by omega)
      rwa [hcj] at this
    have hstep : a₀ + i * S + (N * ((j₀ + 2) * E) + M) ≤ a₀ + (i + 1) * S := by
      have := Nat.mul_le_mul_left N (Nat.mul_le_mul_right E hj2)
      have h3 : N * ((j₀ + 2) * E) + M ≤ S := by rw [hS]; exact Nat.add_le_add_right this M
      have h2 : (i + 1) * S = i * S + S := by ring
      rw [h2]
      omega
    have hL' : a₀ + i * S + (N * ((j₀ + 2) * E) + M) ≤ L := by
      refine hstep.trans (le_trans ?_ hL)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right S hi) a₀
    have hK1 := T.climb_after_le hn hq le_rfl (by omega) hw₀ hz hzh rfl hzr hB' hseed' hδ0 hδ1 hρ' hE' hM' D₀
      (a₀ + i * S) L hL'
    rw [pow_one] at hK1
    refine le_trans (wordProb_mono_compl hπ0 ?_) hK1
    unfold climbBadEv
    rintro γ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun h => h3 (estBy_mono root par d _ hstep _ _ h)⟩
  calc _ ≤ Rqc.wordProb (ownW q root par root) L (⋃ i ∈ range k₀, climbBadEv root par ht d x₀ a₀ S i D₀ L) :=
        wordProb_mono_compl hπ0 hsub
    _ ≤ ∑ i ∈ range k₀, Rqc.wordProb (ownW q root par root) L (climbBadEv root par ht d x₀ a₀ S i D₀ L) :=
        Rqc.wordProb_biUnion_le hπ0 _ _
    _ ≤ ∑ _i ∈ range k₀, (50 * (1 - 9 / 100 * seedSigma q d) ^ N + Real.exp (-(2 * (3 / 100) ^ 2 * d)) +
          d * Real.exp (-(δ ^ 2 * ρ₀ * M / 2))) := sum_le_sum hbad
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end IsDaryTree

end StrongDesign
