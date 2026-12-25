import RqcLean.Probability.IIDPulse
import Designs.Strong.Additive.SecondMoments.Trees.Active.Act
import Designs.Strong.Additive.SecondMoments.Trees.Chain.WordSub

/-!
# Seeding through a path: letters, their masses, and the pathwise pulse

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Active/Act.lean`: the chain of a site `z` runs along own-gate
words of `z`
(letters `OwnGate root par z`, law `ownW q root par z`, `E_z = #(ownEdges root par z)`). Pathwise half of
Lemma 9 ("pulses") of `Notes/13_12_tree_upper_bound_proof.tex` in the local clocks of its Section 10.

## Main definitions (namespace `StrongDesign`)

* `seedTrueOn root par z o`: the own gates of `z` with coin `true` on the edge owned by `o` (both orientations).
* `seedIncE root par z x`: the own edges of `z` with endpoint `x`; `seedFalseAt root par z x`: the own gates of `z` with
  coin `false` on them.
* `seedSigma q d = p / (p + (1 - p) (d + 1))`, `p = coefP q`.

## Main results

* `seed_sum_ownW_filter`, `IsDaryTree.seed_mass_trueOn` (`= 2 p / E_z`), `seed_mass_falseAt` (`= (1 - p) #seedIncE / E_z`),
  `IsDaryTree.seed_card_incE_le` (`≤ 2 (d + 1)`), `IsDaryTree.seed_card_incE_ge` (`≥ 2 d`).
* `seed_mem_stepIn_of_owner_true` (a `true` gate on the edge `{u, v}` with `u` active makes `v` active),
  `seed_mem_stepIn_of_not_false` (an active site stays active unless a `false` gate hits one of its edges).
* `visits_of_pulse` (**the pathwise pulse**): if `v k` is active and the pulse automaton
  `Rqc.pulseStep (seedTrueOn (o ·)) (seedFalseAt (v ·)) M` reads the word from `some k` to `some M`, the chain visits a
  configuration containing `v M`.
* Local runs: `seed_wordTake_self`, `seed_wordTake_wordInit`, `seed_wordTake_append_left`, `seed_localRun_wordTake_succ`,
  `localRun_wordWindow`.
* The path below `z`: `IsDaryTree.seed_iterate_ne_root`, `seed_iterate_mem_darySub`, `IsDaryTree.seed_ht_iterate_eq`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Letters -/

/-- The own gates of `z` with coin `true` on the edge owned by `o`. -/
def seedTrueOn (root : Fin n) (par : Fin n → Fin n) (z o : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.2 = true ∧ g.1.1 ∈ treeEdgesIn root par {o}

/-- The own edges of `z` with endpoint `x`. -/
def seedIncE (root : Fin n) (par : Fin n → Fin n) (z x : Fin n) : Finset (Edge n) :=
  (ownEdges root par z).filter fun e => e.1.1 = x ∨ e.1.2 = x

/-- The own gates of `z` with coin `false` on an edge with endpoint `x`. -/
def seedFalseAt (root : Fin n) (par : Fin n → Fin n) (z x : Fin n) : Finset (OwnGate root par z) :=
  univ.filter fun g => g.1.2 = false ∧ g.1.1 ∈ seedIncE root par z x

/-- `σ = p / (p + (1 - p) (d + 1))`: the probability that a `true` gate on a given edge of a site comes before the
first `false` gate on any of its at most `d + 1` edges. -/
def seedSigma (q d : ℕ) : ℝ := coefP q / (coefP q + (1 - coefP q) * (d + 1))

theorem seed_disjoint_trueOn_falseAt (z o x : Fin n) :
    Disjoint (seedTrueOn root par z o) (seedFalseAt root par z x) := by
  rw [disjoint_left]
  intro g h1 h2
  rw [seedTrueOn, mem_filter] at h1
  rw [seedFalseAt, mem_filter] at h2
  rw [h1.2.1] at h2
  exact Bool.true_eq_false_eq_False h2.2.1

/-! ## Masses -/

/-- The `ownW`-mass of the gates with coin `β` on a set `Es` of own edges. -/
theorem seed_sum_ownW_filter (q : ℕ) (z : Fin n) (β : Bool) {Es : Finset (Edge n)} (hEs : Es ⊆ ownEdges root par z) :
    ∑ g ∈ (univ.filter fun g : OwnGate root par z => g.1.2 = β ∧ g.1.1 ∈ Es), ownW q root par z g =
      coinW q β * #Es / #(ownEdges root par z) := by
  classical
  rw [sum_filter]
  have h := sum_subtype_gate (ownEdges root par z)
    (fun g => if g.2 = β ∧ g.1 ∈ Es then coinW q g.2 / #(ownEdges root par z) else 0)
  simp only [ownW]
  rw [h]
  have h2 : ∀ e ∈ ownEdges root par z, (∑ b : Bool,
      if b = β ∧ e ∈ Es then coinW q b / #(ownEdges root par z) else 0) =
        if e ∈ Es then coinW q β / #(ownEdges root par z) else 0 := by
    intro e _
    rw [Fintype.sum_bool]
    cases β <;> by_cases he : e ∈ Es <;> simp [he]
  rw [sum_congr rfl h2, ← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 hEs, nsmul_eq_mul]
  ring

theorem seed_treeEdgesIn_single_subset {z o : Fin n} (ho : o ∈ darySub par z) :
    treeEdgesIn root par {o} ⊆ ownEdges root par z := by
  intro e he
  obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 he
  rw [mem_singleton] at hx
  subst hx
  exact mem_treeEdgesIn.2 ⟨x, ho, hxo⟩

theorem IsDaryTree.seed_mass_trueOn (T : IsDaryTree d H root par ht) (q : ℕ) {z o : Fin n} (ho : o ∈ darySub par z)
    (hor : o ≠ root) :
    ∑ g ∈ seedTrueOn root par z o, ownW q root par z g = coefP q * 2 / #(ownEdges root par z) := by
  have h := seed_sum_ownW_filter q z true (seed_treeEdgesIn_single_subset (root := root) ho)
  have hc : #(treeEdgesIn root par {o}) = 2 := by
    rw [T.card_treeEdgesIn, erase_eq_of_notMem (by simpa using hor.symm), card_singleton]
  rw [hc] at h
  simp only [coinW, ite_true] at h
  exact_mod_cast h

theorem seed_mass_falseAt (q : ℕ) (z x : Fin n) :
    ∑ g ∈ seedFalseAt root par z x, ownW q root par z g =
      (1 - coefP q) * #(seedIncE root par z x) / #(ownEdges root par z) := by
  have h := seed_sum_ownW_filter q z false (filter_subset (fun e : Edge n => e.1.1 = x ∨ e.1.2 = x)
    (ownEdges root par z))
  simp only [coinW, Bool.false_eq_true, ite_false] at h
  exact h

theorem IsDaryTree.seed_card_incE_le (T : IsDaryTree d H root par ht) {z x : Fin n} (hx : 1 ≤ ht x) :
    #(seedIncE root par z x) ≤ 2 * (d + 1) := by
  refine le_trans (card_le_card ?_) (T.card_incEdges_le hx)
  intro e he
  rw [seedIncE, mem_filter] at he
  obtain ⟨y, -, hyo⟩ := mem_treeEdgesIn.1 he.1
  refine mem_treeEdgesIn.2 ⟨y, ?_, hyo⟩
  rw [mem_insert]
  obtain ⟨hy0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hyo
  · rcases he.2 with h | h
    · exact Or.inl (h1.symm.trans h)
    · exact Or.inr (mem_daryChildren.2 ⟨hy0, h2.symm.trans h⟩)
  · rcases he.2 with h | h
    · exact Or.inr (mem_daryChildren.2 ⟨hy0, h2.symm.trans h⟩)
    · exact Or.inl (h1.symm.trans h)

theorem IsDaryTree.seed_card_incE_ge (T : IsDaryTree d H root par ht) {z x : Fin n} (hxz : x ∈ darySub par z)
    (hx : 1 ≤ ht x) : 2 * d ≤ #(seedIncE root par z x) := by
  have hsub : treeEdgesIn root par (daryChildren root par x) ⊆ seedIncE root par z x := by
    intro e he
    obtain ⟨c, hc, hco⟩ := mem_treeEdgesIn.1 he
    have hcx : par c = x := (mem_daryChildren.1 hc).2
    rw [seedIncE, mem_filter]
    refine ⟨mem_treeEdgesIn.2 ⟨c, child_mem_darySub hxz hc, hco⟩, ?_⟩
    obtain ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := hco
    · exact Or.inr (h2.trans hcx)
    · exact Or.inl (h2.trans hcx)
  have hc := card_le_card hsub
  rw [T.card_treeEdgesIn, erase_eq_of_notMem (fun h => (mem_daryChildren.1 h).1 rfl),
    T.card_daryChildren hx] at hc
  exact hc

/-! ## One gate -/

/-- A `true` gate on the edge `{u, v}` owned by `o`, with `u` active, leaves `v` active. -/
theorem seed_mem_stepIn_of_owner_true {S D : Finset (Fin n)} {e : Edge n} {o u v : Fin n}
    (he : IsOwner root par e o) (huv : (u = o ∧ v = par o) ∨ (u = par o ∧ v = o)) (hu : u ∈ D) (hv : v ∈ S) :
    v ∈ stepIn S D e true := by
  rw [mem_stepIn_owner he hv]
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- An active site stays active unless the gate has coin `false` and the site is an endpoint. -/
theorem seed_mem_stepIn_of_not_false {S D : Finset (Fin n)} {e : Edge n} {β : Bool} {x : Fin n} (hx : x ∈ S)
    (hxD : x ∈ D) (h : ¬(β = false ∧ (e.1.1 = x ∨ e.1.2 = x))) : x ∈ stepIn S D e β := by
  cases β
  · rw [mem_stepIn_iff hx]
    right
    refine ⟨fun hc => h ⟨rfl, ?_⟩, hxD⟩
    rcases hc.2 with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm
  · exact mem_stepIn_true hx hxD

/-! ## The pathwise pulse -/

/-- **The pathwise pulse.** Let `v k`, `v (k + 1)` be the endpoints of the edge owned by `o k` for `k < M`, all
`v k` (`k ≤ M`) in the subtree of `z`. If `v k` is active at `D` and the pulse automaton with `A i = seedTrueOn (o i)`,
`B i = seedFalseAt (v i)` reads `ω` from `some k` to `some M`, then the chain of `z` along `ω` from `D` visits a
configuration containing `v M`. -/
theorem visits_of_pulse {z : Fin n} (v o : ℕ → Fin n) (M : ℕ)
    (hvo : ∀ k < M, (v k = o k ∧ v (k + 1) = par (o k)) ∨ (v k = par (o k) ∧ v (k + 1) = o k))
    (hvS : ∀ k ≤ M, v k ∈ darySub par z) {T : ℕ} (ω : Fin T → OwnGate root par z) :
    ∀ (k : ℕ) (D : Finset (Fin n)), v k ∈ D →
      Rqc.wordRun (Rqc.pulseStep (fun i => seedTrueOn root par z (o i)) (fun i => seedFalseAt root par z (v i)) M)
        (some k) ω = some M →
      Rqc.wordVisits (ownStep root par z) {D | v M ∈ D} D ω := by
  induction T with
  | zero =>
    intro k D hk h
    rw [Rqc.wordRun_zero] at h
    obtain rfl : k = M := Option.some_injective _ h
    exact hk
  | succ T ih =>
    intro k D hk h
    rw [Rqc.wordVisits_succ]
    rw [Rqc.wordRun_succ] at h
    by_cases hkM : M ≤ k
    · have h1 : Rqc.pulseStep (fun i => seedTrueOn root par z (o i)) (fun i => seedFalseAt root par z (v i)) M
          (some k) (ω 0) = some k := by simp only [Rqc.pulseStep, ite_eq_left hkM]
      rw [h1, Rqc.wordRun_pulseStep_done _ _ hkM] at h
      obtain rfl : k = M := Option.some_injective _ h
      exact Or.inl hk
    · have hk' : k < M := not_le.1 hkM
      rw [Rqc.pulseStep_of_lt _ _ hk'] at h
      have hω := (ω 0).2
      by_cases hA : ω 0 ∈ seedTrueOn root par z (o k)
      · rw [ite_eq_left hA] at h
        right
        refine ih (Fin.tail ω) (k + 1) _ ?_ h
        rw [seedTrueOn, mem_filter] at hA
        obtain ⟨-, hβ, he⟩ := hA
        obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 he
        rw [mem_singleton] at hx
        subst hx
        show v (k + 1) ∈ stepIn (darySub par z) D (ω 0).1.1 (ω 0).1.2
        rw [hβ]
        exact seed_mem_stepIn_of_owner_true hxo (hvo k hk') hk (hvS (k + 1) hk')
      · rw [ite_eq_right hA] at h
        by_cases hB : ω 0 ∈ seedFalseAt root par z (v k)
        · rw [ite_eq_left hB, Rqc.wordRun_pulseStep_none] at h
          exact absurd h (by simp)
        · rw [ite_eq_right hB] at h
          right
          refine ih (Fin.tail ω) k _ ?_ h
          show v k ∈ stepIn (darySub par z) D (ω 0).1.1 (ω 0).1.2
          refine seed_mem_stepIn_of_not_false (hvS k hk'.le) hk fun hc => hB ?_
          rw [seedFalseAt, mem_filter, seedIncE, mem_filter]
          exact ⟨mem_univ _, hc.1, hω, hc.2⟩

/-! ## Local runs -/

theorem seed_wordTake_self {α : Type*} {L : ℕ} (γ : Fin L → α) (h : L ≤ L) : wordTake γ L h = γ :=
  funext fun _ => rfl

theorem seed_wordTake_wordInit {α : Type*} {L m t : ℕ} (γ : Fin (L + m) → α) (h : t ≤ L) (h' : t ≤ L + m) :
    wordTake (Rqc.wordInit γ) t h = wordTake γ t h' :=
  funext fun _ => congrArg γ (Fin.ext rfl)

theorem seed_wordTake_append_left {α : Type*} {M M' s : ℕ} (ω : Fin M → α) (ω' : Fin M' → α) (h : s ≤ M)
    (h' : s ≤ M + M') : wordTake (Fin.append ω ω') s h' = wordTake ω s h := by
  funext j
  have : Fin.castLE h' j = Fin.castAdd M' (Fin.castLE h j) := Fin.ext rfl
  simp only [wordTake, this, Fin.append_left]

/-- One more gate. -/
theorem seed_localRun_wordTake_succ {z : Fin n} {L t : ℕ} (γ : Fin L → OwnGate root par z) (h : t + 1 ≤ L)
    (D : Finset (Fin n)) :
    localRun root par z (wordTake γ (t + 1) h) D =
      ownStep root par z (localRun root par z (wordTake γ t (by omega)) D) (γ ⟨t, by omega⟩) := by
  unfold localRun ownStep
  rw [ofFn_wordTake γ Subtype.val (t + 1) h, ofFn_wordTake γ Subtype.val t (by omega),
    take_succ_ofFn _ (by omega), runIn_append]
  rfl

/-- The window of `ω` after position `τ`, run from the configuration at `τ`. -/
theorem localRun_wordWindow {z : Fin n} {L W τ k : ℕ} (γ : Fin (L + W) → OwnGate root par z) (hτ : τ ≤ L)
    (hk : k ≤ W) (D : Finset (Fin n)) :
    localRun root par z (wordTake (Rqc.wordWindow τ hτ γ) k hk)
        (localRun root par z (wordTake γ τ (by omega)) D) =
      localRun root par z (wordTake γ (τ + k) (by omega)) D := by
  rw [← localRun_append]
  congr 1
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · rw [Fin.append_left]
    exact congrArg γ (Fin.ext rfl)
  · rw [Fin.append_right]
    exact congrArg γ (Fin.ext rfl)

/-! ## The path below `z` -/

/-- Below an ancestor `z = par^[m] x` with `ht z = ht x + m`, no `par^[i] x` with `i < m` is the root. -/
theorem IsDaryTree.seed_iterate_ne_root (T : IsDaryTree d H root par ht) {x : Fin n} {m : ℕ}
    (hz : ht (par^[m] x) = ht x + m) {i : ℕ} (hi : i < m) : par^[i] x ≠ root := by
  intro h
  have h1 := T.ht_iterate x i
  have h2 := T.ht_iterate x m
  have h3 := T.ht_le (par^[m] x)
  rw [h, T.ht_root] at h1
  omega

theorem seed_iterate_mem_darySub {x : Fin n} {m i : ℕ} (hi : i ≤ m) : par^[i] x ∈ darySub par (par^[m] x) := by
  refine mem_darySub.2 ⟨m - i, ?_⟩
  rw [← Function.iterate_add_apply]
  congr 1
  omega

theorem IsDaryTree.seed_ht_iterate_eq (T : IsDaryTree d H root par ht) {x : Fin n} {m : ℕ}
    (hz : ht (par^[m] x) = ht x + m) {i : ℕ} (hi : i ≤ m) : ht (par^[i] x) = ht x + i := by
  have h1 := T.ht_iterate x i
  have h2 := T.ht_iterate x m
  have h3 := T.ht_le (par^[m] x)
  omega

end StrongDesign
