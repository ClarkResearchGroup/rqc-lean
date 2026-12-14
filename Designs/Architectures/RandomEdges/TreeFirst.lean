import Architectures.RandomEdges.TreeFirstTerms

/-!
# First life of a seed

Lemma 8 ("first lives") of `Notes/13_12_tree_upper_bound_proof.tex` in the gate version of its Section 10, with two
seeded children. Setting: `T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`, `p = coefP q ≥ 4/5`, a site `z` with
`1 ≤ ht z`, `E_z = #(ownEdges root par z)`. The chain of `z` starts from `{z}` and runs along the real-time word
`rtOwn pat γ` of a class pattern `pat : Fin L → OwnClass z` and class words `γ` of length `L + ℓ`
(`Architectures/RandomEdges/TreeFirstBlock.lean`); for each child `c`, `S c` is a set of words of `ℓ` own gates of
`c` ("the attempt of `c` succeeds").

## Main definitions (namespace `StrongDesign`)

* `FirstSucc S t₀ pat γ`: some child `c` is active in the chain of `z` after `t ≤ t₀` gates, and the `ℓ` letters of
  the class word of `c` starting at the clock of `c` at time `t` (`childBlock pat γ c t`) lie in `S c`.
* `firstLifeProb q S t₀ L ℓ`: its probability, `∑ pat, ∑ γ, firstW q pat γ * 1_{FirstSucc}` (the class pattern
  i.i.d. with law `classRho`, the class words independent i.i.d. with laws `classW`; the real-time word is then
  i.i.d. with law `ownW q root par z`, `IsDaryTree.sum_firstW_rt`).
* `firstA p d = p d / (p d + (1 - p) (d + 1))`, `firstA' p d = p (d - 1) / (p (d - 1) + (1 - p) d)`.

## Main results

* `IsDaryTree.firstLife` (**first life**): for `2 ≤ d`, `E_z ≤ L`, `0 ≤ π` and `π ≤ wordProb (ownW c) ℓ (S c)` for
  every child `c`,
  `a (1 - exp (-d p)) * (π * (1 + a' (1 - exp (-(d - 1) p)) (1 - π))) - 1 / (4 d - 3) ≤ firstLifeProb q S E_z L ℓ`
  with `a = firstA p d`, `a' = firstA' p d`; seeding happens within the first `E_z` gates.
* `IsDaryTree.firstLife_ge`: for `1000 ≤ d` and `3/5 ≤ wordProb (ownW c) ℓ (S c)`: `31/50 ≤ firstLifeProb …`.
* `IsDaryTree.first_pointwise`, `IsDaryTree.first_pointwise_rt`: the pointwise inequality
  `∑ c₁, 1_{ev1 c₁} ξ₁ + ∑ c₁ ∑ c₂ ≠ c₁, 1_{ev1 c₁} 1_{ev2 c₁ c₂} (1 - ξ₁) ξ₂ - ∑ c₁, 1_{ev1 c₁} 1_{evK c₁} ≤
  1_{FirstSucc}`; `IsDaryTree.firstLife_terms` (its expectation), `assemble_children`, `combine_final`.
* `IsDaryTree.firstLife_core`: the same bound with windows `L₁`, `L₂` (`E_z ≤ 2 L₁`, `E_z ≤ 2 L₂`), cap
  `t₀ = L₁ + L₂` and word length `L₁ + L₂ + L₃`.

Proof: `ev1 c₁` (the first relevant gate is a seed of `c₁`, probability `a₀ / r` each), its block `ξ₁`; on
`¬ ξ₁`, `ev2 c₁ c₂` (the first relevant gate off the edge `{z, c₁}` in the next `L₂` gates is a seed of `c₂`) and
its block `ξ₂`, minus `evK c₁` (a failure on `{z, c₁}` comes first). The blocks are independent of the events
(`IsDaryTree.sum_firstW_block`), `ev2` and `evK` are independent of `ev1` (strong Markov at `tau1`), and
`P(evK c₁) ≤ (1 - p) / ((1 - p) + (d - 1) p) ≤ 1 / (4 d - 3)`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- `a = p d / (p d + (1 - p) (d + 1))`. -/
def firstA (p : ℝ) (d : ℕ) : ℝ := p * d / (p * d + (1 - p) * (d + 1))

/-- `a' = p (d - 1) / (p (d - 1) + (1 - p) d)`. -/
def firstA' (p : ℝ) (d : ℕ) : ℝ := p * ((d : ℝ) - 1) / (p * ((d : ℝ) - 1) + (1 - p) * d)

open Classical in
/-- The success event of a first life: some child `c` is active after `t ≤ t₀` gates of the real-time word, and
the block of `c` starting at its clock at `t` lies in `S c`. -/
def FirstSucc {z : Fin n} {L ℓ : ℕ} (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (t₀ : ℕ)
    (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1) : Prop :=
  ∃ (c : ChildOf root par z) (t : ℕ) (ht : t ≤ L), t ≤ t₀ ∧
    c.1 ∈ localRun root par z (wordTake (rtOwn pat γ) t ht) {z} ∧ childBlock pat γ c t ∈ S c.1

open Classical in
/-- The probability of `FirstSucc`. -/
def firstLifeProb (q : ℕ) {z : Fin n} {ℓ : ℕ} (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (t₀ L : ℕ) : ℝ :=
  ∑ pat : Fin L → OwnClass root par z, ∑ γ : (∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1),
    firstW q pat γ * if FirstSucc S t₀ pat γ then 1 else 0

theorem firstW_nonneg (q : ℕ) {z : Fin n} {L N : ℕ} (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin N → ClassGate root par z i.1) : 0 ≤ firstW q pat γ :=
  mul_nonneg (prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => div_nonneg (coinW_nonneg q _) (Nat.cast_nonneg _))

/-! ## The pointwise inequality -/

variable {z : Fin n} {L₁ L₂ L₃ ℓ : ℕ}

theorem indicator_one_le {α : Type*} (S : Set α) (a : α) : S.indicator (fun _ => (1 : ℝ)) a ≤ 1 := by
  by_cases h : a ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; norm_num

theorem indicator_one_nonneg {α : Type*} (S : Set α) (a : α) : 0 ≤ S.indicator (fun _ => (1 : ℝ)) a :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) a

open Classical in
/-- **Pointwise inequality** for the first life, for block indicators `x c t ∈ {0, 1}`. -/
theorem IsDaryTree.first_pointwise (T : IsDaryTree d H root par ht) (W : Fin (L₁ + L₂) → OwnGate root par z)
    (x : ChildOf root par z → ℕ → ℝ) (hx : ∀ c t, x c t = 0 ∨ x c t = 1) :
    (∑ c₁ : ChildOf root par z, (ev1 root par z c₁.1 L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) *
        x c₁ (tau1 W)) +
      (∑ c₁ : ChildOf root par z, ∑ c₂ ∈ univ.erase c₁,
        (ev1 root par z c₁.1 L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) *
          (ev2 root par z c₁.1 c₂.1 L₂).indicator (fun _ => (1 : ℝ)) (win W) *
            ((1 - x c₁ (tau1 W)) * x c₂ (tau1 W + j2 c₁.1 W + 1))) -
      (∑ c₁ : ChildOf root par z, (ev1 root par z c₁.1 L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) *
        (evK root par z c₁.1 L₂).indicator (fun _ => (1 : ℝ)) (win W)) ≤
    if (∃ c : ChildOf root par z, ∃ t, t ≤ L₁ + L₂ ∧ c.1 ∈ chainAt W t ∧ x c t = 1) then 1 else 0 := by
  have hite : (0 : ℝ) ≤ if (∃ c : ChildOf root par z, ∃ t, t ≤ L₁ + L₂ ∧ c.1 ∈ chainAt W t ∧ x c t = 1)
      then 1 else 0 := by split_ifs <;> norm_num
  have hτL := tau1_le W
  by_cases hE : ∃ c₁ : ChildOf root par z, Rqc.wordInit W ∈ ev1 root par z c₁.1 L₁
  · obtain ⟨c₁, h1⟩ := hE
    have hz1 : ∀ c : ChildOf root par z, c ≠ c₁ →
        (ev1 root par z c.1 L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) = 0 := by
      intro c hc
      rw [Set.indicator_of_notMem]
      intro h
      exact hc (Subtype.ext (T.ev1_unique c.2 c₁.2 W h h1))
    rw [sum_eq_single c₁ (fun c _ hc => by rw [hz1 c hc, zero_mul]) (fun h => absurd (mem_univ _) h),
      sum_eq_single c₁ (fun c _ hc => sum_eq_zero fun c₂ _ => by rw [hz1 c hc, zero_mul, zero_mul])
        (fun h => absurd (mem_univ _) h),
      sum_eq_single c₁ (fun c _ hc => by rw [hz1 c hc, zero_mul]) (fun h => absurd (mem_univ _) h),
      Set.indicator_of_mem h1]
    simp only [one_mul]
    have hK0 := indicator_one_nonneg (evK root par z c₁.1 L₂) (win W)
    have hK1 := indicator_one_le (evK root par z c₁.1 L₂) (win W)
    rcases hx c₁ (tau1 W) with h0 | h0
    · -- the first attempt fails
      rw [h0]
      simp only [sub_zero, one_mul, zero_add]
      by_cases hE2 : ∃ c₂ ∈ univ.erase c₁, win W ∈ ev2 root par z c₁.1 c₂.1 L₂
      · obtain ⟨c₂, hc₂, h2⟩ := hE2
        have hne : c₂ ≠ c₁ := ne_of_mem_erase hc₂
        rw [sum_eq_single c₂ (fun c hc hcc => by
            rw [Set.indicator_of_notMem (fun h => hcc (Subtype.ext (T.ev2_unique c₁.2 c.2 c₂.2
              (fun e => ne_of_mem_erase hc (Subtype.ext e)) (fun e => hne (Subtype.ext e)) _ h h2))), zero_mul])
          (fun h => absurd hc₂ h), Set.indicator_of_mem h2, one_mul]
        by_cases hK : win W ∈ evK root par z c₁.1 L₂
        · rw [Set.indicator_of_mem hK]
          rcases hx c₂ (tau1 W + j2 c₁.1 W + 1) with h | h <;> rw [h] <;> linarith
        · rw [Set.indicator_of_notMem hK, sub_zero]
          rcases hx c₂ (tau1 W + j2 c₁.1 W + 1) with h | h
          · rw [h]; exact hite
          · obtain ⟨hj, hmem⟩ := T.mem_chainAt_ev2 c₁.2 c₂.2 (fun e => hne (Subtype.ext e)) W h1 h2 hK
            rw [ite_eq_left ⟨c₂, _, by omega, hmem, h⟩]
            exact h.le
      · rw [sum_eq_zero fun c₂ hc₂ => by
          rw [Set.indicator_of_notMem (fun h => hE2 ⟨c₂, hc₂, h⟩), zero_mul]]
        linarith
    · -- the first attempt succeeds
      rw [h0, ite_eq_left ⟨c₁, tau1 W, by omega, mem_chainAt_ev1 c₁.2 W h1, h0⟩]
      simp only [sub_self, zero_mul, mul_zero, sum_const_zero, add_zero]
      linarith
  · have hz1 : ∀ c : ChildOf root par z,
        (ev1 root par z c.1 L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) = 0 :=
      fun c => Set.indicator_of_notMem (fun h => hE ⟨c, h⟩) _
    simp only [hz1, zero_mul, sum_const_zero, add_zero, sub_zero]
    exact hite

open Classical in
/-- The pointwise inequality along the real-time word, with the blocks of the class words. -/
theorem IsDaryTree.first_pointwise_rt (T : IsDaryTree d H root par ht)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (pat : Fin (L₁ + L₂ + L₃) → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L₁ + L₂ + L₃ + ℓ) → ClassGate root par z i.1) :
    (∑ c₁ : ChildOf root par z, g1 c₁.1 (rtOwn pat γ) *
        (S c₁.1).indicator (fun _ => (1 : ℝ)) (childBlock pat γ c₁ (tau1 (Rqc.wordInit (rtOwn pat γ))))) +
      (∑ c₁ : ChildOf root par z, ∑ c₂ ∈ univ.erase c₁, g2 c₁.1 c₂.1 (rtOwn pat γ) *
          ((1 - (S c₁.1).indicator (fun _ => (1 : ℝ))
              (childBlock pat γ c₁ (tau1 (Rqc.wordInit (rtOwn pat γ))))) *
            (S c₂.1).indicator (fun _ => (1 : ℝ)) (childBlock pat γ c₂
              (tau1 (Rqc.wordInit (rtOwn pat γ)) + j2 c₁.1 (Rqc.wordInit (rtOwn pat γ)) + 1)))) -
      (∑ c₁ : ChildOf root par z, gK c₁.1 (rtOwn pat γ)) ≤
    if FirstSucc S (L₁ + L₂) pat γ then 1 else 0 := by
  let x : ChildOf root par z → ℕ → ℝ := fun c t => (S c.1).indicator (fun _ => (1 : ℝ)) (childBlock pat γ c t)
  have hx : ∀ c t, x c t = 0 ∨ x c t = 1 := by
    intro c t
    by_cases h : childBlock pat γ c t ∈ S c.1
    · right; exact Set.indicator_of_mem h _
    · left; exact Set.indicator_of_notMem h _
  have h := T.first_pointwise (Rqc.wordInit (rtOwn pat γ)) x hx
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · rfl
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      obtain ⟨c, t, ht, hmem, hxt⟩ := h1
      apply h2
      refine ⟨c, t, by omega, ht, ?_, ?_⟩
      · rw [localRun_eq_chainAt, ← chainAt_wordInit (rtOwn pat γ) ht]
        exact hmem
      · by_contra hS
        have : x c t = 0 := Set.indicator_of_notMem hS _
        rw [this] at hxt
        exact zero_ne_one hxt
    · norm_num
    · exact le_rfl

/-! ## Probabilities of the events -/

theorem IsDaryTree.card_pos_ownEdges (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (z : Fin n) :
    (0 : ℝ) < #(ownEdges root par z) := by
  exact_mod_cast (T.ownEdges_nonempty hn z).card_pos

theorem coefP_lt_one (q : ℕ) : coefP q < 1 := by
  unfold coefP
  rw [div_lt_one (by positivity)]
  linarith

/-- `P(ev1 c) = (2 p / E) / r * (1 - (1 - r) ^ L₁)`, `r = m(relG)`. -/
theorem IsDaryTree.prob_ev1 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (hq : 2 ≤ q) {c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c L₁) =
      2 * coefP q / #(ownEdges root par z) / (∑ g ∈ relG root par z, ownW q root par z g) *
        (1 - (1 - ∑ g ∈ relG root par z, ownW q root par z g) ^ L₁) := by
  have hsum : ∑ g ∈ seedG root par z c, ownW q root par z g +
      ∑ g ∈ relG root par z \ seedG root par z c, ownW q root par z g =
        ∑ g ∈ relG root par z, ownW q root par z g := by
    rw [← sum_union Finset.disjoint_sdiff, union_ev1 hc]
  have hE := T.card_pos_ownEdges hn z
  have hp := StrongDesign.coefP_ge q hq
  have hpos : 0 < ∑ g ∈ seedG root par z c, ownW q root par z g +
      ∑ g ∈ relG root par z \ seedG root par z c, ownW q root par z g := by
    have h1 : 0 < ∑ g ∈ seedG root par z c, ownW q root par z g := by
      rw [T.mass_seedG q hc]; positivity
    linarith [mass_nonneg q z (relG root par z \ seedG root par z c)]
  rw [ev1, Rqc.wordProb_firstIn (T.sum_ownW hn q z) Finset.disjoint_sdiff hpos, sub_sub, hsum,
    T.mass_seedG q hc]

/-- `P(ev2 c₁ c₂) = (2 p / E) / r' * (1 - (1 - r') ^ L₂)`, `r' = m(relOff c₁)`. -/
theorem IsDaryTree.prob_ev2 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (hq : 2 ≤ q) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z) (hne : c₂ ≠ c₁) :
    Rqc.wordProb (ownW q root par z) L₂ (ev2 root par z c₁ c₂ L₂) =
      2 * coefP q / #(ownEdges root par z) / (∑ g ∈ relOff root par z c₁, ownW q root par z g) *
        (1 - (1 - ∑ g ∈ relOff root par z c₁, ownW q root par z g) ^ L₂) := by
  have hsum : ∑ g ∈ seedG root par z c₂, ownW q root par z g +
      ∑ g ∈ relOff root par z c₁ \ seedG root par z c₂, ownW q root par z g =
        ∑ g ∈ relOff root par z c₁, ownW q root par z g := by
    rw [← sum_union Finset.disjoint_sdiff, T.union_ev2 hc₁ hc₂ hne]
  have hE := T.card_pos_ownEdges hn z
  have hp := StrongDesign.coefP_ge q hq
  have hpos : 0 < ∑ g ∈ seedG root par z c₂, ownW q root par z g +
      ∑ g ∈ relOff root par z c₁ \ seedG root par z c₂, ownW q root par z g := by
    have h1 : 0 < ∑ g ∈ seedG root par z c₂, ownW q root par z g := by
      rw [T.mass_seedG q hc₂]; positivity
    linarith [mass_nonneg q z (relOff root par z c₁ \ seedG root par z c₂)]
  rw [ev2, Rqc.wordProb_firstIn (T.sum_ownW hn q z) Finset.disjoint_sdiff hpos, sub_sub, hsum,
    T.mass_seedG q hc₂]

theorem disjoint_falseG_relOff {c : Fin n} : Disjoint (falseG root par z c) (relOff root par z c) := by
  rw [disjoint_left]
  intro g h h'
  rw [relOff, mem_sdiff] at h'
  exact h'.2 (mem_union_right _ h)

/-- `P(evK c₁) ≤ (2 (1 - p) / E) / (2 (1 - p) / E + r')`. -/
theorem IsDaryTree.prob_evK_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {c₁ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) :
    Rqc.wordProb (ownW q root par z) L₂ (evK root par z c₁ L₂) ≤
      2 * (1 - coefP q) / #(ownEdges root par z) /
        (2 * (1 - coefP q) / #(ownEdges root par z) + ∑ g ∈ relOff root par z c₁, ownW q root par z g) := by
  have hE := T.card_pos_ownEdges hn z
  have hp := coefP_lt_one q
  have hmf : 0 < ∑ g ∈ falseG root par z c₁, ownW q root par z g := by
    rw [T.mass_falseG q hc₁]
    have : 0 < 1 - coefP q := by linarith
    positivity
  have hpos : 0 < ∑ g ∈ falseG root par z c₁, ownW q root par z g +
      ∑ g ∈ relOff root par z c₁, ownW q root par z g := by
    linarith [mass_nonneg q z (relOff root par z c₁)]
  have hle1 : ∑ g ∈ falseG root par z c₁, ownW q root par z g +
      ∑ g ∈ relOff root par z c₁, ownW q root par z g ≤ 1 := by
    rw [← sum_union disjoint_falseG_relOff]
    exact mass_le_one T hn q z _
  rw [evK, Rqc.wordProb_firstIn (T.sum_ownW hn q z) disjoint_falseG_relOff hpos, T.mass_falseG q hc₁]
  rw [T.mass_falseG q hc₁] at hle1 hpos
  have hpow : 0 ≤ (1 - 2 * (1 - coefP q) / #(ownEdges root par z) -
      ∑ g ∈ relOff root par z c₁, ownW q root par z g) ^ L₂ := pow_nonneg (by linarith) _
  have hr : 0 ≤ 2 * (1 - coefP q) / #(ownEdges root par z) /
      (2 * (1 - coefP q) / #(ownEdges root par z) + ∑ g ∈ relOff root par z c₁, ownW q root par z g) :=
    div_nonneg (by have : 0 ≤ 1 - coefP q := by linarith
                   positivity) hpos.le
  nlinarith

/-! ## Real-number bounds -/

/-- `(1 - r) ^ L ≤ exp (-c)` when `0 ≤ y ≤ r ≤ 1` and `c ≤ y L`. -/
theorem one_sub_pow_le_exp {y r c : ℝ} {L : ℕ} (hyr : y ≤ r) (hr : r ≤ 1)
    (hc : c ≤ y * L) : (1 - r) ^ L ≤ Real.exp (-c) := by
  calc (1 - r) ^ L ≤ (1 - y) ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
    _ ≤ (Real.exp (-y)) ^ L := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)]) L
    _ = Real.exp (-(y * L)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)

/-- The assembly over the children: `∑ c₁ [p₁ π₁ + ∑ c₂ ≠ c₁ p₁ p₂ (1 - π₁) π₂ - p₁ K₁]
`≥ d p₁ (π + (1 - π) π (d - 1) p₂) - d p₁ κ`. -/
theorem assemble_children {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (hcard : Fintype.card ι = d)
    (hd : 1 ≤ d) {p₁ p₂ κ π : ℝ} (πc K : ι → ℝ) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hp₂1 : ((d : ℝ) - 1) * p₂ ≤ 1) (hπ0 : 0 ≤ π) (hπ : ∀ c, π ≤ πc c) (hπ1 : ∀ c, πc c ≤ 1)
    (hK : ∀ c, K c ≤ κ) :
    (d : ℝ) * p₁ * (π + (1 - π) * π * (((d : ℝ) - 1) * p₂)) - (d : ℝ) * p₁ * κ ≤
      ∑ c₁, p₁ * πc c₁ + ∑ c₁, ∑ c₂ ∈ univ.erase c₁, p₁ * p₂ * ((1 - πc c₁) * πc c₂) - ∑ c₁, p₁ * K c₁ := by
  have hcard' : ∀ c₁ : ι, ((univ.erase c₁).card : ℝ) = (d : ℝ) - 1 := by
    intro c₁
    rw [card_erase_of_mem (mem_univ _), card_univ, hcard]
    push_cast [Nat.cast_sub hd]
    ring
  have hterm : ∀ c₁ : ι, p₁ * (π + (1 - π) * π * (((d : ℝ) - 1) * p₂)) - p₁ * κ ≤
      p₁ * πc c₁ + ∑ c₂ ∈ univ.erase c₁, p₁ * p₂ * ((1 - πc c₁) * πc c₂) - p₁ * K c₁ := by
    intro c₁
    have h1 : ∑ c₂ ∈ univ.erase c₁, p₁ * p₂ * ((1 - πc c₁) * π) ≤
        ∑ c₂ ∈ univ.erase c₁, p₁ * p₂ * ((1 - πc c₁) * πc c₂) := by
      refine sum_le_sum fun c₂ _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp₁ hp₂)
      exact mul_le_mul_of_nonneg_left (hπ c₂) (by linarith [hπ1 c₁])
    rw [sum_const, nsmul_eq_mul, hcard'] at h1
    have hY : ((d : ℝ) - 1) * p₂ * π ≤ 1 := by
      have := hπ1 c₁
      have h2 : π ≤ 1 := (hπ c₁).trans this
      nlinarith
    have hY0 : 0 ≤ ((d : ℝ) - 1) * p₂ * π := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ (d : ℝ) - 1 := by linarith
      positivity
    have h3 : π + (1 - π) * π * (((d : ℝ) - 1) * p₂) ≤ πc c₁ + (1 - πc c₁) * (((d : ℝ) - 1) * p₂ * π) := by
      nlinarith [hπ c₁]
    have h4 := mul_le_mul_of_nonneg_left h3 hp₁
    have h5 := mul_le_mul_of_nonneg_left (hK c₁) hp₁
    nlinarith
  have hsum := sum_le_sum fun c₁ (_ : c₁ ∈ (univ : Finset ι)) => hterm c₁
  rw [sum_const, card_univ, hcard, nsmul_eq_mul, sum_sub_distrib, sum_add_distrib] at hsum
  linarith

theorem sum3_comm {P G ι : Type*} [Fintype P] [Fintype G] (s : Finset ι) (F : P → G → ι → ℝ) :
    ∑ p, ∑ g, ∑ c ∈ s, F p g c = ∑ c ∈ s, ∑ p, ∑ g, F p g c :=
  (sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Rearranging the three terms of the pointwise inequality. -/
theorem sum_rearr {P G ι : Type*} [Fintype P] [Fintype G] [Fintype ι] (w : P → G → ℝ) (A : ι → P → G → ℝ)
    (s : ι → Finset ι) (B : ι → ι → P → G → ℝ) (C : ι → P → G → ℝ) :
    ∑ p, ∑ g, w p g * ((∑ c, A c p g) + (∑ c, ∑ c' ∈ s c, B c c' p g) - ∑ c, C c p g) =
      ∑ c, ∑ p, ∑ g, w p g * A c p g + ∑ c, ∑ c' ∈ s c, ∑ p, ∑ g, w p g * B c c' p g -
        ∑ c, ∑ p, ∑ g, w p g * C c p g := by
  simp only [mul_sub, mul_add, Finset.mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [sum3_comm univ (fun p g c => w p g * A c p g), sum3_comm univ (fun p g c => w p g * C c p g),
    sum3_comm univ (fun p g c => ∑ c' ∈ s c, w p g * B c c' p g)]
  congr 2
  exact sum_congr rfl fun c _ => sum3_comm (s c) (fun p g c' => w p g * B c c' p g)

/-! ## The constants -/

theorem firstA_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) : 0 ≤ firstA p d := by
  unfold firstA
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem firstA'_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (hd : 1 ≤ d) : 0 ≤ firstA' p d := by
  unfold firstA'
  have : 0 ≤ 1 - p := by linarith
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ (d : ℝ) - 1 := by linarith
  positivity

/-- A ratio times a tail. -/
theorem ratio_tail {a y r R c : ℝ} {L : ℕ} (hy : 0 < y) (hyr : y ≤ r) (hrR : r ≤ R) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ y * L) (ha0 : 0 ≤ a) (haR : a * R ≤ y) :
    a * (1 - Real.exp (-c)) ≤ y / r * (1 - (1 - r) ^ L) ∧ 0 ≤ y / r * (1 - (1 - r) ^ L) ∧
      y / r * (1 - (1 - r) ^ L) ≤ 1 := by
  have hr : 0 < r := lt_of_lt_of_le hy hyr
  have hpow0 : 0 ≤ (1 - r) ^ L := pow_nonneg (by linarith) _
  have hpow1 : (1 - r) ^ L ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hyr' : y / r ≤ 1 := (div_le_one hr).2 hyr
  have hyr0 : 0 ≤ y / r := by positivity
  have har : a ≤ y / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  have hexp : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ht := one_sub_pow_le_exp (L := L) hyr hr1 hc
  refine ⟨mul_le_mul har (by linarith) (by linarith) hyr0, mul_nonneg hyr0 (by linarith), ?_⟩
  nlinarith

/-- The probability of `ev1 c` (the same for all children). -/
def firstP1 (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (L₁ : ℕ) : ℝ :=
  2 * coefP q / #(ownEdges root par z) / (∑ g ∈ relG root par z, ownW q root par z g) *
    (1 - (1 - ∑ g ∈ relG root par z, ownW q root par z g) ^ L₁)

/-- The probability of `ev2 c₁ c₂` (the same for all `c₂ ≠ c₁`). -/
def firstP2 (q : ℕ) (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (L₂ : ℕ) : ℝ :=
  2 * coefP q / #(ownEdges root par z) /
      (∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z)) *
    (1 - (1 - (∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z))) ^ L₂)

theorem IsDaryTree.prob_ev1_eq (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (c : ChildOf root par z) :
    Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c.1 L₁) = firstP1 q root par z L₁ :=
  T.prob_ev1 hn q hq c.2

theorem IsDaryTree.prob_ev2_eq (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (c₁ c₂ : ChildOf root par z) (hne : c₂ ≠ c₁) :
    Rqc.wordProb (ownW q root par z) L₂ (ev2 root par z c₁.1 c₂.1 L₂) = firstP2 q root par z L₂ := by
  rw [T.prob_ev2 hn q hq c₁.2 c₂.2 (fun e => hne (Subtype.ext e)), T.mass_relOff q c₁.2]
  rfl

theorem IsDaryTree.mass_relG_le (T : IsDaryTree d H root par ht) (q : ℕ) (hz : 1 ≤ ht z) :
    ∑ g ∈ relG root par z, ownW q root par z g ≤
      2 * (coefP q * d + (1 - coefP q) * (d + 1)) / #(ownEdges root par z) := by
  rw [T.mass_relG q hz]
  have h := T.mass_killG_le q hz
  have : 2 * (coefP q * d + (1 - coefP q) * (d + 1)) / (#(ownEdges root par z) : ℝ) =
      2 * d * coefP q / #(ownEdges root par z) + (2 * d + 2) * (1 - coefP q) / #(ownEdges root par z) := by ring
  rw [this]; linarith

theorem IsDaryTree.mass_relG_ge (T : IsDaryTree d H root par ht) (q : ℕ) (hz : 1 ≤ ht z) :
    2 * d * coefP q / #(ownEdges root par z) ≤ ∑ g ∈ relG root par z, ownW q root par z g := by
  rw [T.mass_relG q hz]
  linarith [mass_nonneg q z (killG root par z)]

theorem IsDaryTree.mass_relOff_ge (T : IsDaryTree d H root par ht) (q : ℕ) (hz : 1 ≤ ht z) {c : Fin n}
    (hc : c ∈ daryChildren root par z) :
    2 * ((d : ℝ) - 1) * coefP q / #(ownEdges root par z) ≤
      ∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z) := by
  rw [T.mass_relG q hz]
  have h : ∑ g ∈ falseG root par z c, ownW q root par z g ≤ ∑ g ∈ killG root par z, ownW q root par z g :=
    sum_le_sum_of_subset_of_nonneg falseG_subset_killG fun g _ _ => ownW_nonneg q root par z g
  rw [T.mass_falseG q hc] at h
  have : 2 * ((d : ℝ) - 1) * coefP q / #(ownEdges root par z) =
      2 * d * coefP q / #(ownEdges root par z) + 2 * (1 - coefP q) / #(ownEdges root par z) -
        2 / #(ownEdges root par z) := by ring
  rw [this]; linarith

theorem IsDaryTree.mass_relOff_le (T : IsDaryTree d H root par ht) (q : ℕ) (hz : 1 ≤ ht z) :
    ∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z) ≤
      2 * (coefP q * ((d : ℝ) - 1) + (1 - coefP q) * d) / #(ownEdges root par z) := by
  have h := T.mass_relG_le q hz
  have : 2 * (coefP q * ((d : ℝ) - 1) + (1 - coefP q) * d) / (#(ownEdges root par z) : ℝ) =
      2 * (coefP q * d + (1 - coefP q) * (d + 1)) / #(ownEdges root par z) - 2 / #(ownEdges root par z) := by
    ring
  rw [this]; linarith

/-- `a (1 - exp (-d p)) ≤ d P(ev1) ≤ 1`. -/
theorem IsDaryTree.firstP1_bound (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hz : 1 ≤ ht z) (hL₁ : #(ownEdges root par z) ≤ 2 * L₁) :
    firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) ≤ (d : ℝ) * firstP1 q root par z L₁ ∧
      0 ≤ firstP1 q root par z L₁ ∧ (d : ℝ) * firstP1 q root par z L₁ ≤ 1 := by
  have hE := T.card_pos_ownEdges hn z
  have hp := StrongDesign.coefP_ge q hq
  have hp1 := coefP_lt_one q
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : (#(ownEdges root par z) : ℝ) ≤ 2 * L₁ := by exact_mod_cast hL₁
  have hden : 0 < coefP q * d + (1 - coefP q) * (d + 1) := by
    have : 0 < 1 - coefP q := by linarith
    positivity
  have hid : firstA (coefP q) d * (2 * (coefP q * d + (1 - coefP q) * (d + 1)) / #(ownEdges root par z)) =
      (d : ℝ) * (2 * coefP q / #(ownEdges root par z)) := by
    unfold firstA; field_simp
  have hc : (d : ℝ) * coefP q ≤ (d : ℝ) * (2 * coefP q / #(ownEdges root par z)) * L₁ := by
    have e : (d : ℝ) * (2 * coefP q / #(ownEdges root par z)) * L₁ =
        ((d : ℝ) * coefP q) * (2 * L₁ / #(ownEdges root par z)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hE).2 hL)
  have h := ratio_tail (a := firstA (coefP q) d) (L := L₁) (by positivity)
    (by have := T.mass_relG_ge q hz
        have e : (d : ℝ) * (2 * coefP q / #(ownEdges root par z)) = 2 * d * coefP q / #(ownEdges root par z) := by
          ring
        linarith) (T.mass_relG_le q hz)
    (mass_le_one T hn q z _) (by positivity) hc (firstA_nonneg (by linarith) hp1.le d) (le_of_eq hid)
  have he : (d : ℝ) * firstP1 q root par z L₁ = (d : ℝ) * (2 * coefP q / #(ownEdges root par z)) /
      (∑ g ∈ relG root par z, ownW q root par z g) *
        (1 - (1 - ∑ g ∈ relG root par z, ownW q root par z g) ^ L₁) := by
    unfold firstP1; ring
  rw [he]
  refine ⟨h.1, ?_, h.2.2⟩
  have : 0 ≤ (d : ℝ) * firstP1 q root par z L₁ := by rw [he]; exact h.2.1
  exact not_lt.mp fun h => absurd this (not_le.2 (mul_neg_of_pos_of_neg (by linarith) h))

/-- `a' (1 - exp (-(d - 1) p)) ≤ (d - 1) P(ev2) ≤ 1`. -/
theorem IsDaryTree.firstP2_bound (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hz : 1 ≤ ht z) (hL₂ : #(ownEdges root par z) ≤ 2 * L₂) :
    firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) ≤
        ((d : ℝ) - 1) * firstP2 q root par z L₂ ∧
      0 ≤ firstP2 q root par z L₂ ∧ ((d : ℝ) - 1) * firstP2 q root par z L₂ ≤ 1 := by
  have hE := T.card_pos_ownEdges hn z
  have hp := StrongDesign.coefP_ge q hq
  have hp1 := coefP_lt_one q
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 0 < (d : ℝ) - 1 := by linarith
  have hL : (#(ownEdges root par z) : ℝ) ≤ 2 * L₂ := by exact_mod_cast hL₂
  have hden : 0 < coefP q * ((d : ℝ) - 1) + (1 - coefP q) * d := by
    have : 0 < 1 - coefP q := by linarith
    positivity
  have hden2 : coefP q * ((d : ℝ) - 1) + (d : ℝ) * (1 - coefP q) ≠ 0 := by
    have : (d : ℝ) * (1 - coefP q) = (1 - coefP q) * d := mul_comm _ _
    linarith
  have hid : firstA' (coefP q) d * (2 * (coefP q * ((d : ℝ) - 1) + (1 - coefP q) * d) / #(ownEdges root par z)) =
      ((d : ℝ) - 1) * (2 * coefP q / #(ownEdges root par z)) := by
    unfold firstA'; field_simp
  have hc : ((d : ℝ) - 1) * coefP q ≤ ((d : ℝ) - 1) * (2 * coefP q / #(ownEdges root par z)) * L₂ := by
    have e : ((d : ℝ) - 1) * (2 * coefP q / #(ownEdges root par z)) * L₂ =
        (((d : ℝ) - 1) * coefP q) * (2 * L₂ / #(ownEdges root par z)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hE).2 hL)
  obtain ⟨c, hc'⟩ : (daryChildren root par z).Nonempty := by
    rw [← card_pos, T.card_daryChildren hz]; omega
  have hr1 : ∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z) ≤ 1 := by
    have := mass_le_one T hn q z (relG root par z)
    have : 0 < 2 / (#(ownEdges root par z) : ℝ) := by positivity
    linarith
  have h := ratio_tail (a := firstA' (coefP q) d) (L := L₂) (by positivity)
    (by have := T.mass_relOff_ge q hz hc'
        have e : ((d : ℝ) - 1) * (2 * coefP q / #(ownEdges root par z)) =
            2 * ((d : ℝ) - 1) * coefP q / #(ownEdges root par z) := by ring
        linarith) (T.mass_relOff_le q hz)
    hr1 (by positivity) hc (firstA'_nonneg (by linarith) hp1.le (by omega)) (le_of_eq hid)
  have he : ((d : ℝ) - 1) * firstP2 q root par z L₂ = ((d : ℝ) - 1) * (2 * coefP q / #(ownEdges root par z)) /
      (∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z)) *
        (1 - (1 - (∑ g ∈ relG root par z, ownW q root par z g - 2 / #(ownEdges root par z))) ^ L₂) := by
    unfold firstP2; ring
  rw [he]
  refine ⟨h.1, ?_, h.2.2⟩
  have : 0 ≤ ((d : ℝ) - 1) * firstP2 q root par z L₂ := by rw [he]; exact h.2.1
  exact not_lt.mp fun h => absurd this (not_le.2 (mul_neg_of_pos_of_neg hD1 h))

/-- `P(evK c₁) ≤ 1 / (4 d - 3)`. -/
theorem IsDaryTree.prob_evK_le' (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 2 ≤ d) (hz : 1 ≤ ht z) (c₁ : ChildOf root par z) :
    Rqc.wordProb (ownW q root par z) L₂ (evK root par z c₁.1 L₂) ≤ 1 / (4 * (d : ℝ) - 3) := by
  refine (T.prob_evK_le hn q c₁.2).trans ?_
  rw [T.mass_relOff q c₁.2]
  have hE := T.card_pos_ownEdges hn z
  have hp := StrongDesign.coefP_ge q hq
  have hp1 := coefP_lt_one q
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlow := T.mass_relOff_ge q hz c₁.2
  have h1p : 0 < 1 - coefP q := by linarith
  have h1 : 0 < 2 * (1 - coefP q) / (#(ownEdges root par z) : ℝ) := by positivity
  have h0 : 0 ≤ 2 * ((d : ℝ) - 1) * coefP q / #(ownEdges root par z) := by
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    have : 0 ≤ coefP q := by linarith
    positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith), one_mul]
  have h2 : 2 * (1 - coefP q) / (#(ownEdges root par z) : ℝ) * (4 * (d - 1)) ≤
      2 * ((d : ℝ) - 1) * coefP q / #(ownEdges root par z) := by
    have : 2 * (1 - coefP q) / (#(ownEdges root par z) : ℝ) * (4 * (d - 1)) =
        2 * ((d : ℝ) - 1) * (4 * (1 - coefP q)) / #(ownEdges root par z) := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ hE.le
    have : 0 ≤ (d : ℝ) - 1 := by linarith
    nlinarith
  nlinarith

/-! ## The first-life lemma -/

/-- The bound by the three terms. -/
theorem IsDaryTree.firstLife_terms (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) :
    ∑ c₁ : ChildOf root par z, firstP1 q root par z L₁ * Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1) +
      ∑ c₁ : ChildOf root par z, ∑ c₂ ∈ univ.erase c₁, firstP1 q root par z L₁ * firstP2 q root par z L₂ *
        ((1 - Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1)) * Rqc.wordProb (ownW q root par c₂.1) ℓ (S c₂.1)) -
      ∑ c₁ : ChildOf root par z,
        firstP1 q root par z L₁ * Rqc.wordProb (ownW q root par z) L₂ (evK root par z c₁.1 L₂) ≤
      firstLifeProb (z := z) (ℓ := ℓ) q S (L₁ + L₂) (L₁ + L₂ + L₃) := by
  unfold firstLifeProb
  refine le_trans (le_of_eq ?_) (sum_le_sum fun pat _ => sum_le_sum fun γ _ =>
    mul_le_mul_of_nonneg_left (T.first_pointwise_rt S pat γ) (firstW_nonneg q pat γ))
  rw [sum_rearr]
  congr 1
  congr 1
  · exact sum_congr rfl fun c₁ _ => by rw [T.term1 hn q S c₁, T.prob_ev1_eq hn hq c₁]
  · exact sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ hc₂ => by
      rw [T.term2 hn q S c₁ c₂ (ne_of_mem_erase hc₂), T.prob_ev1_eq hn hq c₁,
        T.prob_ev2_eq hn hq c₁ c₂ (ne_of_mem_erase hc₂)]
  · exact sum_congr rfl fun c₁ _ => by rw [T.termK hn q c₁, T.prob_ev1_eq hn hq c₁]

/-- The final real-number step. -/
theorem combine_final {S A₁ Y A₂ π κ : ℝ} (hA₁ : A₁ ≤ S) (hS1 : S ≤ 1) (hA₂ : A₂ ≤ Y) (hA₂0 : 0 ≤ A₂)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hκ : 0 ≤ κ) (hS0 : 0 ≤ S) :
    A₁ * (π * (1 + A₂ * (1 - π))) - κ ≤ S * (π + (1 - π) * π * Y) - S * κ := by
  have hX0 : 0 ≤ π * (1 + A₂ * (1 - π)) := by
    have : 0 ≤ A₂ * (1 - π) := mul_nonneg hA₂0 (by linarith)
    positivity
  have hX : π * (1 + A₂ * (1 - π)) ≤ π + (1 - π) * π * Y := by
    nlinarith [mul_nonneg hπ0 (sub_nonneg.2 hπ1)]
  have h1 := mul_le_mul_of_nonneg_right hA₁ hX0
  have h2 := mul_le_mul_of_nonneg_left hX hS0
  have h3 : S * κ ≤ κ := by nlinarith
  linarith

open Classical in
/-- **First life**, with windows `L₁`, `L₂`, seeding cap `L₁ + L₂` and word length `L₁ + L₂ + L₃`. -/
theorem IsDaryTree.firstLife_core (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hz : 1 ≤ ht z) (hL₁ : #(ownEdges root par z) ≤ 2 * L₁) (hL₂ : #(ownEdges root par z) ≤ 2 * L₂)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ : ∀ c ∈ daryChildren root par z, π ≤ Rqc.wordProb (ownW q root par c) ℓ (S c)) :
    firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) *
        (π * (1 + firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) * (1 - π))) -
        1 / (4 * (d : ℝ) - 3) ≤
      firstLifeProb (z := z) (ℓ := ℓ) q S (L₁ + L₂) (L₁ + L₂ + L₃) := by
  have hterms := T.firstLife_terms (z := z) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hn hq S
  obtain ⟨hA1, hP10, hP11⟩ := T.firstP1_bound hn hq hd hz hL₁
  obtain ⟨hA2, hP20, hP21⟩ := T.firstP2_bound hn hq hd hz hL₂
  have hp := StrongDesign.coefP_ge q hq
  have hp1 := coefP_lt_one q
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c₀, hc₀⟩ : (daryChildren root par z).Nonempty := by
    rw [← card_pos, T.card_daryChildren hz]; omega
  have hπ1 : π ≤ 1 :=
    (hπ c₀ hc₀).trans (Rqc.wordProb_le_one (ownW_nonneg q root par c₀) (T.sum_ownW hn q c₀) _)
  have hcard : Fintype.card (ChildOf root par z) = d := by
    rw [Fintype.card_coe, T.card_daryChildren hz]
  have hass := assemble_children (ι := ChildOf root par z) d hcard (by omega)
    (fun c => Rqc.wordProb (ownW q root par c.1) ℓ (S c.1))
    (fun c => Rqc.wordProb (ownW q root par z) L₂ (evK root par z c.1 L₂)) hP10 hP20 hP21 hπ0
    (fun c => hπ c.1 c.2)
    (fun c => Rqc.wordProb_le_one (ownW_nonneg q root par c.1) (T.sum_ownW hn q c.1) _)
    (fun c => T.prob_evK_le' hn hq hd hz c)
  have he2 : 0 ≤ 1 - Real.exp (-(((d : ℝ) - 1) * coefP q)) := by
    have : Real.exp (-(((d : ℝ) - 1) * coefP q)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hκ : (0 : ℝ) ≤ 1 / (4 * (d : ℝ) - 3) := by
    have : (0 : ℝ) < 4 * d - 3 := by linarith
    positivity
  have hfin := combine_final hA1 hP11 hA2
    (mul_nonneg (firstA'_nonneg (by linarith) hp1.le (by omega)) he2) hπ0 hπ1 hκ
    (mul_nonneg (by positivity) hP10)
  have : (d : ℝ) * firstP1 q root par z L₁ *
      (π + (1 - π) * π * (((d : ℝ) - 1) * firstP2 q root par z L₂)) -
      (d : ℝ) * firstP1 q root par z L₁ * (1 / (4 * (d : ℝ) - 3)) ≤
      firstLifeProb (z := z) (ℓ := ℓ) q S (L₁ + L₂) (L₁ + L₂ + L₃) := hass.trans hterms
  calc _ = firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) *
        (π * (1 + firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) * (1 - π))) -
        1 / (4 * (d : ℝ) - 3) := rfl
    _ ≤ _ := by
        have h := hfin
        rw [mul_assoc (firstA' (coefP q) d)] at h ⊢
        linarith

open Classical in
/-- **First life.** For `2 ≤ d`, `E_z ≤ L` and `π ≤ P(S c)` for every child `c`, some child is seeded within the
first `E_z` gates and its attempt succeeds, with probability at least
`a (1 - exp (-d p)) π (1 + a' (1 - exp (-(d - 1) p)) (1 - π)) - 1 / (4 d - 3)`. -/
theorem IsDaryTree.firstLife (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hz : 1 ≤ ht z) {L : ℕ} (hL : #(ownEdges root par z) ≤ L)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ : ∀ c ∈ daryChildren root par z, π ≤ Rqc.wordProb (ownW q root par c) ℓ (S c)) :
    firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) *
        (π * (1 + firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) * (1 - π))) -
        1 / (4 * (d : ℝ) - 3) ≤
      firstLifeProb (z := z) (ℓ := ℓ) q S #(ownEdges root par z) L := by
  obtain ⟨m, hm⟩ : ∃ m, #(ownEdges root par z) = m + m :=
    ⟨_, (T.card_treeEdgesIn (darySub par z)).trans (two_mul _)⟩
  obtain ⟨L₃, rfl⟩ : ∃ L₃, L = m + m + L₃ := ⟨L - (m + m), by omega⟩
  rw [hm]
  exact T.firstLife_core hn hq hd hz (by omega) (by omega) S hπ0 hπ

theorem firstA_ge {p : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (hd : 1000 ≤ d) : 79 / 100 ≤ firstA p d := by
  have hD : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  unfold firstA
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ d by linarith),
    mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 / 5 by linarith) (show (0 : ℝ) ≤ d + 1 by linarith)]

theorem firstA'_ge {p : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (hd : 1000 ≤ d) : 79 / 100 ≤ firstA' p d := by
  have hD : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  unfold firstA'
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith),
    mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 / 5 by linarith) (show (0 : ℝ) ≤ d by linarith)]

theorem exp_neg_le_of_le {x : ℝ} (hx : 799 ≤ x) : Real.exp (-x) ≤ 1 / 800 := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

open Classical in
/-- **First life, numerically.** For `1000 ≤ d`, `E_z ≤ L` and `3/5 ≤ P(S c)` for every child `c`, the first life
of `z` seeds a child whose attempt succeeds, within the first `E_z` gates, with probability at least `31/50`. -/
theorem IsDaryTree.firstLife_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 1000 ≤ d) (hz : 1 ≤ ht z) {L : ℕ} (hL : #(ownEdges root par z) ≤ L)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c))
    (hπ : ∀ c ∈ daryChildren root par z, 3 / 5 ≤ Rqc.wordProb (ownW q root par c) ℓ (S c)) :
    31 / 50 ≤ firstLifeProb (z := z) (ℓ := ℓ) q S #(ownEdges root par z) L := by
  refine le_trans ?_ (T.firstLife hn hq (by omega) hz hL S (by norm_num) hπ)
  have hp := StrongDesign.coefP_ge q hq
  have hp1 := (coefP_lt_one q).le
  have hD : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  have he1 : Real.exp (-((d : ℝ) * coefP q)) ≤ 1 / 800 := exp_neg_le_of_le (by nlinarith)
  have he2 : Real.exp (-(((d : ℝ) - 1) * coefP q)) ≤ 1 / 800 := exp_neg_le_of_le (by nlinarith)
  have hA₁ : 79 / 100 * (799 / 800) ≤ firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) :=
    mul_le_mul (firstA_ge hp hp1 hd) (by linarith) (by norm_num) (firstA_nonneg (by linarith) hp1 d)
  have hA₂ : 79 / 100 * (799 / 800) ≤
      firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) :=
    mul_le_mul (firstA'_ge hp hp1 hd) (by linarith) (by norm_num) (firstA'_nonneg (by linarith) hp1 (by omega))
  have hk : 1 / (4 * (d : ℝ) - 3) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have key : 79 / 100 * (799 / 800) * (3 / 5 * (1 + 79 / 100 * (799 / 800) * (1 - 3 / 5))) ≤
      firstA (coefP q) d * (1 - Real.exp (-((d : ℝ) * coefP q))) *
        (3 / 5 * (1 + firstA' (coefP q) d * (1 - Real.exp (-(((d : ℝ) - 1) * coefP q))) * (1 - 3 / 5))) :=
    mul_le_mul hA₁ (by nlinarith) (by norm_num) (by linarith)
  norm_num at key hk ⊢
  linarith

end StrongDesign
