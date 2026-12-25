import Designs.Strong.Additive.SecondMoments.Trees.FirstLife.Gates

/-!
# The two seeding events of a first life

Own-gate words `W : Fin (L₁ + L₂) → OwnGate z` of a site `z`. The first `L₁` gates are searched for the first
relevant gate (`relG z`); `tau1 W` is the time just after it (or `L₁`). The window `win W` is the `L₂` gates after
`tau1 W`.

## Main definitions (namespace `StrongDesign`)

* `ev1 c`: the first relevant gate among the first `L₁` is a seed of `c`.
* `ev2 c₁ c₂`: in the window, the first gate of `relOff z c₁` (relevant, not on the edge `{z, c₁}`) is a seed of
  `c₂`; `j2 c₁ W` is its index in the window.
* `evK c₁`: in the window, a failure on the edge `{z, c₁}` comes before every gate of `relOff z c₁`.

## Main results

* `ev1_spec`, `IsDaryTree.ev1_unique`, `IsDaryTree.ev2_unique`.
* Pathwise: `mem_chainAt_ev1` (on `ev1 c`, `c` is active at `tau1 W`) and `IsDaryTree.mem_chainAt_ev2`
  (on `ev1 c₁`, `ev2 c₁ c₂` and not `evK c₁`, `c₂` is active at `tau1 W + j2 c₁ W + 1 ≤ L₁ + L₂`).
* Stability: `IsDaryTree.stab_ev1`, `IsDaryTree.stab_ev2`.
* `IsDaryTree.wordEx_ev1_mul` (strong Markov at `tau1`):
  `E[1_{ev1 c}(first L₁) * X(window)] = P(ev1 c) * E[X]`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

theorem indicator_one_congr_first {α : Type*} {S : Set α} {a b : α} (h : a ∈ S ↔ b ∈ S) :
    S.indicator (fun _ => (1 : ℝ)) a = S.indicator (fun _ => (1 : ℝ)) b := by
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha)]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt h.2 ha)]

variable {z : Fin n} {L₁ L₂ : ℕ}

/-- The time just after the first relevant gate among the first `L₁` (or `L₁`). -/
def tau1 (W : Fin (L₁ + L₂) → OwnGate root par z) : ℕ := Rqc.stopT (relG root par z) (Rqc.wordInit W)

theorem tau1_le (W : Fin (L₁ + L₂) → OwnGate root par z) : tau1 W ≤ L₁ := Rqc.stopT_le _ _

/-- The `L₂` gates after `tau1 W`. -/
def win (W : Fin (L₁ + L₂) → OwnGate root par z) : Fin L₂ → OwnGate root par z :=
  Rqc.wordWindow (tau1 W) (tau1_le W) W

theorem win_apply (W : Fin (L₁ + L₂) → OwnGate root par z) (j : Fin L₂) :
    win W j = W ⟨tau1 W + j, by have := tau1_le W; omega⟩ := rfl

/-- The first relevant gate among the first `L₁` is a seed of `c`. -/
def ev1 (root : Fin n) (par : Fin n → Fin n) (z c : Fin n) (L₁ : ℕ) : Set (Fin L₁ → OwnGate root par z) :=
  Rqc.firstIn (seedG root par z c) (relG root par z \ seedG root par z c) L₁

/-- The first gate of `relOff z c₁` is a seed of `c₂`. -/
def ev2 (root : Fin n) (par : Fin n → Fin n) (z c₁ c₂ : Fin n) (L₂ : ℕ) : Set (Fin L₂ → OwnGate root par z) :=
  Rqc.firstIn (seedG root par z c₂) (relOff root par z c₁ \ seedG root par z c₂) L₂

/-- A failure on the edge `{z, c₁}` comes before every gate of `relOff z c₁`. -/
def evK (root : Fin n) (par : Fin n → Fin n) (z c₁ : Fin n) (L₂ : ℕ) : Set (Fin L₂ → OwnGate root par z) :=
  Rqc.firstIn (falseG root par z c₁) (relOff root par z c₁) L₂

/-- The index in the window of the first gate of `relOff z c₁`. -/
def j2 (c₁ : Fin n) (W : Fin (L₁ + L₂) → OwnGate root par z) : ℕ := Rqc.firstIdx (relOff root par z c₁) (win W)

theorem union_ev1 {c : Fin n} (hc : c ∈ daryChildren root par z) :
    seedG root par z c ∪ (relG root par z \ seedG root par z c) = relG root par z :=
  union_sdiff_of_subset (seedG_subset_relG hc)

theorem IsDaryTree.union_ev2 (T : IsDaryTree d H root par ht) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z) (hne : c₂ ≠ c₁) :
    seedG root par z c₂ ∪ (relOff root par z c₁ \ seedG root par z c₂) = relOff root par z c₁ :=
  union_sdiff_of_subset (seedG_subset_relOff T hc₁ hc₂ hne)

theorem ev1_spec {c : Fin n} (hc : c ∈ daryChildren root par z)
    (W : Fin (L₁ + L₂) → OwnGate root par z) (h : Rqc.wordInit W ∈ ev1 root par z c L₁) :
    ∃ s : Fin L₁, (s : ℕ) = Rqc.firstIdx (relG root par z) (Rqc.wordInit W) ∧
      Rqc.wordInit W s ∈ seedG root par z c ∧ tau1 W = s + 1 := by
  rw [ev1, Rqc.firstIn_iff, union_ev1 hc] at h
  obtain ⟨s, hs, hA⟩ := h
  refine ⟨s, hs, hA, ?_⟩
  unfold tau1
  rw [Rqc.stopT_eq _ _ (by rw [← hs]; exact s.2), ← hs]

theorem IsDaryTree.ev1_unique (T : IsDaryTree d H root par ht) {c c' : Fin n} (hc : c ∈ daryChildren root par z)
    (hc' : c' ∈ daryChildren root par z) (W : Fin (L₁ + L₂) → OwnGate root par z)
    (h : Rqc.wordInit W ∈ ev1 root par z c L₁) (h' : Rqc.wordInit W ∈ ev1 root par z c' L₁) : c = c' := by
  obtain ⟨s, hs, hA, -⟩ := ev1_spec hc W h
  obtain ⟨s', hs', hA', -⟩ := ev1_spec hc' W h'
  have : s = s' := Fin.ext (hs.trans hs'.symm)
  subst this
  exact T.eq_of_mem_seedG hc hc' hA hA'

theorem IsDaryTree.ev2_unique (T : IsDaryTree d H root par ht) {c₁ c₂ c₂' : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z)
    (hc₂' : c₂' ∈ daryChildren root par z) (hne : c₂ ≠ c₁) (hne' : c₂' ≠ c₁) (U : Fin L₂ → OwnGate root par z)
    (h : U ∈ ev2 root par z c₁ c₂ L₂) (h' : U ∈ ev2 root par z c₁ c₂' L₂) : c₂ = c₂' := by
  rw [ev2, Rqc.firstIn_iff, T.union_ev2 hc₁ hc₂ hne] at h
  rw [ev2, Rqc.firstIn_iff, T.union_ev2 hc₁ hc₂' hne'] at h'
  obtain ⟨s, hs, hA⟩ := h
  obtain ⟨s', hs', hA'⟩ := h'
  have : s = s' := Fin.ext (hs.trans hs'.symm)
  subst this
  exact T.eq_of_mem_seedG hc₂ hc₂' hA hA'

/-- Before the first relevant gate there is no failure at `z`. -/
theorem not_mem_killG_of_lt (W : Fin (L₁ + L₂) → OwnGate root par z) (s' : Fin (L₁ + L₂))
    (hs' : (s' : ℕ) < Rqc.firstIdx (relG root par z) (Rqc.wordInit W)) : W s' ∉ killG root par z := by
  have hL : (s' : ℕ) < L₁ := lt_of_lt_of_le hs' (Rqc.firstIdx_le _ _)
  intro hk
  exact Rqc.not_mem_of_lt_firstIdx _ (Rqc.wordInit W) ⟨s', hL⟩ hs' (killG_subset_relG hk)

/-- **First seed.** On `ev1 c`, the child `c` is active at `tau1 W`. -/
theorem mem_chainAt_ev1 {c : Fin n} (hc : c ∈ daryChildren root par z)
    (W : Fin (L₁ + L₂) → OwnGate root par z) (h : Rqc.wordInit W ∈ ev1 root par z c L₁) :
    c ∈ chainAt W (tau1 W) := by
  obtain ⟨s, hs, hA, hτ⟩ := ev1_spec hc W h
  rw [hτ]
  exact mem_chainAt_child hc W (Fin.castAdd L₂ s)
    (fun s' hs' => not_mem_killG_of_lt W s' (by rw [← hs]; exact hs')) hA

/-- **Second seed.** On `ev1 c₁`, `ev2 c₁ c₂` and not `evK c₁`, the child `c₂` is active at
`tau1 W + j2 c₁ W + 1`. -/
theorem IsDaryTree.mem_chainAt_ev2 (T : IsDaryTree d H root par ht) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z) (hne : c₂ ≠ c₁)
    (W : Fin (L₁ + L₂) → OwnGate root par z) (h1 : Rqc.wordInit W ∈ ev1 root par z c₁ L₁)
    (h2 : win W ∈ ev2 root par z c₁ c₂ L₂) (hK : win W ∉ evK root par z c₁ L₂) :
    j2 c₁ W < L₂ ∧ c₂ ∈ chainAt W (tau1 W + j2 c₁ W + 1) := by
  rw [ev2, Rqc.firstIn_iff, T.union_ev2 hc₁ hc₂ hne] at h2
  obtain ⟨j, hj, hjA⟩ := h2
  obtain ⟨s, hs, hA, hτ⟩ := ev1_spec hc₁ W h1
  have hj2 : j2 c₁ W = j := hj.symm
  refine ⟨by rw [hj2]; exact j.2, ?_⟩
  have hτL := tau1_le W
  have hkill : ∀ s' : Fin (L₁ + L₂), (s' : ℕ) < tau1 W + j → W s' ∉ killG root par z := by
    intro s' hs' hk
    rcases lt_trichotomy (s' : ℕ) s with hlt | heq | hgt
    · exact not_mem_killG_of_lt W s' (by rw [← hs]; exact hlt) hk
    · have : W s' = Rqc.wordInit W s := congrArg W (Fin.ext heq)
      rw [this] at hk
      exact disjoint_left.1 disjoint_seedG_killG hA hk
    · let j' : Fin L₂ := ⟨s' - tau1 W, by omega⟩
      have hwj : win W j' = W s' := by
        rw [win_apply]
        exact congrArg W (Fin.ext (by simp only [j']; omega))
      have hj'lt : (j' : ℕ) < Rqc.firstIdx (relOff root par z c₁) (win W) := by
        rw [← hj]; simp only [j']; omega
      have hoff : win W j' ∉ relOff root par z c₁ := Rqc.not_mem_of_lt_firstIdx _ _ j' hj'lt
      rw [← hwj] at hk
      have hf := mem_falseG_of_kill hk hoff
      apply hK
      rw [evK, Rqc.firstIn_iff]
      have hle : Rqc.firstIdx (falseG root par z c₁ ∪ relOff root par z c₁) (win W) ≤ j' :=
        Rqc.firstIdx_le_of _ _ (Or.inr ⟨j'.2, mem_union_left _ hf⟩)
      have hfL : Rqc.firstIdx (falseG root par z c₁ ∪ relOff root par z c₁) (win W) < L₂ :=
        lt_of_le_of_lt hle j'.2
      refine ⟨⟨_, hfL⟩, rfl, ?_⟩
      have hm := Rqc.firstIdx_mem _ (win W) hfL
      rcases mem_union.1 hm with h | h
      · exact h
      · exact absurd h (Rqc.not_mem_of_lt_firstIdx _ _ _ (lt_of_le_of_lt hle hj'lt))
  have := mem_chainAt_child hc₂ W ⟨tau1 W + j, by omega⟩ hkill hjA
  rw [hj2]
  exact this

/-! ## Stability -/

/-- `tau1` and `ev1` depend only on the gates before `tau1`. -/
theorem stab_ev1 {c : Fin n} (hc : c ∈ daryChildren root par z) {W W' : Fin (L₁ + L₂) → OwnGate root par z}
    (hag : ∀ t : Fin (L₁ + L₂), (t : ℕ) < tau1 W → W' t = W t) :
    tau1 W' = tau1 W ∧ (Rqc.wordInit W' ∈ ev1 root par z c L₁ ↔ Rqc.wordInit W ∈ ev1 root par z c L₁) := by
  have hag' : ∀ t : Fin L₁, (t : ℕ) < Rqc.stopT (relG root par z) (Rqc.wordInit W) →
      Rqc.wordInit W' t = Rqc.wordInit W t := fun t ht => hag (Fin.castAdd L₂ t) ht
  refine ⟨Rqc.stopT_eq_of_agree _ hag', ?_⟩
  rw [ev1]
  exact Rqc.firstIn_congr_stopT _ _ (by rw [union_ev1 hc]; exact hag')

/-- `j2` and `ev2` are unchanged when the window changes only outside `relOff z c₁` up to `j2`. -/
theorem IsDaryTree.stab_ev2 (T : IsDaryTree d H root par ht) {c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (hc₂ : c₂ ∈ daryChildren root par z) (hne : c₂ ≠ c₁)
    {W W' : Fin (L₁ + L₂) → OwnGate root par z}
    (hdev : ∀ j : Fin L₂, (j : ℕ) ≤ j2 c₁ W →
      win W' j = win W j ∨ (win W' j ∉ relOff root par z c₁ ∧ win W j ∉ relOff root par z c₁)) :
    j2 c₁ W' = j2 c₁ W ∧ (win W' ∈ ev2 root par z c₁ c₂ L₂ ↔ win W ∈ ev2 root par z c₁ c₂ L₂) := by
  refine ⟨Rqc.firstIdx_congr _ hdev, ?_⟩
  rw [ev2]
  exact Rqc.firstIn_congr _ _ (by rw [T.union_ev2 hc₁ hc₂ hne]; exact hdev)

/-! ## Probabilities -/

/-- **Strong Markov property at `tau1`.** -/
theorem IsDaryTree.wordEx_ev1_mul (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {c : Fin n}
    (hc : c ∈ daryChildren root par z) (X : (Fin L₂ → OwnGate root par z) → ℝ) :
    Rqc.wordEx (ownW q root par z) (L₁ + L₂)
        (fun W => (ev1 root par z c L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) * X (win W)) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c L₁) * Rqc.wordEx (ownW q root par z) L₂ X :=
  Rqc.wordEx_stopping (T.sum_ownW hn q z) (Rqc.stopT (relG root par z)) (fun ω => Rqc.stopT_le _ ω)
    (fun ω ω' h => Rqc.stopT_eq_of_agree _ fun t ht => (h t ht).symm)
    ((ev1 root par z c L₁).indicator (fun _ => (1 : ℝ)))
    (fun ω ω' h => indicator_one_congr_first (by
      rw [ev1]
      exact Rqc.firstIn_congr_stopT _ _ (by rw [union_ev1 hc]; exact fun t ht => (h t ht).symm))) X

end StrongDesign
