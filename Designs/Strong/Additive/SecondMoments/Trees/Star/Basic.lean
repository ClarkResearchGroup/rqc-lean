import Designs.Strong.Additive.SecondMoments.Trees.Chain.Word
import RqcLean.Probability.IIDTail

/-!
# Stars at height one: a good star stays good, a star started from its centre fills

Let `y` be a site of height `1` of a complete `d`-ary tree `T : IsDaryTree d H root par ht`, so that its `d` children
are leaves. For a configuration `D`, `starAct root par y D` is the number of children of `y` in `D` and
`starInact root par y D` the number of children not in `D`. The chain of a site `z` runs along i.i.d. words of own
gates of `z` (law `ownW q root par z`, `Designs/Strong/Additive/SecondMoments/Trees/Chain/Word.lean`); write
`p = coefP q ≥ 4/5`.

## Main definitions (namespace `StrongDesign`)

* `starAct`, `starInact`; `ownStep root par z D g`, one own gate of `z` (the letter map of `localRun`);
  `stopStep step Tg`, the chain stopped in `Tg`; `gateDrift q S D F e`, the expected change of `F` under one gate on
  the edge `e`; `starTarget root par y d` (`11 d ≤ 20 starAct y`) and `starDead root par y` (`y` and all its children
  inactive).

## Main results

* `wordVisits_ownStep_iff`: `Rqc.wordVisits (ownStep root par z) Bad D₀ γ` iff some prefix
  `localRun root par z (wordTake γ k hk) D₀` lies in `Bad`.
* `IsDaryTree.star_stays_good` (a good star stays good): for `y ∈ darySub par z`, the probability that some prefix of
  an own-gate word of `z` of length `L` leads from `D₀` to a configuration with `M ≤ starInact y` is at most
  `2 ^ (starInact y D₀ + 1) / 2 ^ M + 2 (1 - p) L / (#(ownEdges z) 2 ^ M)`.
* `IsDaryTree.star_stays_half`: if `20 starInact y D₀ ≤ 9 d`, the probability that some prefix leads to
  `d < 2 starInact y` is at most `1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (d / 2 + 1))` (natural
  divisions in the exponents).
* `IsDaryTree.star_fills` (a star started from its centre): for `100 ≤ d`, in the chain of `y` started from `{y}`,
  the probability that some prefix of a word of length `20 d (d + 1)` leads to `11 d ≤ 20 starAct y` is at least
  `18 / 25`. Ingredients: `IsDaryTree.star_die_le` (dying first, superharmonic function) and
  `IsDaryTree.star_slow_le` (not absorbed in time, drift `-13 / (5 (d + 1))`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Chains driven by words: generic facts -/

section Generic

variable {S α : Type*}

theorem wordProb_mono_set [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) {L : ℕ} {A B : Set (Fin L → α)}
    (h : A ⊆ B) : Rqc.wordProb π L A ≤ Rqc.wordProb π L B :=
  Rqc.wordEx_mono hπ0 fun ω => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω

theorem wordVisits_union (step : S → α → S) (A B : Set S) {L : ℕ} (s : S) (ω : Fin L → α)
    (h : Rqc.wordVisits step (A ∪ B) s ω) : Rqc.wordVisits step A s ω ∨ Rqc.wordVisits step B s ω := by
  rw [Rqc.wordVisits_iff] at h
  rw [Rqc.wordVisits_iff, Rqc.wordVisits_iff]
  obtain ⟨k, hk, h | h⟩ := h
  exacts [Or.inl ⟨k, hk, h⟩, Or.inr ⟨k, hk, h⟩]

/-- The chain `step` stopped in `Tg`. -/
def stopStep (step : S → α → S) (Tg : Set S) (s : S) (x : α) : S := by
  classical exact if s ∈ Tg then s else step s x

theorem stopStep_of_mem (step : S → α → S) {Tg : Set S} {s : S} (h : s ∈ Tg) (x : α) :
    stopStep step Tg s x = s := by
  unfold stopStep
  exact ite_eq_left h

theorem stopStep_of_not_mem (step : S → α → S) {Tg : Set S} {s : S} (h : s ∉ Tg) (x : α) :
    stopStep step Tg s x = step s x := by
  unfold stopStep
  exact ite_eq_right h

/-- The stopped chain visits `Tg` iff the chain does. -/
theorem wordVisits_stopStep (step : S → α → S) (Tg : Set S) {L : ℕ} (s : S) (ω : Fin L → α) :
    Rqc.wordVisits (stopStep step Tg) Tg s ω ↔ Rqc.wordVisits step Tg s ω := by
  induction L generalizing s with
  | zero => exact Iff.rfl
  | succ L ih =>
    rw [Rqc.wordVisits_succ, Rqc.wordVisits_succ]
    by_cases h : s ∈ Tg
    · exact ⟨fun _ => Or.inl h, fun _ => Or.inl h⟩
    · rw [stopStep_of_not_mem step h, ih]

end Generic

/-! ## Active children -/

/-- The number of children of `y` in `D`. -/
def starAct (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (D : Finset (Fin n)) : ℕ :=
  #((daryChildren root par y).filter fun c => c ∈ D)

/-- The number of children of `y` not in `D`. -/
def starInact (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (D : Finset (Fin n)) : ℕ :=
  #((daryChildren root par y).filter fun c => c ∉ D)

theorem starAct_add_starInact (y : Fin n) (D : Finset (Fin n)) :
    starAct root par y D + starInact root par y D = #(daryChildren root par y) := by
  unfold starAct starInact
  exact card_filter_add_card_filter_not _

theorem starAct_congr {y : Fin n} {D D' : Finset (Fin n)}
    (h : ∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ D') : starAct root par y D = starAct root par y D' := by
  unfold starAct
  rw [filter_congr h]

theorem starInact_congr {y : Fin n} {D D' : Finset (Fin n)}
    (h : ∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ D') : starInact root par y D = starInact root par y D' := by
  unfold starInact
  rw [filter_congr fun c hc => not_congr (h c hc)]

/-- If `D'` and `D` agree on the children of `y` other than `c`, the counts differ by the change at `c`. -/
theorem starAct_add_ite {y c : Fin n} {D D' : Finset (Fin n)} (hc : c ∈ daryChildren root par y)
    (h : ∀ x ∈ daryChildren root par y, x ≠ c → (x ∈ D' ↔ x ∈ D)) :
    starAct root par y D' + (if c ∈ D then 1 else 0) = starAct root par y D + (if c ∈ D' then 1 else 0) := by
  unfold starAct
  simp only [card_filter]
  have e1 := add_sum_erase (daryChildren root par y) (fun x => if x ∈ D' then (1 : ℕ) else 0) hc
  have e2 := add_sum_erase (daryChildren root par y) (fun x => if x ∈ D then (1 : ℕ) else 0) hc
  have hs : ∑ x ∈ (daryChildren root par y).erase c, (if x ∈ D' then 1 else 0) =
      ∑ x ∈ (daryChildren root par y).erase c, (if x ∈ D then 1 else 0) :=
    sum_congr rfl fun x hx => by simp only [h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)]
  rw [← e1, ← e2, hs]
  ring

theorem starInact_add_ite {y c : Fin n} {D D' : Finset (Fin n)} (hc : c ∈ daryChildren root par y)
    (h : ∀ x ∈ daryChildren root par y, x ≠ c → (x ∈ D' ↔ x ∈ D)) :
    starInact root par y D' + (if c ∉ D then 1 else 0) =
      starInact root par y D + (if c ∉ D' then 1 else 0) := by
  unfold starInact
  simp only [card_filter]
  have e1 := add_sum_erase (daryChildren root par y) (fun x => if x ∉ D' then (1 : ℕ) else 0) hc
  have e2 := add_sum_erase (daryChildren root par y) (fun x => if x ∉ D then (1 : ℕ) else 0) hc
  have hs : ∑ x ∈ (daryChildren root par y).erase c, (if x ∉ D' then 1 else 0) =
      ∑ x ∈ (daryChildren root par y).erase c, (if x ∉ D then 1 else 0) :=
    sum_congr rfl fun x hx => by simp only [h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)]
  rw [← e1, ← e2, hs]
  ring

theorem sum_ite_not_mem_children (y : Fin n) (D : Finset (Fin n)) (K : ℝ) :
    ∑ c ∈ daryChildren root par y, (if c ∉ D then K else 0) = starInact root par y D * K := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem sum_ite_mem_children (y : Fin n) (D : Finset (Fin n)) (K : ℝ) :
    ∑ c ∈ daryChildren root par y, (if c ∈ D then K else 0) = starAct root par y D * K := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-! ## One gate -/

/-- Membership after one gate, for a site `x ∈ S`: the endpoints of a conflict follow the coin, everything else
stays. -/
theorem mem_stepIn_iff {S D : Finset (Fin n)} {e : Edge n} {β : Bool} {x : Fin n} (hx : x ∈ S) :
    x ∈ stepIn S D e β ↔ ((IsConflict D e ∧ (x = e.1.1 ∨ x = e.1.2)) ∧ β = true) ∨
      (¬(IsConflict D e ∧ (x = e.1.1 ∨ x = e.1.2)) ∧ x ∈ D) := by
  unfold stepIn
  rw [mem_inter, and_iff_left hx]
  by_cases hc : IsConflict D e
  · by_cases hxe : x = e.1.1 ∨ x = e.1.2
    · cases β
      · rw [Coins.step_false hc]
        simp only [mem_erase, ne_eq, Bool.false_eq_true, and_false, false_or]
        tauto
      · rw [Coins.step_true hc]
        simp only [mem_insert, and_true]
        tauto
    · rw [Coins.mem_step_iff β (Or.inr (not_or.1 hxe))]
      tauto
  · rw [Coins.step_of_not_conflict hc]
    tauto

/-- `mem_stepIn_iff` for the tree edge owned by `o` (it joins `o` and `par o`). -/
theorem mem_stepIn_owner {S D : Finset (Fin n)} {e : Edge n} {β : Bool} {o x : Fin n}
    (he : IsOwner root par e o) (hx : x ∈ S) :
    x ∈ stepIn S D e β ↔ ((¬(o ∈ D ↔ par o ∈ D) ∧ (x = o ∨ x = par o)) ∧ β = true) ∨
      (¬(¬(o ∈ D ↔ par o ∈ D) ∧ (x = o ∨ x = par o)) ∧ x ∈ D) := by
  have key : (IsConflict D e ∧ (x = e.1.1 ∨ x = e.1.2)) ↔ (¬(o ∈ D ↔ par o ∈ D) ∧ (x = o ∨ x = par o)) := by
    obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
    · unfold IsConflict
      rw [h1, h2]
      tauto
    · unfold IsConflict
      rw [h1, h2]
      tauto
  rw [mem_stepIn_iff hx, key]

theorem mem_stepIn_true {S D : Finset (Fin n)} {e : Edge n} {x : Fin n} (hx : x ∈ S) (hxD : x ∈ D) :
    x ∈ stepIn S D e true := by
  rw [mem_stepIn_iff hx]
  by_cases h : IsConflict D e ∧ (x = e.1.1 ∨ x = e.1.2)
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, hxD⟩

theorem mem_of_mem_stepIn_false {S D : Finset (Fin n)} {e : Edge n} {x : Fin n} (hx : x ∈ S)
    (h : x ∈ stepIn S D e false) : x ∈ D := by
  rw [mem_stepIn_iff hx] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h Bool.false_ne_true
  · exact h

theorem star_subset_darySub {y z : Fin n} (hyz : y ∈ darySub par z) :
    insert y (daryChildren root par y) ⊆ darySub par z := by
  intro x hx
  rcases mem_insert.1 hx with h | hx
  · rw [h]
    exact hyz
  · exact mem_darySub_of_par_mem (by rw [(mem_daryChildren.1 hx).2]; exact hyz)

/-- A gate on the edge owned by a child `c` of `y`: at a conflict between `c` and `y` both follow the coin. -/
theorem child_gate_mem {S D : Finset (Fin n)} {y c : Fin n} (hc : c ∈ daryChildren root par y) {e : Edge n}
    (he : e ∈ treeEdgesIn root par {c}) {β : Bool} {x : Fin n} (hxS : x ∈ S) (hx : x = c ∨ x = y) :
    x ∈ stepIn S D e β ↔ (¬(c ∈ D ↔ y ∈ D) ∧ β = true) ∨ ((c ∈ D ↔ y ∈ D) ∧ x ∈ D) := by
  obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
  rw [mem_singleton] at ho
  rw [ho] at heo
  rw [mem_stepIn_owner heo hxS, (mem_daryChildren.1 hc).2]
  simp only [hx, and_true, not_not]

namespace IsDaryTree

theorem not_mem_daryChildren_self (T : IsDaryTree d H root par ht) (y : Fin n) :
    y ∉ daryChildren root par y := by
  intro h
  obtain ⟨h1, h2⟩ := mem_daryChildren.1 h
  exact T.par_ne_self h1 h2

theorem ht_eq_zero_of_child (T : IsDaryTree d H root par ht) {y c : Fin n} (hy : ht y = 1)
    (hc : c ∈ daryChildren root par y) : ht c = 0 := by
  have := T.ht_child hc
  omega

/-- An edge whose owner is neither `y` nor a child of `y` has no endpoint among them (the children are leaves). -/
theorem not_endpoint_of_owner (T : IsDaryTree d H root par ht) {y o x : Fin n} (hy : ht y = 1) (ho : o ≠ root)
    (hoY : o ∉ insert y (daryChildren root par y)) (hx : x ∈ insert y (daryChildren root par y)) :
    ¬(x = o ∨ x = par o) := by
  rintro (h | h)
  · rw [h] at hx
    exact hoY hx
  · rcases mem_insert.1 hx with hxy | hxc
    · exact hoY (mem_insert_of_mem (mem_daryChildren.2 ⟨ho, by rw [← hxy, h]⟩))
    · have h1 := T.ht_eq_zero_of_child hy hxc
      have h2 := T.ht_par o ho
      rw [← h] at h2
      omega

/-- The edge owned by `y` has no endpoint among the children of `y`. -/
theorem child_not_endpoint_parent (T : IsDaryTree d H root par ht) {y x : Fin n} (hy : ht y = 1)
    (hyr : y ≠ root) (hx : x ∈ daryChildren root par y) : ¬(x = y ∨ x = par y) := by
  rintro (h | h)
  · rw [h] at hx
    exact T.not_mem_daryChildren_self y hx
  · have h1 := T.ht_eq_zero_of_child hy hx
    have h2 := T.ht_par y hyr
    rw [← h] at h2
    omega

/-- The other children of `y` do not see a gate on the edge owned by the child `c`. -/
theorem child_gate_other (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)} {y c : Fin n}
    (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c}) {β : Bool} {x : Fin n}
    (hxS : x ∈ S) (hx : x ∈ daryChildren root par y) (hxc : x ≠ c) : x ∈ stepIn S D e β ↔ x ∈ D := by
  obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
  rw [mem_singleton] at ho
  rw [ho] at heo
  rw [mem_stepIn_owner heo hxS, (mem_daryChildren.1 hc).2]
  have : ¬(x = c ∨ x = y) := by
    rintro (h | h)
    · exact hxc h
    · rw [h] at hx
      exact T.not_mem_daryChildren_self y hx
  tauto

/-- **A gate on the edge of a child `c` of `y`.** Without a conflict nothing changes on `y` and its children; at a
conflict both `c` and `y` follow the coin. -/
theorem child_gate_cases (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)} {y c : Fin n}
    (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c})
    (hS : insert y (daryChildren root par y) ⊆ S) :
    ((c ∈ D ↔ y ∈ D) → ∀ β, (y ∈ D ↔ y ∈ stepIn S D e β) ∧
        ∀ x ∈ daryChildren root par y, x ∈ D ↔ x ∈ stepIn S D e β) ∧
      (y ∈ D → c ∉ D → y ∈ stepIn S D e true ∧
        starAct root par y (stepIn S D e true) = starAct root par y D + 1 ∧
        starInact root par y (stepIn S D e true) + 1 = starInact root par y D ∧ y ∉ stepIn S D e false ∧
        starAct root par y (stepIn S D e false) = starAct root par y D ∧
        starInact root par y (stepIn S D e false) = starInact root par y D) ∧
      (y ∉ D → c ∈ D → y ∈ stepIn S D e true ∧
        starAct root par y (stepIn S D e true) = starAct root par y D ∧
        starInact root par y (stepIn S D e true) = starInact root par y D ∧ y ∉ stepIn S D e false ∧
        starAct root par y (stepIn S D e false) + 1 = starAct root par y D ∧
        starInact root par y (stepIn S D e false) = starInact root par y D + 1) := by
  have hyS : y ∈ S := hS (mem_insert_self _ _)
  have hcS : c ∈ S := hS (mem_insert_of_mem hc)
  have hoth : ∀ β, ∀ x ∈ daryChildren root par y, x ≠ c → (x ∈ stepIn S D e β ↔ x ∈ D) :=
    fun β x hx hxc => T.child_gate_other hc he (hS (mem_insert_of_mem hx)) hx hxc
  have hmy : ∀ β, y ∈ stepIn S D e β ↔ (¬(c ∈ D ↔ y ∈ D) ∧ β = true) ∨ ((c ∈ D ↔ y ∈ D) ∧ y ∈ D) :=
    fun β => child_gate_mem hc he hyS (Or.inr rfl)
  have hmc : ∀ β, c ∈ stepIn S D e β ↔ (¬(c ∈ D ↔ y ∈ D) ∧ β = true) ∨ ((c ∈ D ↔ y ∈ D) ∧ c ∈ D) :=
    fun β => child_gate_mem hc he hcS (Or.inl rfl)
  have hconf : ¬(c ∈ D ↔ y ∈ D) → (y ∈ stepIn S D e true ∧ c ∈ stepIn S D e true) ∧
      (y ∉ stepIn S D e false ∧ c ∉ stepIn S D e false) := by
    intro hcf
    refine ⟨⟨(hmy true).2 (Or.inl ⟨hcf, rfl⟩), (hmc true).2 (Or.inl ⟨hcf, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      rcases (hmy false).1 h with ⟨-, h'⟩ | ⟨h', -⟩
      · exact Bool.false_ne_true h'
      · exact hcf h'
    · intro h
      rcases (hmc false).1 h with ⟨-, h'⟩ | ⟨h', -⟩
      · exact Bool.false_ne_true h'
      · exact hcf h'
  refine ⟨fun hcf β => ⟨?_, fun x hx => ?_⟩, fun hyD hcD => ?_, fun hyD hcD => ?_⟩
  · rw [hmy β]
    tauto
  · by_cases hxc : x = c
    · rw [hxc, hmc β]
      tauto
    · exact (hoth β x hx hxc).symm
  · obtain ⟨⟨yt, ct⟩, yf, cf⟩ := hconf fun h => hcD (h.2 hyD)
    have a1 := starAct_add_ite hc (hoth true)
    have a2 := starAct_add_ite hc (hoth false)
    have i1 := starInact_add_ite hc (hoth true)
    have i2 := starInact_add_ite hc (hoth false)
    rw [ite_eq_right hcD, ite_eq_left ct] at a1
    rw [ite_eq_right hcD, ite_eq_right cf] at a2
    rw [ite_eq_left hcD, ite_eq_right (not_not.2 ct)] at i1
    rw [ite_eq_left hcD, ite_eq_left cf] at i2
    exact ⟨yt, by omega, by omega, yf, by omega, by omega⟩
  · obtain ⟨⟨yt, ct⟩, yf, cf⟩ := hconf fun h => hyD (h.1 hcD)
    have a1 := starAct_add_ite hc (hoth true)
    have a2 := starAct_add_ite hc (hoth false)
    have i1 := starInact_add_ite hc (hoth true)
    have i2 := starInact_add_ite hc (hoth false)
    rw [ite_eq_left hcD, ite_eq_left ct] at a1
    rw [ite_eq_left hcD, ite_eq_right cf] at a2
    rw [ite_eq_right (not_not.2 hcD), ite_eq_right (not_not.2 ct)] at i1
    rw [ite_eq_right (not_not.2 hcD), ite_eq_left cf] at i2
    exact ⟨yt, by omega, by omega, yf, by omega, by omega⟩

end IsDaryTree

/-! ## Expected change under one own gate -/

/-- Expected change of `F` under one gate on `e`, with coin `true` with probability `coefP q`. -/
def gateDrift (q : ℕ) (S D : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (e : Edge n) : ℝ :=
  coefP q * F (stepIn S D e true) + (1 - coefP q) * F (stepIn S D e false) - F D

/-- `F` depends only on the states of `y` and of its children. -/
def StarLocal (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (F : Finset (Fin n) → ℝ) : Prop :=
  ∀ D D' : Finset (Fin n), (y ∈ D ↔ y ∈ D') → (∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ D') → F D = F D'

theorem gateDrift_eq_zero {q : ℕ} {S D : Finset (Fin n)} {F : Finset (Fin n) → ℝ} {e : Edge n} {y : Fin n}
    (hF : StarLocal root par y F)
    (h : ∀ β, (y ∈ D ↔ y ∈ stepIn S D e β) ∧ ∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ stepIn S D e β) :
    gateDrift q S D F e = 0 := by
  unfold gateDrift
  rw [← hF D _ (h true).1 (h true).2, ← hF D _ (h false).1 (h false).2]
  ring

/-- One own gate of `z`: the letter map of `localRun root par z`. -/
def ownStep (root : Fin n) (par : Fin n → Fin n) (z : Fin n) (D : Finset (Fin n)) (g : OwnGate root par z) :
    Finset (Fin n) :=
  stepIn (darySub par z) D g.1.1 g.1.2

theorem wordRun_ownStep (z : Fin n) {L : ℕ} (γ : Fin L → OwnGate root par z) (D : Finset (Fin n)) :
    Rqc.wordRun (ownStep root par z) D γ = localRun root par z γ D := by
  induction L generalizing D with
  | zero => simp [localRun, Rqc.wordRun_zero]
  | succ L ih =>
    rw [Rqc.wordRun_succ, ih]
    unfold localRun
    rw [List.ofFn_succ, runIn_cons]
    rfl

/-- **Visits through prefixes of the local chain.** -/
theorem wordVisits_ownStep_iff (z : Fin n) {L : ℕ} (γ : Fin L → OwnGate root par z)
    (Bad : Set (Finset (Fin n))) (D₀ : Finset (Fin n)) :
    Rqc.wordVisits (ownStep root par z) Bad D₀ γ ↔
      ∃ (k : ℕ) (hk : k ≤ L), localRun root par z (wordTake γ k hk) D₀ ∈ Bad := by
  rw [Rqc.wordVisits_iff]
  simp only [wordRun_ownStep]
  rfl

namespace IsDaryTree

/-- The expectation of `F` after one own gate of `z`: `F D` plus the mean of the edge drifts. -/
theorem sum_ownW_ownStep (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (z : Fin n)
    (D : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ g, ownW q root par z g * F (ownStep root par z D g) =
      F D + (∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D F e) / #(ownEdges root par z) := by
  have hE : (#(ownEdges root par z) : ℝ) ≠ 0 := by
    exact_mod_cast (T.ownEdges_nonempty hn z).card_pos.ne'
  calc ∑ g, ownW q root par z g * F (ownStep root par z D g)
      = ∑ e ∈ ownEdges root par z, ∑ β, coinW q β / #(ownEdges root par z) *
          F (stepIn (darySub par z) D e β) :=
        sum_subtype_gate (ownEdges root par z)
          (fun g => coinW q g.2 / #(ownEdges root par z) * F (stepIn (darySub par z) D g.1 g.2))
    _ = ∑ e ∈ ownEdges root par z, (gateDrift q (darySub par z) D F e + F D) / #(ownEdges root par z) := by
        refine sum_congr rfl fun e _ => ?_
        simp only [Fintype.sum_bool, coinW, gateDrift, ite_true, Bool.false_eq_true, ite_false]
        ring
    _ = _ := by
        rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul]
        field_simp
        ring

/-- For `F` depending only on `y` and its children, only the edges owned by `y` and by its children contribute. -/
theorem sum_gateDrift_split (T : IsDaryTree d H root par ht) {y z : Fin n} (hy : ht y = 1)
    (hyz : y ∈ darySub par z) (q : ℕ) (D : Finset (Fin n)) {F : Finset (Fin n) → ℝ}
    (hF : StarLocal root par y F) :
    ∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D F e =
      ∑ e ∈ treeEdgesIn root par {y}, gateDrift q (darySub par z) D F e +
        ∑ c ∈ daryChildren root par y, ∑ e ∈ treeEdgesIn root par {c}, gateDrift q (darySub par z) D F e := by
  have hYS := star_subset_darySub (root := root) hyz
  have hsub : treeEdgesIn root par (insert y (daryChildren root par y)) ⊆ ownEdges root par z := by
    intro e he
    obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 he
    exact mem_treeEdgesIn.2 ⟨x, hYS hx, hxo⟩
  rw [← sum_subset hsub ?_]
  · rw [insert_eq, treeEdgesIn_union,
      sum_union (T.disjoint_treeEdgesIn (disjoint_singleton_left.2 (T.not_mem_daryChildren_self y)))]
    congr 1
    have hCh : treeEdgesIn root par (daryChildren root par y) =
        (daryChildren root par y).biUnion fun c => treeEdgesIn root par {c} := by
      ext e
      simp [mem_treeEdgesIn]
    rw [hCh, sum_biUnion]
    intro c _ c' _ hne
    exact T.disjoint_treeEdgesIn (disjoint_singleton.2 hne)
  · intro e he hnot
    obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
    have hoY : o ∉ insert y (daryChildren root par y) := fun h => hnot (mem_treeEdgesIn.2 ⟨o, h, heo⟩)
    refine gateDrift_eq_zero hF fun β => ⟨?_, fun c hc => ?_⟩
    · rw [mem_stepIn_owner heo hyz]
      have := T.not_endpoint_of_owner hy heo.1 hoY (mem_insert_self y _)
      tauto
    · rw [mem_stepIn_owner heo (hYS (mem_insert_of_mem hc))]
      have := T.not_endpoint_of_owner hy heo.1 hoY (mem_insert_of_mem hc)
      tauto

/-- **Drift bound.** Each of the (at most two) edges owned by `y` contributes at most `By ≥ 0`, each of the two
edges owned by a child `c` at most `Bc c`. -/
theorem sum_gateDrift_le (T : IsDaryTree d H root par ht) {y z : Fin n} (hy : ht y = 1)
    (hyz : y ∈ darySub par z) (q : ℕ) (D : Finset (Fin n)) {F : Finset (Fin n) → ℝ}
    (hF : StarLocal root par y F) {By : ℝ} (Bc : Fin n → ℝ) (hBy0 : 0 ≤ By)
    (hBy : ∀ e ∈ treeEdgesIn root par {y}, gateDrift q (darySub par z) D F e ≤ By)
    (hBc : ∀ c ∈ daryChildren root par y, ∀ e ∈ treeEdgesIn root par {c},
      gateDrift q (darySub par z) D F e ≤ Bc c) :
    ∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D F e ≤
      2 * By + 2 * ∑ c ∈ daryChildren root par y, Bc c := by
  rw [T.sum_gateDrift_split hy hyz q D hF, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun c hc => ?_)
  · refine (sum_le_card_nsmul _ _ _ hBy).trans ?_
    rw [nsmul_eq_mul, T.card_treeEdgesIn]
    have h1 : (({y} : Finset (Fin n)).erase root).card ≤ 1 := card_erase_le.trans (card_singleton y).le
    have h' : ((2 * (({y} : Finset (Fin n)).erase root).card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (by omega : 2 * (({y} : Finset (Fin n)).erase root).card ≤ 2)
    exact mul_le_mul_of_nonneg_right h' hBy0
  · refine (sum_le_card_nsmul _ _ _ (hBc c hc)).trans (le_of_eq ?_)
    have hcr : root ∉ ({c} : Finset (Fin n)) := by
      rw [mem_singleton]
      exact fun h => (mem_daryChildren.1 hc).1 h.symm
    rw [nsmul_eq_mul, T.card_treeEdgesIn, erase_eq_of_notMem hcr, card_singleton]
    norm_num

/-- **The edge owned by `y`.** For `F = G₁ + G₂ (a if y ∈ D else b)` with `G₁`, `G₂ ≥ 0` depending only on the
children and `a ≤ b`, a gate on the edge owned by `y` has drift at most `(1 - p) G₂ (b - a)` if `y ∈ D`, at most
`0` otherwise. -/
theorem parent_gateDrift_le (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)} {y : Fin n}
    (hy : ht y = 1) (hS : insert y (daryChildren root par y) ⊆ S) {e : Edge n}
    (he : e ∈ treeEdgesIn root par {y}) (q : ℕ) {F G₁ G₂ : Finset (Fin n) → ℝ} {a b : ℝ}
    (hF : ∀ D, F D = G₁ D + G₂ D * (if y ∈ D then a else b))
    (hG₁ : ∀ D D', (∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ D') → G₁ D = G₁ D')
    (hG₂ : ∀ D D', (∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ D') → G₂ D = G₂ D')
    (hG₂0 : 0 ≤ G₂ D) (hab : a ≤ b) :
    gateDrift q S D F e ≤ if y ∈ D then (1 - coefP q) * G₂ D * (b - a) else 0 := by
  obtain ⟨o, ho, heo⟩ := mem_treeEdgesIn.1 he
  rw [mem_singleton] at ho
  rw [ho] at heo
  have hyS : y ∈ S := hS (mem_insert_self _ _)
  have hch : ∀ β, ∀ c ∈ daryChildren root par y, c ∈ D ↔ c ∈ stepIn S D e β := by
    intro β c hc
    rw [mem_stepIn_owner heo (hS (mem_insert_of_mem hc))]
    have := T.child_not_endpoint_parent hy heo.1 hc
    tauto
  have hyt : y ∈ D → y ∈ stepIn S D e true := mem_stepIn_true hyS
  have hyf : y ∈ stepIn S D e false → y ∈ D := mem_of_mem_stepIn_false hyS
  have hp0 := Coins.coefP_nonneg q
  have hp1 := Coins.coefP_le_one q
  unfold gateDrift
  rw [hF, hF, hF, ← hG₁ D _ (hch true), ← hG₁ D _ (hch false), ← hG₂ D _ (hch true),
    ← hG₂ D _ (hch false)]
  by_cases hyD : y ∈ D
  · simp only [ite_eq_left hyD, ite_eq_left (hyt hyD)]
    have hf : (if y ∈ stepIn S D e false then a else b) ≤ b := by split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left hf (mul_nonneg (sub_nonneg.2 hp1) hG₂0)]
  · simp only [ite_eq_right hyD, ite_eq_right (fun h => hyD (hyf h))]
    have ht' : (if y ∈ stepIn S D e true then a else b) ≤ b := by split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left ht' (mul_nonneg hp0 hG₂0)]

end IsDaryTree

/-! ## A good star stays good -/

/-- The potential of `star_stays_good`: `2 ^ starInact y D / 2 ^ M`, doubled when `y ∉ D`. -/
def lyapA (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (M : ℕ) (D : Finset (Fin n)) : ℝ :=
  2 ^ starInact root par y D / 2 ^ M * (if y ∈ D then 1 else 2)

theorem lyapA_local (y : Fin n) (M : ℕ) : StarLocal root par y (lyapA root par y M) := by
  intro D D' hy hc
  unfold lyapA
  rw [starInact_congr hc]
  simp only [hy]

theorem lyapA_nonneg (y : Fin n) (M : ℕ) (D : Finset (Fin n)) : 0 ≤ lyapA root par y M D := by
  unfold lyapA
  split_ifs <;> positivity

theorem IsDaryTree.child_gateDrift_lyapA (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)} {y c : Fin n}
    (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c})
    (hS : insert y (daryChildren root par y) ⊆ S) {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    gateDrift q S D (lyapA root par y M) e ≤
      if y ∈ D ∧ c ∉ D then lyapA root par y M D * (1 - 3 / 2 * coefP q) else 0 := by
  have hp := coefP_ge q hq
  obtain ⟨h0, h1, h2⟩ := T.child_gate_cases (D := D) hc he hS
  by_cases hcf : (c ∈ D ↔ y ∈ D)
  · rw [gateDrift_eq_zero (lyapA_local y M) (h0 hcf), ite_eq_right (fun h => h.2 (hcf.2 h.1))]
  · by_cases hyD : y ∈ D
    · have hcD : c ∉ D := fun h => hcf ⟨fun _ => hyD, fun _ => h⟩
      obtain ⟨yt, -, it, yf, -, i_f⟩ := h1 hyD hcD
      rw [ite_eq_left ⟨hyD, hcD⟩]
      unfold gateDrift lyapA
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_left hyD, i_f, ← it, pow_succ]
      apply le_of_eq
      ring
    · have hcD : c ∈ D := by tauto
      obtain ⟨yt, -, it, yf, -, i_f⟩ := h2 hyD hcD
      rw [ite_eq_right (fun h => hyD h.1)]
      unfold gateDrift lyapA
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_right hyD, it, i_f]
      have hpow : (2 : ℝ) ^ (starInact root par y D + 1) / 2 ^ M = 2 * (2 ^ starInact root par y D / 2 ^ M) := by
        rw [pow_succ]
        ring
      rw [hpow]
      have h0' : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by positivity
      generalize (2 : ℝ) ^ starInact root par y D / 2 ^ M = A at h0' ⊢
      nlinarith [mul_nonneg h0' (sub_nonneg.2 hp)]

/-- **A good star stays good.** Let `y` (of height `1`) lie in the subtree of `z`. Over i.i.d. words of length `L` of
own gates of `z`, the probability that some prefix leads the local chain of `z` from `D₀` to a configuration with at
least `M` inactive children of `y` is at most
`2 ^ (starInact y D₀ + 1) / 2 ^ M + 2 (1 - p) L / (#(ownEdges z) 2 ^ M)`. -/
theorem IsDaryTree.star_stays_good (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y z : Fin n} (hy : ht y = 1) (hyz : y ∈ darySub par z) (M L : ℕ) (D₀ : Finset (Fin n)) :
    Rqc.wordProb (ownW q root par z) L
        {γ | ∃ (k : ℕ) (hk : k ≤ L), M ≤ starInact root par y (localRun root par z (wordTake γ k hk) D₀)} ≤
      2 ^ (starInact root par y D₀ + 1) / 2 ^ M +
        2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M) := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hE : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
  have hE' := hE.ne'
  have hS := star_subset_darySub (root := root) hyz
  have hset : {γ : Fin L → OwnGate root par z |
      ∃ (k : ℕ) (hk : k ≤ L), M ≤ starInact root par y (localRun root par z (wordTake γ k hk) D₀)} =
      {γ | Rqc.wordVisits (ownStep root par z) {D | M ≤ starInact root par y D} D₀ γ} := by
    ext γ
    simp only [Set.mem_ofPred_eq, wordVisits_ownStep_iff]
  rw [hset]
  have hc0 : (0 : ℝ) ≤ 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) :=
    div_nonneg (by linarith) (by positivity)
  have hfB : ∀ D ∈ {D | M ≤ starInact root par y D}, 1 ≤ lyapA root par y M D := by
    intro D hD
    have hD' : M ≤ starInact root par y D := hD
    unfold lyapA
    have h1 : (1 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hD'
    split_ifs <;> nlinarith
  have hf : ∀ D ∉ {D | M ≤ starInact root par y D},
      ∑ g, ownW q root par z g * lyapA root par y M (ownStep root par z D g) ≤
        lyapA root par y M D + 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := by
    intro D _
    rw [T.sum_ownW_ownStep hn q z D]
    have hsum := T.sum_gateDrift_le hy hyz q D (lyapA_local y M)
      (By := if y ∈ D then (1 - coefP q) * (2 ^ starInact root par y D / 2 ^ M) * (2 - 1) else 0)
      (fun c => if y ∈ D ∧ c ∉ D then lyapA root par y M D * (1 - 3 / 2 * coefP q) else 0)
      (by split_ifs
          · exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
          · exact le_rfl)
      (fun e he => T.parent_gateDrift_le hy hS he q (F := lyapA root par y M) (G₁ := fun _ => 0)
        (G₂ := fun D => 2 ^ starInact root par y D / 2 ^ M) (a := 1) (b := 2) (fun D => by simp [lyapA])
        (fun _ _ _ => rfl) (fun D D' h => by simp only [starInact_congr h])
        (by positivity : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M) (by norm_num))
      (fun c hc e he => T.child_gateDrift_lyapA hc he hS hq M)
    have key : 2 * (if y ∈ D then (1 - coefP q) * (2 ^ starInact root par y D / 2 ^ M) * (2 - 1) else 0) +
        2 * ∑ c ∈ daryChildren root par y,
          (if y ∈ D ∧ c ∉ D then lyapA root par y M D * (1 - 3 / 2 * coefP q) else 0) ≤
        2 * (1 - coefP q) / 2 ^ M := by
      by_cases hyD : y ∈ D
      · simp only [hyD, true_and, ite_true]
        rw [sum_ite_not_mem_children]
        have hA : lyapA root par y M D = 2 ^ starInact root par y D / 2 ^ M := by simp [lyapA, hyD]
        rw [hA]
        rcases Nat.eq_zero_or_pos (starInact root par y D) with h0 | hpos
        · rw [h0]
          simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          apply le_of_eq
          ring
        · have hA0 : (0 : ℝ) ≤ 2 ^ starInact root par y D / 2 ^ M := by positivity
          have hi : (1 : ℝ) ≤ starInact root par y D := by exact_mod_cast hpos
          have hR : (0 : ℝ) ≤ 2 * (1 - coefP q) / 2 ^ M := div_nonneg (by linarith) (by positivity)
          nlinarith [mul_nonneg (mul_nonneg hA0 (sub_nonneg.2 hi)) (by linarith : (0 : ℝ) ≤ 3 / 2 * coefP q - 1),
            mul_nonneg hA0 (by linarith : (0 : ℝ) ≤ 5 * coefP q - 4)]
      · simp only [hyD, false_and, ite_false, sum_const_zero, mul_zero, add_zero]
        exact div_nonneg (by linarith) (by positivity)
    have h2 : (∑ e ∈ ownEdges root par z, gateDrift q (darySub par z) D (lyapA root par y M) e) /
        #(ownEdges root par z) ≤ 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) := by
      rw [div_le_iff₀ hE]
      calc _ ≤ _ := hsum.trans key
        _ = 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) * #(ownEdges root par z) := by
          field_simp
    linarith
  refine (Rqc.wordProb_wordVisits_le_leak (ownStep root par z) (ownW_nonneg q root par z) (T.sum_ownW hn q z)
    {D | M ≤ starInact root par y D} (lyapA root par y M) hc0 (lyapA_nonneg y M) hfB hf L D₀).trans ?_
  have hf0 : lyapA root par y M D₀ ≤ 2 ^ (starInact root par y D₀ + 1) / 2 ^ M := by
    unfold lyapA
    have hpow : (2 : ℝ) ^ (starInact root par y D₀ + 1) / 2 ^ M = 2 * (2 ^ starInact root par y D₀ / 2 ^ M) := by
      rw [pow_succ]
      ring
    rw [hpow]
    have : (0 : ℝ) ≤ 2 ^ starInact root par y D₀ / 2 ^ M := by positivity
    split_ifs <;> linarith
  have hcL : 2 * (1 - coefP q) / (#(ownEdges root par z) * 2 ^ M) * L =
      2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ M) := by ring
  linarith

/-- **A good star stays good, the form used later.** If at most `9 d / 20` children of `y` are inactive in `D₀`, the
probability that some prefix leads to more than `d / 2` inactive children is at most
`1 / 2 ^ (d / 20) + 2 (1 - p) L / (#(ownEdges z) 2 ^ (d / 2 + 1))` (natural divisions in the exponents). -/
theorem IsDaryTree.star_stays_half (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y z : Fin n} (hy : ht y = 1) (hyz : y ∈ darySub par z) (L : ℕ) {D₀ : Finset (Fin n)}
    (h20 : 20 * starInact root par y D₀ ≤ 9 * d) :
    Rqc.wordProb (ownW q root par z) L
        {γ | ∃ (k : ℕ) (hk : k ≤ L), d < 2 * starInact root par y (localRun root par z (wordTake γ k hk) D₀)} ≤
      1 / 2 ^ (d / 20) + 2 * (1 - coefP q) * L / (#(ownEdges root par z) * 2 ^ (d / 2 + 1)) := by
  refine (wordProb_mono_set (ownW_nonneg q root par z) ?_).trans
    ((T.star_stays_good hn hq hy hyz (d / 2 + 1) L D₀).trans ?_)
  · rintro γ ⟨k, hk, h⟩
    exact ⟨k, hk, by omega⟩
  · have : (2 : ℝ) ^ (starInact root par y D₀ + 1) / 2 ^ (d / 2 + 1) ≤ 1 / 2 ^ (d / 20) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-! ## A star started from its centre fills -/

theorem coefP_lt_one' {q : ℕ} (hq : 2 ≤ q) : coefP q < 1 := by
  unfold coefP
  rw [div_lt_one (by positivity)]
  linarith

/-- `x = (1 - p) (1 + 20 (1 - p) / (9 δ)) / p`. -/
def starX (p δ : ℝ) : ℝ := (1 - p) * (1 + 20 * (1 - p) / (9 * δ)) / p

/-- `r = p x / (x - (1 - p))`, chosen so that `p x + (1 - p) r = r x`. -/
def starR (p δ : ℝ) : ℝ := p * starX p δ / (starX p δ - (1 - p))

theorem starX_starR_facts {p δ : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p < 1) (hδ : 100 ≤ δ) :
    0 ≤ starX p δ ∧ 0 < starR p δ ∧ 1 ≤ starR p δ ∧ starR p δ * (starX p δ - (1 - p)) = p * starX p δ ∧
      (∀ k : ℝ, 9 * δ ≤ 20 * k →
        (1 - p) * (starR p δ - 1) + k * (p * starX p δ + (1 - p) * starR p δ - 1) ≤ 0) ∧
      1 / starR p δ ≤ 1 / 4 + 1 / 225 := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 20 * (1 - p) / (9 * δ) := ⟨_, rfl⟩
  have hp0 : 0 < p := by linarith
  have hu0 : 0 < 1 - p := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg (by linarith) (by linarith)
  have hε1 : ε ≤ 1 / 225 := by
    rw [hε, div_le_iff₀ (by linarith)]
    linarith
  have hx : starX p δ = (1 - p) * (1 + ε) / p := by rw [starX, hε]
  have hr : starR p δ = p * starX p δ / (starX p δ - (1 - p)) := rfl
  generalize starX p δ = x at hx hr
  generalize starR p δ = r at hr
  have hpx : p * x = (1 - p) * (1 + ε) := by
    rw [hx]
    field_simp
  have hw : x - (1 - p) = (1 - p) * (1 - p + ε) / p := by
    rw [hx]
    field_simp
    ring
  have hw0 : 0 < x - (1 - p) := by
    rw [hw]
    exact div_pos (mul_pos hu0 (by linarith)) hp0
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hp0]
    nlinarith
  have hrw : r * (x - (1 - p)) = p * x := by
    rw [hr]
    exact div_mul_cancel₀ _ hw0.ne'
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hw0, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx1 hu0.le]
  refine ⟨hx0.le, by linarith, hr1, hrw, fun k hk => ?_, ?_⟩
  · have e1 : (1 - p) * (r - 1) * (x - (1 - p)) = (1 - p) * ((1 - p) * (1 - x)) := by
      linear_combination (1 - p) * hrw
    have e2 : (p * x + (1 - p) * r - 1) * (x - (1 - p)) = -((1 - p) * ε * (1 - x)) := by
      linear_combination (1 - p) * hrw + (x - 1) * hpx
    have hkε : 1 - p ≤ k * ε := by
      have : k * ε = 20 * k * (1 - p) / (9 * δ) := by rw [hε]; ring
      rw [this, le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hk hu0.le]
    have hprod : ((1 - p) * (r - 1) + k * (p * x + (1 - p) * r - 1)) * (x - (1 - p)) ≤ 0 := by
      have : ((1 - p) * (r - 1) + k * (p * x + (1 - p) * r - 1)) * (x - (1 - p)) =
          (1 - p) * (1 - x) * ((1 - p) - k * ε) := by
        linear_combination e1 + k * e2
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0.le (by linarith)) (by linarith)
    by_contra hcon
    rw [not_le] at hcon
    linarith [mul_pos hcon hw0]
  · have hinv : 1 / r = (1 - p + ε) / (p * (1 + ε)) := by
      rw [hr, one_div_div, hw, hpx]
      field_simp
    rw [hinv, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ 1 + ε)]

/-- The configurations with at least `11 d / 20` active children of `y`. -/
def starTarget (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (d : ℕ) : Set (Finset (Fin n)) :=
  {D | 11 * d ≤ 20 * starAct root par y D}

/-- The configurations in which `y` and all its children are inactive. -/
def starDead (root : Fin n) (par : Fin n → Fin n) (y : Fin n) : Set (Finset (Fin n)) :=
  {D | y ∉ D ∧ starAct root par y D = 0}

/-- The potential for dying first: `x ^ starAct y D`, divided by `r` when `y ∈ D`. -/
def lyapDie (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (x r : ℝ) (D : Finset (Fin n)) : ℝ :=
  x ^ starAct root par y D * (if y ∈ D then 1 / r else 1)

/-- The potential for the time: `starInact y D`, plus `7 / 2` when `y ∉ D`. -/
def lyapTime (root : Fin n) (par : Fin n → Fin n) (y : Fin n) (D : Finset (Fin n)) : ℝ :=
  starInact root par y D + (if y ∈ D then 0 else 7 / 2)

theorem lyapDie_local (y : Fin n) (x r : ℝ) : StarLocal root par y (lyapDie root par y x r) := by
  intro D D' hy hc
  unfold lyapDie
  rw [starAct_congr hc]
  simp only [hy]

theorem lyapTime_local (y : Fin n) : StarLocal root par y (lyapTime root par y) := by
  intro D D' hy hc
  unfold lyapTime
  rw [starInact_congr hc]
  simp only [hy]

theorem IsDaryTree.starAct_singleton (T : IsDaryTree d H root par ht) (y : Fin n) :
    starAct root par y {y} = 0 := by
  unfold starAct
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c hc h
  rw [mem_singleton] at h
  rw [h] at hc
  exact T.not_mem_daryChildren_self y hc

theorem IsDaryTree.starInact_singleton (T : IsDaryTree d H root par ht) {y : Fin n} (hy : ht y = 1) :
    starInact root par y {y} = d := by
  have h := starAct_add_starInact (root := root) (par := par) y {y}
  rw [T.starAct_singleton, T.card_daryChildren (by omega)] at h
  omega

theorem IsDaryTree.card_ownEdges_le (T : IsDaryTree d H root par ht) {y : Fin n} (hy : ht y = 1) :
    #(ownEdges root par y) ≤ 2 * (d + 1) := by
  have h1 := T.card_treeEdgesIn (darySub par y)
  have h2 := T.card_darySub y
  rw [hy] at h2
  simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one] at h2
  have h3 := card_erase_le (s := darySub par y) (a := root)
  show #(treeEdgesIn root par (darySub par y)) ≤ _
  omega

theorem IsDaryTree.child_gateDrift_lyapDie (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)}
    {y c : Fin n} (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c})
    (hS : insert y (daryChildren root par y) ⊆ S) (q : ℕ) {x r : ℝ} (hr0 : 0 < r)
    (hrx : r * (x - (1 - coefP q)) = coefP q * x) :
    gateDrift q S D (lyapDie root par y x r) e ≤
      if y ∈ D ∧ c ∉ D then
        x ^ starAct root par y D / r * (coefP q * x + (1 - coefP q) * r - 1) else 0 := by
  obtain ⟨h0, h1, h2⟩ := T.child_gate_cases (D := D) hc he hS
  by_cases hcf : (c ∈ D ↔ y ∈ D)
  · rw [gateDrift_eq_zero (lyapDie_local y x r) (h0 hcf), ite_eq_right (fun h => h.2 (hcf.2 h.1))]
  · by_cases hyD : y ∈ D
    · have hcD : c ∉ D := fun h => hcf ⟨fun _ => hyD, fun _ => h⟩
      obtain ⟨yt, at_, -, yf, af, -⟩ := h1 hyD hcD
      rw [ite_eq_left ⟨hyD, hcD⟩]
      unfold gateDrift lyapDie
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_left hyD, at_, af, pow_succ]
      apply le_of_eq
      field_simp
    · have hcD : c ∈ D := by tauto
      obtain ⟨yt, at_, -, yf, af, -⟩ := h2 hyD hcD
      rw [ite_eq_right (fun h => hyD h.1)]
      unfold gateDrift lyapDie
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_right hyD, at_, ← af, pow_succ]
      have hpr : coefP q * x / r = x - (1 - coefP q) := by
        rw [div_eq_iff hr0.ne']
        linarith
      apply le_of_eq
      calc _ = x ^ starAct root par y (stepIn S D e false) * (coefP q * x / r + (1 - coefP q) - x) := by ring
        _ = 0 := by rw [hpr]; ring

theorem IsDaryTree.child_gateDrift_lyapTime (T : IsDaryTree d H root par ht) {S D : Finset (Fin n)}
    {y c : Fin n} (hc : c ∈ daryChildren root par y) {e : Edge n} (he : e ∈ treeEdgesIn root par {c})
    (hS : insert y (daryChildren root par y) ⊆ S) (q : ℕ) :
    gateDrift q S D (lyapTime root par y) e ≤
      if y ∈ D then (if c ∉ D then 7 / 2 - 9 / 2 * coefP q else 0)
      else (if c ∈ D then 1 - 9 / 2 * coefP q else 0) := by
  obtain ⟨h0, h1, h2⟩ := T.child_gate_cases (D := D) hc he hS
  by_cases hcf : (c ∈ D ↔ y ∈ D)
  · rw [gateDrift_eq_zero (lyapTime_local y) (h0 hcf)]
    split_ifs <;> first | exact le_rfl | (exfalso; tauto)
  · by_cases hyD : y ∈ D
    · have hcD : c ∉ D := fun h => hcf ⟨fun _ => hyD, fun _ => h⟩
      obtain ⟨yt, -, it, yf, -, i_f⟩ := h1 hyD hcD
      rw [ite_eq_left hyD, ite_eq_left hcD]
      unfold gateDrift lyapTime
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_left hyD, i_f, ← it]
      push_cast
      apply le_of_eq
      ring
    · have hcD : c ∈ D := by tauto
      obtain ⟨yt, -, it, yf, -, i_f⟩ := h2 hyD hcD
      rw [ite_eq_right hyD, ite_eq_left hcD]
      unfold gateDrift lyapTime
      rw [ite_eq_left yt, ite_eq_right yf, ite_eq_right hyD, it, i_f]
      push_cast
      apply le_of_eq
      ring

/-- **Dying first.** In the chain of `y` stopped in `starTarget`, started from `{y}`, the probability of reaching
`starDead` within `L` steps is at most `1 / r`, for `x`, `r` as in `starX_starR_facts`. -/
theorem IsDaryTree.star_die_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {y : Fin n}
    (hy : ht y = 1) {x r : ℝ} (hx0 : 0 ≤ x) (hr0 : 0 < r) (hr1 : 1 ≤ r)
    (hrx : r * (x - (1 - coefP q)) = coefP q * x)
    (hkey : ∀ k : ℝ, 9 * (d : ℝ) ≤ 20 * k →
      (1 - coefP q) * (r - 1) + k * (coefP q * x + (1 - coefP q) * r - 1) ≤ 0) (L : ℕ) :
    Rqc.wordProb (ownW q root par y) L
        {γ | Rqc.wordVisits (stopStep (ownStep root par y) (starTarget root par y d)) (starDead root par y) {y} γ} ≤
      1 / r := by
  have hp1 := Coins.coefP_le_one q
  have hS := star_subset_darySub (root := root) (mem_darySub_self (par := par) y)
  have hCh : #(daryChildren root par y) = d := T.card_daryChildren (by omega)
  have hE : (0 : ℝ) < #(ownEdges root par y) := by exact_mod_cast (T.ownEdges_nonempty hn y).card_pos
  have hr' := hr0.ne'
  have hf0 : ∀ D, 0 ≤ lyapDie root par y x r D := by
    intro D
    unfold lyapDie
    split_ifs
    · exact mul_nonneg (pow_nonneg hx0 _) (by positivity)
    · exact mul_nonneg (pow_nonneg hx0 _) zero_le_one
  have hfB : ∀ D ∈ starDead root par y, 1 ≤ lyapDie root par y x r D := by
    rintro D ⟨hyD, h0⟩
    simp [lyapDie, hyD, h0]
  have hf : ∀ D ∉ starDead root par y, ∑ g, ownW q root par y g *
      lyapDie root par y x r (stopStep (ownStep root par y) (starTarget root par y d) D g) ≤
        lyapDie root par y x r D := by
    intro D _
    by_cases hT : D ∈ starTarget root par y d
    · simp only [stopStep_of_mem _ hT]
      rw [← sum_mul, T.sum_ownW hn q y, one_mul]
    · simp only [stopStep_of_not_mem _ hT]
      rw [T.sum_ownW_ownStep hn q y D]
      have hsum := T.sum_gateDrift_le hy (mem_darySub_self y) q D (lyapDie_local y x r)
        (By := if y ∈ D then (1 - coefP q) * x ^ starAct root par y D * (1 - 1 / r) else 0)
        (fun c => if y ∈ D ∧ c ∉ D then
          x ^ starAct root par y D / r * (coefP q * x + (1 - coefP q) * r - 1) else 0)
        (by
          split_ifs
          · refine mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hx0 _)) ?_
            rw [sub_nonneg, div_le_one hr0]
            exact hr1
          · exact le_rfl)
        (fun e he => T.parent_gateDrift_le hy hS he q (F := lyapDie root par y x r) (G₁ := fun _ => 0)
          (G₂ := fun D => x ^ starAct root par y D) (a := 1 / r) (b := 1) (fun D => by simp [lyapDie])
          (fun _ _ _ => rfl) (fun D D' h => by simp only [starAct_congr h])
          (pow_nonneg hx0 _ : (0 : ℝ) ≤ x ^ starAct root par y D)
          (by rw [div_le_one hr0]; exact hr1))
        (fun c hc e he => T.child_gateDrift_lyapDie hc he hS q hr0 hrx)
      have key : 2 * (if y ∈ D then (1 - coefP q) * x ^ starAct root par y D * (1 - 1 / r) else 0) +
          2 * ∑ c ∈ daryChildren root par y, (if y ∈ D ∧ c ∉ D then
            x ^ starAct root par y D / r * (coefP q * x + (1 - coefP q) * r - 1) else 0) ≤ 0 := by
        by_cases hyD : y ∈ D
        · simp only [hyD, true_and, ite_true]
          rw [sum_ite_not_mem_children]
          have hT' : ¬(11 * d ≤ 20 * starAct root par y D) := hT
          have hsum' := starAct_add_starInact (root := root) (par := par) y D
          have h9 : 9 * (d : ℝ) ≤ 20 * (starInact root par y D : ℝ) := by
            have : 9 * d ≤ 20 * starInact root par y D := by omega
            exact_mod_cast this
          have hk := hkey _ h9
          have heq : 2 * ((1 - coefP q) * x ^ starAct root par y D * (1 - 1 / r)) +
              2 * ((starInact root par y D : ℝ) *
                (x ^ starAct root par y D / r * (coefP q * x + (1 - coefP q) * r - 1))) =
              2 * x ^ starAct root par y D / r * ((1 - coefP q) * (r - 1) +
                (starInact root par y D : ℝ) * (coefP q * x + (1 - coefP q) * r - 1)) := by
            field_simp
          rw [heq]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hx0 _)) hr0.le) hk
        · simp only [hyD, false_and, ite_false, sum_const_zero, mul_zero, add_zero, le_refl]
      have : (∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (lyapDie root par y x r) e) /
          #(ownEdges root par y) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (hsum.trans key) hE.le
      linarith
  calc _ ≤ lyapDie root par y x r {y} :=
        Rqc.wordProb_wordVisits_le _ (ownW_nonneg q root par y) (T.sum_ownW hn q y) _ _ hf0 hfB hf L {y}
    _ = 1 / r := by simp [lyapDie, T.starAct_singleton]

/-- **Not absorbed in time.** In the chain of `y` stopped in `starTarget`, started from `{y}`, the probability of
reaching neither `starTarget` nor `starDead` within `L` steps is at most `5 (d + 1) d / (13 L)`. -/
theorem IsDaryTree.star_slow_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {y : Fin n} (hy : ht y = 1) (hd : 100 ≤ d) {L : ℕ} (hL : 0 < L) :
    Rqc.wordProb (ownW q root par y) L
        {γ | ¬ Rqc.wordVisits (stopStep (ownStep root par y) (starTarget root par y d))
          (starTarget root par y d ∪ starDead root par y) {y} γ} ≤
      5 * ((d : ℝ) + 1) / 13 * d / L := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hS := star_subset_darySub (root := root) (mem_darySub_self (par := par) y)
  have hCh : #(daryChildren root par y) = d := T.card_daryChildren (by omega)
  have hE : (0 : ℝ) < #(ownEdges root par y) := by exact_mod_cast (T.ownEdges_nonempty hn y).card_pos
  have hEle : (#(ownEdges root par y) : ℝ) ≤ 2 * ((d : ℝ) + 1) := by exact_mod_cast T.card_ownEdges_le hy
  have hc0 : (0 : ℝ) ≤ 5 * ((d : ℝ) + 1) / 13 := by positivity
  have hg0 : ∀ D, 0 ≤ 5 * ((d : ℝ) + 1) / 13 * lyapTime root par y D := by
    intro D
    unfold lyapTime
    have : (0 : ℝ) ≤ (if y ∈ D then 0 else 7 / 2) := by split_ifs <;> norm_num
    positivity
  have hg : ∀ D ∉ starTarget root par y d ∪ starDead root par y, ∑ g, ownW q root par y g *
      (5 * ((d : ℝ) + 1) / 13 *
        lyapTime root par y (stopStep (ownStep root par y) (starTarget root par y d) D g)) ≤
        5 * ((d : ℝ) + 1) / 13 * lyapTime root par y D - 1 := by
    intro D hD
    rw [Set.mem_union, not_or] at hD
    obtain ⟨hT, hDead⟩ := hD
    simp only [stopStep_of_not_mem _ hT]
    have hlin : ∑ g, ownW q root par y g * (5 * ((d : ℝ) + 1) / 13 * lyapTime root par y (ownStep root par y D g)) =
        5 * ((d : ℝ) + 1) / 13 * ∑ g, ownW q root par y g * lyapTime root par y (ownStep root par y D g) := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    rw [hlin, T.sum_ownW_ownStep hn q y D]
    have hsum := T.sum_gateDrift_le hy (mem_darySub_self y) q D (lyapTime_local y)
      (By := if y ∈ D then (1 - coefP q) * 1 * (7 / 2 - 0) else 0)
      (fun c => if y ∈ D then (if c ∉ D then 7 / 2 - 9 / 2 * coefP q else 0)
        else (if c ∈ D then 1 - 9 / 2 * coefP q else 0))
      (by split_ifs <;> linarith)
      (fun e he => T.parent_gateDrift_le hy hS he q (F := lyapTime root par y)
        (G₁ := fun D => (starInact root par y D : ℝ)) (G₂ := fun _ => 1) (a := 0) (b := 7 / 2)
        (fun D => by simp [lyapTime]) (fun D D' h => by simp only [starInact_congr h]) (fun _ _ _ => rfl)
        (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num))
      (fun c hc e he => T.child_gateDrift_lyapTime hc he hS q)
    have key : 2 * (if y ∈ D then (1 - coefP q) * 1 * (7 / 2 - 0) else 0) +
        2 * ∑ c ∈ daryChildren root par y, (if y ∈ D then (if c ∉ D then 7 / 2 - 9 / 2 * coefP q else 0)
          else (if c ∈ D then 1 - 9 / 2 * coefP q else 0)) ≤ -26 / 5 := by
      by_cases hyD : y ∈ D
      · simp only [hyD, ite_true]
        rw [sum_ite_not_mem_children]
        have hT' : ¬(11 * d ≤ 20 * starAct root par y D) := hT
        have hsum' := starAct_add_starInact (root := root) (par := par) y D
        have h45 : (45 : ℝ) ≤ starInact root par y D := by
          have : 45 ≤ starInact root par y D := by omega
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonpos_right h45 (by linarith : 7 / 2 - 9 / 2 * coefP q ≤ 0)]
      · simp only [hyD, ite_false, mul_zero, zero_add]
        rw [sum_ite_mem_children]
        have hne : starAct root par y D ≠ 0 := fun h => hDead ⟨hyD, h⟩
        have h1 : (1 : ℝ) ≤ starAct root par y D := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
        nlinarith [mul_le_mul_of_nonpos_right h1 (by linarith : 1 - 9 / 2 * coefP q ≤ 0)]
    have hdrift := hsum.trans key
    have h2 : 5 * ((d : ℝ) + 1) / 13 *
        ((∑ e ∈ ownEdges root par y, gateDrift q (darySub par y) D (lyapTime root par y) e) /
          #(ownEdges root par y)) ≤ -1 := by
      rw [mul_div_assoc', div_le_iff₀ hE]
      nlinarith [mul_le_mul_of_nonneg_left hdrift hc0]
    nlinarith [h2]
  calc _ ≤ 5 * ((d : ℝ) + 1) / 13 * lyapTime root par y {y} / L :=
        Rqc.wordProb_not_wordVisits_le _ (ownW_nonneg q root par y) (T.sum_ownW hn q y) _ _ hg0 hg hL {y}
    _ = 5 * ((d : ℝ) + 1) / 13 * d / L := by
        simp [lyapTime, T.starInact_singleton hy]

/-- **A star started from its centre fills.** For `100 ≤ d` and `y` of height `1`, in the chain of `y` started from
`{y}`, the probability that some prefix of a word of length `20 d (d + 1)` of own gates of `y` leads to a configuration
with at least `11 d / 20` active children is at least `18 / 25`. -/
theorem IsDaryTree.star_fills (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {y : Fin n}
    (hy : ht y = 1) (hd : 100 ≤ d) :
    18 / 25 ≤ Rqc.wordProb (ownW q root par y) (20 * d * (d + 1))
      {γ | ∃ (k : ℕ) (hk : k ≤ 20 * d * (d + 1)),
        11 * d ≤ 20 * starAct root par y (localRun root par y (wordTake γ k hk) {y})} := by
  have hp := coefP_ge q hq
  have hp1 := coefP_lt_one' hq
  have hdR : (100 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hx0, hr0, hr1, hrx, hkey, hinv⟩ := starX_starR_facts hp hp1 hdR
  have hπ0 := ownW_nonneg q root par y
  have hπ1 := T.sum_ownW hn q y
  have hLpos : 0 < 20 * d * (d + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.succ_pos d)
  have hA := T.star_die_le hn q hy hx0 hr0 hr1 hrx hkey (20 * d * (d + 1))
  have hB := T.star_slow_le hn hq hy hd hLpos
  have hBv : 5 * ((d : ℝ) + 1) / 13 * d / ((20 * d * (d + 1) : ℕ) : ℝ) = 1 / 52 := by
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hBv] at hB
  have hset : {γ : Fin (20 * d * (d + 1)) → OwnGate root par y | ∃ (k : ℕ) (hk : k ≤ 20 * d * (d + 1)),
      11 * d ≤ 20 * starAct root par y (localRun root par y (wordTake γ k hk) {y})} =
      {γ | Rqc.wordVisits (ownStep root par y) (starTarget root par y d) {y} γ} := by
    ext γ
    simp only [Set.mem_ofPred_eq, wordVisits_ownStep_iff, starTarget]
  rw [hset]
  have hsub : {γ : Fin (20 * d * (d + 1)) → OwnGate root par y |
      Rqc.wordVisits (ownStep root par y) (starTarget root par y d) {y} γ}ᶜ ⊆
      {γ | Rqc.wordVisits (stopStep (ownStep root par y) (starTarget root par y d)) (starDead root par y) {y} γ} ∪
        {γ | ¬ Rqc.wordVisits (stopStep (ownStep root par y) (starTarget root par y d))
          (starTarget root par y d ∪ starDead root par y) {y} γ} := by
    intro γ hγ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hγ
    by_cases hv : Rqc.wordVisits (stopStep (ownStep root par y) (starTarget root par y d))
        (starTarget root par y d ∪ starDead root par y) {y} γ
    · rcases wordVisits_union _ _ _ _ _ hv with h | h
      · exact absurd ((wordVisits_stopStep _ _ _ _).1 h) hγ
      · exact Or.inl h
    · exact Or.inr hv
  have hc := Rqc.wordProb_compl hπ1
    {γ : Fin (20 * d * (d + 1)) → OwnGate root par y |
      Rqc.wordVisits (ownStep root par y) (starTarget root par y d) {y} γ}
  have hU := (wordProb_mono_set hπ0 hsub).trans (Rqc.wordProb_union_le hπ0 _ _)
  linarith

end StrongDesign
