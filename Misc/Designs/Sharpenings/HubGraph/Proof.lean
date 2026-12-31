import Misc.Designs.Sharpenings.HubGraph.CoverPolicy
import Misc.Designs.Sharpenings.HubGraph.Design
import Misc.Designs.Sharpenings.HubGraph.DiscEarly
import Misc.Designs.Sharpenings.HubGraph.DiscLate
import Misc.Designs.Sharpenings.HubGraph.Graph
import Misc.Designs.Sharpenings.HubGraph.HideMany
import Misc.Designs.Sharpenings.HubGraph.HideOne
import Misc.Designs.Sharpenings.HubGraph.HideSame
import Misc.Designs.Sharpenings.HubGraph.HubReach
import Misc.Designs.Sharpenings.HubGraph.LabelCover
import Misc.Designs.Sharpenings.HubGraph.LabelRate
import Misc.Designs.Sharpenings.HubGraph.Moments
import Misc.Designs.Sharpenings.HubGraph.Noise
import Misc.Designs.Sharpenings.HubGraph.Restrict
import Misc.Designs.Sharpenings.HubGraph.Smooth
import Misc.Designs.Sharpenings.HubGraph.SuppCover
import Misc.Designs.Sharpenings.HubGraph.Window

/-!
# Random edges of a hub graph form a strong 2-design

**`strongDesignHubGraph : StrongDesignHubGraph`**. For given `q, η, ε` the design property is `HubDesign`, for the graphs of
`HubWeight`. One sequence of graphs that serves all `q, η, ε` is found as follows. The stage `j` stands for all `q ≤ j + 2` and
for `η = ε = 1/(j + 1)`. For every `j` there are graphs of the stage `j` on `n` sites for all large `n`. The graph on `n` sites
is one of the stage `J n`, where `J n` tends slowly to infinity.
-/

open Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover
open ApproxDesign (IsStrongDesign scheduleLaw)

/-! ## Bounds for finitely many parameters -/

theorem exists_pos_le (f : ℕ → ℝ) (hf : ∀ i, 0 < f i) (Q : ℕ) : ∃ E : ℝ, 0 < E ∧ ∀ i < Q, E ≤ f i := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ Q ih =>
    obtain ⟨E, hE, h⟩ := ih
    refine ⟨min E (f Q), lt_min hE (hf Q), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact (min_le_left _ _).trans (h i h1)
    · rw [h1]
      exact min_le_right _ _

theorem exists_pos_ge (f : ℕ → ℝ) (Q : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ i < Q, f i ≤ L := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ Q ih =>
    obtain ⟨L, hL, h⟩ := ih
    refine ⟨max L (f Q), lt_max_of_lt_left hL, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact (h i h1).trans (le_max_left _ _)
    · rw [h1]
      exact le_max_right _ _

/-! ## Stages -/

/-- `G` is a graph of the stage `j`: a hub graph with a hub of at most `n/(j + 1)` sites whose random edges form a strong
2-design for all `q ≤ j + 2` and `η = ε = 1/(j + 1)`. -/
def Stage (j : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hub : Finset (Fin n)) : Prop :=
  IsHubGraph G hub ∧ (hub.card : ℝ) ≤ 1 / ((j : ℝ) + 1) * n ∧
    ∀ q : ℕ, 2 ≤ q → q < j + 3 → ∀ (T : ℕ) (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
      pairCount q (1 / ((j : ℝ) + 1)) n ≤ T →
        IsStrongDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 (1 / ((j : ℝ) + 1))

/-- Every stage has graphs for all large `n`. -/
theorem exists_stage (hW : HubWeight) (hD : HubDesign) (j : ℕ) : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (hub : Finset (Fin n)), Stage j G hub := by
  have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  choose ε₀ L hε₀ hL hd using fun q : ℕ =>
    hD (q + 2) (1 / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) (Nat.le_add_left 2 q) hj hj
  obtain ⟨E, hE, hE'⟩ := exists_pos_le ε₀ hε₀ (j + 1)
  obtain ⟨M, hM, hM'⟩ := exists_pos_ge L (j + 1)
  obtain ⟨m, c, C, δ₀, hc, hδ, hδ', n₁, hG⟩ := hW (1 / ((j : ℝ) + 1)) E M hj hE hM
  have h2 : ∀ q : ℕ, ∃ n₀ : ℕ, q < j + 1 → ∀ (n T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hub : Finset (Fin n)) (blk : Fin n → Fin m) (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1), n₀ ≤ n →
      IsRobust (1 / ((j : ℝ) + 1)) E M m c C δ₀ G hub blk → pairCount ((q + 2 : ℕ) : ℝ) (1 / ((j : ℝ) + 1)) n ≤ T →
        IsStrongDesign (scheduleLaw (q + 2) (randomEdges (reW G) h0 h1 T)) 2 (1 / ((j : ℝ) + 1)) := by
    intro q
    by_cases hq : q < j + 1
    · obtain ⟨n₀, hn₀⟩ := hd q m c C δ₀ (1 / ((j : ℝ) + 1)) E M hc hδ hδ' (hE' q hq) (hM' q hq)
      exact ⟨n₀, fun _ => hn₀⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose n₂ hn₂ using h2
  refine ⟨max n₁ ((range (j + 1)).sup n₂), fun n hn => ?_⟩
  obtain ⟨G, dec, hub, blk, hR⟩ := hG n ((le_max_left _ _).trans hn)
  refine ⟨G, dec, hub, hR.1, hR.2.1, fun q hq hqj T h0 h1 hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hk : k < j + 1 := by omega
  exact hn₂ k hk n T G hub blk h0 h1
    ((Finset.le_sup (f := n₂) (Finset.mem_range.2 hk)).trans ((le_max_right _ _).trans hn)) hR hT

/-- `pairCount` increases with `η`. -/
theorem pairCount_mono {q : ℝ} (hq : 2 ≤ q) {η η' : ℝ} (h : η ≤ η') (n : ℕ) : pairCount q η n ≤ pairCount q η' n := by
  unfold pairCount
  have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h2 : 0 < 4 * (q ^ 2 - 1) := by nlinarith only [hq]
  have h3 : 0 ≤ (q ^ 2 + 1) / (4 * (q ^ 2 - 1)) := div_nonneg (by positivity) h2.le
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (mul_nonneg (mul_nonneg h3 n.cast_nonneg) h1)

/-- **One sequence of graphs** from the graphs of all stages. -/
theorem strongDesignHubGraph_of (hW : HubWeight) (hD : HubDesign) : StrongDesignHubGraph := by
  choose N hN using exists_stage hW hD
  set J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n with hJ
  have hJN : ∀ n, N 0 ≤ n → N (J n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have hJge : ∀ j n, j ≤ n → N j ≤ n → j ≤ J n := fun j n h1 h2 =>
    Nat.le_findGreatest (P := fun j => N j ≤ n) h1 h2
  have hex : ∀ n, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (hub : Finset (Fin n)),
      N 0 ≤ n → Stage (J n) G hub := by
    intro n
    by_cases hn : N 0 ≤ n
    · obtain ⟨G, dec, hub, h⟩ := hN (J n) n (hJN n hn)
      exact ⟨G, dec, hub, fun _ => h⟩
    · exact ⟨⊥, Classical.decRel _, ∅, fun h => absurd h hn⟩
  choose G dec hub hS using hex
  have hinv : ∀ {j n : ℕ}, j ≤ J n → 1 / ((J n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := fun {j n} h =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  refine ⟨G, dec, hub, fun η hη => ?_, ⟨N 0, fun n hn => (hS n hn).1⟩, fun q η ε hq hη hε => ?_⟩
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
    refine ⟨max (N 0) (max j (N j)), fun n hn => ?_⟩
    have h0 := (le_max_left _ _).trans hn
    have h1 := (le_max_right _ _).trans hn
    have hjJ := hJge j n ((le_max_left _ _).trans h1) ((le_max_right _ _).trans h1)
    exact (hS n h0).2.1.trans (mul_le_mul_of_nonneg_right ((hinv hjJ).trans hj.le) n.cast_nonneg)
  · obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt (lt_min hη hε)
    set j := max j₁ q with hj
    have hj' : 1 / ((j : ℝ) + 1) ≤ min η ε :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left j₁ q))).trans hj₁.le
    refine ⟨max (N 0) (max j (N j)), fun n T h0 h1 hn hT => ?_⟩
    have hn0 := (le_max_left _ _).trans hn
    have hn1 := (le_max_right _ _).trans hn
    have hjJ := hJge j n ((le_max_left _ _).trans hn1) ((le_max_right _ _).trans hn1)
    have h2 := (hinv hjJ).trans hj'
    have hqJ : q < J n + 3 := by
      have : q ≤ j := le_max_right j₁ q
      omega
    refine ApproxDesign.IsStrongDesign.mono ((hS n hn0).2.2 q hq hqJ T h0 h1 ?_) (h2.trans (min_le_right _ _))
    exact (pairCount_mono (by exact_mod_cast hq) (h2.trans (min_le_left _ _)) n).trans hT

/-! ## The main theorem -/

/-- **Random edges of a hub graph form a strong 2-design** after `(q² + 1)/(4 (q² - 1)) n log n` gates to leading order. -/
theorem strongDesignHubGraph : StrongDesignHubGraph :=
  strongDesignHubGraph_of hubWeight <|
    hubDesign
      (suppCover coverPolicy smoothList noiseEnough untouchedDecay hubReach windowFill windowKeep (discEarly windowKeep)
        discLate)
      (labelCover coverPolicy labelRough) listRestrictionW restrictSame restrictOpposite hideSame (hideMany hideOne)
      untouchedSmall untouchedLaw

end StrongDesign.HubGraph

end
