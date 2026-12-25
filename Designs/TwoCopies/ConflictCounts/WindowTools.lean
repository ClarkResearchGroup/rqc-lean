import Designs.Model.TwoQueries.DesignStatement
import Designs.TwoCopies.WeightFunction.WeightWindows
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Strong additive-error 2-designs: windows of fixed schedules

Tools for schedules with windows: monotonicity and reversal of `HasWindows` (`hasWindows_mono`, `hasWindows_rev_of`),
the window count for two queries in the same direction (`sameTypeCount_le`: at most `18 (log n + log (1/ε))`), and
`isWindow_of_coversG`: a block that fires every edge of a connected graph is a window. `mixed_le` bounds a mixed pair by
`τ(S)` and `τ(S^rev)`; it serves the results with sharper constants in `Misc/`. The theorem for graphs of bounded degree
is in `Designs/TwoCopies/WeightFunction/WindowDesigns.lean`.
-/

open Real

noncomputable section

namespace StrongDesign

/-! ## Windows: monotonicity and reversal -/

theorem hasWindows_mono {n L R : ℕ} {S : Fin L → Edge n} {P Q : List (Edge n) → Prop} (hPQ : ∀ B, P B → Q B)
    (h : HasWindows S R P) : HasWindows S R Q := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  exact ⟨W, Bw, fun k => hPQ _ (hP k), hS⟩

theorem hasWindows_rev_of {n L R : ℕ} {S : Fin L → Edge n} {P : List (Edge n) → Prop}
    (hP : ∀ B, P B → P B.reverse) (h : HasWindows S R P) : HasWindows (rev S) R P := by
  have h1 : Grid.HW (List.ofFn S) R P := h
  have h2 := Grid.HW_reverse hP R _ h1
  have h3 : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
  show Grid.HW (List.ofFn (rev S)) R P
  rw [h3]; exact h2

theorem gateGraph_reverse {n : ℕ} (B : List (Edge n)) : gateGraph B.reverse = gateGraph B := by
  unfold gateGraph
  congr 1
  ext z
  simp [List.mem_reverse]

theorem isWindow_reverse {n : ℕ} {B : List (Edge n)} (h : IsWindow B) : IsWindow B.reverse := by
  unfold IsWindow at *
  rw [gateGraph_reverse]; exact h

/-! ## Numerics -/

theorem sameTypeCount_le (n q : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sameTypeCount n q ε ≤ 18 * (Real.log n + Real.log (1 / ε)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hx : (9 / 8 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 / (4 * q) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hxpos : (0 : ℝ) < ((q : ℝ) + 1) ^ 2 / (4 * q) := by linarith
  have hlog : 1 / 9 ≤ Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hxpos
    have h2 : (((q : ℝ) + 1) ^ 2 / (4 * q))⁻¹ ≤ 8 / 9 := by
      rw [inv_le_comm₀ hxpos (by norm_num)]; linarith
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ Real.log n + Real.log (1 / ε) := by
    have a := Real.log_nonneg hn'
    have b : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    linarith
  unfold sameTypeCount
  have hc : 2 / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ 18 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_right hc hs

/-! ## Mixed pairs and `τ` -/

/-- Every mixed pair has advantage at most `ε` once `τ(S), τ(S^rev) ≤ ε`. -/
theorem mixed_le {n q : ℕ} [NeZero q] (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (hT : EveryTouched S) (ε : ℝ)
    (h1 : tau (q := q) S ≤ ε) (h2 : tau (q := q) (rev S) ≤ ε) (Q₁ Q₂ : Query) (hne : Q₁.forward ≠ Q₂.forward)
    (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α) : advantage S Q₁ Q₂ x ≤ ε := by
  refine ((theorem1Mixed n q hq L S hT Q₁ Q₂ hne).1 α x).trans ?_
  cases Q₂ <;> simp only [tauFor] <;> assumption

/-! ## Bounded degree -/

theorem isWindow_of_coversG {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)}
    (h : CoversG G B) : IsWindow B := by
  refine hG.mono (fun x y hxy => ?_)
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  obtain ⟨e, he, hs⟩ := h x y hxy
  exact ⟨⟨e, he, hs.symm⟩, hxy.ne⟩

end StrongDesign
