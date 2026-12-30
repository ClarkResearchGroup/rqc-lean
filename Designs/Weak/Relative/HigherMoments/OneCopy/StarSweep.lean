import Designs.Model.WindowSequenceStatement
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.Merging.Potential
import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.JoinByGate

/-!
# One sweep of a star makes groups of low degree

Part C of the plan. After one sweep of a star the averages over any partition are bounded by the bounds for states
with groups before the sweep, and the exponent is a small constant times the number of blocks minus one. The order of
the gates is arbitrary, and gates may be repeated.

## Main result

* **`exists_makesGroups_starSweep`**: for every `a > 0` there are `v ≤ a`, `c > 0` and `s₀`, which depend on `q` and
  `a` only, such that a sweep satisfies `MakesGroups` with the cost `c log (1 + s)` for a group and the weight `a`.

**Proof idea.** Read the sweep backwards from the averages over a partition `P`. All gates contain the centre. The
group of the centre is *open*: it has the factor `regionVLow τ`, at first with `τ = 0`. All other blocks are closed
groups. When a gate meets a block `A` of another group, take `A` out of its group and let `W` be the union of the open
group and `A`. On the part with `1 + regionV W ≤ C (1 + τ)` use the merging inequality `mergeRec_procK`, and `W` is
the new open group. The part on which `1 + regionV W` is `2^j` times larger has the weight `2^(-c j)` by
`exists_norm_gate_block_le`. Before `τ` exceeds `s`, or after `m = c' log (1 + s)` blocks have been added, the open
group is closed and the block of the centre becomes the new open group. So a group is closed only after `m` blocks
were added, or after an excess `∑ j` of order `log (1 + s)`. Both pay for the cost of a group: the first through the
gain `a / 29` of each merging attempt (`exp_potPhi_merge_le`), the second through the weights `2^(-c j)`. Every block
is met, so no other groups remain at the end.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem IsStarSweep.reverse {n : ℕ} {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) : IsStarSweep c B.reverse :=
  ⟨fun e he => h.1 e (List.mem_reverse.1 he), fun x hx => by
    obtain ⟨e, he, hex⟩ := h.2 x hx
    exact ⟨e, List.mem_reverse.2 he, hex⟩⟩

/-- A sweep touches every site. For the centre this needs a second site. -/
theorem IsStarSweep.touches {n : ℕ} (hn : 2 ≤ n) {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) (x : Fin n) :
    ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x := by
  by_cases hx : x = c
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨y, hy⟩ := exists_ne c
    obtain ⟨e, he, -⟩ := h.2 y hy
    exact ⟨e, he, by rw [hx]; exact h.1 e he⟩
  · exact h.2 x hx

/-- A sweep connects all sites. -/
theorem IsStarSweep.isWindow {n : ℕ} {c : Fin n} {B : List (Edge n)} (h : IsStarSweep c B) : IsWindow B := by
  have key : ∀ x, (gateGraph B).Reachable c x := by
    intro x
    by_cases hx : x = c
    · rw [hx]
    · obtain ⟨e, he, hex⟩ := h.2 x hx
      have hs : s(c, x) = edgeSym e := by
        rcases h.1 e he with h1 | h1 <;> rcases hex with h2 | h2
        · exact absurd (h2.symm.trans h1) hx
        · rw [edgeSym, h1, h2]
        · rw [edgeSym, h1, h2, Sym2.eq_swap]
        · exact absurd (h2.symm.trans h1) hx
      have h2 : (gateGraph B).Adj c x := (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, hs⟩, Ne.symm hx⟩
      exact h2.reachable
  have : Nonempty (Fin n) := ⟨c⟩
  show (gateGraph B).Connected
  exact ⟨fun x y => (key x).symm.trans (key y)⟩

/-- **One sweep makes groups** (Proposition 3 of the paper proof). -/
theorem exists_makesGroups_starSweep {q : ℕ} (hq : 2 ≤ q) {a : ℝ} (ha : 0 < a) : ∃ (v c : ℝ) (s₀ : ℕ), 0 < v ∧ v ≤ a ∧
    0 < c ∧ ∀ {n : ℕ} {x : Fin n} {B : List (Edge n)}, 2 ≤ n → IsStarSweep x B → ∀ s : ℕ, s₀ ≤ s →
      MakesGroups q extraBlocks s (c * Real.log (1 + s)) v a B := by
  sorry

end StrongKDesign

end
