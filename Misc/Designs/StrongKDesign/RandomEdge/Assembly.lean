import Misc.Designs.StrongKDesign.WeakRandomEdgeStatement
import StrongKDesign.RandomEdge.Assembly
import StrongKDesign.Middle.PathGapPos

/-!
# Weak `k`-designs from i.i.d. random edges, spanning-tree and cut forms

The static inequalities of `StrongKDesign/RandomEdge/Assembly.lean`, fed into the final reduction
`weakErrLe_iidLawW_of_static` (`StrongKDesign/RandomEdge/Chan.lean`). The statements are in
`Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`. Notation: `C = 3 arbK4 · pfCpath`.

## Main results

* `weakErrLe_iidLawW_of_tree`: if `w ≥ b` on a spanning tree, `T ≥ (C / b) log(n k log q / ε²)` gates give weak error `ε`;
* `weakErrLe_iidLawW_of_packing`: `T ≥ (2C / c) log(n k log q / ε²)` gates give weak error `ε`, from `TreePackingE w c`;
* `weakRandomEdgeTreeGap : WeakRandomEdgeTreeGap`;
* `weakRandomEdgeCutGap_of_packing`: `WeakRandomEdgeCutGap` follows from `IsCutBoundE w c → TreePackingE w c`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

theorem log_natCast_mul (n k : ℕ) (x : ℝ) :
    Real.log (((n * k : ℕ) : ℝ) * Real.log q / x) = Real.log ((n : ℝ) * k * Real.log q / x) := by
  push_cast; rfl

/-- **Weak designs from a spanning tree.** If `w` is a probability vector with `w e ≥ b > 0` on a duplicate-free
window `B`, then `T ≥ (3 arbK4 · pfCpath / b) log(n k log q / ε²)` gates give weak `k`-error `ε`. -/
theorem weakErrLe_iidLawW_of_tree {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {B : List (Edge n)} (hB : IsWindow B)
    (hnd : B.Nodup) {b : ℝ} (hb : 0 < b) (hbw : ∀ e ∈ B, b ≤ w e) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : 3 * arbK4 q k Δ * pfCpath q k Δ / b * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T) :
    WeakErrLe (iidLawW n q w T) k ε := by
  have hA : 0 < 3 * arbK4 q k Δ * pfCpath q k Δ / b :=
    div_pos (mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) (pfCpath_pos (by omega) hΔ)) hb
  refine weakErrLe_iidLawW_of_static (by omega) hw0 hw1 k hA hε ?_ (by rwa [log_natCast_mul])
  intro p hp α _ _ ρ hρ htr
  exact Drel_haarCE_le_gAvgW_of_tree p α hq hΔ hgap hp hn hw0 hB hnd hb hbw hρ htr

/-- **Weak designs from a tree packing.** If `w` is a probability vector with a fractional spanning-tree packing at
level `c > 0` (`TreePackingE w c`), then `T ≥ (6 arbK4 · pfCpath / c) log(n k log q / ε²)` gates give weak
`k`-error `ε`. -/
theorem weakErrLe_iidLawW_of_packing {k : ℕ} {Δ : ℝ} (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {c : ℝ} (hc : 0 < c)
    (hpack : TreePackingE w c) {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : 6 * arbK4 q k Δ * pfCpath q k Δ / c * Real.log ((n : ℝ) * k * Real.log q / ε ^ 2) ≤ T) :
    WeakErrLe (iidLawW n q w T) k ε := by
  have hA : 0 < 6 * arbK4 q k Δ * pfCpath q k Δ / c :=
    div_pos (mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) (pfCpath_pos (by omega) hΔ)) hc
  refine weakErrLe_iidLawW_of_static (by omega) hw0 hw1 k hA hε ?_ (by rwa [log_natCast_mul])
  intro p hp α _ _ ρ hρ htr
  exact Drel_haarCE_le_gAvgW_of_packing p α hq hΔ hgap hp hn hpack hρ htr

/-! ## The headline statements -/

theorem weakRandomEdgeTreeGap : WeakRandomEdgeTreeGap := by
  intro n q k w B b T ε hn hq hk hε hw0 hw1 hB hnd hb hbw hT
  exact weakErrLe_iidLawW_of_tree hq (pathGap_pos hq hk) (pathGapGe_pathGap q k) hn hw0 hw1 hB hnd hb hbw hε hT

/-- `WeakRandomEdgeCutGap` follows from the tree-packing theorem `IsCutBoundE w c → TreePackingE w c`. -/
theorem weakRandomEdgeCutGap_of_packing
    (hpack : ∀ (n : ℕ) (w : Edge n → ℝ) (c : ℝ), 2 ≤ n → 0 < c → IsCutBoundE w c → TreePackingE w c) :
    WeakRandomEdgeCutGap := by
  intro n q k w c T ε hn hq hk hε hc hcut hT
  exact weakErrLe_iidLawW_of_packing hq (pathGap_pos hq hk) (pathGapGe_pathGap q k) hn hcut.1 hcut.2.1 hc
    (hpack n w c hn hc hcut) hε hT

end StrongKDesign
