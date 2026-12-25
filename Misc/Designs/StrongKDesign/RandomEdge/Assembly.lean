import Misc.Designs.StrongKDesign.WeakRandomEdgeStatement
import Misc.Designs.StrongKDesign.RandomEdge.Chan
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums
import Misc.Designs.StrongKDesign.Middle.PathGapPos

/-!
# Weak `k`-designs from i.i.d. random edges, spanning-tree and cut forms

The static inequality `D(ρ‖Eρ) ≤ A g_w(ρ)`, derived from the tree factorization (`Drel_haarCE_le_tree`) and fed into the
final reduction `weakErrLe_iidLawW_of_static` (`Misc/Designs/StrongKDesign/RandomEdge/Chan.lean`). The statements are in
`Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`. Notation: `E = haarCE`, `E_e = gateCE e`,
`g_w(ρ) = Σ_e w_e D(ρ‖E_e ρ)` (`gAvgW`), `C = 3 arbK4 · pfCpath`.

## Main results

* `Drel_haarCE_le_gAvgW_of_tree`: if `w ≥ b > 0` on a spanning tree, `D(ρ‖Eρ) ≤ (C / b) g_w(ρ)`;
* `Drel_haarCE_le_gAvgW_of_packing`: from `TreePackingE w c`, `D(ρ‖Eρ) ≤ (2C / c) g_w(ρ)`;
* `weakErrLe_iidLawW_of_tree`: if `w ≥ b` on a spanning tree, `T ≥ (C / b) log(n k log q / ε²)` gates give weak error `ε`;
* `weakErrLe_iidLawW_of_packing`: `T ≥ (2C / c) log(n k log q / ε²)` gates give weak error `ε`, from `TreePackingE w c`;
* `weakRandomEdgeTreeGap : WeakRandomEdgeTreeGap`;
* `weakRandomEdgeCutGap_of_packing`: `WeakRandomEdgeCutGap` follows from `IsCutBoundE w c → TreePackingE w c`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The static inequality -/

section Static

open Matrix
open scoped ComplexOrder

variable {k : ℕ} {Δ : ℝ} (p : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem Drel_gateCE_nonneg (e : Edge n) {ρ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) : 0 ≤ Rqc.Drel ρ (gateCE p 0 α e ρ) := by
  have hE := isCondExp_gateCE (q := q) p 0 α e
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- The tree factorization in edge counts: `D(ρ‖Eρ) ≤ C Σ_e count_B(e) D_e`. -/
theorem Drel_haarCE_le_count (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p ≤ k) (hn : 2 ≤ n)
    {B : List (Edge n)} (hB : IsWindow B) {ρ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p 0 α ρ) ≤
      3 * arbK4 q k Δ * pfCpath q k Δ * ∑ e : Edge n, (B.count e : ℝ) * Rqc.Drel ρ (gateCE p 0 α e ρ) := by
  have h := Drel_haarCE_le_tree p 0 α hq hΔ hgap (Or.inr rfl) (by omega) hn hB hρ htr
  rwa [sum_getElem_eq_sum_count B (fun e => Rqc.Drel ρ (gateCE p 0 α e ρ))] at h

/-- **Static inequality from a spanning tree.** If `w ≥ 0` and `w e ≥ b > 0` on a duplicate-free window `B`, then
`D(ρ‖Eρ) ≤ (3 arbK4 · pfCpath / b) g_w(ρ)`. -/
theorem Drel_haarCE_le_gAvgW_of_tree (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p ≤ k)
    (hn : 2 ≤ n) {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) {B : List (Edge n)} (hB : IsWindow B) (hnd : B.Nodup)
    {b : ℝ} (hb : 0 < b) (hbw : ∀ e ∈ B, b ≤ w e) {ρ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p 0 α ρ) ≤ 3 * arbK4 q k Δ * pfCpath q k Δ / b * gAvgW p 0 α w ρ := by
  have hC : 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ :=
    (mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) (pfCpath_pos (by omega) hΔ)).le
  refine (Drel_haarCE_le_count p α hq hΔ hgap hpk hn hB hρ htr).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [gAvgW, Finset.sum_div]
  refine Finset.sum_le_sum fun e _ => ?_
  have hD := Drel_gateCE_nonneg p α e hρ htr
  rw [le_div_iff₀ hb, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hD
  by_cases he : e ∈ B
  · rw [List.count_eq_one_of_mem hnd he, Nat.cast_one, one_mul]
    exact hbw e he
  · rw [List.count_eq_zero_of_not_mem he, Nat.cast_zero, zero_mul]
    exact hw0 e

/-- **Static inequality from a tree packing.** From `TreePackingE w c` with `c > 0`:
`D(ρ‖Eρ) ≤ (6 arbK4 · pfCpath / c) g_w(ρ)`. -/
theorem Drel_haarCE_le_gAvgW_of_packing (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p ≤ k)
    (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hpack : TreePackingE w c)
    {ρ : Matrix (PReg n q p 0 × α) (PReg n q p 0 × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p 0 α ρ) ≤ 6 * arbK4 q k Δ * pfCpath q k Δ / c * gAvgW p 0 α w ρ := by
  obtain ⟨m, π, Tr, hπ0, hπ1, hTr, hcount⟩ := hpack
  set C := 3 * arbK4 q k Δ * pfCpath q k Δ with hCdef
  have hC : 0 ≤ C :=
    (mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) (pfCpath_pos (by omega) hΔ)).le
  set D : Edge n → ℝ := fun e => Rqc.Drel ρ (gateCE p 0 α e ρ) with hDdef
  have hD0 : ∀ e, 0 ≤ D e := fun e => Drel_gateCE_nonneg p α e hρ htr
  have hDs : ∀ e, D (edgeSwap e) = D e := fun e => by simp only [hDdef, gateCE_edgeSwap]
  set a : Edge n → ℝ := fun e => ∑ i, π i * ((Tr i).count e : ℝ) with hadef
  set x := Rqc.Drel ρ (haarCE p 0 α ρ)
  -- average the tree bound over `π`
  have hx : x ≤ C * ∑ e, a e * D e := by
    have h : ∀ i, x ≤ C * ∑ e, ((Tr i).count e : ℝ) * D e := fun i =>
      Drel_haarCE_le_count p α hq hΔ hgap hpk hn (hTr i).1 hρ htr
    calc x = ∑ i, π i * x := by rw [← Finset.sum_mul, hπ1, one_mul]
      _ ≤ ∑ i, π i * (C * ∑ e, ((Tr i).count e : ℝ) * D e) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ0 i)
      _ = C * ∑ e, a e * D e := by
          simp only [hadef, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by ring
  -- symmetrize over the orientation
  let σ : Equiv.Perm (Edge n) := Function.Involutive.toPerm edgeSwap edgeSwap_edgeSwap
  have hsym : ∀ f : Edge n → ℝ, ∑ e, f (edgeSwap e) = ∑ e, f e := fun f =>
    Equiv.sum_comp σ f
  have hsplit : 2 * ∑ e, a e * D e = ∑ e, (a e + a (edgeSwap e)) * D e := by
    rw [two_mul]
    nth_rewrite 2 [← hsym (fun e => a e * D e)]
    simp only [hDs, ← Finset.sum_add_distrib, add_mul]
  have hw2 : ∑ e, (w e + w (edgeSwap e)) * D e = 2 * gAvgW p 0 α w ρ := by
    rw [gAvgW, two_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [← hsym (fun e => w e * D e)]
    simp only [hDs]
  have hae : ∀ e, a e + a (edgeSwap e) ≤ 2 / c * (w e + w (edgeSwap e)) := fun e => by
    refine le_trans (le_of_eq ?_) (hcount e)
    simp only [hadef, ← Finset.sum_add_distrib, Nat.cast_add, mul_add]
  have hsum : 2 * ∑ e, a e * D e ≤ 2 / c * (2 * gAvgW p 0 α w ρ) := by
    rw [hsplit, ← hw2, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hae e) (hD0 e)
  have hsum' : ∑ e, a e * D e ≤ 2 / c * gAvgW p 0 α w ρ := by linarith
  calc x ≤ C * ∑ e, a e * D e := hx
    _ ≤ C * (2 / c * gAvgW p 0 α w ρ) := mul_le_mul_of_nonneg_left hsum' hC
    _ = 6 * arbK4 q k Δ * pfCpath q k Δ / c * gAvgW p 0 α w ρ := by rw [hCdef]; ring

end Static

/-! ## Weak designs -/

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
