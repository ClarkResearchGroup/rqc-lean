import Designs.Model.WindowSequenceStatement
import Designs.Weak.Relative.HigherMoments.OneCopy.ConnectedWindows

/-!
# Small weights decay in the number of cut edges of a graph

Part E of the plan. For a connected graph `G` the size of a partition is the number of edges of `G` between different
blocks. If every window contains every edge of `G`, uses no other pairs and has at most `χ` layers, then a small
weight `w · (number of cut edges)` decreases exponentially in the number of windows. The constants depend on `χ` only,
and in particular not on `q`, the graph or the number of sites.

## Main definitions and results

* `cutCount G P`: the number of edges of `G` that are not inside a block of `P`.
* `isSize_cutCount`: for a connected graph the number of blocks is at most the number of cut edges plus one.
* `IsGraphWindow.degree_le`: the degrees of `G` are at most `χ`.
* **`exists_fineDecay_isGraphWindow`**: the condition `FineDecay` for the size `cutCount G`.

**Proof idea.** The first window that acts turns a small weight `w · (cut edges)` into a weight `C w · (blocks - 1)`
(`exists_fineBound_extraBlocks`). Indeed, read this window backwards. After the last gate on an edge of `G` its two
ends are in one block, or the gate has just failed to merge two blocks, and later only a failure at one of its ends
separates them. So the number of cut edges at the end is at most `2 χ` times the number of failures, and the merging
inequality pays for the failures (`mergeRec_procK`, `exp_potPhi_merge_le`). In the other windows the weight
`C w · (blocks - 1)` decays, because they connect all sites (`exists_fineDecay_of_isWindow`), and `blocks - 1` is at
most the number of cut edges.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

open Classical in
/-- The number of edges of `G` between different blocks of `P`. -/
def cutCount (G : SimpleGraph (Fin n)) (P : List (Finset (Fin n))) : ℝ :=
  ((Finset.univ.filter fun e : Sym2 (Fin n) => e ∈ G.edgeSet ∧ ∀ A ∈ P, ¬ ∀ x ∈ e, x ∈ A).card : ℝ)

/-- For a connected graph the number of cut edges is a size of partitions. -/
theorem isSize_cutCount {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2 ≤ n) : IsSize (cutCount G) := by
  sorry

/-- The reversed window is a window on the same graph. -/
theorem IsGraphWindow.reverse {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B) :
    IsGraphWindow G χ B.reverse := by
  sorry

/-- A window on a connected graph touches every site. -/
theorem IsGraphWindow.touches {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (hG : G.Connected) (hn : 2 ≤ n) (x : Fin n) : ∃ e ∈ B, e.1.1 = x ∨ e.1.2 = x := by
  sorry

/-- A window on a connected graph connects all sites. -/
theorem IsGraphWindow.isWindow {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (hG : G.Connected) : IsWindow B := by
  sorry

open Classical in
/-- Every edge at a site is in a different layer, so the degrees are at most the number of layers. -/
theorem IsGraphWindow.degree_le {G : SimpleGraph (Fin n)} {χ : ℕ} {B : List (Edge n)} (h : IsGraphWindow G χ B)
    (x : Fin n) : G.degree x ≤ χ := by
  sorry

/-- **One window turns cut edges into blocks.** A small weight `w · cutCount G P` before a window becomes a weight
`K w · (number of blocks - 1)` after it. -/
theorem exists_fineBound_extraBlocks (χ : ℕ) : ∃ a₁ K : ℝ, 0 < a₁ ∧ 1 ≤ K ∧ ∀ {n q : ℕ} {G : SimpleGraph (Fin n)}
    {B : List (Edge n)}, 2 ≤ q → 2 ≤ n → G.Connected → IsGraphWindow G χ B → ∀ (t : ℕ) (α : Type) [Fintype α]
      [DecidableEq α] (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (b w : ℝ), 0 ≤ w → w ≤ a₁ →
        FineBound (cutCount G) t w b Y → FineBound extraBlocks t (K * w) b (chanList t 0 α B Y) := by
  sorry

/-- **Small weights in the number of cut edges decay exponentially.** -/
theorem exists_fineDecay_isGraphWindow (χ : ℕ) : ∃ a₀ K ζ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ K ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    ∀ {n q : ℕ} {G : SimpleGraph (Fin n)} {Ws : List (List (Edge n))}, 2 ≤ q → 2 ≤ n → G.Connected →
      (∀ B ∈ Ws, IsGraphWindow G χ B) → FineDecay q (cutCount G) a₀ K ζ Ws := by
  obtain ⟨a₁, K₁, ha₁, hK₁, h₁⟩ := exists_fineBound_extraBlocks χ
  obtain ⟨a₂, K₂, ζ, ha₂, -, hK₂, hζ, hζ1, h₂⟩ := exists_fineDecay_of_isWindow
  have hK₁0 : 0 < K₁ := one_pos.trans_le hK₁
  have hz0 : (0 : ℝ) < max ζ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hz1 : max ζ (1 / 2) < 1 := max_lt hζ1 (by norm_num)
  have hK : 1 ≤ K₁ * K₂ / max ζ (1 / 2) :=
    (one_le_div hz0).2 (hz1.le.trans (one_le_mul_of_one_le_of_one_le hK₁ hK₂))
  refine ⟨min (min a₁ (a₂ / K₁)) 1, K₁ * K₂ / max ζ (1 / 2), max ζ (1 / 2),
    lt_min (lt_min ha₁ (div_pos ha₂ hK₁0)) one_pos, min_le_right _ _, hK, hz0.le, hz1, ?_⟩
  intro n q G Ws hq hn hG hWs t α _ _ Y b w hw hwa hY
  have hf := isSize_cutCount hG hn
  have hwa₁ : w ≤ a₁ := hwa.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hwa₂ : K₁ * w ≤ a₂ := by
    have h := hwa.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hK₁0, mul_comm] at h
  cases Ws with
  | nil =>
    refine FineBound.mono_weight hf (v := w) ?_ hY
    rw [List.length_nil, pow_zero, mul_one]
    exact le_mul_of_one_le_left hw hK
  | cons B Ws =>
    rw [List.flatten_cons, chanList_append]
    have h3 := h₁ hq hn hG (hWs B List.mem_cons_self) t α Y b w hw hwa₁ hY
    have h4 := h₂ hq (by omega) (fun B' hB' => (hWs B' (List.mem_cons_of_mem _ hB')).isWindow hG) t α
      (chanList t 0 α B Y) b (K₁ * w) (mul_nonneg hK₁0.le hw) hwa₂ h3
    intro P hP
    refine (h4 P hP).trans (Real.exp_le_exp.2 (add_le_add le_rfl ?_))
    have h5 : extraBlocks P ≤ cutCount G P := by
      have h := hf.nBlocks_le P hP
      unfold extraBlocks
      linarith only [h]
    have h6 : ζ ^ Ws.length ≤ max ζ (1 / 2) ^ Ws.length := pow_le_pow_left₀ hζ (le_max_left _ _) _
    have h7 := (isSize_extraBlocks (n := n) (by omega)).nonneg P hP
    have h8 : 0 ≤ K₂ * max ζ (1 / 2) ^ Ws.length * (K₁ * w) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hK₂) (pow_nonneg hz0.le _)) (mul_nonneg hK₁0.le hw)
    have h9 : K₂ * ζ ^ Ws.length * (K₁ * w) ≤ K₂ * max ζ (1 / 2) ^ Ws.length * (K₁ * w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hK₂)) (mul_nonneg hK₁0.le hw)
    refine (mul_le_mul h9 h5 h7 h8).trans (le_of_eq ?_)
    have h10 : K₁ * K₂ / max ζ (1 / 2) * (max ζ (1 / 2) ^ Ws.length * max ζ (1 / 2)) =
        K₁ * K₂ * max ζ (1 / 2) ^ Ws.length := by
      rw [mul_comm (max ζ (1 / 2) ^ Ws.length), ← mul_assoc, div_mul_cancel₀ _ hz0.ne']
    rw [List.length_cons, pow_succ]
    linear_combination (-(w * cutCount G P)) * h10

end StrongKDesign

end
