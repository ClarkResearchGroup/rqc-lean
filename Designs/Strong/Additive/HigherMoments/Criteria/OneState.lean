import Designs.KCopies.Step2GatesToRegion.VirtualPairs

/-!
# Static bounds along a virtual order

Brief `Notes/plans/ARB_BRIEF.md`, track T2. For a virtual order `v` of the sites (`Designs/Graphs/VirtualPath.lean`) and
a positive definite state `ρ`, the relative entropy to a region twirl along `v` is bounded by
`vEdgeSum v ρ = Σ_j D(ρ‖E_{vEdge v j} ρ)`, the sum over the virtual pairs (Lemma 4.3):

* blocks: `Σ_i D(ρ‖E_{B_i} ρ) ≤ 2 Kblk · vEdgeSum v ρ` (each virtual pair lies in at most two blocks);
* a single region `R = pathSitesV v 0 b`, `2 ≤ b ≤ 3ℓ`: `D(ρ‖E_R ρ) ≤ Kblk · vEdgeSum v ρ`.

Here `ℓ = arbEll` and `Kblk = arbKblk` (`Designs/Constants/AnyGraphStatement.lean`). `WindowBounds.lean` bounds
`vEdgeSum` after a window by the entropy that the window produces, which gives the per-window bounds.

## Main results

* `sum_Drel_regionCE_blocksV_le`, `Drel_pathSitesV_le`: the block and single-region bounds along `v`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

/-! ## Static bounds along a virtual order -/

section Static

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Lemma 4.3 on the blocks of `v`, every sector**: `Σ_i D(ρ‖E_{blockSitesV v ℓ i} ρ) ≤ 2 arbKblk · vEdgeSum v ρ`
for `ℓ = arbEll` (each virtual pair lies in at most two blocks). -/
theorem sum_Drel_regionCE_blocksV_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k) (v : Fin n ≃ Fin n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    ∑ i : Fin (n / arbEll n q k θ - 1), Rqc.Drel ρ (regionCE p p' α (blockSitesV v (arbEll n q k θ) i) ρ) ≤
      2 * arbKblk n q k Δ θ * vEdgeSum p p' α v ρ := by
  set ℓ := arbEll n q k θ with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_arbEll hq hk hn2 hθ hθ2
  set G : ℕ → ℝ := fun i =>
    ∑ j ∈ Finset.Ico (tileStart n ℓ i) (tileStart n ℓ (i + 2) - 1), vEdgeDrel p p' α v ρ j
  have hblock : ∀ i : Fin (n / ℓ - 1),
      Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) ≤ arbKblk n q k Δ θ * G i := by
    intro i
    have hi : (i : ℕ) + 1 < n / ℓ := by have := i.2; omega
    have hsz := block_size (n := n) hℓ hi
    have hm : tileStart n ℓ i ≤ tileStart n ℓ (i + 2) := tileStart_mono (by omega)
    have hc : tileStart n ℓ (i + 2) ≤ n := tileStart_le _
    rw [blockSitesV, regionCE_pathSitesV_eq_blockTwirl p p' α v hm hc]
    have h := Drel_blockTwirl_vInterval_le p p' α v (k := k) (ℓ := ℓ) (by omega) hΔ hgap hpk
      (show tileStart n ℓ i + (tileStart n ℓ (i + 2) - tileStart n ℓ i) ≤ n by omega)
      (by omega) (show _ ≤ 3 * ℓ by omega) hρ htr
    rwa [show tileStart n ℓ i + (tileStart n ℓ (i + 2) - tileStart n ℓ i) - 1 =
      tileStart n ℓ (i + 2) - 1 by omega] at h
  have hK : 0 ≤ arbKblk n q k Δ θ := le_trans (by norm_num) (arbKblk_ge_four hq hΔ)
  have hsum : ∑ i : Fin (n / ℓ - 1), Rqc.Drel ρ (regionCE p p' α (blockSitesV v ℓ i) ρ) ≤
      arbKblk n q k Δ θ * (2 * vEdgeSum p p' α v ρ) := by
    refine (Finset.sum_le_sum fun i _ => hblock i).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range G, vEdgeSum_eq_sum_range]
    exact mul_le_mul_of_nonneg_left
      (sum_blocks_le_two_mul n ℓ _ (fun j => vEdgeDrel_nonneg p p' α v hρ htr j)) hK
  linarith

/-- **Lemma 4.3 on the first `b` sites of `v`, every sector**: for `2 ≤ b ≤ 3ℓ`, `b ≤ n` (`ℓ = arbEll`),
`D(ρ‖E_{pathSitesV v 0 b} ρ) ≤ arbKblk · vEdgeSum v ρ`. -/
theorem Drel_pathSitesV_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hpk : p + p' ≤ k)
    (v : Fin n ≃ Fin n) {b : ℕ} (hb : 2 ≤ b) (hbℓ : b ≤ 3 * arbEll n q k θ) (hbn : b ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 b) ρ) ≤ arbKblk n q k Δ θ * vEdgeSum p p' α v ρ := by
  rw [regionCE_pathSitesV_eq_blockTwirl p p' α v (Nat.zero_le b) hbn]
  have h := Drel_blockTwirl_vInterval_le p p' α v (k := k) (ℓ := arbEll n q k θ) (by omega) hΔ hgap hpk
    (show 0 + (b - 0) ≤ n by omega) (by omega) (by omega) hρ htr
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_trans (by norm_num) (arbKblk_ge_four hq hΔ)))
  rw [vEdgeSum_eq_sum_range, Finset.range_eq_Ico]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
    fun j _ _ => vEdgeDrel_nonneg p p' α v hρ htr j

end Static

end StrongKDesign
