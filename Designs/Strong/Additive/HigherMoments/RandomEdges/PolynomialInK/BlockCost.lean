import Designs.KCopies.Step2GatesToRegion.ConnectedRegion
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums

/-!
# Static bounds for a family of blocks, with a cost linear in `k`

The relative entropy of a state to its Haar average on a connected block `A` is at most
`(locC q Δ / 2) k |A|` times the sum of the relative entropies to the gate averages on the edges of the block
(`Drel_regionCE_le_sum_qjs`, a bound by Jensen–Shannon divergences, and `2 qjs ≤ D`). `BlockSums.lean` uses `lcE` in
place of this coefficient, which is quadratic in `k |A|`. Here the bound is summed over a weighted family of blocks.

## Main results

* `Drel_regionCE_le_edgeDE`: one block;
* **`sum_regionCE_blocks_le`**: `∑ w_i D(σ‖E_{A_i} σ) ≤ ℓ₀ (locC/2) k a_max · E · gAvgW`, every sector;
* **`sum_latIndepCE_blocks_le`**: the same for the independent average on forward and conjugate copies in the sectors
  `(r + 1, r' + 1)`, with the additional term `lem7C(a_max) ∑ w_i h_{A_i}(σ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- **One connected block**, in relative entropy: cost `(locC q Δ / 2) k a_max`. -/
theorem Drel_regionCE_le_edgeDE (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ} (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (hconn : ConnOn Γ A) (hne : Γ.Nonempty)
    {amax : ℕ} (hmax : A.card ≤ amax) {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (regionCE p p' α A σ) ≤ locC q Δ / 2 * k * amax * ∑ z ∈ Γ, edgeDE p p' α σ z := by
  sorry

/-- **The Haar averages on the blocks of a weighted family**, every sector `1 ≤ p + p' ≤ k`. -/
theorem sum_regionCE_blocks_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 1 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {p p' : ℕ} (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amax : ℕ} (hmax : ∀ i, (A i).card ≤ amax) {ell0 : ℝ}
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (regionCE p p' α (A i) σ) ≤
      ell0 * (locC q Δ / 2 * k * amax) * ((reE G : ℝ) * gAvgW p p' α (reW G) σ) := by
  sorry

/-- **The independent averages on the blocks of a weighted family**, sectors `(r + 1, r' + 1)`; the counterpart of
`static_blocks` with a cost linear in `k`. -/
theorem sum_latIndepCE_blocks_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) {r r' : ℕ} (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ} (hmin : ∀ i, amin ≤ (A i).card)
    (hmax : ∀ i, (A i).card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ}
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      ell0 * (locC q Δ / 2 * k * amax) * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
  sorry

end StrongKDesign

end
