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

/-- **One edge**: twice the Jensen–Shannon divergence to the gate average is at most the relative entropy to it. The
pair `z` must not be a loop. -/
theorem two_mul_edgeQJS_le_edgeDE {p p' : ℕ} {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef)
    {z : Sym2 (Fin n)} (hz : ¬ z.IsDiag) : 2 * edgeQJS p p' α σ z ≤ edgeDE p p' α σ z := by
  have hne : (Quot.out z).1 ≠ (Quot.out z).2 := by
    intro h
    have hw : s((Quot.out z).1, (Quot.out z).2) = z := Quot.out_eq z
    exact hz (by rw [← hw, Sym2.mk_isDiag_iff]; exact h)
  have hE := isCondExp_gateCE (q := q) p p' α ⟨Quot.out z, hne⟩
  have hQ : edgeQJS p p' α σ z = Rqc.qjs σ (gateCE p p' α ⟨Quot.out z, hne⟩ σ) := by
    unfold edgeQJS edgeCE
    rw [dite_eq_left hne]
  have hD : edgeDE p p' α σ z = Rqc.Drel σ (gateCE p p' α ⟨Quot.out z, hne⟩ σ) := by
    unfold edgeDE
    rw [dite_eq_left hne]
  rw [hQ, hD]
  exact Rqc.two_mul_qjs_le_Drel hσ (hE.posDef hσ) (by rw [hE.trace])

/-- **One connected block**, in relative entropy: cost `(locC q Δ / 2) k a_max`. -/
theorem Drel_regionCE_le_edgeDE (hq : 1 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) {p p' : ℕ} (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)} (hconn : ConnOn Γ A) (hne : Γ.Nonempty)
    {amax : ℕ} (hmax : A.card ≤ amax) {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (regionCE p p' α A σ) ≤ locC q Δ / 2 * k * amax * ∑ z ∈ Γ, edgeDE p p' α σ z := by
  have h := Drel_regionCE_le_sum_qjs p p' α hq hΔ hgap hr hpk hconn hne hσ
  have hQ : 2 * ∑ z ∈ Γ, edgeQJS p p' α σ z ≤ ∑ z ∈ Γ, edgeDE p p' α σ z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => two_mul_edgeQJS_le_edgeDE hσ (hconn.1 z hz)
  have hS : 0 ≤ ∑ z ∈ Γ, edgeDE p p' α σ z := Finset.sum_nonneg fun z _ => edgeDE_nonneg p p' α hσ htr z
  have hL : 0 ≤ locC q Δ / 2 * k :=
    mul_nonneg (div_nonneg (locC_nonneg hq Δ) (by norm_num)) (Nat.cast_nonneg k)
  have hA : (A.card : ℝ) ≤ amax := by exact_mod_cast hmax
  calc Rqc.Drel σ (regionCE p p' α A σ) ≤ locC q Δ * k * A.card * ∑ z ∈ Γ, edgeQJS p p' α σ z := h
    _ = locC q Δ / 2 * k * A.card * (2 * ∑ z ∈ Γ, edgeQJS p p' α σ z) := by ring
    _ ≤ locC q Δ / 2 * k * A.card * ∑ z ∈ Γ, edgeDE p p' α σ z :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg hL (Nat.cast_nonneg _))
    _ ≤ locC q Δ / 2 * k * amax * ∑ z ∈ Γ, edgeDE p p' α σ z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hL) hS

/-- **Exchange of the sums over blocks and edges**: if every edge lies in blocks of total weight at most `ell0`, the
weighted sum over the blocks of a nonnegative edge function is at most `ell0` times its sum over the graph. -/
theorem sum_mul_blockSum_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (Γ : ι → Finset (Sym2 (Fin n)))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {ell0 : ℝ}
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0) {f : Sym2 (Fin n) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ i, w i * ∑ z ∈ Γ i, f z ≤ ell0 * ∑ z ∈ G.edgeFinset, f z := by
  have h1 : ∀ i, ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * f z = w i * ∑ z ∈ Γ i, f z := by
    intro i
    have hfil : G.edgeFinset.filter (fun z => z ∈ Γ i) = Γ i := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, hfil, Finset.mul_sum]
  calc ∑ i, w i * ∑ z ∈ Γ i, f z
      = ∑ i, ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * f z :=
        Finset.sum_congr rfl fun i _ => (h1 i).symm
    _ = ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * f z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ z ∈ G.edgeFinset, ell0 * f z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hmult z) (hf z)
    _ = ell0 * ∑ z ∈ G.edgeFinset, f z := (Finset.mul_sum _ _ _).symm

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
  have hc : 0 ≤ locC q Δ / 2 * k * amax :=
    mul_nonneg (mul_nonneg (div_nonneg (locC_nonneg hq Δ) (by norm_num)) (Nat.cast_nonneg k)) (Nat.cast_nonneg amax)
  have hsum := sum_mul_blockSum_le w Γ G hsub hmult (f := edgeDE p p' α σ) (edgeDE_nonneg p p' α hσ htr)
  rw [sum_edgeFinset_edgeDE G p p' α σ] at hsum
  have hb : ∀ i, w i * Rqc.Drel σ (regionCE p p' α (A i) σ) ≤
      locC q Δ / 2 * k * amax * (w i * ∑ z ∈ Γ i, edgeDE p p' α σ z) := by
    intro i
    have h := mul_le_mul_of_nonneg_left
      (Drel_regionCE_le_edgeDE hq hΔ hgap hr hpk (hconn i) (hne i) (hmax i) hσ htr) (hw i)
    exact h.trans (le_of_eq (by ring))
  calc ∑ i, w i * Rqc.Drel σ (regionCE p p' α (A i) σ)
      ≤ ∑ i, locC q Δ / 2 * k * amax * (w i * ∑ z ∈ Γ i, edgeDE p p' α σ z) :=
        Finset.sum_le_sum fun i _ => hb i
    _ = locC q Δ / 2 * k * amax * ∑ i, w i * ∑ z ∈ Γ i, edgeDE p p' α σ z := (Finset.mul_sum _ _ _).symm
    _ ≤ locC q Δ / 2 * k * amax * (ell0 * ((reE G : ℝ) * gAvgW p p' α (reW G) σ)) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = ell0 * (locC q Δ / 2 * k * amax) * ((reE G : ℝ) * gAvgW p p' α (reW G) σ) := by ring

/-- **From the Haar average to the independent average on one block**, sector `(r + 1, r' + 1)`: the relative entropy
grows by at most `lem7C(amax)` times the Bell-weighted defect `h_A(σ)`, for a block of `amin ≤ |A| ≤ amax` sites. -/
theorem Drel_latIndepCE_le_regionCE_add_lem7C (hq : 1 ≤ q) {r r' : ℕ} {R : ℝ} (hR : 1 ≤ R) {A : Finset (Fin n)}
    {amin amax : ℕ} (hmin : amin ≤ A.card) (hmax : A.card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin)
    {σ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤
      Rqc.Drel σ (regionCE (r + 1) (r' + 1) α A σ) + lem7C q r r' amax * bellH α R A σ := by
  have hdA : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card := hd.trans (Nat.pow_le_pow_right (by omega) hmin)
  have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq hdA hR hσ htr
  have hH : 0 ≤ bellH α R A σ := bellH_nonneg hq (by linarith) A hσ
  have hc : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) =
      lem7C q r r' A.card := by
    unfold lem7C bellK0
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  rw [hc] at h7
  exact h7.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (lem7C_mono hq r r' hmax) hH))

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
  have hq1 : 1 ≤ q := by omega
  have hr : 1 ≤ (r + 1) + (r' + 1) := by omega
  have hreg := sum_regionCE_blocks_le (p := r + 1) (p' := r' + 1) w A Γ G hq1 hΔ hgap hr hpk hw hconn hne hsub hmax
    hmult hσ htr
  have hb : ∀ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      w i * Rqc.Drel σ (regionCE (r + 1) (r' + 1) α (A i) σ) +
        lem7C q r r' amax * (w i * bellH α R (A i) σ) := by
    intro i
    have h := mul_le_mul_of_nonneg_left
      (Drel_latIndepCE_le_regionCE_add_lem7C hq1 hR (hmin i) (hmax i) hd hσ htr) (hw i)
    exact h.trans (le_of_eq (by ring))
  calc ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ)
      ≤ ∑ i, (w i * Rqc.Drel σ (regionCE (r + 1) (r' + 1) α (A i) σ) +
          lem7C q r r' amax * (w i * bellH α R (A i) σ)) := Finset.sum_le_sum fun i _ => hb i
    _ = ∑ i, w i * Rqc.Drel σ (regionCE (r + 1) (r' + 1) α (A i) σ) +
          lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ell0 * (locC q Δ / 2 * k * amax) * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) +
          lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := add_le_add hreg le_rfl

end StrongKDesign

end
