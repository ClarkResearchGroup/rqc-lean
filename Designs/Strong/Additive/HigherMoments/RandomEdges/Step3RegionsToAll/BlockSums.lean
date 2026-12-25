import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.KCopies.Step5OneUnitaryOrTwo.Detect
import Designs.Graphs.Intervals
import Designs.KCopies.Step6DefectShrinks.Scaled
import RqcLean.Analysis.Sums
import Designs.KCopies.Step3RegionsToAll.IntervalBlocks

/-!
# One-state inequalities for a weighted family of blocks

Fix a finite family of blocks `i : ι` with weights `w i ≥ 0`, site sets `A i` and connected edge sets `Γ i ⊆ E(G)`
(`ConnOn (Γ i) (A i)`). For one state `σ` of the sector `(r + 1, r' + 1)` (positive definite, trace one) this file
sums the per-block estimates of `Designs/KCopies/Step2GatesToRegion/RelativeEntropyForm.lean` (T2),
`Designs/KCopies/Step3RegionsToAll/IndependentConnected.lean` (T3), `Designs/KCopies/Step5OneUnitaryOrTwo/Detect.lean`
(Lemma 7)
and `Designs/KCopies/Step3RegionsToAll/IntervalBlocks.lean` over the family. These are the static hypotheses of the
counting theorem
(`Notes/13_12_single_log_middle_any_graph.tex`).

## Main results

* `static_blocks` (S1): `Σ_i w_i D(σ‖F_{A_i} σ) ≤ ℓ₀ lcE(a_max) · E · gAvgW + lem7C(a_max) Σ_i w_i h_{A_i}(σ)`,
  `lem7C` the coefficient of Lemma 7 (`Designs/Constants/PairDefectBasic.lean`);
* `haarCE_le_family` (S3): `D(σ‖E σ) ≤ γ · 3M · Σ_i w_i D(σ‖F_{A_i} σ)` from the interval blocks;
* `haarCE_le_family_mix` (S3, mixture form): the same when the interval orders `v p` are drawn with weights `π p`
  (`Σ π = 1`) and the interval `s` of order `p` sits in the block `ψ (p, s)` of weight `π p`.

The sum of the edge terms over the edges of `G` (S0, S2) is in
`Designs/KCopies/Step2GatesToRegion/RelativeEntropyForm.lean`; the comparison with the scaled
defects (S4) and T3 with the edge terms restricted to `E(G)` (S5) are in
`Designs/KCopies/Step6DefectShrinks/Scaled.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {Δ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-! ## S1: the static estimate -/

/-- Lemma 7 and T2 on one block of `amin ≤ |A| ≤ amax` sites. -/
theorem Drel_latIndepCE_block_le (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) (hne : Γ.Nonempty) {amin amax : ℕ} (hmin : amin ≤ A.card) (hmax : A.card ≤ amax)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α A σ) ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z + lem7C q r r' amax * bellH α R A σ := by
  have hq1 : 1 ≤ q := by omega
  have hdA : 2 * ((r + 1) + (r' + 1)) ≤ q ^ A.card := hd.trans (Nat.pow_le_pow_right (by omega) hmin)
  have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq1 hdA hR hσ htr
  have hT2 := Drel_regionCE_le_connOn (r + 1) (r' + 1) α hq1 hΔ hgap (by omega) hpk hconn hne hσ htr
  have hsum : 0 ≤ ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_nonneg fun z _ => edgeDE_nonneg _ _ α hσ htr z
  have hE : lcE q k Δ A.card * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z ≤
      lcE q k Δ amax * ∑ z ∈ Γ, edgeDE (r + 1) (r' + 1) α σ z :=
    mul_le_mul_of_nonneg_right (lcE_mono hq1 k hΔ hmax) hsum
  have hH : 0 ≤ bellH α R A σ := bellH_nonneg hq1 (by linarith) A hσ
  have hc : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) =
      lem7C q r r' A.card := by
    unfold lem7C bellK0
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hB : 24 * (r + 1) * (r' + 1) * (10 + 52 / 5 * Real.log (((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))))) *
      bellH α R A σ ≤ lem7C q r r' amax * bellH α R A σ := by
    rw [hc]
    exact mul_le_mul_of_nonneg_right (lem7C_mono hq1 r r' hmax) hH
  linarith

/-- **S1, the static estimate**: Lemma 7 and T2 on every block, summed with the multiplicity bound `ℓ₀`. -/
theorem static_blocks {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n))
    (Γ : ι → Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hq : 2 ≤ q) (hΔ : 0 < Δ)
    (hgap : PathGapGe q k Δ) (hpk : (r + 1) + (r' + 1) ≤ k) {R : ℝ} (hR : 1 ≤ R) (hw : ∀ i, 0 ≤ w i)
    (hconn : ∀ i, ConnOn (Γ i) (A i)) (hne : ∀ i, (Γ i).Nonempty)
    (hsub : ∀ i, (↑(Γ i) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) {amin amax : ℕ} (hmin : ∀ i, amin ≤ (A i).card)
    (hmax : ∀ i, (A i).card ≤ amax) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ amin) {ell0 : ℝ}
    (hmult : ∀ g, ∑ i, (if g ∈ Γ i then w i else 0) ≤ ell0) {σ : LatM} (hσ : σ.PosDef)
    (htr : σ.trace.re = 1) :
    ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      ell0 * lcE q k Δ amax * ((reE G : ℝ) * gAvgW (r + 1) (r' + 1) α (reW G) σ) +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
  have hq1 : 1 ≤ q := by omega
  have hf0 : ∀ z, 0 ≤ edgeDE (r + 1) (r' + 1) α σ z := fun z => edgeDE_nonneg _ _ α hσ htr z
  have hL : 0 ≤ lcE q k Δ amax := lcE_nonneg hq1 k hΔ amax
  have h1 : ∀ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) ≤
      lcE q k Δ amax * ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α R (A i) σ) := by
    intro i
    have hb := Drel_latIndepCE_block_le hq hΔ hgap hpk hR (hconn i) (hne i) (hmin i) (hmax i) hd hσ htr
    have hfil : G.edgeFinset.filter (fun z => z ∈ Γ i) = Γ i := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub i h, h⟩⟩
    have hΓ : ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z =
        w i * ∑ z ∈ Γ i, edgeDE (r + 1) (r' + 1) α σ z := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hfil, Finset.mul_sum]
    rw [hΓ]
    calc _ ≤ w i * (lcE q k Δ amax * ∑ z ∈ Γ i, edgeDE (r + 1) (r' + 1) α σ z +
          lem7C q r r' amax * bellH α R (A i) σ) := mul_le_mul_of_nonneg_left hb (hw i)
      _ = _ := by ring
  have hx : ∑ i, ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z =
      ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  have hm : ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z ≤
      ∑ z ∈ G.edgeFinset, ell0 * edgeDE (r + 1) (r' + 1) α σ z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hmult z) (hf0 z)
  have hS0 := sum_edgeFinset_edgeDE G (r + 1) (r' + 1) α σ
  rw [← Finset.mul_sum] at hm
  calc _ ≤ ∑ i, (lcE q k Δ amax *
          ∑ z ∈ G.edgeFinset, (if z ∈ Γ i then w i else 0) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * (w i * bellH α R (A i) σ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = lcE q k Δ amax *
          ∑ z ∈ G.edgeFinset, (∑ i, (if z ∈ Γ i then w i else 0)) * edgeDE (r + 1) (r' + 1) α σ z +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx]
    _ ≤ lcE q k Δ amax * (ell0 * ∑ z ∈ G.edgeFinset, edgeDE (r + 1) (r' + 1) α σ z) +
        lem7C q r r' amax * ∑ i, w i * bellH α R (A i) σ := by
      have := mul_le_mul_of_nonneg_left hm hL
      linarith
    _ = _ := by rw [hS0]; ring

/-! ## S3: the global twirl against the family -/

/-- **S3**: the gluing inequality `Drel_haarCE_le_blocks`, with the interval `s` inside the block `ψ s` of weight
one (`ψ` injective). -/
theorem haarCE_le_family {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ s, w (ψ s) = 1)
    (hsubψ : ∀ s : Fin (ivN n M), pathSitesV v (ivLo M s) (ivHi n M s) ⊆ A (ψ s)) (hw : ∀ i, 0 ≤ w i)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      pfGamma * (3 * M) * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have h := Drel_haarCE_le_blocks hq hpk v hM hn hσ htr
  rw [Finset.sum_range] at h
  have hK : 0 ≤ pfGamma * (3 * (M : ℝ)) := mul_nonneg (Real.exp_pos _).le (by positivity)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc _ ≤ ∑ s : Fin (ivN n M), w (ψ s) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ s)) σ) :=
        Finset.sum_le_sum fun s _ => by
          rw [hwψ s, one_mul]
          exact Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ s) hσ htr
    _ ≤ _ := sum_comp_le_of_injective hψ hg0

/-- **S3, mixture form**: the interval orders `v p` are drawn with weights `π p`; the block of the interval `s` of
order `p` is `ψ (p, s)`, of weight `π p` (`ψ` injective). -/
theorem haarCE_le_family_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (hπ1 : ∑ p, π p = 1) (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : 32 * pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    (hw : ∀ i, 0 ≤ w i) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      pfGamma * (3 * M) * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have hK : 0 ≤ pfGamma * (3 * (M : ℝ)) := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hp : ∀ p, Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤ pfGamma * (3 * M) *
      ∑ s : Fin (ivN n M), Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ) := by
    intro p
    have h := Drel_haarCE_le_blocks hq hpk (v p) hM hn hσ htr
    rw [Finset.sum_range] at h
    exact h
  set D := Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) with hD
  have hDmix : D = ∑ p, π p * D := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hstep : ∀ p, π p * D ≤ pfGamma * (3 * M) *
      ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) := by
    intro p
    calc π p * D ≤ π p * (pfGamma * (3 * M) * ∑ s : Fin (ivN n M),
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ)) :=
          mul_le_mul_of_nonneg_left (hp p) (hπ0 p)
      _ = pfGamma * (3 * M) * ∑ s : Fin (ivN n M), π p *
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) hK
          rw [hwψ p s]
          exact mul_le_mul_of_nonneg_left
            (Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ p s) hσ htr) (hπ0 p)
  calc D = ∑ p, π p * D := hDmix
    _ ≤ ∑ p, pfGamma * (3 * M) *
        ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) :=
        Finset.sum_le_sum fun p _ => hstep p
    _ = pfGamma * (3 * M) * ∑ x : P × Fin (ivN n M),
        w (ψ x) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ x)) σ) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_comp_le_of_injective hψ hg0) hK

end StrongKDesign

end
