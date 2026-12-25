import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums

/-!
# The global twirl against a weighted family of blocks, with an absolute constant

The `O(1)` block chain of `Chain.lean` summed into a finite family of blocks `A i` with weights `w i ≥ 0`
that contains the interval blocks of an order `v` with weight one (or of a mixture of orders with the mixture
weights). These are `haarCE_le_family` and `haarCE_le_family_mix` of
`Designs/Strong/Additive/HigherMoments/RandomEdges/Step3RegionsToAll/BlockSums.lean` with the constant `2` in place of
`pfGamma · 3M`, and with `pfW q k ≤ M` in place of `32 pfW q k ≤ M`.

## Main results

* `latIndepCE_univ_le_family`, `latIndepCE_univ_le_family_mix`: `D(σ‖F_V σ) ≤ 2 Σ_i w_i D(σ‖F_{A_i} σ)`;
* **`haarCE_le_family_sharp`**, **`haarCE_le_family_mix_sharp`**: `D(σ‖E σ) ≤ 2 Σ_i w_i D(σ‖F_{A_i} σ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The interval `s` inside the block `ψ s` of weight one (`ψ` injective):
`D(σ‖F_V σ) ≤ 2 Σ_i w_i D(σ‖F_{A_i} σ)`. -/
theorem latIndepCE_univ_le_family {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {M : ℕ} (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ s, w (ψ s) = 1)
    (hsubψ : ∀ s : Fin (ivN n M), pathSitesV v (ivLo M s) (ivHi n M s) ⊆ A (ψ s)) (hw : ∀ i, 0 ≤ w i)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α Finset.univ σ) ≤
      2 * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  have h := Drel_latIndepCE_univ_le_two_mul_blocks (r + 1) (r' + 1) α hq hpk v hM hn hσ htr
  rw [Finset.sum_range] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  calc _ ≤ ∑ s : Fin (ivN n M), w (ψ s) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ s)) σ) :=
        Finset.sum_le_sum fun s _ => by
          rw [hwψ s, one_mul]
          exact Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ s) hσ htr
    _ ≤ _ := sum_comp_le_of_injective hψ hg0

/-- The interval orders `v p` are drawn with weights `π p`; the block of the interval `s` of order `p` is
`ψ (p, s)`, of weight `π p` (`ψ` injective): `D(σ‖F_V σ) ≤ 2 Σ_i w_i D(σ‖F_{A_i} σ)`. -/
theorem latIndepCE_univ_le_family_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (hπ1 : ∑ p, π p = 1) (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    (hw : ∀ i, 0 ≤ w i) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α Finset.univ σ) ≤
      2 * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) := by
  have hq1 : 1 ≤ q := by omega
  have hg0 : ∀ i, 0 ≤ w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
    fun i => mul_nonneg (hw i) (Drel_latIndepCE_nonneg (A i) hσ)
  set D := Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α Finset.univ σ) with hD
  have hDmix : D = ∑ p, π p * D := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hstep : ∀ p, π p * D ≤ 2 *
      ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) := by
    intro p
    have h := Drel_latIndepCE_univ_le_two_mul_blocks (r + 1) (r' + 1) α hq hpk (v p) hM hn hσ htr
    rw [Finset.sum_range] at h
    calc π p * D ≤ π p * (2 * ∑ s : Fin (ivN n M),
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ)) :=
          mul_le_mul_of_nonneg_left h (hπ0 p)
      _ = 2 * ∑ s : Fin (ivN n M), π p *
          Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (pathSitesV (v p) (ivLo M s) (ivHi n M s)) σ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) zero_le_two
          rw [hwψ p s]
          exact mul_le_mul_of_nonneg_left
            (Drel_latIndepCE_mono (r + 1) (r' + 1) α hq1 (hsubψ p s) hσ htr) (hπ0 p)
  calc D = ∑ p, π p * D := hDmix
    _ ≤ ∑ p, 2 *
        ∑ s : Fin (ivN n M), w (ψ (p, s)) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ (p, s))) σ) :=
        Finset.sum_le_sum fun p _ => hstep p
    _ = 2 * ∑ x : P × Fin (ivN n M),
        w (ψ x) * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A (ψ x)) σ) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_comp_le_of_injective hψ hg0) zero_le_two

/-- **The global twirl against a block family**, constant `2` (sharp form of `haarCE_le_family`). -/
theorem haarCE_le_family_sharp {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) (v : Fin n ≃ Fin n) {M : ℕ} (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ s, w (ψ s) = 1)
    (hsubψ : ∀ s : Fin (ivN n M), pathSitesV v (ivLo M s) (ivHi n M s) ⊆ A (ψ s)) (hw : ∀ i, 0 ≤ w i)
    {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      2 * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
  (Drel_haarCE_le_latIndepCE_univ (r + 1) (r' + 1) α hσ htr).trans
    (latIndepCE_univ_le_family w A hq hpk v hM hn ψ hψ hwψ hsubψ hw hσ htr)

/-- **The global twirl against a block family of a mixture of orders**, constant `2` (sharp form of
`haarCE_le_family_mix`). -/
theorem haarCE_le_family_mix_sharp {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Finset (Fin n)) (hq : 2 ≤ q)
    (hpk : (r + 1) + (r' + 1) ≤ k) {P : Type*} [Fintype P] (π : P → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (hπ1 : ∑ p, π p = 1) (v : P → (Fin n ≃ Fin n)) {M : ℕ} (hM : pfW q k ≤ M) (hn : 2 * M ≤ n)
    (ψ : P × Fin (ivN n M) → ι) (hψ : Function.Injective ψ) (hwψ : ∀ p s, w (ψ (p, s)) = π p)
    (hsubψ : ∀ p (s : Fin (ivN n M)), pathSitesV (v p) (ivLo M s) (ivHi n M s) ⊆ A (ψ (p, s)))
    (hw : ∀ i, 0 ≤ w i) {σ : LatM} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (haarCE (r + 1) (r' + 1) α σ) ≤
      2 * ∑ i, w i * Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) α (A i) σ) :=
  (Drel_haarCE_le_latIndepCE_univ (r + 1) (r' + 1) α hσ htr).trans
    (latIndepCE_univ_le_family_mix w A hq hpk π hπ0 hπ1 v hM hn ψ hψ hwψ hsubψ hw hσ htr)

end StrongKDesign

end
