import Designs.KCopies.Averages.RegionSplit
import Designs.KCopies.Pairs.Sectors
import Designs.KCopies.Pairs.PairProjection

/-!
# The local pairing projection `P_B`

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, wave 5, step 6; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) §5 and §6.2.

For a region `B` of the lattice register let `e = regionMixedEquiv B p p' α` be the region relabelling of
`Designs/KCopies/Averages/RegionSplit.lean`, under which the region twirl `regionCE B` is the mixed twirl of the block
(`regionMixedBridge`). The **local pairing projection** is `P_B = 1 − Q_B`, `Q_B = regionPairKerProj e` the projector
onto the common kernel of the local pair operators `Ω_{ij,B}` (`localPairProj`). It is an orthogonal projection, and it
commutes with every output of the block twirl: `Q_B` is central in the fixed algebra of the mixed twirl (Eisert (5.9)).

The conclusion of Eisert Lemma 5.2 has the form `PairWeightLe`: `tr(P_B Φρ₀) ≤ τ` for every state `ρ₀` supported on the
global `Q`. The inequality `P ≤ P_B` and the use of `PairWeightLe` in Lemma 6.2 are in
`Misc/Designs/StrongKDesign/PairLevels/SectorLemmas.lean`.

## Main definitions

* `localPairProj B p p' α`: `P_B = 1 − regionPairKerProj (regionMixedEquiv B p p' α)`;
* `PairWeightLe n q r r' B l τ`: the conclusion of Eisert Lemma 5.2 for the region `B` after the edge list `l`.

## Main results

* `conjTranspose_localPairProj`, `localPairProj_mul_self`: `P_B` is an orthogonal projection;
* `regionCE_mul_localPairProj`: `P_B` commutes with the range of the block twirl.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## The local pairing projection -/

section LocalProj

variable {n q : ℕ} (B : Finset (Fin n)) (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The local pairing projection `P_B`** of the region `B`: `1 − Q_B`, `Q_B` the projector onto the common kernel
of the pair operators of the block, in the region relabelling `regionMixedEquiv`. -/
def localPairProj : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  1 - regionPairKerProj (regionMixedEquiv (q := q) B p p' α)

omit [Fintype α] [DecidableEq α] in
theorem conjTranspose_regionPairKerProj {h : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (e : PReg n q p p' × α ≃ MReg h p p' β) : (regionPairKerProj e)ᴴ = regionPairKerProj e := by
  rw [regionPairKerProj, conjTranspose_submatrix, conjTranspose_pairKerProjA]

theorem conjTranspose_localPairProj : (localPairProj (q := q) B p p' α)ᴴ = localPairProj B p p' α := by
  rw [localPairProj, conjTranspose_sub, conjTranspose_one, conjTranspose_regionPairKerProj]

theorem localPairProj_mul_self :
    localPairProj (q := q) B p p' α * localPairProj B p p' α = localPairProj B p p' α := by
  have hQQ : regionPairKerProj (regionMixedEquiv (q := q) B p p' α) *
      regionPairKerProj (regionMixedEquiv (q := q) B p p' α) = regionPairKerProj (regionMixedEquiv B p p' α) := by
    rw [regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA_mul_self]
  rw [localPairProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hQQ]
  abel

/-- **`P_B` commutes with every output of the block twirl** (`Q_B` is central in the fixed algebra of the mixed
twirl, Eisert (5.9)). -/
theorem regionCE_mul_localPairProj (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α B X * localPairProj B p p' α = localPairProj B p p' α * regionCE p p' α B X := by
  have hQ : regionCE p p' α B X * regionPairKerProj (regionMixedEquiv (q := q) B p p' α) =
      regionPairKerProj (regionMixedEquiv (q := q) B p p' α) * regionCE p p' α B X := by
    rw [regionMixedBridge B p p' α, pullMap_apply, regionPairKerProj, submatrix_mul_submatrix_equiv,
      submatrix_mul_submatrix_equiv]
    congr 1
    exact (commute_pairKerProjA_of_mixedCE ((isCondExp_mixedCE _ p p' _).idem _)).eq.symm
  rw [localPairProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQ]

end LocalProj

/-! ## The conclusion of Lemma 5.2 -/

section Weight

variable {n q r r' : ℕ}

/-- **Hypothesis form of Eisert Lemma 5.2** (local pairing weight after the prefix) for the region `B` and the edge
list `l`: for every finite reference `α` and every state `ρ₀` of the sector `(r + 1, r' + 1)` supported on the global
`Q = 1 − P` (`Q ρ₀ = ρ₀`), the weight of the local pairing range is `tr(P_B Φρ₀) ≤ τ`, `Φ = chanList l`,
`P_B = 1 − regionPairKerProj (regionMixedEquiv B …)`. -/
def PairWeightLe (n q r r' : ℕ) (B : Finset (Fin n)) (l : List (Edge n)) (τ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ),
    ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) → (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
      ((1 - regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α)) *
        chanList (r + 1) (r' + 1) α l ρ).trace.re ≤ τ

theorem PairWeightLe.mono {B : Finset (Fin n)} {l : List (Edge n)} {τ τ' : ℝ} (h : PairWeightLe n q r r' B l τ)
    (hτ : τ ≤ τ') : PairWeightLe n q r r' B l τ' :=
  fun α _ _ ρ hρ hQ => (h α ρ hρ hQ).trans hτ

end Weight

end StrongKDesign
