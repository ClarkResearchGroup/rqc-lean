import Designs.KCopies.Averages.RegionSplit
import Designs.KCopies.Pairs.Sectors
import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.KCopies.Pairs.PairProjection

/-!
# The paired-sector projection is central in the fixed algebra of the global twirl

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, wave 5, step 2; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) (5.2) and (5.9). This file discharges the hypothesis `PairCentral` of
`Sectors.lean`.

The paired-sector projection `P = pairProj r r' α` is the range projection of Eisert's `A` (`eprIso r r' α`). Since
`A A† = (Σ_{ij} V_{ij} V_{ij}†) ⊗ 1 = q^{-n} (Σ_{ij} Ω_{ij}) ⊗ 1` (`eprIso_mul_conjTranspose`), the range of `A` is the
support of the sum of the pair operators, i.e. the complement of their common kernel. Under the relabelling
`e₀ = regionMixedEquiv univ` of the whole lattice register (`Designs/KCopies/Averages/RegionSplit.lean`), the lattice
pair operators are the pair operators `pairOp h i j ⊗ 1` (`h = q^n`) of the mixed tensor power, so
`P = 1 − regionPairKerProj e₀`
(`pairProj_eq_one_sub_regionPairKerProj`). Since the region bridge identifies the global twirl `haarCE` with the
mixed twirl `mixedCE` pulled back along `e₀`, the centrality of `Q = pairKerProjA` in `Fix(mixedCE)`
(`commute_pairKerProjA_of_mixedCE`, Eisert (5.9)) transports to `P` and `haarCE` (`pairCentral`).

## Main results

* `eprIns_mul_conjTranspose_kron_one`, `eprIso_mul_conjTranspose_eq`: `V_{ij} V_{ij}† ⊗ 1` and `A A†` as `q^{-n}` times
  the pulled-back pair operators;
* **`pairProj_eq_one_sub_regionPairKerProj`**: `rangeProj (eprIso r r' α) = 1 − regionPairKerProj e₀`;
* **`pairCentral`**: `PairCentral n q r r'` for all `n q r r'` (no hypotheses).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

/-! ## The pair operators of the whole lattice -/

section Lattice

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- The relabelling of the whole lattice register (block dimension `q ^ n`, spectator = reference). -/
abbrev univEquiv (n q r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    PReg n q (r + 1) (r' + 1) × α ≃
      MReg (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1)
        (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) :=
  regionMixedEquiv (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α

/-- The numbering of the lattice configurations used by `univEquiv`. -/
def univNum (n q : ℕ) (x : StrongDesign.Reg n q) : Fin (q ^ (Finset.univ : Finset (Fin n)).card) :=
  regionFinEquiv (Finset.univ : Finset (Fin n)) (restrictB Finset.univ x)

theorem univNum_injective : Function.Injective (univNum n q) := by
  intro x y hxy
  have h := (regionFinEquiv (q := q) (Finset.univ : Finset (Fin n))).injective hxy
  funext k
  exact congrFun h ⟨k, Finset.mem_univ k⟩

theorem univEquiv_fst (x : PReg n q (r + 1) (r' + 1)) (s : α) :
    (univEquiv n q r r' α (x, s)).1 = (fun i => univNum n q (x.1 i), fun j => univNum n q (x.2 j)) := rfl

/-- The spectator of `univEquiv` remembers only the reference: the outside of `univ` is empty. -/
theorem univEquiv_snd_eq_iff (x x' : PReg n q (r + 1) (r' + 1)) (s s' : α) :
    (univEquiv n q r r' α (x, s)).2 = (univEquiv n q r r' α (x', s')).2 ↔ s = s' := by
  have hsub : ∀ f g : ↥(Finset.univ : Finset (Fin n))ᶜ → Fin q, f = g := fun f g =>
    funext fun k => absurd k.2 (by simp)
  constructor
  · intro h; exact congrArg Prod.snd h
  · intro h
    refine Prod.ext (Prod.ext (funext fun i => hsub _ _) (funext fun j => hsub _ _)) h

/-- The normalization `q^{-n} = 1/|Reg n q|` of `V_{ij} V_{ij}† = q^{-n} Ω_{ij}`. -/
def univCoef (n q : ℕ) : ℂ := (((Fintype.card (StrongDesign.Reg n q) : ℝ)⁻¹ : ℝ) : ℂ)

/-- The sum of the pair operators of the whole lattice, `(pairSum ⊗ 1)` pulled back along `univEquiv`. -/
def univPairSum (n q r r' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ :=
  (pairSum (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1) ⊗ₖ
    (1 : Matrix (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α)
      (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) ℂ)).submatrix
    (univEquiv n q r r' α) (univEquiv n q r r' α)

/-- `V_{ij} V_{ij}† ⊗ 1_α = q^{-n} (pairOp ⊗ 1)` pulled back along `univEquiv`. -/
theorem eprIns_mul_conjTranspose_kron_one (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ((eprIns (n := n) (q := q) (r := r) (r' := r') i j * (eprIns (n := n) (q := q) (r := r) (r' := r') i j)ᴴ :
      Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) =
      univCoef n q •
        (pairOp (q ^ (Finset.univ : Finset (Fin n)).card) i j ⊗ₖ
          (1 : Matrix (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α)
            (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) ℂ)).submatrix
          (univEquiv n q r r' α) (univEquiv n q r r' α) := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [kroneckerMap_apply, eprIns_mul_conjTranspose_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply,
    univEquiv_fst, univEquiv_fst, pairOp, mixedPermOp_apply]
  simp only [sumElim_comp_injective_iff univNum_injective, sumElim_eq_comp_swap_iff, one_apply,
    univEquiv_snd_eq_iff, univCoef, smul_eq_mul]
  split_ifs <;> simp

/-- **`A A† = q^{-n} Σ_{ij} Ω_{ij} ⊗ 1`**, with the lattice pair operators written as the pair operators of the mixed
tensor power pulled back along `univEquiv`. -/
theorem eprIso_mul_conjTranspose_eq :
    eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ =
      univCoef n q • univPairSum n q r r' α := by
  refine (eprIso_mul_conjTranspose r r' α).trans ?_
  ext a b
  have key : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
      ((eprIns (n := n) (q := q) (r := r) (r' := r') i j * (eprIns (n := n) (q := q) (r := r) (r' := r') i j)ᴴ :
        Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) a b =
      univCoef n q * (pairOp (q ^ (Finset.univ : Finset (Fin n)).card) i j ⊗ₖ
          (1 : Matrix (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α)
            (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) ℂ)).submatrix
          (univEquiv n q r r' α) (univEquiv n q r r' α) a b := fun i j => by
    rw [eprIns_mul_conjTranspose_kron_one]; rfl
  rw [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply, univPairSum, submatrix_apply,
    kroneckerMap_apply, pairSum, Matrix.sum_apply, Finset.sum_mul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_apply, Finset.sum_mul, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => key i j

end Lattice

/-! ## `P = 1 − Q` and the centrality of `P` -/

section Central

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- `Q_univ · (Σ Ω ⊗ 1) = 0`. -/
theorem regionPairKerProj_mul_univPairSum :
    regionPairKerProj (univEquiv n q r r' α) * univPairSum n q r r' α = 0 := by
  rw [regionPairKerProj, univPairSum, submatrix_mul_submatrix_equiv, pairKerProjA, ← mul_kronecker_mul,
    pairKerProj_mul_pairSum, zero_kronecker]
  rfl

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- `1 − Q_univ = (S⁻¹ ⊗ 1) (Σ Ω ⊗ 1)`, pulled back along `univEquiv`. -/
theorem one_sub_regionPairKerProj_eq_mul :
    1 - regionPairKerProj (univEquiv n q r r' α) =
      ((cfc (fun x : ℝ => x⁻¹) (pairSum (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1))) ⊗ₖ
        (1 : Matrix (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α)
          (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) ℂ)).submatrix
        (univEquiv n q r r' α) (univEquiv n q r r' α) * univPairSum n q r r' α := by
  rw [univPairSum, submatrix_mul_submatrix_equiv, ← mul_kronecker_mul, Matrix.mul_one,
    ← one_sub_pairKerProj_eq_mul, ← one_sub_pairKerProjA, regionPairKerProj]
  ext a b
  simp only [submatrix_apply, Matrix.sub_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The paired-sector projection is the complement of the common kernel of the pair operators** (Eisert (5.2)):
`rangeProj (eprIso r r' α) = 1 − regionPairKerProj e₀`, `e₀ = regionMixedEquiv univ`. -/
theorem pairProj_eq_one_sub_regionPairKerProj :
    pairProj (n := n) (q := q) r r' α = 1 - regionPairKerProj (univEquiv n q r r' α) := by
  by_cases hc : Fintype.card (StrongDesign.Reg n q) = 0
  · have : IsEmpty (StrongDesign.Reg n q) := Fintype.card_eq_zero_iff.1 hc
    have : IsEmpty (PReg n q (r + 1) (r' + 1) × α) := ⟨fun x => isEmptyElim (x.1.1 0)⟩
    ext a b
    exact isEmptyElim a
  have hgram := eprIso_mul_conjTranspose_eq (n := n) (q := q) (r := r) (r' := r') α
  have hc0 : univCoef n q ≠ 0 := by
    rw [univCoef]
    exact_mod_cast inv_ne_zero (Nat.cast_ne_zero.2 hc)
  -- (a) `Q Π = 0`.
  have hQA := (mul_self_mul_conjTranspose_eq_zero (eprIso (n := n) (q := q) r r' α)
    (regionPairKerProj (univEquiv n q r r' α))).1
    (by rw [hgram, Matrix.mul_smul, regionPairKerProj_mul_univPairSum, smul_zero])
  have ha : regionPairKerProj (univEquiv n q r r' α) * pairProj (n := n) (q := q) r r' α = 0 := by
    rw [pairProj, Rqc.rangeProj_eq_mul, ← Matrix.mul_assoc, hQA, Matrix.zero_mul]
  -- (b) `(1 − Q)(1 − Π) = 0`.
  have hRA : (1 - pairProj (n := n) (q := q) r r' α) * eprIso (n := n) (q := q) r r' α = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, pairProj, Rqc.rangeProj_mul_self, sub_self]
  have hRh : (1 - pairProj (n := n) (q := q) r r' α)ᴴ = 1 - pairProj r r' α := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_pairProj]
  have hAR : (eprIso (n := n) (q := q) r r' α)ᴴ * (1 - pairProj (n := n) (q := q) r r' α) = 0 := by
    rw [← hRh, ← conjTranspose_mul, hRA, conjTranspose_zero]
  have hSR : univPairSum n q r r' α * (1 - pairProj (n := n) (q := q) r r' α) = 0 := by
    have h1 := (self_mul_conjTranspose_mul_eq_zero (eprIso (n := n) (q := q) r r' α)
      (1 - pairProj (n := n) (q := q) r r' α)).2 hAR
    rw [hgram, Matrix.smul_mul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hc0
  have hb : (1 - regionPairKerProj (univEquiv n q r r' α)) * (1 - pairProj (n := n) (q := q) r r' α) = 0 := by
    rw [one_sub_regionPairKerProj_eq_mul, Matrix.mul_assoc, hSR, Matrix.mul_zero]
  calc pairProj (n := n) (q := q) r r' α
      = pairProj r r' α + (1 - regionPairKerProj (univEquiv n q r r' α)) * (1 - pairProj r r' α) := by
        rw [hb, add_zero]
    _ = 1 - regionPairKerProj (univEquiv n q r r' α) +
          regionPairKerProj (univEquiv n q r r' α) * pairProj r r' α := by noncomm_ring
    _ = 1 - regionPairKerProj (univEquiv n q r r' α) := by rw [ha, add_zero]

/-- **`PairCentral` holds** (Eisert (5.9), global form): for every reference `α` and every `Y`, the paired-sector
projection `P = rangeProj (eprIso r r' α)` commutes with the global twirl `haarCE Y`. No hypotheses. -/
theorem pairCentral (n q r r' : ℕ) : PairCentral n q r r' := by
  intro α _ _ Y
  have hbr := regionMixedBridge (q := q) (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α
  unfold RegionMixedBridge at hbr
  have hW : ∀ Z, mixedCE (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1)
      (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α)
      (mixedCE (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1)
        (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) Z) =
      mixedCE (q ^ (Finset.univ : Finset (Fin n)).card) (r + 1) (r' + 1)
        (RegionSpec q (Finset.univ : Finset (Fin n)) (r + 1) (r' + 1) α) Z :=
    fun Z => Rqc.groupTwirl_groupTwirl _ _ _
  rw [pairProj_eq_one_sub_regionPairKerProj, haarCE_eq_regionCE_univ, hbr, pullMap_apply, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, regionPairKerProj, submatrix_mul_submatrix_equiv,
    submatrix_mul_submatrix_equiv, (commute_pairKerProjA_of_mixedCE (hW _)).eq]

end Central

end StrongKDesign
