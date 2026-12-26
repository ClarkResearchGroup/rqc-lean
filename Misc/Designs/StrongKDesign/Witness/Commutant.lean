import Designs.KCopies.Pairs.Diagrams
import Designs.KCopies.Averages.Support
import Designs.KCopies.Pairs.LocalPairs
import Misc.Designs.StrongKDesign.Witness.Support
import Misc.Designs.StrongKDesign.PairLevels.SectorLemmas

/-!
# The range of a region twirl as a sum over walled-Brauer diagrams: superseded part

The part of `Designs/KCopies/Pairs/Diagrams.lean` that the main line does not use.

## Main declarations

* `latPair_mul_locOp_mixedPermOp_of_cross`: a diagram of `S` that maps the conjugate slot `j` to the forward slot
  `i` lies in the range of the pair projector `Ω^{ij}_S`; `latQ_mul_latPair`: `Q_J Ω^{ij}_J = 0`.
* **`latQ_mul_locOp_mixedPermOp_of_cross`**: for disjoint `L`, `J`, `Q_J` kills the crossing diagrams of `L ∪ J`.
* `coe_latFwdRep_eq_locOp_of_subset`, `coe_latConjRep_eq_locOp_of_subset`: the forward and the conjugate unitary
  of `L ⊆ S` as operators on the copies of `S`; `commute_locOp`: `locOp S` preserves commutation.
* **`commute_latFwdRep_locOp_sumCongr`**, **`commute_latConjRep_locOp_sumCongr`**: the wall-preserving diagrams of
  `S` commute with the forward and the conjugate unitaries of `L ⊆ S`.
* `latQ_mul_locOp_mixedPermOp_eq_zero_or_commute`: the dichotomy for the diagrams of `L ∪ J`, in one statement.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The range of the mixed twirl with a spectator -/

section Range

variable {d p p' : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- A wall-preserving diagram lies in the independent commutant. -/
theorem mixedPermOp_sumCongr_mem_indepSpan (d : ℕ) (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    mixedPermOp d (Equiv.sumCongr σ₁ σ₂) ∈ indepSpan d p p' := by
  rw [mixedPermOp_sumCongr]
  exact Submodule.subset_span ⟨(σ₁, σ₂⁻¹), rfl⟩

end Range

/-! ## The range of the region twirl; wall-preserving diagrams -/

section Region

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `locOp B` preserves commutation. -/
theorem commute_locOp (B : Finset (Fin n))
    {A A' : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ}
    (h : Commute A A') : Commute (locOp p p' α B A) (locOp p p' α B A') := by
  show _ * _ = _ * _
  rw [← locOp_mul, ← locOp_mul, h.eq]

/-- The forward unitary of the region `L ⊆ S` is an operator on the copies of `S`: `ũ^{⊗p} ⊗ 1` with
`ũ = reindex (subLocal u)`. -/
theorem coe_latFwdRep_eq_locOp_of_subset {L S : Finset (Fin n)} (h : L ⊆ S) (u : UG (↥L → Fin q)) :
    (latFwdRep p p' α L u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      locOp p p' α S
        (tpow p (Matrix.reindex (regionFinEquiv S) (regionFinEquiv S)
            (subLocal h (u : Matrix (↥L → Fin q) (↥L → Fin q) ℂ))) ⊗ₖ
          (1 : Matrix (Idx (q ^ S.card) p') (Idx (q ^ S.card) p') ℂ)) := by
  refine (coe_latFwdRep p p' α L u).trans ?_
  rw [← embedRegion_subLocal h]
  exact fwd_embedRegion_kron_one S p p' α (regionFinEquiv S) _

/-- The conjugate unitary of the region `L ⊆ S` is an operator on the copies of `S`: `1 ⊗ conj ṽ^{⊗p'}` with
`ṽ = reindex (subLocal v)`. -/
theorem coe_latConjRep_eq_locOp_of_subset {L S : Finset (Fin n)} (h : L ⊆ S) (v : UG (↥L → Fin q)) :
    (latConjRep p p' α L v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      locOp p p' α S
        ((1 : Matrix (Idx (q ^ S.card) p) (Idx (q ^ S.card) p) ℂ) ⊗ₖ
          (tpow p' (Matrix.reindex (regionFinEquiv S) (regionFinEquiv S)
            (subLocal h (v : Matrix (↥L → Fin q) (↥L → Fin q) ℂ)))).map (starRingEnd ℂ)) := by
  refine (coe_latConjRep p p' α L v).trans ?_
  rw [← embedRegion_subLocal h]
  exact conj_embedRegion_kron_one S p p' α (regionFinEquiv S) _

/-- **Wall-preserving diagrams of `S` commute with the forward unitaries of `L ⊆ S`.** -/
theorem commute_latFwdRep_locOp_sumCongr {L S : Finset (Fin n)} (h : L ⊆ S) (u : UG (↥L → Fin q))
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    Commute (latFwdRep p p' α L u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
      (locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂))) := by
  have hc := commute_of_mem_indepSpan (mixedPermOp_sumCongr_mem_indepSpan (q ^ S.card) σ₁ σ₂)
    (Matrix.reindex (regionFinEquiv S) (regionFinEquiv S) (subLocal h (u : Matrix (↥L → Fin q) (↥L → Fin q) ℂ))) 1
  rw [tpow_one] at hc
  rw [coe_latFwdRep_eq_locOp_of_subset p p' α h u]
  exact commute_locOp p p' α S hc

/-- **Wall-preserving diagrams of `S` commute with the conjugate unitaries of `L ⊆ S`.** -/
theorem commute_latConjRep_locOp_sumCongr {L S : Finset (Fin n)} (h : L ⊆ S) (v : UG (↥L → Fin q))
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    Commute (latConjRep p p' α L v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
      (locOp p p' α S (mixedPermOp (q ^ S.card) (Equiv.sumCongr σ₁ σ₂))) := by
  have hc := commute_of_mem_indepSpan (mixedPermOp_sumCongr_mem_indepSpan (q ^ S.card) σ₁ σ₂) 1
    ((Matrix.reindex (regionFinEquiv S) (regionFinEquiv S)
      (subLocal h (v : Matrix (↥L → Fin q) (↥L → Fin q) ℂ))).map (starRingEnd ℂ))
  rw [tpow_one, ← tpow_map_conj] at hc
  rw [coe_latConjRep_eq_locOp_of_subset p p' α h v]
  exact commute_locOp p p' α S hc

end Region

/-! ## Crossing diagrams -/

section Cross

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- A diagram of the region `S` that maps the conjugate slot `j` to the forward slot `i` lies in the range of the
pair projector `Ω^{ij}_S`. -/
theorem latPair_mul_locOp_mixedPermOp_of_cross (hq : 1 ≤ q) (S : Finset (Fin n))
    {σ : Equiv.Perm (Fin (r + 1) ⊕ Fin (r' + 1))} {i : Fin (r + 1)} {j : Fin (r' + 1)}
    (hσ : σ (Sum.inr j) = Sum.inl i) :
    latPair (q := q) α S i j * locOp (r + 1) (r' + 1) α S (mixedPermOp (q ^ S.card) σ) =
      locOp (r + 1) (r' + 1) α S (mixedPermOp (q ^ S.card) σ) := by
  have hh : 0 < q ^ S.card := pow_pos (by omega) _
  have h0 : ((q ^ S.card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  rw [latPair_eq_locOp hq, Matrix.smul_mul, ← locOp_mul, pairOp_mul_mixedPermOp hσ, locOp_smul, smul_smul,
    inv_mul_cancel₀ h0, one_smul]

/-- **Crossing diagrams of `L ∪ J` are killed by `Q_J`** (`L`, `J` disjoint). -/
theorem latQ_mul_locOp_mixedPermOp_of_cross (hq : 1 ≤ q) {L J : Finset (Fin n)} (hLJ : Disjoint L J)
    {σ : Equiv.Perm (Fin (r + 1) ⊕ Fin (r' + 1))} {i : Fin (r + 1)} {j : Fin (r' + 1)}
    (hσ : σ (Sum.inr j) = Sum.inl i) :
    latQ (q := q) (r + 1) (r' + 1) α J *
      locOp (r + 1) (r' + 1) α (L ∪ J) (mixedPermOp (q ^ (L ∪ J).card) σ) = 0 := by
  have hc : Commute (latPair (q := q) α L i j) (latQ (r + 1) (r' + 1) α J) :=
    (actsOn_latPair (α := α) hq L i j).commute_of_disjoint hLJ (actsOn_latQ (r + 1) (r' + 1) α J)
  have h1 : latQ (q := q) (r + 1) (r' + 1) α J * (latPair α L i j * latPair α J i j) =
      latPair α L i j * (latQ (r + 1) (r' + 1) α J * latPair α J i j) := by
    rw [← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc]
  rw [← latPair_mul_locOp_mixedPermOp_of_cross hq (L ∪ J) hσ, ← latPair_mul_of_disjoint hq hLJ i j,
    ← Matrix.mul_assoc, h1, latQ_mul_latPair hq J i j, Matrix.mul_zero, Matrix.zero_mul]

/-- **The dichotomy for the diagrams of `L ∪ J`** (`L`, `J` disjoint): a diagram is killed by `Q_J` (it crosses
the wall) or commutes with the forward and with the conjugate unitaries of `L` (it preserves the wall). -/
theorem latQ_mul_locOp_mixedPermOp_eq_zero_or_commute (hq : 1 ≤ q) {L J : Finset (Fin n)} (hLJ : Disjoint L J)
    (σ : Equiv.Perm (Fin (r + 1) ⊕ Fin (r' + 1))) :
    latQ (q := q) (r + 1) (r' + 1) α J *
        locOp (r + 1) (r' + 1) α (L ∪ J) (mixedPermOp (q ^ (L ∪ J).card) σ) = 0 ∨
      ((∀ u : UG (↥L → Fin q), Commute
          (latFwdRep (r + 1) (r' + 1) α L u :
            Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
          (locOp (r + 1) (r' + 1) α (L ∪ J) (mixedPermOp (q ^ (L ∪ J).card) σ))) ∧
        ∀ v : UG (↥L → Fin q), Commute
          (latConjRep (r + 1) (r' + 1) α L v :
            Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ)
          (locOp (r + 1) (r' + 1) α (L ∪ J) (mixedPermOp (q ^ (L ∪ J).card) σ))) := by
  rcases eq_sumCongr_or_crosses σ with ⟨σ₁, σ₂, rfl⟩ | ⟨⟨i, j, hij⟩, -⟩
  · exact Or.inr
      ⟨fun u => commute_latFwdRep_locOp_sumCongr (r + 1) (r' + 1) α Finset.subset_union_left u σ₁ σ₂,
        fun v => commute_latConjRep_locOp_sumCongr (r + 1) (r' + 1) α Finset.subset_union_left v σ₁ σ₂⟩
  · exact Or.inl (latQ_mul_locOp_mixedPermOp_of_cross hq hLJ hij)

end Cross

end StrongKDesign

end
