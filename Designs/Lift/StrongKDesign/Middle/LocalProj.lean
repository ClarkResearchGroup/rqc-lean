import StrongKDesign.Middle.RegionBridge
import StrongKDesign.Middle.SectorInduction

/-!
# The local pairing projection `P_B` and the coherence bound `CohLe` (Eisert Lemma 6.2)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, wave 5, step 6; Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) §6.2, Lemma 6.2 and Step 2 of the proof of Theorem 2.2.

For a region `B` of the lattice register let `e = regionMixedEquiv B p p' α` be the region relabelling of
`StrongKDesign/Middle/RegionBridge.lean`, under which the region twirl `regionCE B` is the mixed twirl of the block
(`regionMixedBridge`). The **local pairing projection** is `P_B = 1 − Q_B`, `Q_B = regionPairKerProj e` the projector
onto the common kernel of the local pair operators `Ω_{ij,B}` (`localPairProj`). This file proves the three
properties of `P_B` that Lemma 6.2 uses:
* `P_B` is an orthogonal projection (`conjTranspose_localPairProj`, `localPairProj_mul_self`);
* `P_B` commutes with every output of the block twirl and is fixed by it (`regionCE_mul_localPairProj`,
  `regionCE_localPairProj`): `Q_B` is central in the fixed algebra of the mixed twirl (Eisert (5.9));
* **`P ≤ P_B`** (`pairProj_mul_localPairProj`, Eisert (6.8)). A global EPR vector contains its local EPR vector on
  `B`: each global insertion `V_{ij}` satisfies `Ω_{ij,B} V_{ij} = V_{ij}` (`localPairOp_mul_eprIso_apply`), so
  `Q_B A = 0` for Eisert's `A = Σ V_{ij}` (`regionPairKerProj_mul_eprIso`), and `P = rangeProj A` has its range in
  that of `A`.

With these, `cohLe_of_localProj` (`StrongKDesign/Middle/SectorInduction.lean`) reduces `CohLe` to the weight
`tr(F Φρ (P_B − P))`. That weight is converted here into the form of Eisert Lemma 5.2: for a positive definite input
`ρ`, `tr(F Φρ (P_B − P)) = tr(P_B Φ(QρQ))` (`F` fixes `Q P_B Q = P_B − P` and is trace self-adjoint; `Q` commutes
with the circuit), and `QρQ` is a `Q`-supported state times its weight `≤ 1` (`weight_le_of_pairWeightLe`). The input
of Lemma 5.2 is the hypothesis `PairWeightLe`: `tr(P_B Φρ₀) ≤ τ` for every state `ρ₀` supported on global `Q`.

## Main definitions

* `localPairProj B p p' α`: `P_B = 1 − regionPairKerProj (regionMixedEquiv B p p' α)`;
* `PairWeightLe n q r r' B l τ`: the conclusion of Eisert Lemma 5.2 for the region `B` after the edge list `l`.

## Main results

* `regionPairKerProj_mul_eprIso`, **`pairProj_mul_localPairProj`** (`P ≤ P_B`);
* `regionCE_mul_localPairProj`, `regionCE_localPairProj`;
* `weight_le_of_pairWeightLe`: the weight of `cohLe_of_localProj` from `PairWeightLe`;
* **`cohLe_of_pairWeightLe`**, `cohLe_of_pairWeightLe_sqrt`: `CohLe` from Lemma 5.2;
* **`coherence_of_pairWeightLe`**: the field `coherence` of `MixedInputs` from Lemma 5.2 with target
  `τ = midTmin² / 4` (so that `2√τ = midTmin`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick Rqc Rqc.Weingarten

/-! ## `P ≤ P_B`: the global EPR insertions lie in the local pairing range -/

section Insertion

variable {n q : ℕ} (B : Finset (Fin n)) {h : ℕ} {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- The forward copies of a relabelled-back tuple whose local parts were updated at one slot. -/
theorem regionEquiv_symm_update_fst (φ : (↥B → Fin q) ≃ Fin h) (x : PReg n q (r + 1) (r' + 1)) (s : α)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (c : Fin h) :
    ((regionEquiv (p := r + 1) (p' := r' + 1) B φ).symm
        ((Function.update (fun m => φ (restrictB B (x.1 m))) i c,
          Function.update (fun m => φ (restrictB B (x.2 m))) j c),
          ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s))).1 =
      (Function.update x.1 i ((regionSplit B).symm (φ.symm c, restrictB Bᶜ (x.1 i))),
        Function.update x.2 j ((regionSplit B).symm (φ.symm c, restrictB Bᶜ (x.2 j)))) := by
  refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
  · show (regionSplit B).symm (φ.symm (Function.update (fun m => φ (restrictB B (x.1 m))) i c m),
      restrictB Bᶜ (x.1 m)) = _
    by_cases hm : m = i
    · subst hm; simp only [Function.update_self]
    · simp only [Function.update_of_ne hm, Equiv.symm_apply_apply, regionSplit_symm_restrictB]
  · show (regionSplit B).symm (φ.symm (Function.update (fun m => φ (restrictB B (x.2 m))) j c m),
      restrictB Bᶜ (x.2 m)) = _
    by_cases hm : m = j
    · subst hm; simp only [Function.update_self]
    · simp only [Function.update_of_ne hm, Equiv.symm_apply_apply, regionSplit_symm_restrictB]

/-- Two register configurations agree iff their parts in `B` (numbered by `φ`) and outside `B` agree. -/
theorem eq_iff_regionParts (φ : (↥B → Fin q) ≃ Fin h) (a b : StrongDesign.Reg n q) :
    a = b ↔ φ (restrictB B a) = φ (restrictB B b) ∧ restrictB Bᶜ a = restrictB Bᶜ b := by
  rw [φ.apply_eq_iff_eq, ← Prod.mk.injEq, ← regionSplit_apply, ← regionSplit_apply,
    (regionSplit B).apply_eq_iff_eq]

/-- **A global EPR insertion lies in the range of the local pair operator** (Eisert (6.8)): in the region
relabelling, `(pairOp h i j ⊗ 1) V_{ij} = h V_{ij}`, column by column of `A = eprIso`. -/
theorem localPairOp_mul_eprIso_apply (φ : (↥B → Fin q) ≃ Fin h) (z : PReg n q (r + 1) (r' + 1) × α)
    (y : PReg n q r r') (i : Fin (r + 1)) (j : Fin (r' + 1)) (t : α) :
    (((pairOp h i j ⊗ₖ (1 : Matrix (RegionSpec q B (r + 1) (r' + 1) α) (RegionSpec q B (r + 1) (r' + 1) α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ)) * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) z (y, ((i, j), t)) =
      (h : ℂ) * eprIso (n := n) (q := q) r r' α z (y, ((i, j), t)) := by
  set e := regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ with he
  obtain ⟨x, s⟩ := z
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp only [submatrix_apply, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- the row `(e (x, s)).1` of `pairOp h i j * N`
  have hpm := pairOp_mul_apply (d := h) i j
    (Matrix.of fun v (_ : Idx h (r + 1) × Idx h (r' + 1)) => eprIso (n := n) (q := q) r r' α
      (e.symm (v, (e (x, s)).2)) (y, ((i, j), t)))
    (e (x, s)).1.1 (e (x, s)).1.2 (e (x, s)).1
  rw [Matrix.mul_apply] at hpm
  simp only [of_apply] at hpm
  rw [show (e (x, s)).1 = ((e (x, s)).1.1, (e (x, s)).1.2) from rfl, hpm]
  -- evaluate the updated rows
  have hrow : ∀ c : Fin h, eprIso (n := n) (q := q) r r' α
      (e.symm ((Function.update (e (x, s)).1.1 i c, Function.update (e (x, s)).1.2 j c), (e (x, s)).2))
        (y, ((i, j), t)) =
      (if restrictB Bᶜ (x.1 i) = restrictB Bᶜ (x.2 j) ∧ Fin.removeNth i x.1 = y.1 ∧ Fin.removeNth j x.2 = y.2
        then eprCoef n q else 0) * (if s = t then 1 else 0) := by
    intro c
    have h1 := regionEquiv_symm_update_fst B α φ x s i j c
    simp only [eprIso, eprIns, of_apply]
    rw [show (e (x, s)).1.1 = fun m => φ (restrictB B (x.1 m)) from rfl,
      show (e (x, s)).1.2 = fun m => φ (restrictB B (x.2 m)) from rfl,
      show (e (x, s)).2 = ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s) from rfl, h1]
    have hs : (e.symm ((Function.update (fun m => φ (restrictB B (x.1 m))) i c,
        Function.update (fun m => φ (restrictB B (x.2 m))) j c),
          ((fun m => restrictB Bᶜ (x.1 m), fun m => restrictB Bᶜ (x.2 m)), s))).2 = s := rfl
    rw [hs]
    simp only [Function.update_self, Fin.removeNth_update, (regionSplit B).symm.apply_eq_iff_eq, Prod.mk.injEq,
      true_and]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [eprIso, eprIns, of_apply]
  have hcond : x.1 i = x.2 j ↔ ((e (x, s)).1.1 i = (e (x, s)).1.2 j ∧ restrictB Bᶜ (x.1 i) = restrictB Bᶜ (x.2 j)) :=
    eq_iff_regionParts B φ (x.1 i) (x.2 j)
  simp only [hcond]
  by_cases hij : (e (x, s)).1.1 i = (e (x, s)).1.2 j
  · simp [hij]
  · simp [hij]

/-- **`Q_B A = 0`**: the common kernel projector of the local pair operators annihilates the range of Eisert's
`A = eprIso` (`h ≠ 0`). -/
theorem regionPairKerProj_mul_eprIso (φ : (↥B → Fin q) ≃ Fin h) (hh : (h : ℂ) ≠ 0) :
    regionPairKerProj (regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ) * eprIso (n := n) (q := q) r r' α
      = 0 := by
  ext z ⟨y, ⟨i, j⟩, t⟩
  set e := regionEquiv (p := r + 1) (p' := r' + 1) (α := α) B φ with he
  set M := (pairOp h i j ⊗ₖ
    (1 : Matrix (RegionSpec q B (r + 1) (r' + 1) α) (RegionSpec q B (r + 1) (r' + 1) α) ℂ)).submatrix e e with hM
  have hQM : regionPairKerProj e * M = 0 := by
    rw [hM, regionPairKerProj, submatrix_mul_submatrix_equiv, pairKerProjA, ← mul_kronecker_mul,
      pairKerProj_mul_pairOp, zero_kronecker]
    rfl
  have hcol : ∀ w, eprIso (n := n) (q := q) r r' α w (y, ((i, j), t)) =
      (h : ℂ)⁻¹ * (M * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) w (y, ((i, j), t)) := by
    intro w
    rw [hM, localPairOp_mul_eprIso_apply B α φ w y i j t, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
  rw [Matrix.zero_apply, Matrix.mul_apply, Finset.sum_congr rfl fun w _ => by rw [hcol w]]
  have : ∑ w, regionPairKerProj e z w * ((h : ℂ)⁻¹ * (M * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) w (y, ((i, j), t))) =
      (h : ℂ)⁻¹ * ((regionPairKerProj e * M) * eprIso (n := n) (q := q) r r' α : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q r r' × ((Fin (r + 1) × Fin (r' + 1)) × α)) ℂ) z (y, ((i, j), t)) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [this, hQM, Matrix.zero_mul, Matrix.zero_apply, mul_zero]

end Insertion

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

/-- The block twirl fixes `Q_B`. -/
theorem regionCE_regionPairKerProj :
    regionCE p p' α B (regionPairKerProj (regionMixedEquiv (q := q) B p p' α)) =
      regionPairKerProj (regionMixedEquiv (q := q) B p p' α) := by
  rw [regionMixedBridge B p p' α, pullMap_apply, regionPairKerProj, submatrix_submatrix_symm,
    mixedCE_pairKerProjA]

/-- **The block twirl fixes `P_B`.** -/
theorem regionCE_localPairProj :
    regionCE p p' α B (localPairProj (q := q) B p p' α) = localPairProj B p p' α := by
  rw [localPairProj, map_sub, (isCondExp_regionCE p p' α B).map_one, regionCE_regionPairKerProj]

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

section Paired

variable {n q r r' : ℕ} (B : Finset (Fin n)) (α : Type) [Fintype α] [DecidableEq α]

/-- **`P ≤ P_B`** (Eisert (6.8)): `P · P_B = P` for the paired-sector projection `P = pairProj` and every region. -/
theorem pairProj_mul_localPairProj (hq : 0 < q) :
    pairProj (n := n) (q := q) r r' α * localPairProj B (r + 1) (r' + 1) α = pairProj r r' α := by
  have hh : ((q ^ B.card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne')
  have h1 : regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) *
      eprIso (n := n) (q := q) r r' α = 0 :=
    regionPairKerProj_mul_eprIso B α (regionFinEquiv B) hh
  have h2 : regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) *
      pairProj (n := n) (q := q) r r' α = 0 := by
    rw [pairProj, rangeProj_eq_mul, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have h3 : pairProj (n := n) (q := q) r r' α *
      regionPairKerProj (regionMixedEquiv (q := q) B (r + 1) (r' + 1) α) = 0 := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_pairProj, conjTranspose_regionPairKerProj, conjTranspose_zero] at this
  rw [localPairProj, Matrix.mul_sub, Matrix.mul_one, h3, sub_zero]

theorem localPairProj_mul_pairProj (hq : 0 < q) :
    localPairProj B (r + 1) (r' + 1) α * pairProj (n := n) (q := q) r r' α = pairProj r r' α := by
  have := congrArg conjTranspose (pairProj_mul_localPairProj (r := r) (r' := r') B α hq)
  rwa [conjTranspose_mul, conjTranspose_pairProj, conjTranspose_localPairProj] at this

end Paired

/-! ## The weight of Lemma 6.2 from Lemma 5.2 -/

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

/-- **The weight `q_B` of Lemma 6.2 from Lemma 5.2.** For a state `ρ`, `tr(F Φρ (P_B − P)) ≤ τ`, `F = regionCE B`,
given `PairWeightLe` with `τ ≥ 0`. Proof (`weight_le_of_supp`): `P_B − P = Q P_B Q` is fixed by `F`, so the weight
is `tr(Φρ · Q P_B Q) = tr(P_B Φ(QρQ))`, and `QρQ = w ρ_Q` with `w = tr(Qρ) ∈ [0, 1]` and `ρ_Q` a `Q`-supported
state. -/
theorem weight_le_of_pairWeightLe (hq : 0 < q) {B : Finset (Fin n)} {l : List (Edge n)} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hw : PairWeightLe n q r r' B l τ) (α : Type) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) :
    (regionCE (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α l ρ) *
      (localPairProj B (r + 1) (r' + 1) α - pairProj r r' α)).trace.re ≤ τ :=
  weight_le_of_supp (isCondExp_regionCE _ _ α B) (conjTranspose_pairProj α) (pairProj_mul_self α)
    (pairProj_mul_localPairProj B α hq) (localPairProj_mul_pairProj B α hq) (regionCE_pairProj α B)
    (regionCE_localPairProj B (r + 1) (r' + 1) α)
    (fun Y => rangeProj_mul_chanList (isSectorIntertwiner_eprIso r r' α) l Y)
    (fun Y => chanList_mul_rangeProj (isSectorIntertwiner_eprIso r r' α) l Y) hτ0
    (fun ρ₀ h₀ hQ => hw α ρ₀ h₀ hQ) hρ

end Weight

/-! ## `CohLe` from Lemma 5.2 -/

section Coherence

variable {L D q : ℕ}

/-- **`CohLe` from Eisert Lemma 5.2** (Lemma 6.2 with the local pairing projection `P_B` of the block
`pathSites L D 0 b`). If the local pairing weight after the edge list `l` is at most `τ` for every `Q`-supported
input (`PairWeightLe`, Eisert (6.10)), `0 ≤ τ ≤ 1/2` and `h(τ) ≤ t`, then `CohLe L D q r r' b l t`. -/
theorem cohLe_of_pairWeightLe (hq : 0 < q) {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 2) (hτt : Real.binEntropy τ ≤ t) (hw : PairWeightLe (L ^ D) q r r' (pathSites L D 0 b) l τ) :
    CohLe L D q r r' b l t :=
  cohLe_of_localProj hτ hτt (fun α _ _ => localPairProj (pathSites L D 0 b) (r + 1) (r' + 1) α)
    (fun α _ _ => conjTranspose_localPairProj _ _ _ α) (fun α _ _ => localPairProj_mul_self _ _ _ α)
    (fun α _ _ => pairProj_mul_localPairProj _ α hq) (fun α _ _ X => regionCE_mul_localPairProj _ _ _ α X)
    (fun α _ _ _ hρ _ => weight_le_of_pairWeightLe hq hτ0 hw α hρ)

/-- **`CohLe` from Lemma 5.2, with `h(τ) ≤ 2√τ`** (Eisert, Step 2 of the proof of Theorem 2.2): `2√τ ≤ t`
suffices. -/
theorem cohLe_of_pairWeightLe_sqrt (hq : 0 < q) {r r' b : ℕ} {l : List (Edge (L ^ D))} {t τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / 2) (ht : 2 * Real.sqrt τ ≤ t) (hw : PairWeightLe (L ^ D) q r r' (pathSites L D 0 b) l τ) :
    CohLe L D q r r' b l t :=
  cohLe_of_pairWeightLe hq hτ0 hτ ((binEntropy_le_two_sqrt hτ0 (by linarith)).trans ht) hw

variable {k : ℕ} {Δ : ℝ}

/-- **The field `coherence` of `MixedInputs` from Eisert Lemma 5.2.** Suppose that, in the situation of
`MixedInputs.coherence` (large system, prefix `W` with `m(ν_W) ≤ η θ`, `s ≥ midNord` brickwork sweeps, mixed sector
`(r + 1, r' + 1)` with `r + r' + 2 ≤ k`), the local pairing weight of the block of the first `2 midEll` snake
positions is at most `τ = midTmin k θ ^ 2 / 4` (`PairWeightLe`). Then the coherence bound `CohLe … (midTmin k θ)`
holds: `h(τ) ≤ 2√τ = midTmin k θ`. -/
theorem coherence_of_pairWeightLe (η : ℝ → ℝ)
    (hw : 1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        PairWeightLe (L ^ D) q r r' (pathSites L D 0 (2 * midEll L D q k θ))
          (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ ^ 2 / 4)) :
    1 ≤ D → 2 ≤ L → 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → 2 * midEll L D q k θ ≤ L ^ D →
      ∀ σ : ℕ → Fin D × Fin 2, IsBrickOrder D σ → ∀ (a : ℕ) (W : Fin a → Edge (L ^ D)), MErrLe (q := q) W (η θ) →
      ∀ r r', r + r' + 2 ≤ k → ∀ s, midNord L D q k Δ θ ≤ s →
        CohLe L D q r r' (2 * midEll L D q k θ) (List.ofFn W ++ brickwork L D (2 * D * s) σ) (midTmin k θ) := by
  intro hD hL hq θ hθ hθ2 hn σ hσ a W hW r r' hrk s hs
  have ht0 := (midTmin_pos (k := k) hθ).le
  have ht1 := midTmin_le_half (k := k) hθ hθ2
  refine cohLe_of_pairWeightLe_sqrt (by omega) (by positivity) (by nlinarith) (le_of_eq ?_)
    (hw hD hL hq θ hθ hθ2 hn σ hσ a W hW r r' hrk s hs)
  rw [show midTmin k θ ^ 2 / 4 = (midTmin k θ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

end Coherence

end StrongKDesign
