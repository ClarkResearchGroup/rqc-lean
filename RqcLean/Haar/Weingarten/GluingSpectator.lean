import RqcLean.Haar.Weingarten.Gluing

/-!
# Gluing two Haar twirls in the presence of a spectator

`RqcLean/Haar/Weingarten/Gluing.lean` proves the upper CP half of the gluing lemma (Schuster–Haferkamp–Huang
Lemma 8) on the bare index `Trip α β γ k` of three subsystems `A, B, C`. In applications the subsystems sit inside
a larger register with a spectator (the remaining sites, other copies, a reference system). This file transfers the
inequality to any index `I` with a decomposition `h : I ≃ S × Trip α β γ k` (spectator `S`):

* `reindexL g`: reindexing along `g : I ≃ J` as a linear map; it is completely positive (`isCP_reindexL`);
* `ampConj h Φ = g⁻¹ ∘ (id_S ⊗ Φ) ∘ g` for `h : I ≃ S × J`: the map `Φ` acting on the `J` factor, with spectator
  `S`. It is linear in `Φ`, multiplicative (`ampConj_comp`), preserves complete positivity (`isCP_ampConj`) and the
  CP order (`CPLe.ampConj`);
* `specE h e`: from a region decomposition `e : J ≃ (Fin k → κ) × T` of `J` and `h`, the region decomposition of
  `I` with spectator `T × S`; the region twirl along it is the spectator form of the region twirl along `e`
  (`regionTwirl_specE : regionTwirl κ k (specE h e) = ampConj h (regionTwirl κ k e)`).

## Main result

* `twBC_comp_twAB_cpLe_exp_spec`: for `h : I ≃ S × Trip α β γ k` and `2 k² ≤ D_B`,
  `E_{BC} ∘ E_{AB} ≤_CP exp (4 k² / D_B) · E_{ABC}`, where `E_X` is the region twirl over a Haar unitary on the
  subsystem `X` (`specE h eAB`, `specE h eBC`, `specE h eABC`), the rest of `I` being a spectator.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

section ReindexAmp

variable {I J S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

/-- Reindexing along `g : I ≃ J`, as a linear map. -/
def reindexL (g : I ≃ J) : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ := (Matrix.reindexLinearEquiv ℂ ℂ g g).toLinearMap

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem reindexL_apply (g : I ≃ J) (X : Matrix I I ℂ) : reindexL g X = Matrix.reindex g g X := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem reindexL_reindexL_symm (g : I ≃ J) (Y : Matrix J J ℂ) : reindexL g (reindexL g.symm Y) = Y := by
  ext i j
  simp [reindexL_apply]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Reindexing is completely positive. -/
theorem isCP_reindexL (g : I ≃ J) : IsCP (reindexL g) := fun k X hX => by
  have e : amplify (Fin k) (reindexL g) X = X.submatrix (Prod.map id g.symm) (Prod.map id g.symm) := by
    ext; rfl
  rw [e]
  exact hX.submatrix _

/-- `id_S ⊗ Φ` on the index `I`, through `h : I ≃ S × J`: the map `Φ` acting on the `J` factor of `I`, with
spectator `S`. -/
def ampConj (h : I ≃ S × J) (Φ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  reindexL h.symm ∘ₗ amplify S Φ ∘ₗ reindexL h

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem ampConj_apply (h : I ≃ S × J) (Φ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ) (X : Matrix I I ℂ) (i j : I) :
    ampConj h Φ X i j = Φ (matBlock (Matrix.reindex h h X) (h i).1 (h j).1) (h i).2 (h j).2 := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem ampConj_comp (h : I ≃ S × J) (Γ Φ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ) :
    ampConj h (Γ ∘ₗ Φ) = ampConj h Γ ∘ₗ ampConj h Φ :=
  LinearMap.ext fun X => by
    simp only [ampConj, LinearMap.comp_apply, amplify_comp, reindexL_reindexL_symm]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem ampConj_smul (h : I ≃ S × J) (c : ℂ) (Φ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ) :
    ampConj h (c • Φ) = c • ampConj h Φ :=
  LinearMap.ext fun X => by
    simp only [ampConj, LinearMap.comp_apply, amplify_smul, LinearMap.smul_apply, map_smul]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem ampConj_sub (h : I ≃ S × J) (Φ Ψ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ) :
    ampConj h (Ψ - Φ) = ampConj h Ψ - ampConj h Φ :=
  LinearMap.ext fun X => by
    simp only [ampConj, LinearMap.comp_apply, amplify_sub, LinearMap.sub_apply, map_sub]

omit [Fintype I] [DecidableEq I] in
theorem isCP_ampConj (h : I ≃ S × J) {Φ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ} (hΦ : IsCP Φ) :
    IsCP (ampConj h Φ) :=
  (isCP_reindexL h.symm).comp ((hΦ.amplify S).comp (isCP_reindexL h))

omit [Fintype I] [DecidableEq I] in
/-- The spectator form preserves the CP order. -/
theorem CPLe.ampConj (h : I ≃ S × J) {Φ Ψ : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ} (hΦΨ : CPLe Φ Ψ) :
    CPLe (Rqc.ampConj h Φ) (Rqc.ampConj h Ψ) := by
  unfold CPLe
  rw [← ampConj_sub]
  exact isCP_ampConj h hΦΨ

omit [DecidableEq J] in
/-- `(1_S ⊗ R) Y (1_S ⊗ R)†` blockwise. -/
theorem one_kronecker_conj_apply (R : Matrix J J ℂ) (Y : Matrix (S × J) (S × J) ℂ) (x y : S × J) :
    (((1 : Matrix S S ℂ) ⊗ₖ R) * Y * ((1 : Matrix S S ℂ) ⊗ₖ R)ᴴ) x y = (R * matBlock Y x.1 y.1 * Rᴴ) x.2 y.2 := by
  have h := amplify_krausL S (fun _ : Unit => R) Y
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [← h, amplify_apply, krausL_apply, Finset.univ_unique, Finset.sum_singleton]

omit [DecidableEq I] [DecidableEq J] in
/-- Conjugating by a reindexed matrix. -/
theorem reindex_symm_conj (g : I ≃ J) (M : Matrix J J ℂ) (X : Matrix I I ℂ) :
    Matrix.reindex g.symm g.symm M * X * (Matrix.reindex g.symm g.symm M)ᴴ =
      Matrix.reindex g.symm g.symm (M * Matrix.reindex g g X * Mᴴ) := by
  have hX : X = Matrix.reindex g.symm g.symm (Matrix.reindex g g X) := by
    ext i j
    simp
  conv_lhs => rw [hX]
  rw [reindex_mul_equiv, reindex_mul_equiv, reindex_conjTranspose_equiv]

end ReindexAmp

namespace Weingarten

section Spectator

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
  {I J S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

/-- The region decomposition of `I` obtained from `h : I ≃ S × J` and a region decomposition `e` of `J`: the
region of `e`, with spectator `T × S`. -/
def specE (h : I ≃ S × J) (e : J ≃ (Fin k → κ) × T) : I ≃ (Fin k → κ) × (T × S) :=
  h.trans ((Equiv.prodComm S J).trans ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)))

omit [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem specE_apply (h : I ≃ S × J) (e : J ≃ (Fin k → κ) × T) (i : I) :
    specE h e i = ((e (h i).2).1, ((e (h i).2).2, (h i).1)) := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype T] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] in
theorem regionMat_specE (h : I ≃ S × J) (e : J ≃ (Fin k → κ) × T) (U : Matrix κ κ ℂ) :
    regionMat κ k (specE h e) U = Matrix.reindex h.symm h.symm ((1 : Matrix S S ℂ) ⊗ₖ regionMat κ k e U) := by
  ext i i'
  simp only [regionMat, specE_apply, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : (e (h i).2).2 = (e (h i').2).2
  · by_cases h2 : (h i).1 = (h i').1
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : (h i).1 = (h i').1
    · simp [h1, h2]
    · simp [h1, h2]

/-- **A region twirl with spectator** is the spectator form of the region twirl. -/
theorem regionTwirl_specE (h : I ≃ S × J) (e : J ≃ (Fin k → κ) × T) :
    regionTwirl κ k (specE h e) = ampConj h (regionTwirl κ k e) := by
  refine LinearMap.ext fun X => ?_
  ext i j
  rw [ampConj_apply]
  simp only [regionTwirl, groupTwirl_apply, mint, Matrix.of_apply, coe_regionRep]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only
  rw [regionMat_specE, reindex_symm_conj, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    one_kronecker_conj_apply]

end Spectator

section TripleSpectator

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] {k : ℕ} [Nonempty α] [Nonempty β] [Nonempty γ]
  {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- **Gluing with a spectator.** For `h : I ≃ S × Trip α β γ k` and `2 k² ≤ D_B`:
`E_{BC} ∘ E_{AB} ≤_CP exp (4 k² / D_B) · E_{ABC}`, where `E_X` is the Haar twirl of `U_X^{⊗k}` on the subsystem
`X` of `I`, everything else (including the spectator `S`) untouched. -/
theorem twBC_comp_twAB_cpLe_exp_spec (h : I ≃ S × Trip α β γ k) (h2k : 2 * k ^ 2 ≤ Fintype.card β) :
    CPLe (regionTwirl (β × γ) k (specE h (eBC α β γ k)) ∘ₗ regionTwirl (α × β) k (specE h (eAB α β γ k)))
      (((Real.exp (4 * (k : ℝ) ^ 2 / Fintype.card β) : ℝ) : ℂ) •
        regionTwirl (α × β × γ) k (specE h (eABC α β γ k))) := by
  rw [regionTwirl_specE, regionTwirl_specE, regionTwirl_specE, ← ampConj_comp, ← ampConj_smul]
  exact CPLe.ampConj h (twBC_comp_twAB_cpLe_exp h2k)

end TripleSpectator

end Weingarten

end Rqc
