import RqcLean.Haar.Index
import RqcLean.Haar.Weingarten.AllDegrees
import RqcLean.Haar.Weingarten.CycleSum

/-!
# The average of `k` copies of a Haar random pure state

The first column `ψ x = U x d₀` of a Haar random `U ∈ U(D)` is a random pure state. The average of the `k`-fold
tensor power of `|ψ⟩⟨ψ|` is the normalised projector onto the symmetric subspace.

## Main results

* `Rqc.Weingarten.integral_col_pow`: for `U` Haar on `U(ι)`, `|ι| = D ≥ 1`,
  `𝔼 [∏_m U_{x m, z} · conj U_{y m, z}] = #{σ ∈ S_k | y = x ∘ σ} / (D (D+1) ⋯ (D+k−1))`.
-/

open Matrix MeasureTheory

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- The average of `∏_m U_{i m, d₀} conj U_{j m, d₀}` over `U(d)`. -/
theorem integral_col_pow_fin (d₀ : Fin d) (i j : Idx d k) :
    ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀) * star (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (j m) d₀)
        ∂haarU
      = (∑ σ : Equiv.Perm (Fin k), permOp d σ i j) / ∏ l ∈ Finset.range k, ((d : ℂ) + l) := by
  set z : Idx d k := fun _ => d₀ with hz
  set X := twirlK k (Matrix.single z z (1 : ℂ)) with hX
  have hentry : ∀ i j : Idx d k, X i j = ∫ U : UG d,
      (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀) * star (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (j m) d₀) ∂haarU := by
    intro i j
    rw [hX, twirlK_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have h : ∀ (M : Matrix (Idx d k) (Idx d k) ℂ), (M * Matrix.single z z (1 : ℂ) * Mᴴ) i j = M i z * star (M j z) := by
      intro M
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp
      · intro b _ hb
        simp [Matrix.mul_single_apply_of_ne (hbj := hb)]
      · simp
    simp only [h]
    rfl
  -- the average lies in the span of the permutation operators and is invariant under them
  obtain ⟨c, hc⟩ := exists_eq_sum_permOp (twirlK_inCommutant (d := d) k (Matrix.single z z (1 : ℂ)))
  rw [← hX] at hc
  have hinv : ∀ τ : Equiv.Perm (Fin k), permOp d τ * X = X := by
    intro τ
    ext i j
    have h : (permOp d τ * X) i j = X (i ∘ τ) j := by
      simp [Matrix.mul_apply, permOp_apply]
    rw [h, hentry, hentry]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hp : (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) ((i ∘ τ) m) d₀) = ∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀ :=
      Equiv.prod_comp τ fun m => (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀
    simp only [hp]
  set S : Matrix (Idx d k) (Idx d k) ℂ := ∑ σ : Equiv.Perm (Fin k), permOp d σ with hS
  have hPS : ∀ π : Equiv.Perm (Fin k), (∑ τ : Equiv.Perm (Fin k), permOp d τ * permOp d π) = S := by
    intro π
    simp only [permOp_mul]
    exact Equiv.sum_comp (Equiv.mulRight π) fun σ => permOp d σ
  have hXS : (k.factorial : ℂ) • X = (∑ π, c π) • S := by
    have h1 : ∑ τ : Equiv.Perm (Fin k), permOp d τ * X = (k.factorial : ℂ) • X := by
      simp only [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    have h2 : ∑ τ : Equiv.Perm (Fin k), permOp d τ * X = (∑ π, c π) • S := by
      conv_lhs => rw [hc]
      simp only [Finset.mul_sum, Matrix.mul_smul]
      rw [Finset.sum_comm, Finset.sum_smul]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.smul_sum, hPS]
    rw [← h1, h2]
  have htrS : S.trace = ∏ l ∈ Finset.range k, ((d : ℂ) + l) := by
    rw [hS, Matrix.trace_sum]
    simp only [trace_permOp_eq_pow_numCycles]
    exact sum_pow_numCycles (d : ℂ) k
  have htrX : X.trace = 1 := by
    have hentryC : ∀ a b : Fin d, Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) a b :=
      fun a b => (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
    have hcont : ∀ i : Idx d k, Continuous fun U : UG d => ∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀ := fun i =>
      continuous_finsetProd _ fun m _ => hentryC (i m) d₀
    have hint : ∀ i : Idx d k, Integrable (fun U : UG d => (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀)
        * star (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀)) haarU := fun i => by
      have hc := (hcont i).mul (hcont i).star
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [Matrix.trace, Matrix.diag_apply, hentry]
    rw [← integral_finsetSum _ fun i _ => hint i]
    have h1 : ∀ U : UG d, ∑ i : Idx d k, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀)
        * star (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) d₀) = 1 := by
      intro U
      have hcol : ∑ a, (U : Matrix (Fin d) (Fin d) ℂ) a d₀ * star ((U : Matrix (Fin d) (Fin d) ℂ) a d₀) = 1 := by
        have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) d₀) d₀
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        rw [← h]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp only [star_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.sum_pow (fun a => (U : Matrix (Fin d) (Fin d) ℂ) a d₀
        * star ((U : Matrix (Fin d) (Fin d) ℂ) a d₀)) k, hcol, one_pow]
    simp only [h1, integral_const, probReal_univ, one_smul]
  have htr : (k.factorial : ℂ) = (∑ π, c π) * ∏ l ∈ Finset.range k, ((d : ℂ) + l) := by
    have h := congrArg Matrix.trace hXS
    rwa [Matrix.trace_smul, Matrix.trace_smul, htrX, htrS, smul_eq_mul, smul_eq_mul, mul_one] at h
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hprod : (∏ l ∈ Finset.range k, ((d : ℂ) + l)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at htr
    exact hfac htr
  have hfin := congrFun (congrFun hXS i) j
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hS, Matrix.sum_apply] at hfin
  rw [← hentry, eq_div_iff hprod]
  refine mul_left_cancel₀ hfac ?_
  rw [← mul_assoc, hfin, htr]
  ring

/-- **Average of `k` copies of a Haar random pure state** on `ℂ^ι`, `|ι| = D`: the entry `x, y` of
`𝔼 (|ψ⟩⟨ψ|)^{⊗k}`, `ψ = U e_z`, is `#{σ ∈ S_k | y = x ∘ σ} / (D (D+1) ⋯ (D+k−1))`. -/
theorem integral_col_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ} (hD : Fintype.card ι = D) (z : ι)
    (x y : Fin k → ι) :
    ∫ U : UGι ι, (∏ m, (U : Matrix ι ι ℂ) (x m) z) * star (∏ m, (U : Matrix ι ι ℂ) (y m) z) ∂haarι ι
      = (∑ σ : Equiv.Perm (Fin k), if y = x ∘ σ then (1 : ℂ) else 0) / ∏ l ∈ Finset.range k, ((D : ℂ) + l) := by
  let e : ι ≃ Fin D := Fintype.equivFinOfCardEq hD
  have h := integral_col_pow_fin (k := k) (e z) (e ∘ x) (e ∘ y)
  rw [haarU_eq_haarι, ← integral_reindexUG e] at h
  have hsum : (∑ σ : Equiv.Perm (Fin k), permOp D σ (e ∘ x) (e ∘ y))
      = ∑ σ : Equiv.Perm (Fin k), if y = x ∘ σ then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : e ∘ y = (e ∘ x) ∘ σ ↔ y = x ∘ σ := by
      simp only [funext_iff, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
    simp only [permOp_apply, hiff]
  rw [hsum] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [coe_reindexUG]

end Rqc.Weingarten

end
