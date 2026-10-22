import RqcLean.Haar.Weingarten.FirstFundamental

/-!
# General Weingarten calculus: the Weingarten formula and the moments of a Haar unitary

For `k ≤ d` the degree-`k` twirl is the Hilbert–Schmidt projection onto the span of the permutation
operators, written with the Weingarten matrix `Wg d k = (gram d k)⁻¹`:
`twirlK k X = Σ_τ (Σ_σ Wg d k τ σ * tr (P_σ† X)) • P_τ`.  Taking `X` a matrix unit gives the
Weingarten formula for the moments
`∫ ∏_m U (i m) (j m) * conj (U (i' m) (j' m)) dU = Σ_{σ, τ} [i' = i ∘ τ] [j' = j ∘ σ] Wg d k τ σ`.
Since `Wg d k` is symmetric (`Wg_symm`), it is immaterial which of the two permutations is paired with the
rows `i, i'` and which with the columns `j, j'`: `Wg d k τ σ = Wg d k σ τ`.

## Main results

* `twirlK_eq_sum_Wg` (**Weingarten formula**, `k ≤ d`);
* `trace_star_permOp_mul_single`: `tr (P_σ† |j⟩⟨j'|) = [j' = j ∘ σ]`;
* `twirlK_single_apply`: the entries of the twirl of a matrix unit are the moments;
* `integral_prod_mul_prod_star` (**moment formula**, `k ≤ d`);
* `integral_mul_star_k1`: the case `k = 1`, `∫ U i j * conj (U i' j') = [i = i'] [j = j'] / d`
  (no hypothesis on `d`: the statement is vacuous for `d = 0`);
* `integral_prod_mul_prod_star_k2`: the case `k = 2` with `Wg d 2` written out
  (`d² - 1` in the denominator).
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- **Weingarten formula.**  For `k ≤ d` the degree-`k` twirl of `X` is
`Σ_τ (Σ_σ Wg d k τ σ * tr (P_σ† X)) • P_τ`. -/
theorem twirlK_eq_sum_Wg (h : k ≤ d) (X : Matrix (Idx d k) (Idx d k) ℂ) :
    twirlK k X = ∑ τ, (∑ σ, Wg d k τ σ * trace (star (permOp d σ) * X)) • permOp d τ := by
  obtain ⟨c, hc⟩ := exists_eq_sum_permOp_of_le h (twirlK_inCommutant (d := d) k X)
  set b : Equiv.Perm (Fin k) → ℂ := fun σ => trace (star (permOp d σ) * X) with hb
  have h1 : gram d k *ᵥ c = b := by
    funext σ
    have h2 := trace_star_permOp_mul_twirlK (d := d) σ X
    rw [hc] at h2
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      ← gram_apply, smul_eq_mul] at h2
    rw [Matrix.mulVec, dotProduct]
    simpa only [hb, mul_comm] using h2
  have h3 : c = Wg d k *ᵥ b := by
    rw [← h1, Matrix.mulVec_mulVec, Wg_mul_gram_of_le h, Matrix.one_mulVec]
  rw [hc]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [h3]
  rfl

/-- the Hilbert–Schmidt pairing of `P_σ` with a matrix unit: `tr (P_σ† |j⟩⟨j'|) = [j' = j ∘ σ]` -/
theorem trace_star_permOp_mul_single (σ : Equiv.Perm (Fin k)) (j j' : Idx d k) :
    trace (star (permOp d σ) * Matrix.single j j' (1 : ℂ)) = if j' = j ∘ ⇑σ then 1 else 0 := by
  rw [Matrix.trace_mul_single]
  simp [Matrix.star_apply, permOp_apply]

/-- the entries of the twirl of a matrix unit are the moments `∫ ∏ U (i m) (j m) * conj (U (i' m) (j' m))` -/
theorem twirlK_single_apply (i i' j j' : Idx d k) :
    twirlK k (Matrix.single j j' (1 : ℂ)) i i'
      = ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
          * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU := by
  rw [twirlK_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Matrix.mul_apply, Matrix.single_apply, tpow_apply, Matrix.star_apply, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, zero_mul,
    star_prod]

/-- **Moment formula.**  For `k ≤ d`, the Haar integral of `∏_m U (i m) (j m) * conj (U (i' m) (j' m))`
is `Σ_{σ, τ} [i' = i ∘ τ] [j' = j ∘ σ] Wg d k τ σ`.  (`τ` acts on the row indices, `σ` on the column
indices; by `Wg_symm` the order of the two arguments of `Wg` is immaterial.) -/
theorem integral_prod_mul_prod_star (h : k ≤ d) (i j i' j' : Idx d k) :
    ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
        * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU
      = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          (if i' = i ∘ ⇑τ then 1 else 0) * (if j' = j ∘ ⇑σ then 1 else 0) * Wg d k τ σ := by
  rw [← twirlK_single_apply, twirlK_eq_sum_Wg h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, trace_star_permOp_mul_single, permOp_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- the case `k = 1` of the moment formula -/
theorem integral_mul_star_k1 (i j i' j' : Fin d) :
    ∫ U : UG d, (U : Matrix (Fin d) (Fin d) ℂ) i j * star ((U : Matrix (Fin d) (Fin d) ℂ) i' j') ∂haarU
      = (if i' = i then 1 else 0) * (if j' = j then 1 else 0) * (d : ℂ)⁻¹ := by
  have h := integral_prod_mul_prod_star (d := d) (k := 1) (Fin.pos i) (fun _ => i) (fun _ => j)
    (fun _ => i') (fun _ => j')
  simp only [Fin.prod_univ_one] at h
  rw [h]
  have e : ∀ (a b : Fin d) (σ : Equiv.Perm (Fin 1)),
      ((fun _ : Fin 1 => a) = (fun _ => b) ∘ ⇑σ) ↔ a = b := fun a b σ => by
    simp [funext_iff]
  simp only [Fintype.sum_unique, Wg_k1_apply, e]

/-- the case `k = 2` of the moment formula (`d ≥ 2`), with `Wg d 2` written out -/
theorem integral_prod_mul_prod_star_k2 (hd : 2 ≤ d) (i j i' j' : Idx d 2) :
    ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
        * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU
      = ((if i' = i then 1 else 0) * (if j' = j then 1 else 0)
          + (if i' = i ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2)) then 1 else 0) * (if j' = j ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2)) then 1 else 0))
          / ((d : ℂ) ^ 2 - 1)
        - ((if i' = i then 1 else 0) * (if j' = j ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2)) then 1 else 0)
          + (if i' = i ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 2)) then 1 else 0) * (if j' = j then 1 else 0))
          / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin_two σ
  rw [integral_prod_mul_prod_star hd, hsum, Finset.sum_pair swap_zero_one_ne_one.symm,
    Finset.sum_pair swap_zero_one_ne_one.symm, Finset.sum_pair swap_zero_one_ne_one.symm]
  rw [Equiv.Perm.coe_one, Function.comp_id, Function.comp_id]
  simp only [Wg_k2_apply hd, swap_zero_one_ne_one, swap_zero_one_ne_one.symm, ite_true, ite_false]
  ring

end Rqc.Weingarten
