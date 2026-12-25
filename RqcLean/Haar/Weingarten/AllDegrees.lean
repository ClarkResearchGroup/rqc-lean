import RqcLean.Matrix.HilbertSchmidt.Bicommutant
import RqcLean.Haar.Weingarten.Newton
import RqcLean.Haar.Weingarten.Polarization

/-!
# General Weingarten calculus: the first fundamental theorem and the Weingarten formula for all `k` and `d`

The commutant of `{U^{⊗k} : U ∈ U(d)}` is spanned by the permutation operators for **every** `k` and `d`
(Schur–Weyl duality); for `k > d` the permutation operators are linearly dependent and the Gram matrix is
singular, so the Weingarten formula takes the form "`twirlK k X = Σ_τ c τ • permOp d τ` for every solution `c` of
`gram d k *ᵥ c = (tr (P_σ† X))_σ`", and such solutions exist.

Proof of the first fundamental theorem: `Z` in the commutant commutes with every `tpow k A`
(`InCommutant.tpow_comm`), hence (`mem_span_tpow_of_commute_permOp`) with every operator commuting with all
permutation operators, i.e. `Z` lies in the bicommutant of the span of the permutation operators, which is a unital
`ᴴ`-closed subalgebra, hence equals its bicommutant (`Rqc.mem_of_mem_bicommutant`).

The Weingarten formula follows by pairing with the permutation operators: the twirl lies in the commutant, so it is
a combination `Σ_τ c₀ τ • P_τ`, and the Hilbert–Schmidt pairing with `P_σ` turns this into `gram d k *ᵥ c₀`;
two combinations with the same image under `gram d k` coincide, because the difference `D` has
`tr (D† D) = 0`.

## Main results

* `exists_eq_sum_permOp`, `mem_span_permOp`, `inCommutant_iff_mem_span` (**first fundamental theorem**, all `k`, `d`);
* `twirlK_eq_sum_of_gram_mulVec_eq` (**Weingarten formula**, all `k`, `d`): `twirlK k X = Σ_τ c τ • permOp d τ`
  for every `c` with `gram d k *ᵥ c = fun σ => tr ((permOp d σ)ᴴ * X)`; `exists_gram_mulVec_eq`: such `c`
  exists;
* `integral_prod_mul_prod_star_of_gram_mulVec_eq` (**moment formula**, all `k`, `d`): the moment
  `∫ ∏_m U (i m) (j m) * conj (U (i' m) (j' m)) dU` is `Σ_τ [i' = i ∘ τ] c τ` for every `c` with
  `gram d k *ᵥ c = fun σ => [j' = j ∘ σ]`; `exists_gram_mulVec_eq_indicator`: such `c` exists.

Auxiliary results: `mul_mem_span_permOp`, `conjTranspose_mem_span_permOp` (the span of the permutation operators is a
unital `ᴴ`-closed subalgebra), `gram_mulVec_apply` (the Hilbert–Schmidt pairing of `P_σ` with `Σ c τ • P_τ` is
`(gram *ᵥ c) σ`), `sum_smul_permOp_eq_of_gram_mulVec_eq` (the combination `Σ c τ • P_τ` depends on `c` only
through `gram d k *ᵥ c`).
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- the span of the permutation operators is closed under products -/
theorem mul_mem_span_permOp {a b : Matrix (Idx d k) (Idx d k) ℂ}
    (ha : a ∈ Submodule.span ℂ (Set.range (permOp d (k := k))))
    (hb : b ∈ Submodule.span ℂ (Set.range (permOp d (k := k)))) :
    a * b ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨τ, rfl⟩ := hy
      rw [permOp_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- the span of the permutation operators is closed under `ᴴ` -/
theorem conjTranspose_mem_span_permOp {a : Matrix (Idx d k) (Idx d k) ℂ}
    (ha : a ∈ Submodule.span ℂ (Set.range (permOp d (k := k)))) :
    aᴴ ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    rw [conjTranspose_permOp]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

/-- the Hilbert–Schmidt pairing of `P_σ` with `Σ_τ c τ • P_τ` is `(gram d k *ᵥ c) σ` -/
theorem gram_mulVec_apply (c : Equiv.Perm (Fin k) → ℂ) (σ : Equiv.Perm (Fin k)) :
    (gram d k *ᵥ c) σ = trace ((permOp d σ)ᴴ * ∑ τ, c τ • permOp d τ) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, ← gram_apply,
    smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun τ _ => mul_comm _ _

open scoped ComplexOrder in
/-- the combination `Σ_τ c τ • P_τ` of permutation operators depends on `c` only through `gram d k *ᵥ c`:
the difference `D` of two combinations with the same Gram image satisfies `tr (D† D) = 0`, so `D = 0` -/
theorem sum_smul_permOp_eq_of_gram_mulVec_eq {c c' : Equiv.Perm (Fin k) → ℂ}
    (h : gram d k *ᵥ c = gram d k *ᵥ c') :
    ∑ τ, c τ • permOp d τ = ∑ τ, c' τ • permOp d τ := by
  set D : Matrix (Idx d k) (Idx d k) ℂ := ∑ τ, (c - c') τ • permOp d τ with hD
  have h0 : ∀ σ, trace ((permOp d σ)ᴴ * D) = 0 := fun σ => by
    rw [hD, ← gram_mulVec_apply, Matrix.mulVec_sub, h, sub_self]
    rfl
  have h1 : (Dᴴ * D).trace = 0 := by
    have hDH : Dᴴ = ∑ σ, star ((c - c') σ) • (permOp d σ)ᴴ := by
      rw [hD, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun σ _ => Matrix.conjTranspose_smul _ _
    rw [hDH, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, h0 σ, smul_zero]
  have hD0 : D = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  have : ∑ τ, c τ • permOp d τ - ∑ τ, c' τ • permOp d τ = 0 := by
    rw [← hD0, hD, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by rw [Pi.sub_apply, sub_smul]
  exact sub_eq_zero.mp this

/-- every matrix in the commutant of `{U^{⊗k}}` lies in the span of the permutation operators (every `k`, `d`) -/
theorem mem_span_permOp {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    Z ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  refine mem_of_mem_bicommutant (Submodule.span ℂ (Set.range (permOp d (k := k)))) ?_
    (fun a ha b hb => mul_mem_span_permOp ha hb) (fun a ha => conjTranspose_mem_span_permOp ha) ?_
  · rw [← permOp_one k (d := d)]
    exact Submodule.subset_span ⟨1, rfl⟩
  · intro Y hY
    have hYperm : ∀ σ : Equiv.Perm (Fin k), permOp d σ * Y = Y * permOp d σ := fun σ =>
      hY (permOp d σ) (Submodule.subset_span ⟨σ, rfl⟩)
    have key : ∀ y ∈ Submodule.span ℂ (Set.range (tpow (d := d) k)), y * Z = Z * y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨A, rfl⟩ := hx
        exact hZ.tpow_comm A
      | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
      | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
      | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
    exact key Y (mem_span_tpow_of_commute_permOp hYperm)

/-- **First fundamental theorem** (every `k`, `d`): the commutant is spanned by the permutation operators. -/
theorem exists_eq_sum_permOp {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, Z = ∑ π, c π • permOp d π := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (mem_span_permOp hZ)
  exact ⟨c, hc.symm⟩

/-- the commutant of `U^{⊗k}` is the span of the permutation operators (every `k`, `d`) -/
theorem inCommutant_iff_mem_span {Z : Matrix (Idx d k) (Idx d k) ℂ} :
    InCommutant d k Z ↔ Z ∈ Submodule.span ℂ (Set.range (permOp d (k := k))) := by
  refine ⟨mem_span_permOp, fun hZ => ?_⟩
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π, rfl⟩ := hx
    exact permOp_inCommutant π
  | zero => exact fun U => by rw [Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

/-- the system `gram d k *ᵥ c = (tr (P_σ† X))_σ` has a solution (every `k`, `d`) -/
theorem exists_gram_mulVec_eq (X : Matrix (Idx d k) (Idx d k) ℂ) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, gram d k *ᵥ c = fun σ => trace ((permOp d σ)ᴴ * X) := by
  obtain ⟨c, hc⟩ := exists_eq_sum_permOp (twirlK_inCommutant (d := d) k X)
  refine ⟨c, funext fun σ => ?_⟩
  rw [gram_mulVec_apply, ← hc]
  exact trace_conjTranspose_permOp_mul_twirlK σ X

/-- the system `gram d k *ᵥ c = fun σ => [j' = j ∘ σ]` of the moment formula has a solution (every `k`, `d`) -/
theorem exists_gram_mulVec_eq_indicator (j j' : Idx d k) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      gram d k *ᵥ c = fun σ : Equiv.Perm (Fin k) => if j' = j ∘ ⇑σ then 1 else 0 := by
  obtain ⟨c, hc⟩ := exists_gram_mulVec_eq (Matrix.single j j' (1 : ℂ))
  refine ⟨c, ?_⟩
  rw [hc]
  funext σ
  rw [trace_conjTranspose_permOp_mul_single]

/-- **Weingarten formula** (every `k`, `d`): any solution `c` of the Gram system gives the twirl -/
theorem twirlK_eq_sum_of_gram_mulVec_eq (X : Matrix (Idx d k) (Idx d k) ℂ) {c : Equiv.Perm (Fin k) → ℂ}
    (hc : gram d k *ᵥ c = fun σ => trace ((permOp d σ)ᴴ * X)) :
    twirlK k X = ∑ τ, c τ • permOp d τ := by
  obtain ⟨c₀, hc₀⟩ := exists_eq_sum_permOp (twirlK_inCommutant (d := d) k X)
  have h : gram d k *ᵥ c₀ = gram d k *ᵥ c := by
    rw [hc]
    funext σ
    rw [gram_mulVec_apply, ← hc₀]
    exact trace_conjTranspose_permOp_mul_twirlK σ X
  rw [hc₀]
  exact sum_smul_permOp_eq_of_gram_mulVec_eq h

/-- **Moment formula** (every `k`, `d`): for any `c` with `gram d k *ᵥ c = (fun σ => [j' = j ∘ σ])`,
`∫ ∏_m U (i m) (j m) * conj (U (i' m) (j' m)) dU = Σ_τ [i' = i ∘ τ] c τ` -/
theorem integral_prod_mul_prod_star_of_gram_mulVec_eq (i j i' j' : Idx d k) {c : Equiv.Perm (Fin k) → ℂ}
    (hc : gram d k *ᵥ c = fun σ : Equiv.Perm (Fin k) => if j' = j ∘ ⇑σ then 1 else 0) :
    ∫ U : UG d, (∏ m, (U : Matrix (Fin d) (Fin d) ℂ) (i m) (j m))
        * ∏ m, star ((U : Matrix (Fin d) (Fin d) ℂ) (i' m) (j' m)) ∂haarU
      = ∑ τ : Equiv.Perm (Fin k), (if i' = i ∘ ⇑τ then 1 else 0) * c τ := by
  have hc' : gram d k *ᵥ c
      = fun σ => trace ((permOp d σ)ᴴ * Matrix.single j j' (1 : ℂ)) := by
    rw [hc]
    funext σ
    rw [trace_conjTranspose_permOp_mul_single]
  rw [← twirlK_single_apply, twirlK_eq_sum_of_gram_mulVec_eq _ hc']
  simp only [Matrix.sum_apply, Matrix.smul_apply, permOp_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun τ _ => mul_comm _ _

end Rqc.Weingarten
