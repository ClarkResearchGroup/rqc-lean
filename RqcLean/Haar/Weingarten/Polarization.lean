import RqcLean.Haar.Weingarten.Basic

/-!
# General Weingarten calculus: symmetric operators are spanned by tensor powers (polarization)

An operator on `(ℂ^d)^{⊗k}` that commutes with every permutation operator `permOp d σ` is a linear combination of
tensor powers `tpow k A`, for every `k` and `d`.

Proof: such a `Y` equals its symmetrization `(1/k!) Σ_σ P_σ Y P_σ⁻¹`; the matrix units of `Idx d k` are the
tensor products `⊗_m single (i m) (j m)`; the symmetrization of a tensor product `⊗_m A_m` is, by the polarization
identity `Σ_{S ⊆ [k]} (-1)^{k-|S|} tpow k (Σ_{m ∈ S} A_m) = Σ_{π ∈ S_k} ⊗_m A_{π m}` (inclusion–exclusion
over the maps `[k] → [k]`, only the bijective ones surviving), a combination of tensor powers.

## Main results

* `tensorProd`: the tensor product `⊗_m A_m` of `k` matrices; `permOp_mul_tensorProd_mul_permOp`
  (`P_σ (⊗_m A_m) P_σ⁻¹ = ⊗_m A_{σ⁻¹ m}`), `single_eq_tensorProd` (matrix units of `Idx d k`);
* `sum_superset_neg_one_pow`, `sum_subsets_containing_range`, `sum_surjective_eq_sum_perm`: the
  inclusion–exclusion steps (`Σ_{S ⊇ R} (-1)^{k-|S|} = [R = univ]`, surjective self-maps of `Fin k` are
  permutations);
* `sum_perm_tensorProd_eq_polarization` (**polarization identity**);
* `sum_perm_conj_tensorProd_mem_span`, `sum_perm_conj_mem_span`: the symmetrization `Σ_σ P_σ Y P_σ⁻¹` of any
  operator lies in `Submodule.span ℂ (Set.range (tpow k))`;
* `mem_span_tpow_of_commute_permOp`: an operator commuting with all `permOp d σ` lies in
  `Submodule.span ℂ (Set.range (tpow k))`.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- the tensor product `⊗_m A_m` of `k` matrices: `(tensorProd A) i j = ∏ m, A m (i m) (j m)` -/
def tensorProd (A : Fin k → Matrix (Fin d) (Fin d) ℂ) : Matrix (Idx d k) (Idx d k) ℂ :=
  Matrix.of fun i j => ∏ m, A m (i m) (j m)

/-- entrywise formula of `tensorProd` -/
theorem tensorProd_apply (A : Fin k → Matrix (Fin d) (Fin d) ℂ) (i j : Idx d k) :
    tensorProd A i j = ∏ m, A m (i m) (j m) := rfl

/-! ## Inclusion–exclusion -/

/-- Inclusion–exclusion: `Σ_{S ⊇ R} (-1)^{k-|S|} = [R = univ]`. -/
theorem sum_superset_neg_one_pow (R : Finset (Fin k)) :
    ∑ S : Finset (Fin k), (if R ⊆ S then ((-1 : ℂ) ^ (k - S.card)) else 0)
      = if R = Finset.univ then 1 else 0 := by
  classical
  have h1 : ∑ S : Finset (Fin k), (if R ⊆ S then ((-1 : ℂ) ^ (k - S.card)) else 0)
      = ∑ T ∈ (Finset.univ \ R).powerset, ((-1 : ℂ) ^ T.card) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun S _ => Sᶜ) (fun T _ => Tᶜ) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_powerset, Finset.subset_sdiff]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [disjoint_compl_left_iff]
      exact hS.2
    · intro T hT
      rw [Finset.mem_powerset, Finset.subset_sdiff] at hT
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [le_compl_iff_disjoint_right]
      exact hT.2.symm
    · intro S _
      exact compl_compl S
    · intro T _
      exact compl_compl T
    · intro S _
      rw [Finset.card_compl, Fintype.card_fin]
  have h2 := Finset.sum_powerset_neg_one_pow_card (x := Finset.univ \ R)
  have h3 : ∑ T ∈ (Finset.univ \ R).powerset, ((-1 : ℂ) ^ T.card)
      = ((∑ T ∈ (Finset.univ \ R).powerset, ((-1 : ℤ) ^ T.card) : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h1, h3, h2]
  by_cases hR : R = Finset.univ
  · simp [hR]
  · have : Finset.univ \ R ≠ ∅ := by
      intro h
      apply hR
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x)
    simp [this, hR]

/-- The coefficient of a map `f : [k] → [k]` in the inclusion–exclusion sum: `Σ_{S ⊇ range f} (-1)^{k-|S|}`
is `1` when `f` is surjective and `0` otherwise. -/
theorem sum_subsets_containing_range (f : Fin k → Fin k) :
    ∑ S : Finset (Fin k), (if (∀ l, f l ∈ S) then ((-1 : ℂ) ^ (k - S.card)) else 0)
      = if Function.Surjective f then 1 else 0 := by
  classical
  have h : ∀ S : Finset (Fin k), (∀ l, f l ∈ S) ↔ Finset.univ.image f ⊆ S := by
    intro S
    simp [Finset.subset_iff]
  simp_rw [h]
  rw [sum_superset_neg_one_pow]
  have h' : Finset.univ.image f = Finset.univ ↔ Function.Surjective f := by
    rw [Finset.eq_univ_iff_forall, Function.Surjective]
    simp
  simp only [h']

/-- the sum over surjective self-maps of `[k]` is the sum over permutations -/
theorem sum_surjective_eq_sum_perm {M : Type*} [AddCommMonoid M] (g : (Fin k → Fin k) → M) :
    ∑ f : Fin k → Fin k, (if Function.Surjective f then g f else 0)
      = ∑ π : Equiv.Perm (Fin k), g π := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun π _ => (π : Fin k → Fin k)) ?_ ?_ ?_ ?_
  · intro π _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, π.surjective⟩
  · intro π _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hb : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf.2, hf.2⟩
    exact ⟨Equiv.ofBijective f hb, Finset.mem_univ _, rfl⟩
  · intro π _
    rfl

/-- **Polarization identity.** For `k` matrices `A_0, …, A_{k-1}`,
`Σ_{π ∈ S_k} ⊗_m A_{π m} = Σ_{S ⊆ [k]} (-1)^{k-|S|} (Σ_{m ∈ S} A_m)^{⊗k}`. -/
theorem sum_perm_tensorProd_eq_polarization (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    ∑ π : Equiv.Perm (Fin k), tensorProd (fun m => A (π m))
      = ∑ S : Finset (Fin k), ((-1 : ℂ) ^ (k - S.card)) • tpow k (∑ m ∈ S, A m) := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, tensorProd_apply, tpow_apply]
  have hR : ∀ S : Finset (Fin k), ∏ l, ∑ m ∈ S, A m (i l) (j l)
      = ∑ f : Fin k → Fin k, if (∀ l, f l ∈ S) then ∏ l, A (f l) (i l) (j l) else 0 := by
    intro S
    rw [Finset.prod_univ_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun f _ => rfl
    ext f
    simp [Fintype.mem_piFinset]
  simp_rw [hR, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin k → Fin k,
      ∑ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card) * (if (∀ l, f l ∈ S) then ∏ l, A (f l) (i l) (j l) else 0)
      = if Function.Surjective f then ∏ l, A (f l) (i l) (j l) else 0 := by
    intro f
    have : ∀ S : Finset (Fin k), (-1 : ℂ) ^ (k - S.card)
          * (if (∀ l, f l ∈ S) then ∏ l, A (f l) (i l) (j l) else 0)
        = (if (∀ l, f l ∈ S) then ((-1 : ℂ) ^ (k - S.card)) else 0) * ∏ l, A (f l) (i l) (j l) := by
      intro S
      split_ifs <;> simp
    simp_rw [this]
    rw [← Finset.sum_mul, sum_subsets_containing_range]
    split_ifs <;> simp
  simp_rw [h2]
  rw [sum_surjective_eq_sum_perm (fun f => ∏ l, A (f l) (i l) (j l))]

/-! ## Conjugating a tensor product by a permutation operator -/

/-- `(permOp σ * B) i j = B (i ∘ σ) j` -/
theorem permOp_mul_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (B : Matrix (Idx d k) (Idx d k) ℂ)
    (i j : Idx d k) : (permOp d σ * B) i j = B (i ∘ σ) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i ∘ σ)]
  · simp [permOp_apply]
  · intro l _ hl
    simp [permOp_apply, hl]
  · simp

/-- `(B * permOp σ) i j = B i (j ∘ σ⁻¹)` -/
theorem mul_permOp_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (B : Matrix (Idx d k) (Idx d k) ℂ)
    (i j : Idx d k) : (B * permOp d σ) i j = B i (j ∘ ⇑σ⁻¹) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j ∘ ⇑σ⁻¹)]
  · have e : permOp d σ (j ∘ ⇑σ⁻¹) j = 1 := by simp [permOp_apply, funext_iff]
    rw [e, mul_one]
  · intro l _ hl
    have : ¬ (j = l ∘ σ) := by
      rintro rfl
      apply hl
      funext m
      simp
    simp [permOp_apply, this]
  · simp

/-- Conjugating `⊗_m A_m` by the permutation operator of `σ` permutes the tensor factors:
`P_σ (⊗_m A_m) P_σ⁻¹ = ⊗_m A_{σ⁻¹ m}`. -/
theorem permOp_mul_tensorProd_mul_permOp {k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    permOp d σ * tensorProd A * permOp d σ⁻¹ = tensorProd (fun m => A (σ⁻¹ m)) := by
  ext i j
  rw [mul_permOp_apply, permOp_mul_apply]
  simp only [tensorProd_apply, Function.comp_apply, inv_inv]
  have := Equiv.prod_comp σ (fun m => A (σ⁻¹ m) (i m) (j m))
  simpa using this

/-- the matrix unit of `Idx d k` is the tensor product of the matrix units of the factors -/
theorem single_eq_tensorProd {k : ℕ} (i j : Idx d k) :
    Matrix.single i j (1 : ℂ) = tensorProd (fun m => Matrix.single (i m) (j m) (1 : ℂ)) := by
  classical
  ext a b
  simp only [tensorProd_apply, Matrix.single_apply]
  rw [Finset.prod_boole]
  simp [funext_iff, forall_and]

/-- the symmetrization of a tensor product lies in the span of the tensor powers -/
theorem sum_perm_conj_tensorProd_mem_span {k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    ∑ σ : Equiv.Perm (Fin k), permOp d σ * tensorProd A * permOp d σ⁻¹
      ∈ Submodule.span ℂ (Set.range (tpow (d := d) k)) := by
  simp_rw [permOp_mul_tensorProd_mul_permOp]
  have h := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun σ => tensorProd (fun m => A (σ m)))
  simp only [Equiv.inv_apply] at h
  rw [h, sum_perm_tensorProd_eq_polarization]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- the symmetrization `Σ_σ P_σ Y P_σ⁻¹` of any operator lies in the span of the tensor powers -/
theorem sum_perm_conj_mem_span {k : ℕ} (Y : Matrix (Idx d k) (Idx d k) ℂ) :
    ∑ σ : Equiv.Perm (Fin k), permOp d σ * Y * permOp d σ⁻¹
      ∈ Submodule.span ℂ (Set.range (tpow (d := d) k)) := by
  have hY : Y = ∑ i, ∑ j, Y i j • tensorProd (fun m => Matrix.single (i m) (j m) (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← single_eq_tensorProd, Matrix.smul_single, smul_eq_mul, mul_one]
  have key : ∀ c : Idx d k → Idx d k → ℂ,
      ∑ σ : Equiv.Perm (Fin k), permOp d σ
          * (∑ i, ∑ j, c i j • tensorProd (fun m => Matrix.single (i m) (j m) (1 : ℂ))) * permOp d σ⁻¹
        ∈ Submodule.span ℂ (Set.range (tpow (d := d) k)) := by
    intro c
    have h : ∑ σ : Equiv.Perm (Fin k), permOp d σ
          * (∑ i, ∑ j, c i j • tensorProd (fun m => Matrix.single (i m) (j m) (1 : ℂ))) * permOp d σ⁻¹
        = ∑ i, ∑ j, c i j • ∑ σ : Equiv.Perm (Fin k), permOp d σ
            * tensorProd (fun m => Matrix.single (i m) (j m) (1 : ℂ)) * permOp d σ⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (sum_perm_conj_tensorProd_mem_span _)
  have := key (fun i j => Y i j)
  rwa [← hY] at this

/-- an operator commuting with every permutation operator is a linear combination of tensor powers -/
theorem mem_span_tpow_of_commute_permOp {Y : Matrix (Idx d k) (Idx d k) ℂ}
    (hY : ∀ σ : Equiv.Perm (Fin k), permOp d σ * Y = Y * permOp d σ) :
    Y ∈ Submodule.span ℂ (Set.range (tpow (d := d) k)) := by
  have h1 : ∑ σ : Equiv.Perm (Fin k), permOp d σ * Y * permOp d σ⁻¹ = (k.factorial : ℂ) • Y := by
    have h : ∀ σ : Equiv.Perm (Fin k), permOp d σ * Y * permOp d σ⁻¹ = Y := by
      intro σ
      rw [hY σ, Matrix.mul_assoc, permOp_mul, mul_inv_cancel, permOp_one, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : Y = (k.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), permOp d σ * Y * permOp d σ⁻¹ := by
    rw [h1, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (sum_perm_conj_mem_span Y)

end Rqc.Weingarten
