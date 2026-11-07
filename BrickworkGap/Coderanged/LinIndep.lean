import BrickworkGap.Coderanged.Statement

/-!
# Linear independence of the permutation states

For `t ≤ q` the permutation states `|σ⟩` of one site (and the product states `|σ₁, …, σ_N⟩` on `N` sites,
each site satisfying `t ≤ qᵢ`) are linearly independent; for `q < t` they are not (the signed sum over
`S_t` vanishes), so the Gram matrix `gram1 q t` is invertible exactly when `t ≤ q`.

These are the facts the paper uses without proof ("when `t ≤ q` the basis states are linearly
independent", L612, L628), and they feed Lemma 28, Corollary 29 and `WeingartenInv`.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

/-! ### Helper lemmas -/

lemma permState_apply (q t : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    permState q t σ x =
      if x.2 = x.1 ∘ σ.symm then (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) else 0 := rfl

lemma permStateN_apply {N : ℕ} (q : Fin N → ℕ) (t : ℕ) (σ : Fin N → Perm (Fin t))
    (x : Cfg q t) : permStateN q t σ x = ∏ i, permState (q i) t (σ i) (x i) := rfl

/-- The normalization constant `(√q)⁻¹ ^ t` of the permutation states is nonzero when `t ≤ q`. -/
lemma permNorm_ne_zero {q t : ℕ} (h : t ≤ q) : (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) ≠ 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hq : 0 < q := lt_of_lt_of_le ht h
    have : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
    exact_mod_cast (pow_pos (inv_pos.2 this) t).ne'

/-- A family of vectors is linearly independent if some evaluation points `x i` separate them
(`v j (x i)` vanishes for `j ≠ i` and is nonzero for `j = i`). -/
lemma linearIndependent_of_eval {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → EuclideanSpace ℂ X} (x : ι → X) (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (h : ∀ i j, v j (x i) = if j = i then a i else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrArg (fun w : EuclideanSpace ℂ X => w (x i)) hg
  simp only [PiLp.zero_apply] at h1
  have h2 : (∑ j, g j • v j) (x i) = ∑ j, g j * v j (x i) := by
    simp
  rw [h2] at h1
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact (mul_eq_zero.1 h1).resolve_right (ha i)

/-! ### `t ≤ q`: linear independence -/

/-- **Linear independence of the single-site permutation states** (L612, L628): for `t ≤ q` the
states `|σ⟩`, `σ ∈ S_t`, are linearly independent. -/
theorem permState_linearIndependent {q t : ℕ} (h : t ≤ q) :
    LinearIndependent ℂ (permState q t) := by
  classical
  let i₀ : Fin t → Fin q := Fin.castLE h
  have hi₀ : Function.Injective i₀ := Fin.castLE_injective h
  refine linearIndependent_of_eval (fun σ => (i₀, i₀ ∘ σ.symm)) (fun _ => _)
    (fun _ => permNorm_ne_zero h) ?_
  intro σ τ
  rw [permState_apply]
  have : (i₀ ∘ σ.symm = i₀ ∘ τ.symm) ↔ τ = σ := by
    rw [(hi₀.comp_left).eq_iff]
    constructor
    · intro h'
      exact (Equiv.symm_bijective.injective (Equiv.ext (congrFun h'))).symm
    · rintro rfl; rfl
  simp only [this]

/-- **Linear independence of the product permutation states**: if `t ≤ qᵢ` at every site, the states
`|σ₁, …, σ_N⟩` are linearly independent. -/
theorem permStateN_linearIndependent {N : ℕ} (q : Fin N → ℕ) (t : ℕ) (h : ∀ i, t ≤ q i) :
    LinearIndependent ℂ (permStateN q t) := by
  classical
  let i₀ : (i : Fin N) → Fin t → Fin (q i) := fun i => Fin.castLE (h i)
  have hi₀ : ∀ i, Function.Injective (i₀ i) := fun i => Fin.castLE_injective (h i)
  refine linearIndependent_of_eval (fun σ i => (i₀ i, i₀ i ∘ (σ i).symm))
    (fun _ => ∏ i, (((Real.sqrt (q i))⁻¹ ^ t : ℝ) : ℂ))
    (fun _ => Finset.prod_ne_zero_iff.2 fun i _ => permNorm_ne_zero (h i)) ?_
  intro σ τ
  rw [permStateN_apply]
  by_cases hτσ : τ = σ
  · subst hτσ
    simp only [permState_apply, ↓reduceIte]
  · simp only [hτσ, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
      by_contra hcon
      push Not at hcon
      exact hτσ (funext hcon)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [permState_apply, ite_eq_right_iff]
    intro h'
    exfalso
    apply hi
    have := (hi₀ i).comp_left h'
    exact (Equiv.symm_bijective.injective (Equiv.ext (congrFun this))).symm

/-- `PermStatesLinearIndependent` (the audit-surface statement) holds. -/
theorem permStatesLinearIndependent : PermStatesLinearIndependent :=
  fun _ t q h => permStateN_linearIndependent q t h

/-! ### `q < t`: the signed sum vanishes -/

/-- Right multiplication by a transposition `(a b)` with `i a = i b` does not change the entry of
`|σ⟩` at `(i, j)`. -/
lemma permState_mul_swap {q t : ℕ} {i : Fin t → Fin q} {a b : Fin t} (hab : i a = i b)
    (σ : Perm (Fin t)) (j : Fin t → Fin q) :
    permState q t (σ * swap a b) (i, j) = permState q t σ (i, j) := by
  have key : ∀ m, i (swap a b m) = i m := by
    intro m
    by_cases ha : m = a
    · subst ha; simp [hab]
    · by_cases hb : m = b
      · subst hb; simp [hab]
      · rw [swap_apply_of_ne_of_ne ha hb]
  have : i ∘ (σ * swap a b).symm = i ∘ σ.symm := by
    funext k
    simp only [Function.comp_apply, Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    rw [key]
  rw [permState_apply, permState_apply]
  simp only [this]

/-- **The signed sum of permutation states vanishes when `q < t`**: every `i : Fin t → Fin q` repeats
a value, so right multiplication by the corresponding transposition is a sign-reversing bijection
of `S_t` preserving the entry at `(i, j)`. -/
theorem sum_sign_smul_permState {q t : ℕ} (h : q < t) :
    ∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : ℂ) • permState q t σ = 0 := by
  classical
  ext ⟨i, j⟩
  obtain ⟨a, b, hne, hab⟩ : ∃ a b : Fin t, a ≠ b ∧ i a = i b :=
    Fintype.exists_ne_map_eq_of_card_lt i (by simpa using h)
  have h2 : (∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : ℂ) • permState q t σ) (i, j) =
      ∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : ℂ) * permState q t σ (i, j) := by
    simp
  rw [h2, PiLp.zero_apply]
  set S := ∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : ℂ) * permState q t σ (i, j) with hS
  have hneg : S = -S := by
    calc S = ∑ σ : Perm (Fin t), ((Perm.sign (σ * swap a b) : ℤ) : ℂ) *
            permState q t (σ * swap a b) (i, j) :=
          (Equiv.sum_comp (Equiv.mulRight (swap a b))
            (fun σ => ((Perm.sign σ : ℤ) : ℂ) * permState q t σ (i, j))).symm
      _ = ∑ σ : Perm (Fin t), -(((Perm.sign σ : ℤ) : ℂ) * permState q t σ (i, j)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [permState_mul_swap hab, Perm.sign_mul, Perm.sign_swap hne]
          push_cast
          ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  linear_combination hneg / 2

/-- For `q < t` the permutation states are linearly dependent (the signed sum over `S_t` vanishes). -/
theorem not_linearIndependent_permState {q t : ℕ} (h : q < t) :
    ¬ LinearIndependent ℂ (permState q t) := by
  intro hli
  have := Fintype.linearIndependent_iff.1 hli (fun σ => ((Perm.sign σ : ℤ) : ℂ))
    (sum_sign_smul_permState h) 1
  simp at this

/-! ### The Gram matrix -/

/-- `gram1 q t` is invertible iff the permutation states are linearly independent. -/
lemma isUnit_gram1_iff {q t : ℕ} :
    IsUnit (gram1 q t) ↔ LinearIndependent ℂ (permState q t) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- For `t ≤ q` the Gram matrix `⟨σ|τ⟩` of the permutation states is invertible. -/
theorem isUnit_gram1 {q t : ℕ} (h : t ≤ q) : IsUnit (gram1 q t) :=
  isUnit_gram1_iff.2 (permState_linearIndependent h)

/-- For `q < t` the Gram matrix `⟨σ|τ⟩` of the permutation states is singular. -/
theorem not_isUnit_gram1 {q t : ℕ} (h : q < t) : ¬ IsUnit (gram1 q t) :=
  fun hu => not_linearIndependent_permState h (isUnit_gram1_iff.1 hu)

end BrickworkGap
