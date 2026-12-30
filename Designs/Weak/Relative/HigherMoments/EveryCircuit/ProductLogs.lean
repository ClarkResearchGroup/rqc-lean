import Designs.Weak.Relative.HigherMoments.OneCopy.LogSubadditive

/-!
# Mean logarithms from the mean of a product of commuting operators

Let `A₁, …, A_m ≥ 0` be commuting operators. If the mean value of `∏ (L + Aᵢ)^τ` in a vector `Y` is at most `exp c`
times `‖Y‖²`, then the mean values of the `ln (L + Aᵢ)` add up to at most `(c / τ) ‖Y‖²`. This is Jensen's inequality
for the joint spectral measure of `Y`.

## Main results

* **`exp_smul_le_prod_shiftRpow`**: `exp c (1 - c + τ ∑ᵢ ln (L + Aᵢ)) ≤ ∏ᵢ (L + Aᵢ)^τ` for every number `c`.
* **`sum_mean_log_le`**: the inequality for the mean values.

**Proof idea.** For numbers the first statement is `1 + x ≤ exp x`. It is proved by induction on the number of
operators: on an eigenvector of `A₁` with eigenvalue `a` it is the statement for the other operators and the number
`c - τ ln (L + a)`. So no joint spectral measure is needed.
-/

noncomputable section

namespace StrongKDesign

open Rqc
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quadratic form of a real multiple of an operator. -/
theorem re_inner_real_smul_apply (r : ℝ) (T : H →L[ℂ] H) (ψ : H) :
    (⟪ψ, (r • T) ψ⟫_ℂ).re = r * (⟪ψ, T ψ⟫_ℂ).re := by
  rw [real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

/-- The quadratic form of a sum of operators. -/
theorem re_inner_add_apply (S T : H →L[ℂ] H) (ψ : H) :
    (⟪ψ, (S + T) ψ⟫_ℂ).re = (⟪ψ, S ψ⟫_ℂ).re + (⟪ψ, T ψ⟫_ℂ).re := by
  rw [_root_.add_apply, inner_add_right, Complex.add_re]

/-- The quadratic form of the identity. -/
theorem re_inner_one_apply (ψ : H) : (⟪ψ, (1 : H →L[ℂ] H) ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
  rw [one_apply_eq_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

/-- The quadratic form of the sum of a list of operators. -/
theorem re_inner_list_sum_apply {ι : Type*} (f : ι → H →L[ℂ] H) (l : List ι) (ψ : H) :
    (⟪ψ, (l.map f).sum ψ⟫_ℂ).re = (l.map fun i => (⟪ψ, f i ψ⟫_ℂ).re).sum := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, _root_.zero_apply, inner_zero_right,
      Complex.zero_re]
  | cons i l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, re_inner_add_apply, ih]

variable [CompleteSpace H]

theorem commute_shiftLog {T A : H →L[ℂ] H} (h : Commute T A) (L : ℝ) : Commute T (shiftLog L A) :=
  (h.symm.cfc_real _).symm

variable [FiniteDimensional ℂ H] {ι : Type*} {A : ι → H →L[ℂ] H} {L τ : ℝ}

/-- **Jensen's inequality for commuting operators**, as an inequality between operators. -/
theorem exp_smul_le_prod_shiftRpow (hL : 0 < L) {l : List ι} (hA : ∀ i ∈ l, 0 ≤ A i)
    (hc : l.Pairwise fun i j => Commute (A i) (A j)) :
    IsSelfAdjoint (l.map fun i => shiftLog L (A i)).sum ∧ IsSelfAdjoint (l.map fun i => shiftRpow L (A i) τ).prod ∧
      ∀ c : ℝ, Real.exp c • ((1 - c) • (1 : H →L[ℂ] H) + τ • (l.map fun i => shiftLog L (A i)).sum) ≤
        (l.map fun i => shiftRpow L (A i) τ).prod := by
  induction l with
  | nil =>
    refine ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.one _, fun c => ?_⟩
    rw [List.map_nil, List.map_nil, List.sum_nil, List.prod_nil, smul_zero, add_zero, smul_smul]
    have h1 : Real.exp c * (1 - c) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c)) (Real.exp_pos c).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith only [h2]
    refine le_of_joint_eigenvectors (V := 1) (W := 1) (isSelfAdjoint_real_smul _ (IsSelfAdjoint.one _))
      (IsSelfAdjoint.one _) (IsSelfAdjoint.one _) (IsSelfAdjoint.one _) (Commute.one_left _) (Commute.one_right _)
      (Commute.one_right _) (Commute.one_right _) (Commute.one_right _) fun _ _ ψ _ _ _ => ?_
    rw [re_inner_real_smul_apply, re_inner_one_apply]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  | cons i l ih =>
    obtain ⟨hc1, hc2⟩ := List.pairwise_cons.1 hc
    obtain ⟨hS, hM, ih⟩ := ih (fun j hj => hA j (List.mem_cons_of_mem i hj)) hc2
    have hAi := hA i List.mem_cons_self
    have hsa : IsSelfAdjoint (A i) := IsSelfAdjoint.of_nonneg hAi
    obtain ⟨S, hSd⟩ : ∃ S, S = (l.map fun i => shiftLog L (A i)).sum := ⟨_, rfl⟩
    obtain ⟨M, hMd⟩ : ∃ M, M = (l.map fun i => shiftRpow L (A i) τ).prod := ⟨_, rfl⟩
    have cS : Commute (A i) S := by
      rw [hSd]
      refine Commute.list_sum_right _ _ fun T hT => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hT
      exact commute_shiftLog (hc1 j hj) L
    have cM : Commute (A i) M := by
      rw [hMd]
      refine Commute.list_prod_right _ _ fun T hT => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hT
      exact commute_shiftRpow (hc1 j hj) τ
    rw [← hSd] at hS ih
    rw [← hMd] at hM ih
    have cXM : Commute (shiftRpow L (A i) τ) M := (commute_shiftRpow cM.symm τ).symm
    have cXA : Commute (shiftRpow L (A i) τ) (A i) := (commute_shiftRpow (Commute.refl _) τ).symm
    have cGA : Commute (shiftLog L (A i)) (A i) := (commute_shiftLog (Commute.refl _) L).symm
    have hX : IsSelfAdjoint (shiftRpow L (A i) τ) := isSelfAdjoint_shiftRpow _ _
    have hG : IsSelfAdjoint (shiftLog L (A i)) := isSelfAdjoint_shiftLog _ _
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [← hSd, ← hMd]
    have hXM : IsSelfAdjoint (shiftRpow L (A i) τ * M) := (hX.commute_iff hM).1 cXM
    have hGS : IsSelfAdjoint (shiftLog L (A i) + S) := hG.add hS
    refine ⟨hGS, hXM, fun c => ?_⟩
    have cl : Commute (Real.exp c • ((1 - c) • (1 : H →L[ℂ] H) + τ • (shiftLog L (A i) + S))) (A i) := by
      rw [real_smul_clm_eq, real_smul_clm_eq, real_smul_clm_eq]
      exact (((Commute.one_left _).smul_left _).add_left ((cGA.add_left cS.symm).smul_left _)).smul_left _
    have cr : Commute (shiftRpow L (A i) τ * M) (A i) := cXA.mul_left cM.symm
    refine le_of_joint_eigenvectors (V := A i) (W := A i)
      (isSelfAdjoint_real_smul _ ((isSelfAdjoint_real_smul _ (IsSelfAdjoint.one _)).add
        (isSelfAdjoint_real_smul _ hGS))) hXM hsa hsa (Commute.refl _) cl cl cr cr fun a _ ψ hψ ha _ => ?_
    have ha0 : 0 < L + a := add_pos_of_pos_of_nonneg hL (eigenvalue_nonneg_of_nonneg hAi hψ ha)
    obtain ⟨u, hu⟩ : ∃ u, u = τ * Real.log (L + a) := ⟨_, rfl⟩
    have e1 : (⟪ψ, (shiftRpow L (A i) τ * M) ψ⟫_ℂ).re = Real.exp u * (⟪ψ, M ψ⟫_ℂ).re := by
      rw [cXM.eq, mul_apply_eq_comp, shiftRpow_apply_of_eigenvector hL hAi ha, map_smul, inner_smul_right,
        Complex.re_ofReal_mul, Real.rpow_def_of_pos ha0, hu, mul_comm τ]
    have e2 : (⟪ψ, shiftLog L (A i) ψ⟫_ℂ).re = Real.log (L + a) * ‖ψ‖ ^ 2 :=
      re_inner_of_eigenvector (cfc_apply_of_eigenvector hsa ha _)
    have h1 := re_inner_le_of_le (ih (c - u)) ψ
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [re_inner_real_smul_apply, re_inner_add_apply, re_inner_real_smul_apply, re_inner_real_smul_apply,
      re_inner_one_apply, ← mul_assoc, ← Real.exp_add, add_sub_cancel] at h2
    rw [e1, re_inner_real_smul_apply, re_inner_add_apply, re_inner_real_smul_apply, re_inner_real_smul_apply,
      re_inner_one_apply, re_inner_add_apply, e2]
    refine le_trans (le_of_eq ?_) h2
    rw [hu]
    ring

/-- **The mean logarithms add up.** If the mean value of the product of the `(L + Aᵢ)^τ` is at most `exp c`, then the
sum of the mean values of the `ln (L + Aᵢ)` is at most `c / τ`. The vector `Y` need not be normalized. -/
theorem sum_mean_log_le (hL : 0 < L) (hτ : 0 < τ) {l : List ι} (hA : ∀ i ∈ l, 0 ≤ A i)
    (hc : l.Pairwise fun i j => Commute (A i) (A j)) {Y : H} {c : ℝ}
    (h : (⟪Y, (l.map fun i => shiftRpow L (A i) τ).prod Y⟫_ℂ).re ≤ Real.exp c * ‖Y‖ ^ 2) :
    (l.map fun i => (⟪Y, shiftLog L (A i) Y⟫_ℂ).re).sum ≤ c / τ * ‖Y‖ ^ 2 := by
  have h1 := (re_inner_le_of_le ((exp_smul_le_prod_shiftRpow (τ := τ) hL hA hc).2.2 c) Y).trans h
  rw [re_inner_real_smul_apply, re_inner_add_apply, re_inner_real_smul_apply, re_inner_real_smul_apply,
    re_inner_one_apply, re_inner_list_sum_apply] at h1
  have h2 := le_of_mul_le_mul_left h1 (Real.exp_pos c)
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  linarith only [h2]

end StrongKDesign

end
