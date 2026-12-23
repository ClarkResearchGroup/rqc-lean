import PathGap.Chain
import PathGap.Modes
import PathGap.SmallOrder.Range
import RqcLean.Haar.Weingarten.PermCycles

/-!
# Known eigenvalues of the product of two overlapping edge twirls

On three sites `E₁ E₀` fixes the `t!` permutation operators of the register and has, for every permutation `β` and
every transposition `τ`, an eigenvector `knownVec β τ` with eigenvalue `overlap q ^ 2`. It is obtained from the
second-order modes of `PathGap/Modes.lean` by multiplication with permutation operators from the left and the right.
Both families are linearly independent, so the two eigenvalues have multiplicities at least `t!` and `(t choose 2) t!`.

## Main results

* `edgeTwirl_diagTri`: both edge twirls fix `diagTri σ = |σ⟩ ⊗ |σ⟩ ⊗ |σ⟩`;
* **`edgeTwirl_edgeTwirl_knownVec`**: `E₁ E₀ (knownVec β τ) = overlap q ^ 2 • knownVec β τ`;
* `edgeTwirl_one_knownVec`: `E₁` fixes `knownVec β τ`;
* **`linearIndependent_diagTri`**, **`linearIndependent_knownVec`**: both families are linearly independent.
-/

open Matrix Equiv Rqc Rqc.Weingarten

noncomputable section

namespace PathGap

variable {q t : ℕ}

/-! ## Permutation operators and the edge twirls -/

/-- The edge twirls commute with left and right multiplication by permutation operators of the register. -/
theorem edgeTwirl_permOpι_mul_mul (i : Fin (3 - 1)) (a b : Perm (Fin t)) (X : Op 3 q t) :
    edgeTwirl q t i (permOpι (Reg 3 q) a * X * permOpι (Reg 3 q) b) =
      permOpι (Reg 3 q) a * edgeTwirl q t i X * permOpι (Reg 3 q) b := by
  have h : ∀ σ : Perm (Fin t), InRepCommutant ((tpowRepι t (Reg 3 q)).comp (gateRep i)) (permOpι (Reg 3 q) σ) :=
    fun σ u => tpowι_mul_permOpι σ _
  rw [← edgeTwirlL_apply, ← edgeTwirlL_apply, edgeTwirlL, groupTwirl_mul_right _ (h b), groupTwirl_mul_left _ (h a)]

theorem permOp_comp_comp (a b α : Perm (Fin t)) (u v : Idx q t) :
    permOp q α (u ∘ a) (v ∘ ⇑b⁻¹) = permOp q (a * α * b) u v := by
  rw [permOp_apply, permOp_apply]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · funext c
    simpa using congrFun h (b c)
  · rw [h]
    funext c
    simp

theorem permOpι_mul_tri_mul (a b α β γ : Perm (Fin t)) :
    permOpι (Reg 3 q) a * tri (permOp q α) (permOp q β) (permOp q γ) * permOpι (Reg 3 q) b =
      tri (permOp q (a * α * b)) (permOp q (a * β * b)) (permOp q (a * γ * b)) := by
  ext x y
  rw [mul_permOpι_apply, permOpι_mul_apply]
  simp only [tri, Matrix.of_apply, ← permOp_comp_comp]
  rfl

/-! ## The modes as products -/

private theorem copySwap_copySwap (c : Fin t) : copySwap t (copySwap t c) = c := by
  unfold copySwap
  split_ifs <;> simp

private theorem mode_eq_tri (k : ℕ) : mode 3 q t k = tri (permOp q (if 0 < k then 1 else copySwap t))
    (permOp q (if 1 < k then 1 else copySwap t)) (permOp q (if 2 < k then 1 else copySwap t)) := by
  ext x y
  have h : ∀ j : Fin 3, (∀ c, x c j = y (if j.1 < k then c else copySwap t c) j) ↔
      (fun c => y c j) = (fun c => x c j) ∘ (if j.1 < k then 1 else copySwap t : Perm (Fin t)) := fun j => by
    rw [funext_iff]
    split_ifs
    · exact forall_congr' fun c => eq_comm
    · exact ⟨fun h c => by simp [h, copySwap_copySwap], fun h c => by simp [h, copySwap_copySwap]⟩
  simp only [mode, tri, Matrix.of_apply, permOp_apply, ← ite_and, mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  rw [forall_comm, Fin.forall_fin_succ, Fin.forall_fin_two]
  exact (and_congr (h 0) (and_congr (h 1) (h 2))).trans (by tauto)

/-- The operator `|σ⟩ ⊗ |σ⟩ ⊗ |σ⟩` of a permutation of the `t` copies of the register. -/
def diagTri (q : ℕ) (σ : Perm (Fin t)) : Op 3 q t := tri (permOp q σ) (permOp q σ) (permOp q σ)

/-- Both edge twirls fix the permutation operators of the register. -/
theorem edgeTwirl_diagTri (i : Fin (3 - 1)) (σ : Perm (Fin t)) : edgeTwirl q t i (diagTri q σ) = diagTri q σ := by
  have h1 : diagTri q (1 : Perm (Fin t)) = mode 3 q t 3 := (mode_eq_tri 3).symm
  have h : diagTri q σ = permOpι (Reg 3 q) σ * diagTri q 1 * permOpι (Reg 3 q) 1 := by
    rw [diagTri, diagTri, permOpι_mul_tri_mul, mul_one, mul_one]
  rw [h, edgeTwirl_permOpι_mul_mul, h1, ← globalTwirl_mode_last, edgeTwirl_globalTwirl]

/-! ## The eigenvectors with eigenvalue `overlap q ^ 2` -/

private theorem exists_conj_copySwap {τ : Perm (Fin t)} (hτ : τ.IsSwap) :
    2 ≤ t ∧ ∃ ρ : Perm (Fin t), ρ * copySwap t * ρ⁻¹ = τ := by
  obtain ⟨k, l, hkl, rfl⟩ := hτ
  have ht : 2 ≤ t := by
    have := Fin.val_ne_of_ne hkl
    omega
  refine ⟨ht, isConj_iff.1 ?_⟩
  rw [copySwap, dite_eq_left ht]
  exact Perm.isConj_swap (by simp) hkl

/-- `E₁ E₀` on `|βτ⟩ ⊗ |β⟩ ⊗ |β⟩` for a transposition `τ`. -/
theorem edgeTwirl_edgeTwirl_tri (hq : 2 ≤ q) (β : Perm (Fin t)) {τ : Perm (Fin t)} (hτ : τ.IsSwap) :
    edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 (tri (permOp q (β * τ)) (permOp q β) (permOp q β))) =
      ((overlap q ^ 2 : ℝ) : ℂ) • tri (permOp q (β * τ)) (permOp q β) (permOp q β) +
        ((overlap q ^ 2 : ℝ) : ℂ) • diagTri q (β * τ) + (overlap q : ℂ) • diagTri q β := by
  obtain ⟨ht, ρ, hρ⟩ := exists_conj_copySwap hτ
  have hs : copySwap t * copySwap t = 1 := Perm.ext copySwap_copySwap
  -- transport by left multiplication with `a` and right multiplication with `ρ⁻¹`
  let a : Perm (Fin t) := β * τ * ρ
  have ha1 : a * 1 * ρ⁻¹ = β * τ := by simp [a]
  have ha2 : a * copySwap t * ρ⁻¹ = β := by
    have h : a * copySwap t * ρ⁻¹ = β * (τ * (ρ * copySwap t * ρ⁻¹)) := by simp only [a, mul_assoc]
    rw [h, ← hρ]
    calc β * (ρ * copySwap t * ρ⁻¹ * (ρ * copySwap t * ρ⁻¹)) = β * (ρ * (copySwap t * copySwap t) * ρ⁻¹) := by group
      _ = β := by rw [hs]; group
  have m1 : tri (permOp q (β * τ)) (permOp q β) (permOp q β) =
      permOpι (Reg 3 q) a * mode 3 q t 1 * permOpι (Reg 3 q) ρ⁻¹ := by
    rw [mode_eq_tri, permOpι_mul_tri_mul]
    simp only [zero_lt_one, lt_irrefl, Nat.not_ofNat_lt_one, ite_true, ite_false, ha1, ha2]
  have m0 : diagTri q β = permOpι (Reg 3 q) a * mode 3 q t 0 * permOpι (Reg 3 q) ρ⁻¹ := by
    rw [mode_eq_tri, permOpι_mul_tri_mul]
    simp only [Nat.not_lt_zero, ite_false, ha2, diagTri]
  have m3 : diagTri q (β * τ) = permOpι (Reg 3 q) a * mode 3 q t 3 * permOpι (Reg 3 q) ρ⁻¹ := by
    rw [mode_eq_tri, permOpι_mul_tri_mul]
    simp only [Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_succ_self, ite_true, ha1, diagTri]
  have hE : edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 (mode 3 q t 1)) =
      ((overlap q ^ 2 : ℝ) : ℂ) • mode 3 q t 1 + ((overlap q ^ 2 : ℝ) : ℂ) • mode 3 q t 3 +
        (overlap q : ℂ) • mode 3 q t 0 := by
    have e0 := edgeTwirl_mode_succ (n := 3) hq ht 0
    have e1 := edgeTwirl_mode_succ (n := 3) hq ht 1
    have e2 := edgeTwirl_mode_of_ne (n := 3) hq ht 1 (k := 0) (by simp)
    change edgeTwirl q t (n := 3) 0 (mode 3 q t 1) = _ • (mode 3 q t 0 + mode 3 q t 2) at e0
    change edgeTwirl q t (n := 3) 1 (mode 3 q t 2) = _ • (mode 3 q t 1 + mode 3 q t 3) at e1
    rw [e0, ← edgeTwirlL_apply, map_smul, map_add, edgeTwirlL_apply, edgeTwirlL_apply, e1, e2]
    push_cast
    module
  rw [m1, m0, m3, edgeTwirl_permOpι_mul_mul, edgeTwirl_permOpι_mul_mul, hE]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem overlap_sq_lt_one (q : ℕ) : overlap q ^ 2 < 1 := by
  have h : overlap q < 1 := by
    rw [overlap, div_lt_one (by positivity)]
    nlinarith only [sq_nonneg ((q : ℝ) - 1)]
  exact pow_lt_one₀ (overlap_nonneg q) h two_ne_zero

/-- The coefficients of `knownVec β τ` in the coordinates of `xi`. -/
def knownCoef (q : ℕ) (β τ : Perm (Fin t)) : PermMat t :=
  Matrix.single (β * τ) β 1 - ((overlap q ^ 2 / (1 - overlap q ^ 2) : ℝ) : ℂ) • Matrix.single (β * τ) (β * τ) 1 -
    ((overlap q / (1 - overlap q ^ 2) : ℝ) : ℂ) • Matrix.single β β 1

/-- The vector `|βτ⟩ ⊗ |β⟩ ⊗ |β⟩`, corrected by multiples of `diagTri (β τ)` and `diagTri β`. -/
def knownVec (q : ℕ) (β τ : Perm (Fin t)) : Op 3 q t := xi q t (knownCoef q β τ)

theorem knownVec_eq (β τ : Perm (Fin t)) : knownVec q β τ = tri (permOp q (β * τ)) (permOp q β) (permOp q β) -
    ((overlap q ^ 2 / (1 - overlap q ^ 2) : ℝ) : ℂ) • diagTri q (β * τ) -
      ((overlap q / (1 - overlap q ^ 2) : ℝ) : ℂ) • diagTri q β := by
  simp only [knownVec, knownCoef, map_sub, map_smul, xi_single, diagTri]

/-- **`knownVec β τ` is an eigenvector of `E₁ E₀` with eigenvalue `overlap q ^ 2`.** -/
theorem edgeTwirl_edgeTwirl_knownVec (hq : 2 ≤ q) (β : Perm (Fin t)) {τ : Perm (Fin t)} (hτ : τ.IsSwap) :
    edgeTwirl q t (n := 3) 1 (edgeTwirl q t (n := 3) 0 (knownVec q β τ)) =
      ((overlap q ^ 2 : ℝ) : ℂ) • knownVec q β τ := by
  have h1 : 1 - (overlap q : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (sub_pos.2 (overlap_sq_lt_one q)).ne'
  have h := edgeTwirl_edgeTwirl_tri hq β hτ
  have h0 := edgeTwirl_diagTri (q := q) (t := t) 0
  have h2 := edgeTwirl_diagTri (q := q) (t := t) 1
  rw [knownVec_eq]
  simp only [← edgeTwirlL_apply] at h h0 h2 ⊢
  simp only [map_sub, map_smul, h, h0, h2]
  push_cast
  match_scalars <;> field_simp <;> ring

/-- The second edge twirl fixes `knownVec β τ`. -/
theorem edgeTwirl_one_knownVec (ht : t ≤ q ^ 2) (β τ : Perm (Fin t)) :
    edgeTwirl q t (n := 3) 1 (knownVec q β τ) = knownVec q β τ := edgeTwirl_one_xi ht _

/-! ## Linear independence -/

/-- The permutation operators of the register are linearly independent for `t ≤ q²`. -/
theorem linearIndependent_diagTri (hq : 2 ≤ q) (ht : t ≤ q ^ 2) :
    LinearIndependent ℂ (diagTri q : Perm (Fin t) → Op 3 q t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have hX : xi q t (∑ σ, c σ • Matrix.single σ σ 1) = 0 := by
    simpa only [map_sum, map_smul, xi_single, diagTri] using hc
  let a : Idx q t := fun _ => ⟨0, by omega⟩
  have h := sum_mul_permOp_of_xi_eq_zero ht hX β a (a ∘ β)
  rw [Finset.sum_eq_single β] at h
  · simpa [Matrix.sum_apply, Matrix.single_apply, permOp_apply] using h
  · intro α _ hα
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ _
    rw [ite_eq_right fun h => hα (h.1.symm.trans h.2), mul_zero]
  · simp

/-- Two transpositions that act in the same way on a word with exactly one letter `1`, moved by the first, agree. -/
private theorem swap_eq_of_comp_eq {k l : Fin t} (hkl : k ≠ l) {z w : Fin q} (hzw : z ≠ w) {τ : Perm (Fin t)}
    (hτ : τ.IsSwap)
    (h : (fun i => if i = k then w else z) ∘ swap k l = (fun i => if i = k then w else z) ∘ τ) : τ = swap k l := by
  have hl := congrFun h l
  simp only [Function.comp_apply, swap_apply_right, ite_true] at hl
  have hτl : τ l = k := by
    by_contra hne
    rw [ite_eq_right hne] at hl
    exact hzw hl.symm
  obtain ⟨a, b, hab, rfl⟩ := hτ
  rcases (swap_apply_ne_self_iff.1 (hτl.trans_ne hkl)).2 with rfl | rfl
  · rw [swap_apply_left] at hτl
    rw [hτl, Equiv.swap_comm]
  · rw [swap_apply_right] at hτl
    rw [hτl]

/-- **The eigenvectors `knownVec β τ`, `τ` a transposition, are linearly independent** for `q ≥ 2` and `t ≤ q²`. -/
theorem linearIndependent_knownVec (hq : 2 ≤ q) (ht : t ≤ q ^ 2) :
    LinearIndependent ℂ (fun p : Perm (Fin t) × {τ : Perm (Fin t) // τ.IsSwap} => knownVec q p.1 p.2.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨β, τ, hτ⟩
  have hX : xi q t (∑ p : Perm (Fin t) × {τ : Perm (Fin t) // τ.IsSwap}, c p • knownCoef q p.1 p.2.1) = 0 := by
    simpa only [map_sum, map_smul, knownVec] using hc
  obtain ⟨k, l, hkl, rfl⟩ := id hτ
  let z : Fin q := ⟨0, by omega⟩
  let w : Fin q := ⟨1, by omega⟩
  have hzw : z ≠ w := by simp [z, w, Fin.ext_iff]
  -- the entry of the column relation at a word on which `τ` acts nontrivially
  let x : Idx q t := fun i => if i = k then w else z
  let F : Perm (Fin t) → ℂ := fun α => permOp q α (x ∘ ⇑β⁻¹) (x ∘ swap k l)
  have hF : ∀ σ, F (β * σ) = if x ∘ swap k l = x ∘ σ then 1 else 0 := fun σ => by
    have h : (x ∘ ⇑β⁻¹) ∘ ⇑(β * σ) = x ∘ σ := by
      funext c
      simp
    simp only [F, permOp_apply, h]
  have hF1 : F β = 0 := by
    have h := hF 1
    rw [mul_one] at h
    rw [h]
    refine ite_eq_right fun h => hzw ?_
    simpa [x, hkl.symm] using (congrFun h l).symm
  have hF2 : ∀ σ : Perm (Fin t), σ.IsSwap → F (β * σ) = if σ = swap k l then 1 else 0 := fun σ hσ => by
    rw [hF]
    exact if_congr ⟨swap_eq_of_comp_eq hkl hzw hσ, fun h => by rw [h]⟩ rfl rfl
  let φ : PermMat t →ₗ[ℂ] ℂ := ∑ α, F α • Matrix.entryLinearMap ℂ ℂ α β
  have hφ : ∀ X, φ X = ∑ α, X α β * F α := fun X => by
    simp [φ, LinearMap.sum_apply, mul_comm]
  have hφs : ∀ a b, φ (Matrix.single a b 1) = if b = β then F a else 0 := fun a b => by
    rw [hφ, Finset.sum_eq_single a]
    · simp [Matrix.single_apply]
    · intro α _ hα
      simp [hα.symm]
    · simp
  have h := sum_mul_permOp_of_xi_eq_zero ht hX β (x ∘ ⇑β⁻¹) (x ∘ swap k l)
  rw [← hφ, map_sum, Finset.sum_eq_single (β, ⟨swap k l, hτ⟩)] at h
  · have hne : β * swap k l ≠ β := fun h' => hkl (swap_eq_one_iff.1 (mul_eq_left.1 h'))
    simpa only [knownCoef, map_smul, map_sub, hφs, hF1, hF2 _ hτ, hne, ite_true, ite_false, smul_eq_mul, mul_zero,
      sub_zero, mul_one] using h
  · rintro ⟨β', σ, hσ⟩ _ hne
    have h1 : (if β' * σ = β then F (β' * σ) else 0) = 0 := by
      split_ifs with h
      · rw [h, hF1]
      · rfl
    have h2 : (if β' = β then F β' else 0) = 0 := by
      split_ifs with h
      · rw [h, hF1]
      · rfl
    have h3 : (if β' = β then F (β' * σ) else 0) = 0 := by
      split_ifs with h
      · subst h
        rw [hF2 σ hσ, ite_eq_right]
        rintro rfl
        exact hne rfl
      · rfl
    simp only [knownCoef, map_smul, map_sub, hφs, h1, h2, h3, smul_zero, sub_zero]
  · simp

end PathGap

end
