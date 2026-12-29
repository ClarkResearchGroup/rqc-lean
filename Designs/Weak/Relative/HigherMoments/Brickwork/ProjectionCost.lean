import Designs.Weak.Relative.HigherMoments.Brickwork.ContractCopy
import RqcLean.Channel.HSToRelativeError

/-!
# The cost of the projection to low degree

A region `B` is divided into `r` blocks. `F` is the product of the Haar averages over the blocks, `E` the Haar average
over `B`, and `P_s` the projection to degree at most `s` in `B`, all on `t ≤ k` copies and a reference. This file bounds
`P_s F` by a multiple of `E` on positive semidefinite matrices. The logarithm of the constant is of order
`r s log (2k)`; it does not depend on the size of `B` or on the local dimension.

## Main results

* `partCE_one_copy_region`: on one copy the product of the averages over the blocks of `B` is the average over `B`;
* `hsN_le_contractCopy`: `‖Y‖² ≤ (t+1)^(2r) ‖contractCopy Y‖²` for `Y ⪰ 0` in the range of `F`;
* **`hsN_lowDegree_partCE_le`**: `‖P_s F Z‖² ≤ (2k+1)^((2r+8)s) ‖E Z‖²` for `Z ⪰ 0` and `s ≥ 1`;
* **`posDominated_lowDegree_partCE`**: `±P_s F Z ⪯ (2k+1)^((2r+8)s) E Z` for `Z ⪰ 0`;
* `PosDominated.comp`, `PosDominated.hsN_le`: such bounds multiply under composition, and give bounds for squared norms.

## Proof idea

For at most `s` copies `P_s = 1`, and one copy after the other is removed with `hsN_le_contractCopy`. For more than `s`
copies let `G = contractCopy`, which commutes with `P_s`, `F` and `E`. With `t + 1` copies
`(t + 1/2 - s) ‖P_s F Z‖² ≤ ‖G P_s F Z‖² = ‖P_s F G Z‖²`, the bound for `t` copies gives `‖E G Z‖² = ‖G E Z‖²`, and this
is at most `(t + 3/2) ‖E Z‖²`. The product of the factors `(t + 3/2) / (t + 1/2 - s)` is a power of `k` with exponent
`s + 1`. This needs `4 k² ≤ q^|B|`. For smaller regions the reproducing kernel of the functions of degree `s` is at most
`(2k)^(8s)`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten

variable {n q : ℕ}

/-! ## Maps that are dominated by a positive map -/

section Dominated

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P` is a positive map and `±A Z ⪯ Λ P Z` for `Z ⪰ 0`. -/
structure PosDominated (Λ : ℝ) (P A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  pos : ∀ Z, Z.PosSemidef → (P Z).PosSemidef
  sub : ∀ Z, Z.PosSemidef → ((Λ : ℂ) • P Z - A Z).PosSemidef
  add : ∀ Z, Z.PosSemidef → ((Λ : ℂ) • P Z + A Z).PosSemidef

omit [Fintype ι] [DecidableEq ι] in
theorem PosDominated.id : PosDominated 1 (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) LinearMap.id where
  pos _ h := h
  sub Z _ := by
    rw [LinearMap.id_apply, Complex.ofReal_one, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  add Z h := by
    rw [LinearMap.id_apply, Complex.ofReal_one, one_smul]
    exact h.add h

omit [Fintype ι] [DecidableEq ι] in
/-- **The bounds multiply under composition.** -/
theorem PosDominated.comp {Λ₁ Λ₂ : ℝ} {P₁ A₁ P₂ A₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h₁ : PosDominated Λ₁ P₁ A₁)
    (h₂ : PosDominated Λ₂ P₂ A₂) : PosDominated (Λ₁ * Λ₂) (P₁ ∘ₗ P₂) (A₁ ∘ₗ A₂) := by
  have hhalf : ∀ M : Matrix ι ι ℂ, (M + M).PosSemidef → M.PosSemidef := fun M h => by
    have h1 := h.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← two_smul ℝ M, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h1
  refine ⟨fun Z hZ => h₁.pos _ (h₂.pos Z hZ), fun Z hZ => hhalf _ ?_, fun Z hZ => hhalf _ ?_⟩
  · have h3 := (h₁.sub _ (h₂.add Z hZ)).add (h₁.add _ (h₂.sub Z hZ))
    convert h3 using 1
    simp only [LinearMap.comp_apply, map_add, map_sub, map_smul, Complex.ofReal_mul, smul_add, smul_sub, smul_smul]
    abel
  · have h3 := (h₁.add _ (h₂.add Z hZ)).add (h₁.sub _ (h₂.sub Z hZ))
    convert h3 using 1
    simp only [LinearMap.comp_apply, map_add, map_sub, map_smul, Complex.ofReal_mul, smul_add, smul_sub, smul_smul]
    abel

/-- A dominated orthogonal projection: `‖A Z‖² ≤ Λ ‖P Z‖²` for `Z ⪰ 0`. -/
theorem PosDominated.hsN_le {Λ : ℝ} {P A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : PosDominated Λ P A)
    (hA : Rqc.IsHSProjection A) (hP : Rqc.IsCondExp P) {Z : Matrix ι ι ℂ} (hZ : Z.PosSemidef) :
    hsN (A Z) ≤ Λ * hsN (P Z) := by
  have h1 := Rqc.re_trace_mul_nonneg hZ (h.sub Z hZ)
  have h2 : hsN (A Z) = Rqc.hsRe Z (A Z) := Rqc.hsRe_proj_self hA Z
  have h3 : hsN (P Z) = Rqc.hsRe Z (P Z) := by
    have h4 : hsN (P Z) = Rqc.hsRe Z (P (P Z)) := Rqc.hsRe_condExp hP Z (P Z)
    rwa [hP.idem] at h4
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at h1
  rw [h2, h3, Rqc.hsRe, Rqc.hsRe, hZ.1.eq]
  linarith only [h1]

/-- **From squared norms to PSD order.** An orthogonal projection `A` that is bimodular over the range of a conditional
expectation `F`, fixes this range, and satisfies `‖A Y‖² ≤ (1 + ε) ‖F Y‖²` for `Y ⪰ 0`, is dominated by
`(1 + ε) F`. -/
theorem posDominated_of_hsN {F A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : Rqc.IsCondExp F)
    (hA : Rqc.IsHSProjection A) (hAF : ∀ X, A (F X) = F X) (hAh : ∀ X, (A X)ᴴ = A Xᴴ)
    (hbi : ∀ M N X, F M = M → F N = N → A (M * X * N) = M * A X * N) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ Y, Y.PosSemidef → hsN (A Y) ≤ (1 + ε) * hsN (F Y)) : PosDominated (1 + ε) F A := by
  have hFp : Rqc.IsHSProjection F := ⟨hF.idem, fun X Y => by rw [← hF.map_conjTranspose, hF.trace_mul]⟩
  have hFA : ∀ X, F (A X) = F X := hA.comp_eq_of_comp_eq hFp hAF
  have hA1 : A 1 = 1 := by
    have h1 := hAF 1
    rwa [hF.map_one] at h1
  have hT : ∀ Z Ω : Matrix ι ι ℂ, Z.PosSemidef → Ω.PosSemidef →
      |(Z * A Ω).trace.re - (Z * F Ω).trace.re| ≤ ε * (Z * F Ω).trace.re := fun Z Ω hZ hΩ =>
    relSandwich_abs_trace_le_of_posSemidef hF.map_one hA1 (fun _ _ hZ' hΩ' => relSandwich_abs_trace_le hF hbi
      (fun Y Z hY hZ => relSandwich_abs_hsRe_le hF (fun X => (hA.idem X).symm)
        (fun X Y => (Rqc.hsRe_hsProjection_symm hA X Y).symm) hFA hFA hε h h hY hZ) hZ' hΩ') hZ hΩ
  have hFh : ∀ Ω : Matrix ι ι ℂ, Ω.PosSemidef → (((1 + ε : ℝ) : ℂ) • F Ω).IsHermitian := fun Ω hΩ => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hF.isHermitian hΩ.1).eq, Complex.star_def, Complex.conj_ofReal]
  have hAh' : ∀ Ω : Matrix ι ι ℂ, Ω.PosSemidef → (A Ω).IsHermitian := fun Ω hΩ => by
    rw [Matrix.IsHermitian, hAh, hΩ.1.eq]
  have ht : ∀ Z Ω : Matrix ι ι ℂ, (Z * (((1 + ε : ℝ) : ℂ) • F Ω)).trace.re = (1 + ε) * (Z * F Ω).trace.re :=
    fun Z Ω => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨hF.posSemidef, fun Ω hΩ => relSandwich_posSemidef_of_trace ((hFh Ω hΩ).sub (hAh' Ω hΩ)) fun Z hZ => ?_,
    fun Ω hΩ => relSandwich_posSemidef_of_trace ((hFh Ω hΩ).add (hAh' Ω hΩ)) fun Z hZ => ?_⟩
  · rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ht]
    linarith only [(abs_le.mp (hT Z Ω hZ hΩ)).2]
  · rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, ht]
    linarith only [(abs_le.mp (hT Z Ω hZ hΩ)).1, Rqc.re_trace_mul_nonneg hZ (hF.posSemidef Ω hΩ)]

end Dominated

/-! ## Matrices that do not act on a region -/

section ActsOff

/-- `m` acts as a multiple of the identity on the sites of `A`: it does not change their values, and its entries do not
depend on them. -/
def ActsOff (A : Finset (Fin n)) (m : Matrix (Reg n q) (Reg n q) ℂ) : Prop :=
  (∀ x y : Reg n q, (∃ k ∈ A, x k ≠ y k) → m x y = 0) ∧
    ∀ x y x' y' : Reg n q, AgreeOff A x x' → AgreeOff A y y' → (∀ k ∈ A, x k = y k) → (∀ k ∈ A, x' k = y' k) →
      m x y = m x' y'

theorem actsOff_empty (m : Matrix (Reg n q) (Reg n q) ℂ) : ActsOff ∅ m := by
  refine ⟨fun x y ⟨k, hk, _⟩ => absurd hk (Finset.notMem_empty k), fun x y x' y' hx hy _ _ => ?_⟩
  rw [show x = x' from funext fun k => hx k (Finset.notMem_empty k),
    show y = y' from funext fun k => hy k (Finset.notMem_empty k)]

theorem actsOff_of_comm (A : Finset (Fin n)) (m : Matrix (Reg n q) (Reg n q) ℂ)
    (h : ∀ u : UG (↥A → Fin q), embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) * m =
      m * embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) : ActsOff A m := by
  refine ⟨fun x y ⟨k, hk, hne⟩ => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · obtain ⟨c, hc⟩ := exists_scalar_of_comm_region A m h x y
    have h1 := hc (restrictB A x) (restrictB A y)
    have h2 : ¬ restrictB A x = restrictB A y := fun h' => hne (congrFun h' ⟨k, hk⟩)
    rwa [extendB_restrictB A (AgreeOff.refl x), extendB_restrictB A (AgreeOff.refl y), ite_eq_right h2] at h1
  · obtain ⟨c, hc⟩ := exists_scalar_of_comm_region A m h x y
    have h1 := hc (restrictB A x) (restrictB A y)
    have h2 := hc (restrictB A x') (restrictB A y')
    rw [extendB_restrictB A (AgreeOff.refl x), extendB_restrictB A (AgreeOff.refl y),
      
      ite_eq_left (show restrictB A x = restrictB A y from funext fun k => hxy k k.2)] at h1
    rw [extendB_restrictB A hx, extendB_restrictB A hy,
      ite_eq_left (show restrictB A x' = restrictB A y' from funext fun k => hxy' k k.2)] at h2
    rw [h1, h2]

theorem ActsOff.union {A A' : Finset (Fin n)} {m : Matrix (Reg n q) (Reg n q) ℂ} (h : ActsOff A m)
    (h' : ActsOff A' m) : ActsOff (A ∪ A') m := by
  have hin : ∀ (x z : Reg n q) (k : Fin n), k ∈ A → extendB A x (restrictB A z) k = z k := fun x z k hk => by
    simp [extendB, restrictB, hk]
  have hout : ∀ (x z : Reg n q) (k : Fin n), k ∉ A → extendB A x (restrictB A z) k = x k := fun x z k hk => by
    simp [extendB, hk]
  refine ⟨fun x y ⟨k, hk, hne⟩ => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · rcases Finset.mem_union.1 hk with hk | hk
    · exact h.1 x y ⟨k, hk, hne⟩
    · exact h'.1 x y ⟨k, hk, hne⟩
  · have hAA : ∀ k ∈ A, k ∈ A ∪ A' := fun k hk => Finset.mem_union_left _ hk
    have hAA' : ∀ k ∈ A', k ∈ A ∪ A' := fun k hk => Finset.mem_union_right _ hk
    have h1 : m x y = m (extendB A x (restrictB A x')) (extendB A y (restrictB A y')) :=
      h.2 _ _ _ _ (agreeOff_extendB A x _) (agreeOff_extendB A y _) (fun k hk => hxy k (hAA k hk))
        (fun k hk => by rw [hin x x' k hk, hin y y' k hk, hxy' k (hAA k hk)])
    have hoff : ∀ z z' : Reg n q, AgreeOff (A ∪ A') z z' → AgreeOff A' (extendB A z (restrictB A z')) z' := by
      intro z z' hz k hk
      by_cases hkA : k ∈ A
      · exact hin z z' k hkA
      · rw [hout z z' k hkA]
        exact hz k (by simp [hkA, hk])
    refine h1.trans (h'.2 _ _ _ _ (hoff x x' hx) (hoff y y' hy) (fun k hk => ?_) fun k hk => hxy' k (hAA' k hk))
    by_cases hkA : k ∈ A
    · rw [hin x x' k hkA, hin y y' k hkA, hxy' k (hAA k hkA)]
    · rw [hout x x' k hkA, hout y y' k hkA, hxy k (hAA' k hk)]

/-- A matrix that does not act on `A` commutes with every matrix on `A`. -/
theorem ActsOff.comm {A : Finset (Fin n)} {m : Matrix (Reg n q) (Reg n q) ℂ} (h : ActsOff A m)
    (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) : embedRegion A u * m = m * embedRegion A u := by
  have hin : ∀ (x : Reg n q) (c : ↥A → Fin q) (k : Fin n) (hk : k ∈ A), extendB A x c k = c ⟨k, hk⟩ :=
    fun x c k hk => by simp [extendB, hk]
  ext x y
  have h1 := embedRegion_mul_apply_extendB A u m x y (restrictB A x)
  have h2 := mul_embedRegion_apply_extendB A u m x y (restrictB A y)
  rw [extendB_restrictB A (AgreeOff.refl x), Finset.sum_eq_single (restrictB A y)] at h1
  · rw [extendB_restrictB A (AgreeOff.refl y), Finset.sum_eq_single (restrictB A x)] at h2
    · rw [h1, h2, mul_comm]
      refine congrArg (· * _) (h.2 _ _ _ _ (agreeOff_extendB A x _).symm (agreeOff_extendB A y _) ?_ ?_)
      · exact fun k hk => hin x (restrictB A y) k hk
      · exact fun k hk => (hin y (restrictB A x) k hk).symm
    · intro c _ hc
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
      rw [h.1 x (extendB A y c) ⟨k, k.2, by rw [hin y c k k.2]; exact hk.symm⟩, zero_mul]
    · exact fun hx => absurd (Finset.mem_univ _) hx
  · intro c _ hc
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    rw [h.1 (extendB A x c) y ⟨k, k.2, by rw [hin x c k k.2]; exact hk⟩, mul_zero]
  · exact fun hx => absurd (Finset.mem_univ _) hx

end ActsOff

/-! ## Regions that are divided into blocks -/

/-- `L` is a list of disjoint blocks with union `B`. -/
structure BlockCover (B : Finset (Fin n)) (L : List (Finset (Fin n))) : Prop where
  disjoint : L.Pairwise Disjoint
  mem_iff : ∀ x, x ∈ B ↔ ∃ A ∈ L, x ∈ A

theorem BlockCover.subset {B : Finset (Fin n)} {L : List (Finset (Fin n))} (h : BlockCover B L)
    {A : Finset (Fin n)} (hA : A ∈ L) : A ⊆ B := fun x hx => (h.mem_iff x).2 ⟨A, hA, hx⟩

theorem actsOff_of_blocks {L : List (Finset (Fin n))} {m : Matrix (Reg n q) (Reg n q) ℂ}
    (h : ∀ A ∈ L, ActsOff A m) : ActsOff (L.foldr (· ∪ ·) ∅) m := by
  induction L with
  | nil => exact actsOff_empty m
  | cons A L ih =>
    exact (h A List.mem_cons_self).union (ih fun A' hA' => h A' (List.mem_cons_of_mem _ hA'))

theorem BlockCover.eq_foldr {B : Finset (Fin n)} {L : List (Finset (Fin n))} (h : BlockCover B L) :
    B = L.foldr (· ∪ ·) ∅ := by
  have h1 : ∀ (L : List (Finset (Fin n))) (x : Fin n), x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ L, x ∈ A := by
    intro L x
    induction L with
    | nil => simp
    | cons A L ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
  ext x
  rw [h.mem_iff, h1]

section Cover

variable {B : Finset (Fin n)} {L : List (Finset (Fin n))} (hB : BlockCover B L) {t : ℕ}

include hB

/-- The average over `B` absorbs the averages over its blocks. -/
theorem regionCE_partCE_of_cover (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionCE t 0 α B (partCE t α L X) = regionCE t 0 α B X := by
  have h : ∀ L' : List (Finset (Fin n)), (∀ A ∈ L', A ⊆ B) → ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      regionCE t 0 α B (partCE t α L' X) = regionCE t 0 α B X := by
    intro L' hL'
    induction L' with
    | nil => exact fun _ => rfl
    | cons A L' ih =>
      intro X
      rw [siteTw_partCE_cons, ih fun A' hA' => hL' A' (List.mem_cons_of_mem _ hA'),
        regionCE_regionCE_of_subset' α t 0 (hL' A List.mem_cons_self)]
  exact h L (fun A hA => hB.subset hA) X

/-- The averages over the blocks fix the range of the average over `B`. -/
theorem partCE_regionCE_of_cover (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    partCE t α L (regionCE t 0 α B X) = regionCE t 0 α B X := by
  have h : ∀ L' : List (Finset (Fin n)), (∀ A ∈ L', A ⊆ B) →
      partCE t α L' (regionCE t 0 α B X) = regionCE t 0 α B X := by
    intro L' hL'
    induction L' with
    | nil => rfl
    | cons A L' ih =>
      rw [siteTw_partCE_cons, siteTw_regionCE_subset_fix α t 0 (hL' A List.mem_cons_self),
        ih fun A' hA' => hL' A' (List.mem_cons_of_mem _ hA')]
  exact h L fun A hA => hB.subset hA

/-- **On one copy the product of the averages over the blocks of `B` is the average over `B`.** -/
theorem partCE_one_copy_region {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (PReg n q 1 0 × β) (PReg n q 1 0 × β) ℂ) : partCE 1 β L X = regionCE 1 0 β B X := by
  have h1 : regionCE 1 0 β B (partCE 1 β L X) = partCE 1 β L X := by
    refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Reg n q × β) (Reg n q × β) ℂ,
        partCE 1 β L X = M.submatrix (oneCopyEquiv β) (oneCopyEquiv β) :=
      ⟨(partCE 1 β L X).submatrix (oneCopyEquiv β).symm (oneCopyEquiv β).symm,
        (Rqc.submatrix_symm_submatrix (oneCopyEquiv β) _).symm⟩
    have h2 : ∀ A ∈ L, ∀ w w', ActsOff A (refBlock M w w') := fun A hA w w' => by
      refine actsOff_of_comm A _ fun v => ?_
      have h3 := (Rqc.groupTwirl_eq_self_iff (haar (↥A → Fin q))).1
        (regionCE_partCE 1 β hB.disjoint hA (Finset.Subset.refl A) X) v
      rw [hM] at h3
      exact (parRepA_one_comm_iff (regionRep A v) M).1 h3 w w'
    rw [hM]
    refine (parRepA_one_comm_iff (regionRep B u) M).2 fun w w' => ?_
    have h4 : ActsOff B (refBlock M w w') := by
      rw [hB.eq_foldr]
      exact actsOff_of_blocks fun A hA => h2 A hA w w'
    exact h4.comm _
  exact h1.symm.trans (regionCE_partCE_of_cover hB 1 β X)

end Cover

/-! ## Removing one copy costs `(t+1)^2` per block -/

section OneCopy

variable (B : Finset (Fin n)) (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Let the insertions `g c : J → I` contain the insertion of `c` into the only copy. Then the quadratic form of the
average over this copy is a part of the squared norm of the contraction along `g`. -/
theorem hsRe_regionTwirl_one_le {I κ S J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype S] [DecidableEq S] [Fintype J] (f : I ≃ (Fin 1 → κ) × S) {ψ : S → J} (hinj : Function.Injective ψ)
    (g : κ → J → I) (hg : ∀ c s, g c (ψ s) = f.symm (fun _ => c, s)) (Y : Matrix I I ℂ) (G : Matrix J J ℂ)
    (hG : ∀ x y, ‖G x y‖ ^ 2 = (Fintype.card κ : ℝ)⁻¹ * ‖∑ c, Y (g c x) (g c y)‖ ^ 2) :
    Rqc.hsRe Y (regionTwirl κ 1 f Y) ≤ hsN G := by
  let E : I ≃ κ × S := f.trans ((constEquiv κ).symm.prodCongr (Equiv.refl S))
  have hE : ∀ c s, E.symm (c, s) = f.symm (fun _ => c, s) := fun _ _ => rfl
  have h1 := hsRe_contraction E E Y (regionTwirl κ 1 f Y) (Fintype.card κ : ℝ)⁻¹ fun c p c' p' => by
    simp only [hE]
    refine (regionTwirl_one_apply f Y (fun _ => c) (fun _ => c') p p').trans ?_
    by_cases hc : c = c'
    · rw [ite_eq_left hc, ite_eq_left hc, mul_one, div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  let e : S × S ↪ J × J := ⟨Prod.map ψ ψ, hinj.prodMap hinj⟩
  calc Rqc.hsRe Y (regionTwirl κ 1 f Y) = ∑ w : S × S, ‖G (e w).1 (e w).2‖ ^ 2 := by
        rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        change _ = ‖G (ψ p) (ψ p')‖ ^ 2
        rw [hG]
        simp only [hE, hg]
    _ = ∑ z ∈ Finset.univ.map e, ‖G z.1 z.2‖ ^ 2 :=
        (Finset.sum_map Finset.univ e fun z : J × J => ‖G z.1 z.2‖ ^ 2).symm
    _ ≤ ∑ z : J × J, ‖G z.1 z.2‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : J × J => ‖G z.1 z.2‖ ^ 2) (Finset.subset_univ _)
          fun z _ _ => sq_nonneg ‖G z.1 z.2‖
    _ = hsN G := (Rqc.hsN_eq_sum_prod _).symm

/-- The configurations outside the region `B` of the first copy, as an index of `contractCopy` with both labels `0`. -/
def firstLabel (s : (Fin t → (↥B → Fin q)) × ((Fin (t + 1) → (↥Bᶜ → Fin q)) × α)) :
    PReg n q t 0 × ContractRef q B t α :=
  ((fun j => (regionSplit B).symm (s.1 j, s.2.1 j.succ), Fin.elim0), (s.2.1 0, (s.2.2, 0)))

omit [Fintype α] [DecidableEq α] in
theorem firstLabel_injective : Function.Injective (firstLabel (q := q) B t α) := by
  intro s s' h
  have h1 : ∀ j, (s.1 j, s.2.1 j.succ) = (s'.1 j, s'.2.1 j.succ) := fun j =>
    (regionSplit B).symm.injective (congrFun (congrArg (fun y => y.1.1) h) j)
  have h2 : s.2.1 0 = s'.2.1 0 := congrArg (fun y => y.2.1) h
  have h3 : s.2.2 = s'.2.2 := congrArg (fun y => y.2.2.1) h
  refine Prod.ext (funext fun j => congrArg Prod.fst (h1 j)) (Prod.ext (funext fun m => ?_) h3)
  exact Fin.cases h2 (fun j => congrArg Prod.snd (h1 j)) m

omit [Fintype α] [DecidableEq α] in
theorem insertCopy_firstLabel (c : ↥B → Fin q) (s : (Fin t → (↥B → Fin q)) × ((Fin (t + 1) → (↥Bᶜ → Fin q)) × α)) :
    insertCopy B t α c (firstLabel B t α s) =
      (firstCopyE (regionCopiesEquiv α (t + 1) B)).symm (fun _ => c, s) := by
  have h1 : (insertCopy B t α c (firstLabel B t α s)).1.1 =
      fun m => (regionSplit B).symm ((Fin.cons c s.1 : Fin (t + 1) → (↥B → Fin q)) m, s.2.1 m) := by
    funext m
    refine Fin.cases ?_ (fun j => ?_) m
    · rw [Fin.cons_zero]
      exact splitCopy_symm_apply_self (regionSplit B) 0 c _
    · rw [Fin.cons_succ]
      refine (splitCopy_symm_apply (regionSplit B) 0 c _ j.succ).trans ?_
      rw [Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
      rfl
  exact Prod.ext (Prod.ext h1 (Subsingleton.elim _ _)) rfl

/-- The quadratic form of the average over `B` in the first copy is one of the terms of `‖contractCopy Y‖²`. -/
theorem hsRe_firstCopy_le (hq : 1 ≤ q) (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    Rqc.hsRe Y (regionTwirl (↥B → Fin q) 1 (firstCopyE (regionCopiesEquiv α (t + 1) B)) Y) ≤
      hsN (contractCopy B t α Y) := by
  have : Nonempty (↥B → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  refine hsRe_regionTwirl_one_le _ (firstLabel_injective B t α) (insertCopy B t α) (insertCopy_firstLabel B t α) Y _
    fun x y => ?_
  rw [contractCopy_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

variable {B t α}

/-- **Removing one copy costs `(t+1)²` per block**, for `Y ⪰ 0` in the range of the averages over the blocks. -/
theorem hsN_le_contractCopy (hq : 1 ≤ q) {L : List (Finset (Fin n))} (hB : BlockCover B L)
    {Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hY : Y.PosSemidef)
    (hfix : ∀ A ∈ L, regionCE (t + 1) 0 α A Y = Y) :
    hsN Y ≤ (((t + 1 : ℕ) : ℝ) ^ 2) ^ nBlocks L * hsN (contractCopy B t α Y) := by
  have h1 := posSemidef_firstCopy_part_sub t α hB.disjoint hY hfix
  have h2 : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 ((Fin t → Reg n q) × α) L) Y =
      regionTwirl (↥B → Fin q) 1 (firstCopyE (regionCopiesEquiv α (t + 1) B)) Y := by
    rw [← pullMap_regionCE_eq_regionTwirl, Rqc.pullMap_apply, Rqc.pullMap_apply, partCE_one_copy_region hB]
  rw [h2] at h1
  have h3 := Rqc.re_trace_mul_nonneg hY h1
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul] at h3
  have h4 := hsRe_firstCopy_le B t α hq Y
  rw [Rqc.hsRe, hY.1.eq] at h4
  have h5 : hsN Y = (Y * Y).trace.re := by
    unfold hsN
    rw [hY.1.eq]
  rw [h5]
  exact (sub_nonneg.1 h3).trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg (sq_nonneg _) _))

end OneCopy

/-! ## The projection to low degree in a region -/

section Projection

variable (s t : ℕ) (B : Finset (Fin n))

/-- The projection to degree at most `s` in the region `B`, on `t` copies and a reference. -/
def regionLow (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  Rqc.lowDegree s ((parRepA t 0 α).comp (regionRep B))

variable {s t B} {α : Type*} [Fintype α] [DecidableEq α]

theorem isHSProjection_regionLow : Rqc.IsHSProjection (regionLow (q := q) s t B α) :=
  Rqc.isHSProjection_lowDegree _

theorem nonempty_region (hq : 1 ≤ q) (B : Finset (Fin n)) : Nonempty (↥B → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩

/-- The projection to low degree fixes the range of the average. -/
theorem regionLow_regionCE (hq : 1 ≤ q) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionLow s t B α (regionCE t 0 α B X) = regionCE t 0 α B X := by
  have := nonempty_region hq B
  have h : regionCE t 0 α B X = Rqc.lowDegree 0 ((parRepA t 0 α).comp (regionRep B)) X :=
    (Rqc.lowDegree_zero _ X).symm
  rw [h]
  exact Rqc.lowDegree_lowDegree_of_le _ (Nat.zero_le s) X

/-- The unitaries on `B` act on `t` copies with degree at most `t`. -/
theorem repDegreeLE_region (B : Finset (Fin n)) (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Rqc.RepDegreeLE ((parRepA (n := n) (q := q) t 0 α).comp (regionRep B)) t := by
  refine Rqc.repDegreeLE_of_entries _ (fun x i => restrictB B (x.1.1 i))
    (fun x y => (∏ i, (1 : Matrix (↥Bᶜ → Fin q) (↥Bᶜ → Fin q) ℂ) (restrictB Bᶜ (x.1.1 i)) (restrictB Bᶜ (y.1.1 i))) *
      (1 : Matrix α α ℂ) x.2 y.2) fun u x y => ?_
  refine (parRepA_zero_apply t (regionRep B u) x y).trans ?_
  have h : ∀ a b : Reg n q, (regionRep B u : Matrix (Reg n q) (Reg n q) ℂ) a b =
      (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) (restrictB B a) (restrictB B b) *
        (1 : Matrix (↥Bᶜ → Fin q) (↥Bᶜ → Fin q) ℂ) (restrictB Bᶜ a) (restrictB Bᶜ b) := fun a b => by
    have h1 := embedRegion_regionSplit_symm B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) (restrictB B a) (restrictB B b)
      (restrictB Bᶜ a) (restrictB Bᶜ b)
    rwa [regionSplit_symm_restrictB, regionSplit_symm_restrictB] at h1
  simp only [h, Finset.prod_mul_distrib, Rqc.tpowι_apply]
  ring

/-- On at most `s` copies every operator has degree at most `s`. -/
theorem regionLow_eq_self (hq : 1 ≤ q) (hts : t ≤ s) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionLow s t B α X = X := by
  have := nonempty_region hq B
  exact Rqc.lowDegree_eq_self_of_repDegreeLE (repDegreeLE_region B t α) hts X

/-- The projection to low degree in `B` commutes with the average over a region inside `B`. -/
theorem regionLow_regionCE_comm {A : Finset (Fin n)} (hA : A ⊆ B)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionLow s t B α (regionCE t 0 α A X) = regionCE t 0 α A (regionLow s t B α X) :=
  Rqc.map_groupTwirl (haar (↥A → Fin q)) (π := (parRepA t 0 α).comp (regionRep A))
    (σ := (parRepA t 0 α).comp (regionRep A)) (regionLow s t B α) (fun v Y => by
      obtain ⟨u, hu⟩ := exists_regionRep_eq_of_subset hA v
      have e : (parRepA t 0 α).comp (regionRep A) v = (parRepA t 0 α).comp (regionRep B) u :=
        congrArg (parRepA t 0 α) hu.symm
      rw [e]
      exact Rqc.lowDegree_conj _ u Y) X

theorem regionLow_partCE_comm {L : List (Finset (Fin n))} (hL : ∀ A ∈ L, A ⊆ B)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionLow s t B α (partCE t α L X) = partCE t α L (regionLow s t B α X) := by
  induction L generalizing X with
  | nil => rfl
  | cons A L ih =>
    rw [siteTw_partCE_cons, ih fun A' hA' => hL A' (List.mem_cons_of_mem _ hA'),
      regionLow_regionCE_comm (hL A List.mem_cons_self), siteTw_partCE_cons]

/-- The projection to low degree after the averages over the blocks of `B` is an orthogonal projection. -/
theorem isHSProjection_regionLow_partCE {L : List (Finset (Fin n))} (hB : BlockCover B L) :
    Rqc.IsHSProjection (regionLow (q := q) s t B α ∘ₗ partCE t α L) := by
  have hF := isCondExp_partCE (q := q) t α hB.disjoint
  have hFs : ∀ X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      ((partCE t α L X)ᴴ * Y).trace = (Xᴴ * partCE t α L Y).trace := fun X Y => by
    rw [← hF.map_conjTranspose, hF.trace_mul]
  have hc := regionLow_partCE_comm (q := q) (s := s) (t := t) (α := α) fun A hA => hB.subset hA
  refine ⟨fun X => ?_, fun X Y => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hc, hF.idem, isHSProjection_regionLow.idem]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, isHSProjection_regionLow.trace_symm, hFs, hc]

/-! ### Multiplication by matrices in the range of the average -/

/-- The map `X ↦ M X N`. -/
def sandwichMap {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := M * X * N
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem sandwichMap_apply {ι : Type*} [Fintype ι] (M N X : Matrix ι ι ℂ) : sandwichMap M N X = M * X * N := rfl

/-- `X ↦ M X N` commutes with conjugation by `U`, if `U` commutes with `M` and `N`. -/
theorem sandwichMap_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {M N U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hM : U * M = M * U) (hN : U * N = N * U) (X : Matrix ι ι ℂ) :
    sandwichMap M N (U * X * Uᴴ) = U * sandwichMap M N X * Uᴴ := by
  have h3 := Rqc.mul_conjTranspose_comm_of_comm hU hN
  rw [sandwichMap_apply, sandwichMap_apply]
  calc M * (U * X * Uᴴ) * N = (M * U) * X * (Uᴴ * N) := by simp only [Matrix.mul_assoc]
    _ = (U * M) * X * (N * Uᴴ) := by rw [hM, h3]
    _ = U * (M * X * N) * Uᴴ := by simp only [Matrix.mul_assoc]

/-- A matrix in the range of the average over `B` commutes with the unitaries on every region `A ⊆ B`. -/
theorem comm_of_regionCE_eq {A : Finset (Fin n)} (hA : A ⊆ B) {M : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hM : regionCE t 0 α B M = M) (v : UG (↥A → Fin q)) :
    ((parRepA t 0 α).comp (regionRep A) v : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) * M =
      M * ((parRepA t 0 α).comp (regionRep A) v : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) := by
  obtain ⟨u, hu⟩ := exists_regionRep_eq_of_subset hA v
  have e : (parRepA t 0 α).comp (regionRep A) v = (parRepA t 0 α).comp (regionRep B) u :=
    congrArg (parRepA t 0 α) hu.symm
  rw [e]
  exact (Rqc.groupTwirl_eq_self_iff (haar (↥B → Fin q))).1 hM u

theorem regionCE_mul_mul {A : Finset (Fin n)} (hA : A ⊆ B) {M N : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hM : regionCE t 0 α B M = M) (hN : regionCE t 0 α B N = N) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionCE t 0 α A (M * X * N) = M * regionCE t 0 α A X * N := by
  have h := Rqc.map_groupTwirl (haar (↥A → Fin q)) (π := (parRepA t 0 α).comp (regionRep A))
    (σ := (parRepA t 0 α).comp (regionRep A)) (sandwichMap M N) (fun v Y => sandwichMap_conj (Subtype.property _)
      (comm_of_regionCE_eq hA hM v) (comm_of_regionCE_eq hA hN v) Y) X
  rw [sandwichMap_apply, sandwichMap_apply] at h
  exact h.symm

theorem regionLow_mul_mul {M N : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hM : regionCE t 0 α B M = M) (hN : regionCE t 0 α B N = N) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionLow s t B α (M * X * N) = M * regionLow s t B α X * N := by
  have h := Rqc.map_lowDegree (s := s) (π := (parRepA t 0 α).comp (regionRep B))
    (σ := (parRepA t 0 α).comp (regionRep B)) (sandwichMap M N) (fun v Y => sandwichMap_conj (Subtype.property _)
      (comm_of_regionCE_eq subset_rfl hM v) (comm_of_regionCE_eq subset_rfl hN v) Y) X
  rw [sandwichMap_apply, sandwichMap_apply] at h
  exact h.symm

theorem partCE_mul_mul {M N : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hM : regionCE t 0 α B M = M) (hN : regionCE t 0 α B N = N) {L : List (Finset (Fin n))} (hL : ∀ A ∈ L, A ⊆ B)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : partCE t α L (M * X * N) = M * partCE t α L X * N := by
  induction L generalizing X with
  | nil => rfl
  | cons A L ih =>
    rw [siteTw_partCE_cons, regionCE_mul_mul (hL A List.mem_cons_self) hM hN,
      ih fun A' hA' => hL A' (List.mem_cons_of_mem _ hA'), siteTw_partCE_cons]

/-! ## The bound for the squared norms -/

/-- On zero copies all averages are the identity. -/
theorem regionCE_zero_copies (A : Finset (Fin n)) (X : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) :
    regionCE 0 0 α A X = X := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have h : ((parRepA 0 0 α).comp (regionRep A) u : Matrix (PReg n q 0 0 × α) (PReg n q 0 0 × α) ℂ) = 1 := by
    ext x y
    refine (parRepA_zero_apply 0 (regionRep A u) x y).trans ?_
    rw [Fin.prod_univ_zero, one_mul]
    have hxy : x = y ↔ x.2 = y.2 := ⟨congrArg Prod.snd, fun h => Prod.ext (Subsingleton.elim _ _) h⟩
    simp only [Matrix.one_apply, hxy]
  rw [h, Matrix.one_mul, Matrix.mul_one]

end Projection

section Bounds

variable {B : Finset (Fin n)} {L : List (Finset (Fin n))} {k s : ℕ}

/-- **All copies, one after the other.** -/
theorem hsN_partCE_le_of_large (hq : 1 ≤ q) (hB : BlockCover B L) (hN : 4 * k ^ 2 ≤ Fintype.card (↥B → Fin q)) (t : ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α], t ≤ k → ∀ {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ},
      Z.PosSemidef → hsN (partCE t α L Z) ≤
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 1) * t) * hsN (regionCE t 0 α B Z) := by
  induction t with
  | zero =>
    intro α _ _ _ Z _
    have h : ∀ L' : List (Finset (Fin n)), partCE 0 α L' Z = Z := by
      intro L'
      induction L' with
      | nil => rfl
      | cons A L' ih => rw [siteTw_partCE_cons, regionCE_zero_copies, ih]
    rw [h, regionCE_zero_copies, Nat.mul_zero, pow_zero, one_mul]
  | succ t ih =>
    intro α _ _ htk Z hZ
    have hF := isCondExp_partCE (q := q) (t + 1) α hB.disjoint
    have h1 := hsN_le_contractCopy hq hB (hF.posSemidef Z hZ) fun A hA =>
      regionCE_partCE (t + 1) α hB.disjoint hA (Finset.Subset.refl A) Z
    rw [contractCopy_partCE B t α (fun A hA => hB.subset hA)] at h1
    have h2 := ih (α := ContractRef q B t α) (Nat.le_of_succ_le htk) (posSemidef_contractCopy B t α hZ)
    rw [← contractCopy_regionCE B t α (Finset.Subset.refl B)] at h2
    have hN' : 4 * (t + 1) ^ 2 ≤ Fintype.card (↥B → Fin q) :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left htk 2)).trans hN
    have h3 := hsN_contractCopy_le hN' ((isCondExp_regionCE (q := q) (t + 1) 0 α B).idem Z)
    set M : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    set h := hsN (regionCE (t + 1) 0 α B Z)
    have h0 : 0 ≤ h := hsN_nonneg _
    have htk' : (t : ℝ) + 1 ≤ k := by exact_mod_cast htk
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hM : M = 2 * k + 1 := by simp only [M]; push_cast; ring
    have hM1 : (t : ℝ) + 3 / 2 ≤ M := by rw [hM]; linarith only [htk', ht0]
    have hM2 : ((t + 1 : ℕ) : ℝ) ≤ M := by rw [hM]; push_cast; linarith only [htk', ht0]
    have hM0 : 0 ≤ M := Nat.cast_nonneg _
    have h4 : (((t + 1 : ℕ) : ℝ) ^ 2) ^ nBlocks L ≤ M ^ (2 * nBlocks L) := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hM2 _
    calc _ ≤ _ := h1
      _ ≤ M ^ (2 * nBlocks L) * (M ^ ((2 * nBlocks L + 1) * t) * (M * h)) := by
          refine mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0 _))) (hsN_nonneg _)
            (pow_nonneg hM0 _)
          exact h3.trans (mul_le_mul_of_nonneg_right hM1 h0)
      _ = M ^ ((2 * nBlocks L + 1) * (t + 1)) * h := by ring

/-- `(m + 1/2)⁻¹ (s + m + 3/2) (2m+1)^(s+1) ≤ (2m+3)^(s+1)`: one factor of the product over the number of copies. -/
theorem copies_factor_le (s m : ℕ) : ((s + m : ℕ) + 3 / 2 : ℝ) * (2 * m + 1) ^ (s + 1) ≤
    (m + 1 / 2) * (2 * (m + 1 : ℕ) + 1) ^ (s + 1) := by
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  have h0 := div_pos two_pos hm
  have h1 := one_add_mul_le_pow (a := 2 / (2 * (m : ℝ) + 1)) (by linarith only [h0]) (s + 1)
  have h2 : (2 * ((m + 1 : ℕ) : ℝ) + 1) = (2 * m + 1) * (1 + 2 / (2 * (m : ℝ) + 1)) := by
    push_cast
    field_simp
    ring
  have h3 : ((s + m : ℕ) + 3 / 2 : ℝ) = (m + 1 / 2) * (1 + ((s + 1 : ℕ) : ℝ) * (2 / (2 * (m : ℝ) + 1))) := by
    push_cast
    field_simp
    ring
  rw [h2, h3, mul_pow]
  have h4 : (0 : ℝ) ≤ (m + 1 / 2) * (2 * m + 1) ^ (s + 1) := by positivity
  calc _ = (m + 1 / 2) * (2 * m + 1) ^ (s + 1) * (1 + ((s + 1 : ℕ) : ℝ) * (2 / (2 * (m : ℝ) + 1))) := by ring
    _ ≤ (m + 1 / 2) * (2 * m + 1) ^ (s + 1) * (1 + 2 / (2 * (m : ℝ) + 1)) ^ (s + 1) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ = _ := by ring

/-- **The bound for `s + m` copies**, for regions with at least `4 k²` configurations. -/
theorem hsN_regionLow_partCE_le_of_large (hq : 1 ≤ q) (hB : BlockCover B L)
    (hN : 4 * k ^ 2 ≤ Fintype.card (↥B → Fin q)) (m : ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α], s + m ≤ k →
      ∀ {Z : Matrix (PReg n q (s + m) 0 × α) (PReg n q (s + m) 0 × α) ℂ}, Z.PosSemidef →
        hsN (regionLow s (s + m) B α (partCE (s + m) α L Z)) ≤
          ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 1) * s) * (2 * m + 1) ^ (s + 1) *
            hsN (regionCE (s + m) 0 α B Z) := by
  induction m with
  | zero =>
    intro α _ _ hk Z hZ
    rw [regionLow_eq_self hq (Nat.add_zero s).le, Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
    exact hsN_partCE_le_of_large hq hB hN (s + 0) hk hZ
  | succ m ih =>
    intro α _ _ hk Z hZ
    have hk' : s + m + 1 ≤ k := hk
    have hN' : 4 * (s + m + 1) ^ 2 ≤ Fintype.card (↥B → Fin q) :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk' 2)).trans hN
    have h1 := le_hsN_contractCopy (t := s + m) (α := α) (show s ≤ s + m + 1 by omega) hN'
      (isHSProjection_regionLow.idem (partCE (s + m + 1) α L Z))
    have h2 : contractCopy B (s + m) α (regionLow s (s + m + 1) B α (partCE (s + m + 1) α L Z)) =
        regionLow s (s + m) B (ContractRef q B (s + m) α)
          (partCE (s + m) (ContractRef q B (s + m) α) L (contractCopy B (s + m) α Z)) := by
      rw [← contractCopy_partCE B (s + m) α (fun A hA => hB.subset hA)]
      exact contractCopy_lowDegree B (s + m) α s _
    rw [h2] at h1
    have h3 := ih (α := ContractRef q B (s + m) α) (Nat.le_of_succ_le hk') (posSemidef_contractCopy B (s + m) α hZ)
    rw [← contractCopy_regionCE B (s + m) α (Finset.Subset.refl B)] at h3
    have h4 := hsN_contractCopy_le hN' ((isCondExp_regionCE (q := q) (s + m + 1) 0 α B).idem Z)
    change hsN (regionLow s (s + m + 1) B α (partCE (s + m + 1) α L Z)) ≤ _ * hsN (regionCE (s + m + 1) 0 α B Z)
    set K : ℝ := ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 1) * s)
    set h := hsN (regionCE (s + m + 1) 0 α B Z)
    set a := hsN (regionLow s (s + m + 1) B α (partCE (s + m + 1) α L Z))
    have hK : 0 ≤ K := pow_nonneg (Nat.cast_nonneg _) _
    have h0 : 0 ≤ h := hsN_nonneg _
    have hP : (0 : ℝ) ≤ (2 * m + 1) ^ (s + 1) := by positivity
    have h5 : ((s + m : ℕ) : ℝ) + 1 / 2 - s = m + 1 / 2 := by push_cast; ring
    rw [h5] at h1
    have h6 : ((m : ℝ) + 1 / 2) * a ≤ (m + 1 / 2) * (K * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (s + 1) * h) := by
      calc ((m : ℝ) + 1 / 2) * a ≤ _ := h1
        _ ≤ _ := h3
        _ ≤ K * (2 * m + 1) ^ (s + 1) * ((((s + m : ℕ) : ℝ) + 3 / 2) * h) :=
            mul_le_mul_of_nonneg_left h4 (mul_nonneg hK hP)
        _ = K * h * ((((s + m : ℕ) : ℝ) + 3 / 2) * (2 * m + 1) ^ (s + 1)) := by ring
        _ ≤ K * h * ((m + 1 / 2) * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (s + 1)) :=
            mul_le_mul_of_nonneg_left (copies_factor_le s m) (mul_nonneg hK h0)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 (by positivity)

variable {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **The cost of the projection to low degree, for squared norms.** -/
theorem hsN_lowDegree_partCE_le (hq : 1 ≤ q) (hs : 1 ≤ s) (hB : BlockCover B L) (htk : t ≤ k)
    {Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (regionLow s t B α (partCE t α L Z)) ≤
      ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 8) * s) * hsN (regionCE t 0 α B Z) := by
  have hM : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * k)
  have h0 := hsN_nonneg (regionCE t 0 α B Z)
  rcases le_or_gt (4 * k ^ 2) (Fintype.card (↥B → Fin q)) with hN | hN
  · rcases le_total t s with hts | hst
    · rw [regionLow_eq_self hq hts]
      refine (hsN_partCE_le_of_large hq hB hN t htk hZ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM ?_) h0)
      exact Nat.mul_le_mul (by omega) hts
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
      refine (hsN_regionLow_partCE_le_of_large hq hB hN m htk hZ).trans (mul_le_mul_of_nonneg_right ?_ h0)
      have h1 : (2 * (m : ℝ) + 1) ^ (s + 1) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (s + 1) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * k + 1)
      refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
      rw [← pow_add]
      refine pow_le_pow_right₀ hM ?_
      have h2 : (2 * nBlocks L + 8) * s = (2 * nBlocks L + 1) * s + 7 * s := by ring
      omega
  · have hF := isCondExp_partCE (q := q) t α hB.disjoint
    set W := partCE t α L Z
    have hW : W.PosSemidef := hF.posSemidef Z hZ
    have h1 : regionCE t 0 α B W = regionCE t 0 α B Z := regionCE_partCE_of_cover hB t α Z
    have hE := isCondExp_regionCE (q := q) t 0 α B
    have h2 : hsN (regionCE t 0 α B Z) = (W * regionCE t 0 α B W).trace.re := by
      have h3 : hsN (regionCE t 0 α B W) = Rqc.hsRe W (regionCE t 0 α B (regionCE t 0 α B W)) :=
        Rqc.hsRe_condExp hE W _
      rw [← h1, h3, hE.idem, Rqc.hsRe, hW.1.eq]
    have h4 : hsN (regionLow s t B α W) = (W * regionLow s t B α W).trace.re := by
      have h5 : hsN (regionLow s t B α W) = Rqc.hsRe W (regionLow s t B α W) :=
        Rqc.hsRe_proj_self isHSProjection_regionLow W
      rw [h5, Rqc.hsRe, hW.1.eq]
    have h6 := (Complex.re_le_norm _).trans
      (Rqc.norm_trace_lowDegree_le (s := s) ((parRepA t 0 α).comp (regionRep B)) hW hW)
    have h7 : (Module.finrank ℂ (Rqc.degreeFun (↥B → Fin q) s) : ℝ) ≤
        ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 8) * s) := by
      have h8 : Fintype.card (↥B → Fin q) ^ (4 * s) ≤ (2 * k + 1) ^ ((2 * nBlocks L + 8) * s) := by
        calc Fintype.card (↥B → Fin q) ^ (4 * s) ≤ ((2 * k + 1) ^ 2) ^ (4 * s) :=
              Nat.pow_le_pow_left (hN.le.trans (by
                have h9 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + (4 * k + 1) := by ring
                omega)) _
          _ = (2 * k + 1) ^ (8 * s) := by rw [← pow_mul]; ring_nf
          _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right s (by omega))
      exact_mod_cast (Rqc.finrank_degreeFun_le_pow (ι := ↥B → Fin q) (k := s)).trans h8
    rw [h4, h2]
    refine h6.trans (mul_le_mul_of_nonneg_right h7 ?_)
    exact Rqc.re_trace_mul_nonneg hW (hE.posSemidef W hW)

/-- **The cost of the projection to low degree, in PSD order.** -/
theorem posDominated_lowDegree_partCE (hq : 1 ≤ q) (hs : 1 ≤ s) (hB : BlockCover B L) (htk : t ≤ k) :
    PosDominated (((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 8) * s)) (regionCE (q := q) t 0 α B)
      (regionLow s t B α ∘ₗ partCE t α L) := by
  have hE := isCondExp_regionCE (q := q) t 0 α B
  have hM : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * k)
  have h1 := one_le_pow₀ (n := (2 * nBlocks L + 8) * s) hM
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ((2 * k + 1 : ℕ) : ℝ) ^ ((2 * nBlocks L + 8) * s) = 1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hbi : ∀ M N X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, regionCE t 0 α B M = M →
      regionCE t 0 α B N = N →
        (regionLow s t B α ∘ₗ partCE t α L) (M * X * N) = M * (regionLow s t B α ∘ₗ partCE t α L) X * N := by
    intro M N X hM hN
    rw [LinearMap.comp_apply, LinearMap.comp_apply, partCE_mul_mul hM hN (fun A hA => hB.subset hA),
      regionLow_mul_mul hM hN]
  rw [hε]
  refine posDominated_of_hsN hE (isHSProjection_regionLow_partCE hB) (fun X => ?_) (fun X => ?_) hbi
    (by linarith only [h1, hε]) fun Y hY => ?_
  · rw [LinearMap.comp_apply, partCE_regionCE_of_cover hB, regionLow_regionCE hq]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, (isCondExp_partCE (q := q) t α hB.disjoint).map_conjTranspose]
    exact Rqc.conjTranspose_lowDegree _ _
  · have h2 := hsN_lowDegree_partCE_le hq hs hB htk hY
    rw [hε] at h2
    rw [LinearMap.comp_apply]
    exact h2

end Bounds

end StrongKDesign

end
