import Mathlib.LinearAlgebra.Matrix.Permutation
import Designs.Weak.Relative.HigherMoments.Merging.RegionDepolariser
import Designs.KCopies.Pairs.Diagrams

/-!
# Relative-error `k`-designs: permutations of the copies

`copyPerm τ` permutes the `t` copies of the register. A matrix that is fixed by the Haar twirl of a region `B` is
a sum over `τ` of `copyPerm τ` times a matrix that is maximally mixed on all copies of `B`, and the terms of such a
sum are almost orthogonal: their overlaps are at most `q ^ (-|B|)` relative to their Hilbert-Schmidt norms.

## Main results

* `exists_eq_sum_copyPerm_mul`: a matrix fixed by `regionCE B` is `∑ τ, copyPerm τ * Z τ` with every `Z τ` fixed by
  the depolariser of all copies of `B`.
* `regionCE_copyPerm_mul`: every region twirl commutes with left multiplication by `copyPerm τ`.
* `cdep_copyPerm`: the depolariser of the copies of `B` turns `copyPerm π` into a multiple of the permutation of
  the copies outside `B`; `copyPermFix_mul_le` bounds the factor by `q ^ (-|B|)` for `π ≠ 1`.
* `abs_hsN_sum_copyPerm_sub_le`: `‖∑ τ, copyPerm τ * W τ‖²` equals `∑ τ, ‖W τ‖²` up to the relative error
  `t! / q ^ |B|`, for `W τ` fixed by the depolariser of the copies of `B`.

## Proof idea

`copyPermOn S τ` permutes the copies of the sites of `S` only, so `copyPerm τ` is the product of `copyPermOn B τ` and
`copyPermOn Bᶜ τ`. The range of the twirl of `B` is spanned by `copyPermOn B τ` times operators on the rest; the
missing factor `copyPermOn Bᶜ τ` is moved into the second operator. For the overlap of two terms, the depolariser is
moved from the matrices `W` to the permutation `π = τ σ⁻¹`. The factor that appears is the fraction of configurations
that are invariant under `π` on `B`. If `π` moves the copy `m`, the values of copy `m` on `B` are determined by the
other copies, so the fraction is at most `q ^ (-|B|)`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## Permutations of the copies -/

/-- The operator that permutes the `t` copies of the register by `τ` and leaves the reference alone. -/
def copyPerm (τ : Equiv.Perm (Fin t)) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  Matrix.of fun x y => if x.1.1 = y.1.1 ∘ τ ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 then 1 else 0

omit [Fintype α] [DecidableEq α] in
/-- The bijection of configurations that permutes the copies of the sites of `S` by `τ`. -/
def copyMove (S : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) : Equiv.Perm (PReg n q t 0 × α) where
  toFun y := ((fun m i => if i ∈ S then y.1.1 (τ m) i else y.1.1 m i, y.1.2), y.2)
  invFun y := ((fun m i => if i ∈ S then y.1.1 (τ⁻¹ m) i else y.1.1 m i, y.1.2), y.2)
  left_inv y := by
    refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) rfl) rfl
    by_cases h : i ∈ S <;> simp [h]
  right_inv y := by
    refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) rfl) rfl
    by_cases h : i ∈ S <;> simp [h]

/-- The operator that permutes the copies of the sites of `S` by `τ`. -/
def copyPermOn (S : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  (copyMove t α S τ)⁻¹.permMatrix ℂ

omit [Fintype α] [DecidableEq α] in
/-- `x` arises from `y` by permuting the copies of the sites of `S` if and only if `x` has the permuted values of `y` on
`S`, the values of `y` off `S`, and the same value on the reference. -/
theorem eq_copyMove_iff (S : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) (x y : PReg n q t 0 × α) :
    x = copyMove t α S τ y ↔ (∀ m, ∀ i ∈ S, x.1.1 m i = y.1.1 (τ m) i) ∧
      (∀ m, ∀ i ∉ S, x.1.1 m i = y.1.1 m i) ∧ x.2 = y.2 := by
  constructor
  · rintro rfl
    refine ⟨fun m i hi => ?_, fun m i hi => ?_, rfl⟩ <;> simp [copyMove, hi]
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) (Subsingleton.elim _ _)) h3
    by_cases hi : i ∈ S
    · simpa [copyMove, hi] using h1 m i hi
    · simpa [copyMove, hi] using h2 m i hi

omit [Fintype α] in
/-- The entry of `copyPermOn S τ` at `(x, y)` is `1` if `x` arises from `y` by permuting the copies of the sites of `S`,
and `0` otherwise. -/
theorem copyPermOn_apply (S : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) (x y : PReg n q t 0 × α) :
    copyPermOn t α S τ x y = if x = copyMove t α S τ y then 1 else 0 := by
  rw [copyPermOn, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  exact if_congr (by rw [Option.mem_some_iff, Equiv.Perm.inv_eq_iff_eq]) rfl rfl

/-- Permuting the copies of some sites preserves the squared norm. -/
theorem hsN_copyPermOn_mul (S : Finset (Fin n)) (τ : Equiv.Perm (Fin t))
    (W : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : hsN (copyPermOn t α S τ * W) = hsN W := by
  rw [copyPermOn, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, hsN_eq_sum, hsN_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (copyMove t α S τ)⁻¹ fun j => ‖W j i‖ ^ 2

omit [Fintype α] in
/-- `copyPerm τ` permutes the copies of all sites. -/
theorem copyPerm_eq_copyPermOn (τ : Equiv.Perm (Fin t)) :
    copyPerm (n := n) (q := q) t α τ = copyPermOn t α Finset.univ τ := by
  ext x y
  rw [copyPermOn_apply, copyPerm, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [eq_copyMove_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨fun m i _ => congrFun (congrFun h1 m) i, fun m i hi => absurd (Finset.mem_univ i) hi, h3⟩
  · rintro ⟨h1, -, h3⟩
    exact ⟨funext fun m => funext fun i => h1 m i (Finset.mem_univ i), Subsingleton.elim _ _, h3⟩

/-- Permuting the copies of all sites after undoing the permutation outside `B` permutes the copies of `B` only. -/
theorem copyPerm_mul_copyPermOn_compl (B : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) :
    copyPerm (q := q) t α τ * copyPermOn t α Bᶜ τ⁻¹ = copyPermOn t α B τ := by
  simp only [copyPerm_eq_copyPermOn, copyPermOn]
  rw [← Matrix.permMatrix_mul, ← _root_.mul_inv_rev]
  congr 2
  refine Equiv.ext fun y => ?_
  refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) rfl) rfl
  by_cases h : i ∈ B <;> simp [copyMove, h]

/-- The product of the adjoint of `copyPerm σ` with `copyPerm τ` is the permutation of the copies by `τ σ⁻¹`. -/
theorem conjTranspose_copyPerm_mul_copyPerm (σ τ : Equiv.Perm (Fin t)) :
    (copyPerm (n := n) (q := q) t α σ)ᴴ * copyPerm t α τ = copyPerm t α (τ * σ⁻¹) := by
  simp only [copyPerm_eq_copyPermOn, copyPermOn]
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, ← _root_.mul_inv_rev]
  congr 2
  rw [inv_mul_eq_iff_eq_mul]
  refine Equiv.ext fun y => ?_
  refine Prod.ext (Prod.ext (funext fun m => funext fun i => ?_) rfl) rfl
  simp [copyMove]

/-- Permuting the copies preserves the squared norm. -/
theorem hsN_copyPerm_mul (τ : Equiv.Perm (Fin t)) (W : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (copyPerm t α τ * W) = hsN W := by
  rw [copyPerm_eq_copyPermOn, hsN_copyPermOn_mul]

/-! ## Region twirls commute with permutations of the copies -/

/-- A permutation of the copies commutes with the same unitary of `R` applied to every copy. -/
theorem inRepCommutant_copyPerm (R : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) :
    Rqc.InRepCommutant ((parRepA (n := n) (q := q) t 0 α).comp (regionRep R)) (copyPerm t α τ) := by
  intro u
  rw [copyPerm_eq_copyPermOn, copyPermOn, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
    PEquiv.toMatrix_toPEquiv_mul]
  ext x y
  show (parRep t 0 (embedRegion R u.1) ⊗ₖ (1 : Matrix α α ℂ)) x (copyMove t α Finset.univ τ y) =
    (parRep t 0 (embedRegion R u.1) ⊗ₖ (1 : Matrix α α ℂ)) ((copyMove t α Finset.univ τ).symm x) y
  simp only [kroneckerMap_apply, parRep, Matrix.of_apply, copyMove, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Finset.mem_univ, ite_true]
  congr 2
  rw [← Equiv.prod_comp τ (fun m => embedRegion R u.1 (fun i => x.1.1 (τ⁻¹ m) i) (y.1.1 m))]
  simp

/-- **Region twirls commute with permutations of the copies**: `E_R (Π_τ X) = Π_τ (E_R X)`. -/
theorem regionCE_copyPerm_mul (R : Finset (Fin n)) (τ : Equiv.Perm (Fin t))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionCE t 0 α R (copyPerm t α τ * X) = copyPerm t α τ * regionCE t 0 α R X :=
  Rqc.groupTwirl_mul_left _ (inRepCommutant_copyPerm t α R τ) X

/-! ## The depolariser of the copies of a region -/

omit [Fintype α] [DecidableEq α] in
/-- The entries of `cdep` on all copies of `B`. -/
theorem cdep_univ_apply (B : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (x y : PReg n q t 0 × α) :
    cdep t α (Finset.univ ×ˢ B) X x y = if ∀ m, ∀ i ∈ B, x.1.1 m i = y.1.1 m i then
      ((Fintype.card (Fin t × Fin n → Fin q) : ℂ))⁻¹ * ∑ a : Fin t × Fin n → Fin q,
        X ((fun m i => if i ∈ B then a (m, i) else x.1.1 m i, x.1.2), x.2)
          ((fun m i => if i ∈ B then a (m, i) else y.1.1 m i, y.1.2), y.2) else 0 := by
  show (if ∀ z ∈ Finset.univ ×ˢ B, x.1.1 z.1 z.2 = y.1.1 z.1 z.2 then _ else _) = _
  refine if_congr ?_ ?_ rfl
  · simp [Prod.forall]
  · refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    show X ((fun m i => if (m, i) ∈ Finset.univ ×ˢ B then a (m, i) else x.1.1 m i, x.1.2), x.2)
      ((fun m i => if (m, i) ∈ Finset.univ ×ˢ B then a (m, i) else y.1.1 m i, y.1.2), y.2) = _
    simp only [Finset.mem_product, Finset.mem_univ, true_and]

/-- The number of configurations of all cells is not zero. -/
theorem card_cells_ne_zero (hq : 1 ≤ q) : (Fintype.card (Fin t × Fin n → Fin q) : ℂ) ≠ 0 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

variable {t α} in
omit [Fintype α] [DecidableEq α] in
/-- An operator of the form `1_B ⊗ Z` is fixed by the depolariser of the copies of `B`. -/
theorem FixesOn.cdep_univ_eq (hq : 1 ≤ q) {B : Finset (Fin n)}
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : FixesOn t 0 α B X) :
    cdep t α (Finset.univ ×ˢ B) X = X := by
  ext x y
  rw [cdep_univ_apply]
  split_ifs with h
  · have hxy : AgreeOnP t 0 α B x y := ⟨h, fun j => j.elim0⟩
    have hterm : ∀ a : Fin t × Fin n → Fin q,
        X ((fun m i => if i ∈ B then a (m, i) else x.1.1 m i, x.1.2), x.2)
          ((fun m i => if i ∈ B then a (m, i) else y.1.1 m i, y.1.2), y.2) = X x y := by
      intro a
      refine hX.dep _ _ _ _ ⟨fun m i hi => ?_, fun j => j.elim0⟩ hxy ⟨fun m i hi => ?_, fun j => j.elim0, rfl⟩
        ⟨fun m i hi => ?_, fun j => j.elim0, rfl⟩ <;> simp [hi]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (card_cells_ne_zero t hq)]
  · exact (hX.eq_zero fun h' => h h'.1).symm

omit [Fintype α] in
/-- A permutation of the copies of the sites outside `B` acts as the identity on `B`. -/
theorem fixesOn_copyPermOn_compl (B : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) :
    FixesOn t 0 α B (copyPermOn (q := q) t α Bᶜ τ) where
  supp x y h := by
    have h' : x = copyMove t α Bᶜ τ y := by
      by_contra hn
      exact h (by rw [copyPermOn_apply, ite_eq_right hn])
    rw [eq_copyMove_iff] at h'
    exact ⟨fun m i hi => h'.2.1 m i (by simpa using hi), fun j => j.elim0⟩
  dep x y x₁ y₁ h h₁ hx hy := by
    rw [copyPermOn_apply, copyPermOn_apply]
    refine if_congr ?_ rfl rfl
    rw [eq_copyMove_iff, eq_copyMove_iff, hx.2.2, hy.2.2]
    refine and_congr (forall_congr' fun m => forall_congr' fun i => forall_congr' fun hi => ?_)
      (and_congr_left fun _ => iff_of_true (fun m i hi => h.1 m i (by simpa using hi))
        fun m i hi => h₁.1 m i (by simpa using hi))
    have hi' : i ∉ B := by simpa using hi
    rw [hx.1 m i hi', hy.1 (τ m) i hi']

/-! ## The range of a region twirl -/

/-- The permutation of the slots of the mixed register without conjugate copies that belongs to `copyPermOn τ`. -/
def slotPerm : Equiv.Perm (Fin t) ≃ Equiv.Perm (Fin t ⊕ Fin 0) :=
  (Equiv.inv (Equiv.Perm (Fin t))).trans (Equiv.sumEmpty (Fin t) (Fin 0)).symm.permCongr

/-- `slotPerm τ` moves the slot `m` to `τ⁻¹ m`. -/
theorem slotPerm_inl (τ : Equiv.Perm (Fin t)) (m : Fin t) : slotPerm t τ (Sum.inl m) = Sum.inl (τ⁻¹ m) := by
  simp [slotPerm, Equiv.permCongr_apply]

omit [Fintype α] in
/-- The permutation operator of the slots, applied on the region `B`, is the permutation of the copies of `B` by `τ`. -/
theorem locOp_mixedPermOp_slotPerm (B : Finset (Fin n)) (τ : Equiv.Perm (Fin t)) :
    locOp (q := q) t 0 α B (Rqc.Weingarten.mixedPermOp (q ^ B.card) (slotPerm t τ)) = copyPermOn t α B τ := by
  have hB : ∀ u v : StrongDesign.Reg n q, regionFinEquiv B (restrictB B u) = regionFinEquiv B (restrictB B v) ↔
      ∀ i ∈ B, u i = v i := fun u v => by
    rw [(regionFinEquiv B).apply_eq_iff_eq]
    simp only [restrictB, funext_iff, Subtype.forall]
  ext x y
  rw [locOp_apply]
  simp only [copyPermOn_apply, Matrix.of_apply, Rqc.Weingarten.mixedPermOp]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [eq_copyMove_iff]
  have key : (Sum.elim (regionMixedEquiv B t 0 α y).1.1 (regionMixedEquiv B t 0 α x).1.2 =
      Sum.elim (regionMixedEquiv B t 0 α x).1.1 (regionMixedEquiv B t 0 α y).1.2 ∘ slotPerm t τ) ↔
      ∀ m, ∀ i ∈ B, x.1.1 m i = y.1.1 (τ m) i := by
    constructor
    · intro h m
      have h1 := congrFun h (Sum.inl (τ m))
      rw [Function.comp_apply, slotPerm_inl, show τ⁻¹ (τ m) = m from τ.symm_apply_apply m] at h1
      exact (hB _ _).1 h1.symm
    · intro h
      funext s
      rcases s with m | j
      · rw [Function.comp_apply, slotPerm_inl]
        refine ((hB _ _).2 fun i hi => ?_).symm
        have := h (τ⁻¹ m) i hi
        rwa [show τ (τ⁻¹ m) = m from τ.apply_symm_apply m] at this
      · exact j.elim0
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.1, h1.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, fun j => j.elim0, h3⟩, h1⟩

/-- **The range of the twirl of a region `B`**: a matrix fixed by `regionCE B` is a sum, over the permutations `τ` of
the copies, of `copyPerm τ` times a matrix that is maximally mixed on all copies of `B`. -/
theorem exists_eq_sum_copyPerm_mul (hq : 1 ≤ q) {B : Finset (Fin n)}
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hX : regionCE t 0 α B X = X) :
    ∃ Z : Equiv.Perm (Fin t) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      X = ∑ τ, copyPerm t α τ * Z τ ∧ ∀ τ, cdep t α (Finset.univ ×ˢ B) (Z τ) = Z τ := by
  obtain ⟨C, hC⟩ := regionCE_eq_sum_locOp_mul_specOp t 0 α B X
  refine ⟨fun τ => copyPermOn t α Bᶜ τ⁻¹ * specOp t 0 α B (C (slotPerm t τ)), ?_, fun τ => ?_⟩
  · rw [hX] at hC
    rw [hC, ← Equiv.sum_comp (slotPerm t)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Matrix.mul_assoc, copyPerm_mul_copyPermOn_compl, locOp_mixedPermOp_slotPerm]
  · have h1 := (fixesOn_copyPermOn_compl (q := q) t α B τ⁻¹).cdep_univ_eq hq
    have h2 := (fixesOn_specOp t 0 α B (C (slotPerm t τ))).cdep_univ_eq hq
    have h := (isCondExp_cdep t α hq (Finset.univ ×ˢ B)).mul_left (copyPermOn t α Bᶜ τ⁻¹)
      (specOp t 0 α B (C (slotPerm t τ)))
    rwa [h1, h2] at h

/-! ## Overlaps of different permutations -/

/-- The configurations of all cells whose values on `B` are invariant under the permutation `π` of the copies. -/
def copyPermFix (q : ℕ) (B : Finset (Fin n)) (π : Equiv.Perm (Fin t)) : Finset (Fin t × Fin n → Fin q) :=
  Finset.univ.filter fun a => ∀ m, ∀ i ∈ B, a (m, i) = a (π m, i)

omit [Fintype α] in
/-- The depolariser of the copies of `B` turns `copyPerm π` into the permutation of the copies outside `B`, times the
fraction of configurations that are invariant under `π` on `B`. -/
theorem cdep_copyPerm (B : Finset (Fin n)) (π : Equiv.Perm (Fin t)) :
    cdep (q := q) t α (Finset.univ ×ˢ B) (copyPerm t α π) =
      (((Fintype.card (Fin t × Fin n → Fin q) : ℂ))⁻¹ * ((copyPermFix t q B π).card : ℂ)) •
        copyPermOn t α Bᶜ π := by
  ext x y
  rw [cdep_univ_apply, Matrix.smul_apply, smul_eq_mul]
  have hmem : ∀ i, i ∈ Bᶜ ↔ i ∉ B := fun i => Finset.mem_compl
  by_cases h : ∀ m, ∀ i ∈ B, x.1.1 m i = y.1.1 m i
  · rw [ite_eq_left h, mul_assoc]
    congr 1
    by_cases hxy : x = copyMove t α Bᶜ π y
    · have h1 : copyPermOn t α Bᶜ π x y = 1 := by rw [copyPermOn_apply, ite_eq_left hxy]
      rw [h1, mul_one, copyPermFix, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [eq_copyMove_iff] at hxy
      rw [copyPerm, Matrix.of_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine if_congr ⟨fun h' m i hi => ?_, fun h' => ⟨?_, Subsingleton.elim _ _, hxy.2.2⟩⟩ rfl rfl
      · simpa [hi] using congrFun (congrFun h'.1 m) i
      · funext m i
        by_cases hi : i ∈ B
        · simpa [hi] using h' m i hi
        · simpa [hi] using hxy.1 m i ((hmem i).2 hi)
    · have h1 : copyPermOn t α Bᶜ π x y = 0 := by rw [copyPermOn_apply, ite_eq_right hxy]
      rw [h1, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [copyPerm, Matrix.of_apply, ite_eq_right]
      rintro ⟨h2, -, h3⟩
      refine hxy ((eq_copyMove_iff t α Bᶜ π x y).2 ⟨fun m i hi => ?_, fun m i hi => ?_, h3⟩)
      · simpa [(hmem i).1 hi] using congrFun (congrFun h2 m) i
      · exact h m i (by simpa using hi)
  · have h1 : copyPermOn t α Bᶜ π x y = 0 := by
      have hxy : x ≠ copyMove t α Bᶜ π y := fun hxy =>
        h fun m i hi => ((eq_copyMove_iff t α Bᶜ π x y).1 hxy).2.1 m i (by simpa using hi)
      rw [copyPermOn_apply, ite_eq_right hxy]
    rw [ite_eq_right h, h1, mul_zero]

/-- If `π` moves a copy, at most the fraction `q ^ (-|B|)` of all configurations is invariant under `π` on `B`. -/
theorem copyPermFix_mul_le (B : Finset (Fin n)) {π : Equiv.Perm (Fin t)} (hπ : π ≠ 1) :
    (copyPermFix t q B π).card * q ^ B.card ≤ Fintype.card (Fin t × Fin n → Fin q) := by
  obtain ⟨m₀, hm⟩ : ∃ m, π m ≠ m := by
    by_contra h
    push Not at h
    exact hπ (Equiv.ext h)
  have hc : (Finset.univ : Finset (↥B → Fin q)).card = q ^ B.card := by simp
  rw [← hc, ← Finset.card_product, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun p z => if h : z.1 = m₀ ∧ z.2 ∈ B then p.2 ⟨z.2, h.2⟩ else p.1 z) (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
  have ha := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
  have ha' := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
  have hoff : ∀ z : Fin t × Fin n, ¬(z.1 = m₀ ∧ z.2 ∈ B) → a z = a' z := fun z hz => by
    simpa only [dite_eq_right hz] using congrFun heq z
  refine Prod.ext (funext fun z => ?_) (funext fun i => ?_)
  · by_cases hz : z.1 = m₀ ∧ z.2 ∈ B
    · obtain ⟨m, i⟩ := z
      obtain ⟨rfl, hi⟩ := hz
      show a (m, i) = a' (m, i)
      exact (ha m i hi).trans ((hoff (π m, i) fun h => hm h.1).trans (ha' m i hi).symm)
    · exact hoff z hz
  · have h := congrFun heq (m₀, (i : Fin n))
    simpa using h

/-- **Different permutations of the copies are almost orthogonal** on matrices that are maximally mixed on the copies
of `B`: the overlap is at most `q ^ (-|B|)` times the product of the norms. -/
theorem abs_re_trace_copyPerm_le (hq : 2 ≤ q) {B : Finset (Fin n)} {σ τ : Equiv.Perm (Fin t)} (hne : σ ≠ τ)
    {W W' : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hW : cdep t α (Finset.univ ×ˢ B) W = W) (hW' : cdep t α (Finset.univ ×ˢ B) W' = W') :
    |((copyPerm t α σ * W)ᴴ * (copyPerm t α τ * W')).trace.re| ≤
      ((q : ℝ) ^ B.card)⁻¹ * (hsNorm W * hsNorm W') := by
  have hq1 : 1 ≤ q := by omega
  have hE := isCondExp_cdep (q := q) t α hq1 (Finset.univ ×ˢ B)
  have hπ : τ * σ⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h).symm
  have hM : cdep t α (Finset.univ ×ˢ B) (W' * Wᴴ) = W' * Wᴴ := by
    have h := hE.mul_left W' Wᴴ
    rwa [hW', hE.map_conjTranspose, hW] at h
  set D := Fintype.card (Fin t × Fin n → Fin q) with hD
  set N := (copyPermFix t q B (τ * σ⁻¹)).card with hN
  have htr : ((copyPerm t α σ * W)ᴴ * (copyPerm t α τ * W')).trace =
      (((D : ℝ)⁻¹ * (N : ℝ) : ℝ) : ℂ) * (Wᴴ * (copyPermOn t α Bᶜ (τ * σ⁻¹) * W')).trace := by
    calc ((copyPerm t α σ * W)ᴴ * (copyPerm t α τ * W')).trace
        = (Wᴴ * ((copyPerm t α σ)ᴴ * copyPerm t α τ * W')).trace := by
          rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (copyPerm t α (τ * σ⁻¹) * (W' * Wᴴ)).trace := by
          rw [conjTranspose_copyPerm_mul_copyPerm, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (cdep t α (Finset.univ ×ˢ B) (copyPerm t α (τ * σ⁻¹)) * (W' * Wᴴ)).trace := by
          rw [hE.trace_mul, hM]
      _ = _ := by
          rw [cdep_copyPerm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
            Matrix.trace_mul_comm _ Wᴴ]
          push_cast
          rfl
  have hc : (D : ℝ)⁻¹ * (N : ℝ) ≤ ((q : ℝ) ^ B.card)⁻¹ := by
    have hq0 : (0 : ℝ) < (q : ℝ) ^ B.card := pow_pos (by exact_mod_cast hq1) _
    have hD0 : (0 : ℝ) < D := by
      have h0 := card_cells_ne_zero (n := n) t hq1
      exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 h0)
    have h1 : (N : ℝ) * (q : ℝ) ^ B.card ≤ D := by exact_mod_cast copyPermFix_mul_le (q := q) t B hπ
    rw [inv_mul_eq_div, div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hq0]
    exact h1
  have hcs := abs_re_trace_le W (copyPermOn t α Bᶜ (τ * σ⁻¹) * W')
  have hn : hsNorm (copyPermOn t α Bᶜ (τ * σ⁻¹) * W') = hsNorm W' := by
    rw [hsNorm, hsN_copyPermOn_mul, hsNorm]
  rw [hn] at hcs
  rw [htr, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul hc hcs (abs_nonneg _) (by positivity)

/-- **Almost Pythagoras**: for matrices `W τ` that are maximally mixed on the copies of `B`, the squared norm of
`∑ τ, copyPerm τ * W τ` is the sum of the squared norms of the `W τ`, up to the relative error `t! / q ^ |B|`. -/
theorem abs_hsN_sum_copyPerm_sub_le (hq : 2 ≤ q) {B : Finset (Fin n)}
    {W : Equiv.Perm (Fin t) → Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hW : ∀ τ, cdep t α (Finset.univ ×ˢ B) (W τ) = W τ) :
    |hsN (∑ τ, copyPerm t α τ * W τ) - ∑ τ, hsN (W τ)| ≤
      (t.factorial : ℝ) / (q : ℝ) ^ B.card * ∑ τ, hsN (W τ) := by
  set f : Equiv.Perm (Fin t) → Equiv.Perm (Fin t) → ℝ := fun σ τ =>
    ((copyPerm t α σ * W σ)ᴴ * (copyPerm t α τ * W τ)).trace.re with hf
  have hexp : hsN (∑ τ, copyPerm t α τ * W τ) = ∑ σ, ∑ τ, f σ τ := by
    rw [hsN, conjTranspose_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  have hdiag : ∀ σ, f σ σ = hsN (W σ) := fun σ => hsN_copyPerm_mul t α σ (W σ)
  have hterm : ∀ σ τ, |f σ τ - if σ = τ then hsN (W σ) else 0| ≤
      ((q : ℝ) ^ B.card)⁻¹ * (hsNorm (W σ) * hsNorm (W τ)) := by
    intro σ τ
    by_cases h : σ = τ
    · subst h
      rw [ite_eq_left rfl, hdiag, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
    · rw [ite_eq_right h, sub_zero]
      exact abs_re_trace_copyPerm_le t α hq h (hW σ) (hW τ)
  have hsplit : hsN (∑ τ, copyPerm t α τ * W τ) - ∑ τ, hsN (W τ) =
      ∑ σ, ∑ τ, (f σ τ - if σ = τ then hsN (W σ) else 0) := by
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsq : (∑ τ, hsNorm (W τ)) ^ 2 ≤ (t.factorial : ℝ) * ∑ τ, hsN (W τ) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Equiv.Perm (Fin t))))
      (f := fun τ => hsNorm (W τ))
    simpa only [hsNorm_sq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
  rw [hsplit]
  calc |∑ σ, ∑ τ, (f σ τ - if σ = τ then hsN (W σ) else 0)|
      ≤ ∑ σ, ∑ τ, ((q : ℝ) ^ B.card)⁻¹ * (hsNorm (W σ) * hsNorm (W τ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => hterm σ τ))
    _ = ((q : ℝ) ^ B.card)⁻¹ * (∑ τ, hsNorm (W τ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ((q : ℝ) ^ B.card)⁻¹ * ((t.factorial : ℝ) * ∑ τ, hsN (W τ)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end StrongKDesign

end
