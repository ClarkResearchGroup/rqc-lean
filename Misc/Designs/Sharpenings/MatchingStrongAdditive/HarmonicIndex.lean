import Designs.KCopies.Step5OneUnitaryOrTwo.Detect
import Designs.KCopies.Step6DefectShrinks.SmallWeight
import Misc.Designs.Sharpenings.MatchingStrongAdditive.PartialTranspose
import RqcLean.Haar.Weingarten.FirstCopyTwirl

/-!
# The Haar average of a harmonic state is close to the maximally mixed state

For a harmonic state without a reference the relative entropy of its global twirl to the maximally mixed state is at most a
constant that does not depend on `n`. First the forward and the conjugate copies are twirled independently. This costs a
multiple of the Bell defect on all sites, which is of order `q^(-2n)`. Then the twirl of `t` copies has index at most `(t!)²`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak Rqc.Weingarten

/-! ## Operators on one factor of a product index -/

section CopOp

variable {I A B S T : Type}

/-- The operator `m ⊗ 1` for the decomposition `e` of the index. -/
def copOp [DecidableEq T] (e : I ≃ A × T) (m : Matrix A A ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => m (e x).1 (e y).1 * (if (e x).2 = (e y).2 then 1 else 0)

/-- The operator `1 ⊗ h` for the decomposition `e` of the index. -/
def specMat [DecidableEq A] (e : I ≃ A × T) (h : Matrix T T ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y => h (e x).2 (e y).2 * (if (e x).1 = (e y).1 then 1 else 0)

/-- The matrix unit at `(a, b)`. -/
def unitAt [DecidableEq A] (a b : A) : Matrix A A ℂ := Matrix.of fun x y => if x = a ∧ y = b then 1 else 0

theorem copOp_apply [DecidableEq T] (e : I ≃ A × T) (m : Matrix A A ℂ) (x y : I) :
    copOp e m x y = m (e x).1 (e y).1 * (if (e x).2 = (e y).2 then 1 else 0) := rfl

theorem specMat_apply [DecidableEq A] (e : I ≃ A × T) (h : Matrix T T ℂ) (x y : I) :
    specMat e h x y = h (e x).2 (e y).2 * (if (e x).1 = (e y).1 then 1 else 0) := rfl

theorem unitAt_apply [DecidableEq A] (a b x y : A) : unitAt a b x y = if x = a ∧ y = b then 1 else 0 := rfl

theorem copOp_mul_specMat [Fintype I] [DecidableEq A] [DecidableEq T] (e : I ≃ A × T) (m : Matrix A A ℂ)
    (h : Matrix T T ℂ) (x y : I) :
    (copOp e m * specMat e h) x y = m (e x).1 (e y).1 * h (e x).2 (e y).2 := by
  obtain ⟨z, hz⟩ : ∃ z, e z = ((e y).1, (e x).2) := ⟨e.symm ((e y).1, (e x).2), e.apply_symm_apply _⟩
  have h1 : (e z).1 = (e y).1 := by rw [hz]
  have h2 : (e x).2 = (e z).2 := by rw [hz]
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single z (fun w _ hw => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
  · rw [copOp_apply, specMat_apply]
    by_cases h3 : (e x).2 = (e w).2
    · have h4 : ¬(e w).1 = (e y).1 := fun h4 => hw (e.injective (by
        rw [hz]
        exact Prod.ext h4 h3.symm))
      rw [ite_eq_right h4, mul_zero, mul_zero]
    · rw [ite_eq_right h3, mul_zero, zero_mul]
  · rw [copOp_apply, specMat_apply, ite_eq_left h1, ite_eq_left h2, mul_one, mul_one, h1, ← h2]

theorem specMat_mul_copOp [Fintype I] [DecidableEq A] [DecidableEq T] (e : I ≃ A × T) (m : Matrix A A ℂ)
    (h : Matrix T T ℂ) (x y : I) :
    (specMat e h * copOp e m) x y = m (e x).1 (e y).1 * h (e x).2 (e y).2 := by
  obtain ⟨z, hz⟩ : ∃ z, e z = ((e x).1, (e y).2) := ⟨e.symm ((e x).1, (e y).2), e.apply_symm_apply _⟩
  have h1 : (e x).1 = (e z).1 := by rw [hz]
  have h2 : (e z).2 = (e y).2 := by rw [hz]
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single z (fun w _ hw => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
  · rw [copOp_apply, specMat_apply]
    by_cases h3 : (e x).1 = (e w).1
    · have h4 : ¬(e w).2 = (e y).2 := fun h4 => hw (e.injective (by
        rw [hz]
        exact Prod.ext h3.symm h4))
      rw [ite_eq_right h4, mul_zero, mul_zero]
    · rw [ite_eq_right h3, mul_zero, zero_mul]
  · rw [copOp_apply, specMat_apply, ite_eq_left h1, ite_eq_left h2, mul_one, mul_one, h2, ← h1]
    exact mul_comm _ _

theorem copOp_specMat_comm [Fintype I] [DecidableEq A] [DecidableEq T] (e : I ≃ A × T) (m : Matrix A A ℂ)
    (h : Matrix T T ℂ) :
    copOp e m * specMat e h = specMat e h * copOp e m := by
  ext x y
  rw [copOp_mul_specMat, specMat_mul_copOp]

/-- The exchange of the first two factors. -/
def swapMid (A B S : Type) : A × (B × S) ≃ B × (A × S) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first two factors as one factor. -/
def joinTwo (A B S : Type) : A × (B × S) ≃ (A × B) × S where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem ite_pair_eq [DecidableEq A] [DecidableEq B] (a b : A) (c d : B) :
    (if (a, c) = (b, d) then (1 : ℂ) else 0) = (if a = b then 1 else 0) * (if c = d then 1 else 0) := by
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]

/-- An operator on the second factor as an operator on the spectator of the first one. -/
theorem copOp_swapMid [DecidableEq A] [DecidableEq S] (e : I ≃ A × (B × S)) (m : Matrix B B ℂ) :
    copOp (e.trans (swapMid A B S)) m =
    specMat e (Matrix.of fun s s' => m s.1 s'.1 * (if s.2 = s'.2 then 1 else 0)) := by
  ext x y
  have h := ite_pair_eq (e x).1 (e y).1 (e x).2.2 (e y).2.2
  change m (e x).2.1 (e y).2.1 * (if ((e x).1, (e x).2.2) = ((e y).1, (e y).2.2) then (1 : ℂ) else 0) =
    m (e x).2.1 (e y).2.1 * (if (e x).2.2 = (e y).2.2 then 1 else 0) * (if (e x).1 = (e y).1 then 1 else 0)
  rw [h]
  ring

theorem copOp_swapMid_comm [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq S] (e : I ≃ A × (B × S))
    (m : Matrix A A ℂ) (m' : Matrix B B ℂ) :
    copOp e m * copOp (e.trans (swapMid A B S)) m' = copOp (e.trans (swapMid A B S)) m' * copOp e m := by
  rw [copOp_swapMid, copOp_specMat_comm]

theorem copOp_mul_copOp_swapMid [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq S] (e : I ≃ A × (B × S))
    (m : Matrix A A ℂ) (m' : Matrix B B ℂ) (x y : I) :
    (copOp e m * copOp (e.trans (swapMid A B S)) m') x y =
      m (e x).1 (e y).1 * (m' (e x).2.1 (e y).2.1 * (if (e x).2.2 = (e y).2.2 then 1 else 0)) := by
  rw [copOp_swapMid, copOp_mul_specMat, Matrix.of_apply]

theorem unitAt_mul_unitAt [DecidableEq A] [DecidableEq B] (a b : A × B) (x y : A) (x' y' : B) :
    unitAt a.1 b.1 x y * unitAt a.2 b.2 x' y' = if (x, x') = a ∧ (y, y') = b then 1 else 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [unitAt_apply, Prod.mk.injEq]
  by_cases h1 : x = a1 <;> by_cases h2 : y = b1 <;> by_cases h3 : x' = a2 <;> by_cases h4 : y' = b2 <;>
    simp [h1, h2, h3, h4]

/-- An operator on two factors is a combination of products of operators on one factor. -/
theorem copOp_joinTwo_eq_sum [Fintype I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq S]
    (e : I ≃ A × (B × S)) (m : Matrix (A × B) (A × B) ℂ) :
    copOp (e.trans (joinTwo A B S)) m = ∑ a, ∑ b, m a b •
      (copOp e (unitAt a.1 b.1) * copOp (e.trans (swapMid A B S)) (unitAt a.2 b.2)) := by
  ext x y
  have h : ∀ a b : A × B, (m a b • (copOp e (unitAt a.1 b.1) * copOp (e.trans (swapMid A B S)) (unitAt a.2 b.2))) x y =
      m a b * ((if ((e x).1, (e x).2.1) = a ∧ ((e y).1, (e y).2.1) = b then 1 else 0) *
        (if (e x).2.2 = (e y).2.2 then 1 else 0)) := fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, copOp_mul_copOp_swapMid, ← mul_assoc (unitAt a.1 b.1 _ _), unitAt_mul_unitAt]
  simp only [Matrix.sum_apply, h]
  refine Eq.symm ((Finset.sum_eq_single ((e x).1, (e x).2.1) (fun a _ ha => ?_)
    (fun hn => absurd (Finset.mem_univ _) hn)).trans
      ((Finset.sum_eq_single ((e y).1, (e y).2.1) (fun b _ hb => ?_)
        (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_))
  · refine Finset.sum_eq_zero fun b _ => ?_
    have h1 : ¬(((e x).1, (e x).2.1) = a ∧ ((e y).1, (e y).2.1) = b) := fun h1 => ha h1.1.symm
    rw [ite_eq_right h1, zero_mul, mul_zero]
  · have h1 : ¬(((e x).1, (e x).2.1) = ((e x).1, (e x).2.1) ∧ ((e y).1, (e y).2.1) = b) := fun h1 => hb h1.2.symm
    rw [ite_eq_right h1, zero_mul, mul_zero]
  · have h1 : ((e x).1, (e x).2.1) = ((e x).1, (e x).2.1) ∧ ((e y).1, (e y).2.1) = ((e y).1, (e y).2.1) := ⟨rfl, rfl⟩
    rw [ite_eq_left h1, one_mul]
    rfl

/-- A matrix that commutes with the operators on each of two factors commutes with the operators on both. -/
theorem comm_copOp_joinTwo [Fintype I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq S]
    (e : I ≃ A × (B × S)) {W : Matrix I I ℂ}
    (h1 : ∀ m, W * copOp e m = copOp e m * W)
    (h2 : ∀ m, W * copOp (e.trans (swapMid A B S)) m = copOp (e.trans (swapMid A B S)) m * W)
    (m : Matrix (A × B) (A × B) ℂ) :
    W * copOp (e.trans (joinTwo A B S)) m = copOp (e.trans (joinTwo A B S)) m * W := by
  rw [copOp_joinTwo_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- A matrix that commutes with all matrices is a multiple of the identity. -/
theorem eq_smul_one_of_comm [Fintype I] [DecidableEq I] {W : Matrix I I ℂ} (h : ∀ M : Matrix I I ℂ, W * M = M * W) :
    W = (W.trace / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ) := by
  have h1 : ∀ i j x y : I, (if y = j then W x i else 0) = (if x = i then W j y else 0) := by
    intro i j x y
    have e1 : (W * unitAt i j) x y = if y = j then W x i else 0 := by
      rw [Matrix.mul_apply]
      refine (Finset.sum_eq_single i (fun z _ hz => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
      · rw [unitAt_apply, ite_eq_right (show ¬(z = i ∧ y = j) from fun h => hz h.1), mul_zero]
      · rw [unitAt_apply]
        by_cases hy : y = j <;> simp [hy]
    have e2 : (unitAt i j * W) x y = if x = i then W j y else 0 := by
      rw [Matrix.mul_apply]
      refine (Finset.sum_eq_single j (fun z _ hz => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
      · rw [unitAt_apply, ite_eq_right (show ¬(x = i ∧ z = j) from fun h => hz h.2), zero_mul]
      · rw [unitAt_apply]
        by_cases hx : x = i <;> simp [hx]
    rw [← e1, ← e2, h]
  have hd : ∀ i j : I, W i i = W j j := fun i j => by simpa using h1 i j i j
  have h0 : ∀ i j : I, i ≠ j → W i j = 0 := fun i j hij => by
    have h2 := h1 i i i j
    rw [ite_eq_right hij.symm] at h2
    simpa using h2.symm
  ext i j
  have hc : (Fintype.card I : ℂ) ≠ 0 := by
    have : Nonempty I := ⟨i⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ht : W.trace = (Fintype.card I : ℂ) * W i i := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_congr rfl fun j _ => hd j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Matrix.smul_apply, smul_eq_mul, ht, mul_div_cancel_left₀ _ hc]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
  · rw [Matrix.one_apply_ne hij, mul_zero, h0 i j hij]

end CopOp

/-! ## The iteration over the copies -/

section Copies

variable {κ I : Type}

/-- The representation on `t + 1` copies is the product of the one on the first copy and the one on the others. -/
theorem copOp_tpowι_succ [DecidableEq κ] [Fintype I] {t : ℕ} {S : Type} [DecidableEq S]
    (e : I ≃ (Fin (t + 1) → κ) × S) (U : Matrix κ κ ℂ) : copOp e (Rqc.tpowι (t + 1) U) =
      copOp (firstCopyE e) (Rqc.tpowι 1 U) *
        copOp ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S)) (Rqc.tpowι t U) := by
  ext x y
  rw [copOp_mul_copOp_swapMid, copOp_apply, ← mul_assoc]
  have h : Rqc.tpowι (t + 1) U (e x).1 (e y).1 = Rqc.tpowι 1 U (firstCopyE e x).1 (firstCopyE e y).1 *
      Rqc.tpowι t U (firstCopyE e x).2.1 (firstCopyE e y).2.1 := by
    have h1 := Fin.prod_univ_succ fun m : Fin (t + 1) => U ((e x).1 m) ((e y).1 m)
    have h2 := Fin.prod_univ_one fun m : Fin 1 => U ((firstCopyE e x).1 m) ((firstCopyE e y).1 m)
    exact h1.trans (congrArg (fun c : ℂ => c * ∏ m : Fin t, U ((e x).1 m.succ) ((e y).1 m.succ)) h2.symm)
  exact congrArg (fun c : ℂ => c * (if (e x).2 = (e y).2 then 1 else 0)) h

/-- The operators on `t + 1` copies, with the first copy as a factor of its own. -/
theorem copOp_eq_joinTwo {t : ℕ} {S : Type} [DecidableEq S] (e : I ≃ (Fin (t + 1) → κ) × S)
    (m : Matrix (Fin (t + 1) → κ) (Fin (t + 1) → κ) ℂ) :
    copOp e m = copOp ((firstCopyE e).trans (joinTwo (Fin 1 → κ) (Fin t → κ) S))
      (Matrix.of fun a b => m (Fin.cons (a.1 0) a.2) (Fin.cons (b.1 0) b.2)) := by
  ext x y
  have h : ∀ z : I, (Fin.cons ((e z).1 0) (fun j : Fin t => (e z).1 j.succ) : Fin (t + 1) → κ) = (e z).1 :=
    fun z => Fin.cons_self_tail (e z).1
  change m (e x).1 (e y).1 * (if (e x).2 = (e y).2 then 1 else 0) =
    m (Fin.cons ((e x).1 0) (fun j : Fin t => (e x).1 j.succ)) (Fin.cons ((e y).1 0) (fun j : Fin t => (e y).1 j.succ)) *
      (if (e x).2 = (e y).2 then 1 else 0)
  rw [h, h]

/-- An operator on the first copy is an operator on all copies. -/
theorem copOp_firstCopyE_eq [DecidableEq κ] {t : ℕ} {S : Type} [DecidableEq S] (e : I ≃ (Fin (t + 1) → κ) × S)
    (m : Matrix (Fin 1 → κ) (Fin 1 → κ) ℂ) : copOp (firstCopyE e) m = copOp e (Matrix.of fun a b =>
      m (fun _ => a 0) (fun _ => b 0) * (if (fun j : Fin t => a j.succ) = (fun j : Fin t => b j.succ) then 1 else 0)) := by
  ext x y
  have h := ite_pair_eq (firstCopyE e x).2.1 (firstCopyE e y).2.1 (firstCopyE e x).2.2 (firstCopyE e y).2.2
  change m (firstCopyE e x).1 (firstCopyE e y).1 *
      (if ((firstCopyE e x).2.1, (firstCopyE e x).2.2) = ((firstCopyE e y).2.1, (firstCopyE e y).2.2) then (1 : ℂ)
        else 0) =
    m (firstCopyE e x).1 (firstCopyE e y).1 * (if (firstCopyE e x).2.1 = (firstCopyE e y).2.1 then 1 else 0) *
      (if (firstCopyE e x).2.2 = (firstCopyE e y).2.2 then 1 else 0)
  rw [h, mul_assoc]

/-- An operator on the copies after the first one is an operator on all copies. -/
theorem copOp_restE_eq [DecidableEq κ] {t : ℕ} {S : Type} [DecidableEq S] (e : I ≃ (Fin (t + 1) → κ) × S)
    (m : Matrix (Fin t → κ) (Fin t → κ) ℂ) :
    copOp ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S)) m = copOp e (Matrix.of fun a b =>
      m (fun j => a j.succ) (fun j => b j.succ) *
        (if (fun _ : Fin 1 => a 0) = (fun _ : Fin 1 => b 0) then 1 else 0)) := by
  ext x y
  have h := ite_pair_eq (firstCopyE e x).1 (firstCopyE e y).1 (firstCopyE e x).2.2 (firstCopyE e y).2.2
  change m (firstCopyE e x).2.1 (firstCopyE e y).2.1 *
      (if ((firstCopyE e x).1, (firstCopyE e x).2.2) = ((firstCopyE e y).1, (firstCopyE e y).2.2) then (1 : ℂ) else 0) =
    m (firstCopyE e x).2.1 (firstCopyE e y).2.1 * (if (firstCopyE e x).1 = (firstCopyE e y).1 then 1 else 0) *
      (if (firstCopyE e x).2.2 = (firstCopyE e y).2.2 then 1 else 0)
  rw [h, mul_assoc]

/-- The twirl of one copy acts as the identity on this copy. -/
theorem regionTwirl_one_eq_specMat [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {T : Type} [Fintype T]
    [DecidableEq T] (f : I ≃ (Fin 1 → κ) × T) (Y : Matrix I I ℂ) :
    regionTwirl κ 1 f Y = specMat f (Matrix.of fun s s' =>
      (∑ c : κ, Y (f.symm (fun _ => c, s)) (f.symm (fun _ => c, s'))) / (Fintype.card κ : ℂ)) := by
  ext x y
  have h := regionTwirl_one_apply f Y (f x).1 (f y).1 (f x).2 (f y).2
  have hx : f.symm ((f x).1, (f x).2) = x := f.symm_apply_apply x
  have hy : f.symm ((f y).1, (f y).2) = y := f.symm_apply_apply y
  rw [hx, hy] at h
  rw [h, specMat_apply, Matrix.of_apply]
  congr 1
  by_cases h1 : (f x).1 = (f y).1
  · rw [ite_eq_left h1, ite_eq_left (congrFun h1 0)]
  · have h2 : ¬(f x).1 0 = (f y).1 0 := fun h2 => h1 (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact h2)
    rw [ite_eq_right h1, ite_eq_right h2]

/-- **All copies at once.** A positive semidefinite matrix in the commutant of `U^{⊗t} ⊗ 1` is at most `(t!)²` times a
positive semidefinite matrix `W` with the same trace that acts as the identity on the `t` copies. The operators on the
spectator that commute with the given matrix also commute with `W`. -/
theorem exists_copies_dominated [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] :
    ∀ (t : ℕ) (S : Type) [Fintype S] [DecidableEq S] (e : I ≃ (Fin t → κ) × S) (Y : Matrix I I ℂ), Y.PosSemidef →
      Rqc.InRepCommutant (Rqc.Weingarten.regionRep κ t e) Y → ∃ W : Matrix I I ℂ, W.PosSemidef ∧
      W.trace = Y.trace ∧ ((((Nat.factorial t : ℕ) : ℝ) ^ 2) • W - Y).PosSemidef ∧
      (∀ m, W * copOp e m = copOp e m * W) ∧
      ∀ A : Matrix I I ℂ, (∀ m, A * copOp e m = copOp e m * A) → A * Y = Y * A → A * W = W * A := by
  intro t
  induction t with
  | zero =>
    intro S _ _ e Y hY _
    refine ⟨Y, hY, rfl, ?_, fun m => ?_, fun A _ h => h⟩
    · have e0 : (((Nat.factorial 0 : ℕ) : ℝ) ^ 2) • Y - Y = 0 := by
        rw [Nat.factorial_zero, Nat.cast_one, one_pow, one_smul, sub_self]
      rw [e0]
      exact Matrix.PosSemidef.zero
    · obtain ⟨z, _⟩ : ∃ z : Fin 0 → κ, z = z := ⟨fun i => i.elim0, rfl⟩
      have h : copOp e m = m z z • (1 : Matrix I I ℂ) := by
        ext x y
        rw [copOp_apply, Matrix.smul_apply, smul_eq_mul, Subsingleton.elim (e x).1 z, Subsingleton.elim (e y).1 z]
        by_cases hxy : x = y
        · subst hxy
          rw [Matrix.one_apply_eq, ite_eq_left rfl]
        · have h2 : ¬(e x).2 = (e y).2 := fun h2 => hxy (e.injective (Prod.ext (Subsingleton.elim _ _) h2))
          rw [Matrix.one_apply_ne hxy, ite_eq_right h2]
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  | succ t ih =>
    intro S _ _ e Y hY hcomm
    have hE : Rqc.IsCondExp (Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e))) :=
      Rqc.isCondExp_groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e))
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = regionTwirl κ 1 (firstCopyE e) Y := ⟨_, rfl⟩
    have hZ' : Z = Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) Y := hZ
    have hZ0 : Z.PosSemidef := by
      rw [hZ']
      exact hE.posSemidef Y hY
    have hZtr : Z.trace = Y.trace := by
      rw [hZ']
      exact hE.trace Y
    -- operators on the other copies commute with the twirl of the first copy
    have hout : ∀ A : Matrix I I ℂ, (∀ m, A * copOp (firstCopyE e) m = copOp (firstCopyE e) m * A) →
        Rqc.InRepCommutant (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) A := fun A hA U =>
      (hA (Rqc.tpowι 1 (U : Matrix κ κ ℂ))).symm
    have hZcomm : Rqc.InRepCommutant
        (Rqc.Weingarten.regionRep κ t ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S))) Z := by
      intro U
      obtain ⟨P, hP⟩ : ∃ P : Matrix I I ℂ, P = copOp (firstCopyE e) (Rqc.tpowι 1 (U : Matrix κ κ ℂ)) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B : Matrix I I ℂ, B = copOp ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S))
        (Rqc.tpowι t (U : Matrix κ κ ℂ)) := ⟨_, rfl⟩
      have hPmem : P ∈ Matrix.unitaryGroup I ℂ := by
        rw [hP]
        exact (Rqc.Weingarten.regionRep κ 1 (firstCopyE e) U).2
      have hP1 : P * Pᴴ = 1 := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hPmem
      have hP2 : Pᴴ * P = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hPmem
      have hPE : ∀ X, P * Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) X =
          Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) X * P := fun X => by
        rw [hP]
        exact Rqc.inRepCommutant_groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) X U
      have hPE' : ∀ X, Pᴴ * Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) X =
          Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) X * Pᴴ := fun X =>
        (Rqc.mul_conjTranspose_comm_of_comm hPmem (hPE X)).symm
      have hBfix : Rqc.groupTwirl (Rqc.haarι κ) (Rqc.Weingarten.regionRep κ 1 (firstCopyE e)) B = B :=
        Rqc.groupTwirl_of_inRepCommutant (Rqc.haarι κ) (hout B fun m => by
          rw [hB]
          exact (copOp_swapMid_comm (firstCopyE e) m _).symm)
      have hPB : P * B * Y = Y * (P * B) := by
        have h := hcomm U
        change copOp e (Rqc.tpowι (t + 1) (U : Matrix κ κ ℂ)) * Y =
          Y * copOp e (Rqc.tpowι (t + 1) (U : Matrix κ κ ℂ)) at h
        rwa [copOp_tpowι_succ, ← hP, ← hB] at h
      have h := hE.comm_of_mul_comm hPE hPE' hP1 hP2 hBfix hPB
      rw [← hZ'] at h
      have hPZ : P * Z = Z * P := by
        rw [hZ']
        exact hPE Y
      change copOp ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S)) (Rqc.tpowι t (U : Matrix κ κ ℂ)) * Z =
        Z * copOp ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S)) (Rqc.tpowι t (U : Matrix κ κ ℂ))
      rw [← hB]
      calc B * Z = Pᴴ * P * (B * Z) := by rw [hP2, Matrix.one_mul]
        _ = Pᴴ * (P * B * Z) := by simp only [Matrix.mul_assoc]
        _ = Pᴴ * (Z * P * B) := by rw [h, Matrix.mul_assoc Z P B]
        _ = Pᴴ * (P * Z * B) := by rw [hPZ]
        _ = Pᴴ * P * (Z * B) := by simp only [Matrix.mul_assoc]
        _ = Z * B := by rw [hP2, Matrix.one_mul]
    obtain ⟨W, hW0, hWtr, hWle, hWc, hWp⟩ := ih ((Fin 1 → κ) × S)
      ((firstCopyE e).trans (swapMid (Fin 1 → κ) (Fin t → κ) S)) Z hZ0 hZcomm
    have hWf : ∀ m, W * copOp (firstCopyE e) m = copOp (firstCopyE e) m * W := fun m =>
      (hWp (copOp (firstCopyE e) m) (fun m' => copOp_swapMid_comm (firstCopyE e) m m') (by
        rw [hZ, regionTwirl_one_eq_specMat]
        exact copOp_specMat_comm _ _ _)).symm
    refine ⟨W, hW0, hWtr.trans hZtr, ?_, fun m => ?_, fun A hA hAY => ?_⟩
    · have h1 := posSemidef_sq_smul_firstCopyTwirl_sub e hY hcomm
      rw [← hZ] at h1
      have h2 := hWle.smul (sq_nonneg (((t + 1 : ℕ) : ℝ)))
      have h3 := h2.add h1
      have e1 : ((((t + 1 : ℕ) : ℝ)) ^ 2) • ((((Nat.factorial t : ℕ) : ℝ) ^ 2) • W - Z) +
          ((((t + 1 : ℕ) : ℝ) ^ 2) • Z - Y) = (((Nat.factorial (t + 1) : ℕ) : ℝ) ^ 2) • W - Y := by
        rw [smul_sub, smul_smul, sub_add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_pow]
      rwa [e1] at h3
    · rw [copOp_eq_joinTwo e m]
      exact comm_copOp_joinTwo (firstCopyE e) hWf hWc _
    · refine hWp A (fun m => ?_) ?_
      · rw [copOp_restE_eq]
        exact hA _
      · have hA' := hout A fun m => by
          rw [copOp_firstCopyE_eq]
          exact hA _
        rw [hZ', ← Rqc.groupTwirl_mul_left (Rqc.haarι κ) hA', hAY, Rqc.groupTwirl_mul_right (Rqc.haarι κ) hA']

end Copies

/-! ## The index of the independent twirl -/

section Index

variable {n q p p' : ℕ}

/-- The forward copies, and the conjugate copies with the trivial reference. -/
def fwdFactor (n q p p' : ℕ) : PReg n q p p' × Unit ≃ (Fin p → Reg n q) × ((Fin p' → Reg n q) × Unit) where
  toFun z := (z.1.1, (z.1.2, z.2))
  invFun z := ((z.1, z.2.1), z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representation on the forward copies. -/
theorem coe_pullRep_fwdSplit (U : UG (Reg n q)) :
    (Rqc.pullRep (fwdSplit p p' Unit) (parRepA p 0 ((Fin p' → Reg n q) × Unit)) U :
      Matrix (PReg n q p p' × Unit) (PReg n q p p' × Unit) ℂ) =
      copOp (fwdFactor n q p p') (Rqc.tpowι p (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
  rw [Rqc.coe_pullRep, coe_parRepA]
  ext ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩
  simp only [copOp_apply, Rqc.tpowι_apply, fwdFactor, submatrix_apply, kroneckerMap_apply, fwdSplit, Equiv.coe_fn_mk,
    parRep, of_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_apply]

/-- The representation on the conjugate copies, at the complex conjugate of `V`. -/
theorem coe_pullRep_conjSplit (V : UG (Reg n q)) :
    (Rqc.pullRep (conjSplit p p' Unit) (parRepA 0 p' ((Fin p → Reg n q) × Unit))
        ⟨(V : Matrix (Reg n q) (Reg n q) ℂ).map star, Matrix.map_star_mem_unitaryGroup_iff.mpr V.2⟩ :
      Matrix (PReg n q p p' × Unit) (PReg n q p p' × Unit) ℂ) =
      copOp ((fwdFactor n q p p').trans (swapMid (Fin p → Reg n q) (Fin p' → Reg n q) Unit))
        (Rqc.tpowι p' (V : Matrix (Reg n q) (Reg n q) ℂ)) := by
  rw [Rqc.coe_pullRep, coe_parRepA]
  ext ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩
  simp only [copOp_apply, Rqc.tpowι_apply, fwdFactor, swapMid, Equiv.trans_apply, submatrix_apply, kroneckerMap_apply,
    conjSplit, Equiv.coe_fn_mk, parRep, of_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul, one_apply,
    Matrix.map_apply, star_star]
  exact congrArg (HMul.hMul _) (if_congr Iff.rfl rfl rfl)

/-- An operator fixed by the twirl of the forward copies over all sites is in the commutant of `U^{⊗p} ⊗ 1`. -/
theorem inRepCommutant_of_latFwdCE {Z : SecOp n q p p' Unit} (h : latFwdCE p p' Unit Finset.univ Z = Z) :
    Rqc.InRepCommutant (Rqc.Weingarten.regionRep (Reg n q) p (fwdFactor n q p p')) Z := by
  rw [latFwdCE, ← haarCE_eq_regionCE_univ, haarCE, Rqc.pullMap_groupTwirl, Rqc.groupTwirl_eq_self_iff] at h
  intro U
  have h1 := h U
  rw [coe_pullRep_fwdSplit] at h1
  exact h1

/-- An operator fixed by the twirl of the conjugate copies over all sites is in the commutant of `1 ⊗ V^{⊗p'}`. -/
theorem inRepCommutant_of_latConjCE {Z : SecOp n q p p' Unit} (h : latConjCE p p' Unit Finset.univ Z = Z) :
    Rqc.InRepCommutant (Rqc.Weingarten.regionRep (Reg n q) p'
      ((fwdFactor n q p p').trans (swapMid (Fin p → Reg n q) (Fin p' → Reg n q) Unit))) Z := by
  rw [latConjCE, ← haarCE_eq_regionCE_univ, haarCE, Rqc.pullMap_groupTwirl, Rqc.groupTwirl_eq_self_iff] at h
  intro V
  have h1 := h ⟨(V : Matrix (Reg n q) (Reg n q) ℂ).map star, Matrix.map_star_mem_unitaryGroup_iff.mpr V.2⟩
  rw [coe_pullRep_conjSplit] at h1
  exact h1

/-- Every matrix is an operator on the forward and the conjugate copies. -/
theorem eq_copOp_joinTwo (M : SecOp n q p p' Unit) :
    M = copOp ((fwdFactor n q p p').trans (joinTwo (Fin p → Reg n q) (Fin p' → Reg n q) Unit))
      (Matrix.of fun a b => M (a, ()) (b, ())) := by
  ext ⟨x, u⟩ ⟨y, v⟩
  have h : (if u = v then (1 : ℂ) else 0) = 1 := ite_eq_left (Subsingleton.elim u v)
  change M (x, ()) (y, ()) = M (x, ()) (y, ()) * (if u = v then (1 : ℂ) else 0)
  rw [h, mul_one]

end Index

/-- **The index of the independent twirl** of the forward and the conjugate copies, without a reference. -/
theorem exists_posSemidef_index_latIndepCE {q : ℕ} (hq : 2 ≤ q) (p p' : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (Y : SecOp n q p p' Unit), 1 ≤ n → Y.PosSemidef →
      (((C * Y.trace.re / Fintype.card (PReg n q p p' × Unit)) • (1 : SecOp n q p p' Unit)) -
        latIndepCE p p' Unit Finset.univ Y).PosSemidef := by
  have _ := hq
  refine ⟨((Nat.factorial p : ℕ) : ℝ) ^ 2 * ((Nat.factorial p' : ℕ) : ℝ) ^ 2, by positivity, fun n Y _ hY => ?_⟩
  have hF := isCondExp_latIndepCE (n := n) (q := q) p p' Unit Finset.univ
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = latIndepCE p p' Unit Finset.univ Y := ⟨_, rfl⟩
  have hZ0 : Z.PosSemidef := by
    rw [hZ]
    exact hF.posSemidef Y hY
  have hZtr : Z.trace = Y.trace := by
    rw [hZ]
    exact hF.trace Y
  have hZc : latConjCE p p' Unit Finset.univ Z = Z := by
    rw [hZ]
    exact (isCondExp_latConjCE (n := n) (q := q) p p' Unit Finset.univ).idem (latFwdCE p p' Unit Finset.univ Y)
  have hZf : latFwdCE p p' Unit Finset.univ Z = Z := by
    have h : Z = latFwdCE p p' Unit Finset.univ (latConjCE p p' Unit Finset.univ Y) := by
      rw [hZ]
      exact (latFwdCE_latConjCE_comm p p' Unit Finset.univ Finset.univ Y).symm
    rw [h]
    exact (isCondExp_latFwdCE (n := n) (q := q) p p' Unit Finset.univ).idem _
  have hZc' := inRepCommutant_of_latConjCE hZc
  -- the forward copies
  obtain ⟨W₁, h10, h1tr, h1le, h1c, h1p⟩ := exists_copies_dominated p ((Fin p' → Reg n q) × Unit)
    (fwdFactor n q p p') Z hZ0 (inRepCommutant_of_latFwdCE hZf)
  have h1' : Rqc.InRepCommutant (Rqc.Weingarten.regionRep (Reg n q) p'
      ((fwdFactor n q p p').trans (swapMid (Fin p → Reg n q) (Fin p' → Reg n q) Unit))) W₁ := fun V =>
    h1p _ (fun m => (copOp_swapMid_comm (fwdFactor n q p p') m
      (Rqc.tpowι p' (V : Matrix (Reg n q) (Reg n q) ℂ))).symm) (hZc' V)
  -- the conjugate copies
  obtain ⟨W₂, _, h2tr, h2le, h2c, h2p⟩ := exists_copies_dominated p' ((Fin p → Reg n q) × Unit)
    ((fwdFactor n q p p').trans (swapMid (Fin p → Reg n q) (Fin p' → Reg n q) Unit)) W₁ h10 h1'
  have h2f : ∀ m, W₂ * copOp (fwdFactor n q p p') m = copOp (fwdFactor n q p p') m * W₂ := fun m =>
    (h2p (copOp (fwdFactor n q p p') m) (fun m' => copOp_swapMid_comm (fwdFactor n q p p') m m') (h1c m).symm).symm
  have h2 : W₂ = (W₂.trace / (Fintype.card (PReg n q p p' × Unit) : ℂ)) • (1 : SecOp n q p p' Unit) :=
    eq_smul_one_of_comm fun M => by
      rw [eq_copOp_joinTwo M]
      exact comm_copOp_joinTwo (fwdFactor n q p p') h2f h2c _
  have htr : W₂.trace = ((Y.trace.re : ℝ) : ℂ) := by
    rw [h2tr, h1tr, hZtr]
    exact Complex.ext (Complex.ofReal_re _).symm
      (((Complex.le_def.mp hY.trace_nonneg).2).symm.trans (Complex.ofReal_im _).symm)
  have h2' : W₂ = (Y.trace.re / Fintype.card (PReg n q p p' × Unit)) • (1 : SecOp n q p p' Unit) := by
    have h3 : W₂.trace / (Fintype.card (PReg n q p p' × Unit) : ℂ) =
        ((Y.trace.re / Fintype.card (PReg n q p p' × Unit) : ℝ) : ℂ) := by
      rw [htr, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [h2, h3]
    exact Complex.coe_smul _ _
  have h4 := (h2le.smul (sq_nonneg ((Nat.factorial p : ℕ) : ℝ))).add h1le
  have e : (((Nat.factorial p : ℕ) : ℝ) ^ 2) • ((((Nat.factorial p' : ℕ) : ℝ) ^ 2) • W₂ - W₁) +
      ((((Nat.factorial p : ℕ) : ℝ) ^ 2) • W₁ - Z) =
      ((((Nat.factorial p : ℕ) : ℝ) ^ 2 * ((Nat.factorial p' : ℕ) : ℝ) ^ 2 * Y.trace.re /
        Fintype.card (PReg n q p p' × Unit)) • (1 : SecOp n q p p' Unit)) - Z := by
    rw [smul_sub, smul_smul, sub_add_sub_cancel, h2', smul_smul, mul_div_assoc]
  rw [e, hZ] at h4
  exact h4

theorem mixId_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    Rqc.mixId 1 ρ = (1 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℂ) := by
  rw [Rqc.mixId, sub_self, zero_smul, zero_add]

/-- `n log q` is small against `q^(2n)`. -/
theorem linear_mul_linear_mul_le {a b Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ : 1 ≤ Q) :
    (10 + a * Real.log Q) * ((2 + b * Real.log Q) * (Q ^ 2)⁻¹) ≤ (10 + a) * (2 + b) := by
  have h0 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h1 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith only [hQ])).trans (sub_le_self _ zero_le_one)
  have hQ2 : 0 < Q ^ 2 := by positivity
  have h2 : 10 + a * Real.log Q ≤ (10 + a) * Q := by
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    linarith only [h3, hQ]
  have h3 : 2 + b * Real.log Q ≤ (2 + b) * Q := by
    have h4 := mul_le_mul_of_nonneg_left h1 hb
    linarith only [h4, hQ]
  have h4 : (10 + a * Real.log Q) * (2 + b * Real.log Q) ≤ (10 + a) * Q * ((2 + b) * Q) :=
    mul_le_mul h2 h3 (add_nonneg zero_le_two (mul_nonneg hb h0)) (mul_nonneg (by linarith only [ha]) (by linarith only [hQ]))
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hQ2]
  calc (10 + a * Real.log Q) * (2 + b * Real.log Q) ≤ (10 + a) * Q * ((2 + b) * Q) := h4
    _ = (10 + a) * (2 + b) * Q ^ 2 := by ring

/-- **The Haar average of a harmonic state**: relative entropy at most `C` to the maximally mixed state. -/
theorem exists_Drel_haarCE_mixed_le {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) : ∃ (C : ℝ) (n₀ : ℕ),
    ∀ (n : ℕ) (ρ : SecOp n q (r + 1) (r' + 1) Unit) (s : ℝ), n₀ ≤ n →
      ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) →
      (1 - pairProj (n := n) (q := q) r r' Unit) * ρ = ρ → 0 < s → s ≤ 1 →
        Rqc.Drel (haarCE (r + 1) (r' + 1) Unit (Rqc.mixId s ρ)) (Rqc.mixId 1 ρ) ≤ C := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨C₁, hC₁, hidx⟩ := exists_posSemidef_index_latIndepCE hq (r + 1) (r' + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (((r : ℝ) + 1) + ((r' : ℝ) + 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * ((10 + 52 / 5 * K) * (2 + (2 * K + 2))) + Real.log C₁,
    2 * ((r + 1) + (r' + 1)), fun n ρ s hn hρ hharm hs hs1 => ?_⟩
  have hF := isCondExp_latIndepCE (n := n) (q := q) (r + 1) (r' + 1) Unit Finset.univ
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) Unit
  have hXpd : (Rqc.mixId s ρ).PosDef := Rqc.posDef_mixId hρ.1 hρ.2 hs hs1
  have hXtr : (Rqc.mixId s ρ).trace.re = 1 := Rqc.re_trace_mixId hρ.2 s
  have hμpd : (Rqc.mixId 1 ρ).PosDef := Rqc.posDef_mixId hρ.1 hρ.2 one_pos le_rfl
  have hμtr : (Rqc.mixId 1 ρ).trace.re = 1 := Rqc.re_trace_mixId hρ.2 1
  have hμF : latIndepCE (r + 1) (r' + 1) Unit Finset.univ (Rqc.mixId 1 ρ) = Rqc.mixId 1 ρ := by
    rw [mixId_one_eq, LinearMap.map_smul_of_tower, hF.map_one]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = haarCE (r + 1) (r' + 1) Unit (Rqc.mixId s ρ) := ⟨_, rfl⟩
  have hσpd : σ.PosDef := by
    rw [hσ]
    exact hE.posDef hXpd
  have hσtr : σ.trace.re = 1 := by
    rw [hσ, hE.trace]
    exact hXtr
  have hσE : regionCE (r + 1) (r' + 1) Unit Finset.univ σ = σ := by
    rw [← haarCE_eq_regionCE_univ, hσ]
    exact hE.idem _
  rw [← hσ]
  -- the second term of the chain rule
  have hFσ : (latIndepCE (r + 1) (r' + 1) Unit Finset.univ σ).PosDef := hF.posDef hσpd
  have hFσtr : (latIndepCE (r + 1) (r' + 1) Unit Finset.univ σ).trace.re = 1 := by rw [hF.trace, hσtr]
  have hsecond : Rqc.Drel (latIndepCE (r + 1) (r' + 1) Unit Finset.univ σ) (Rqc.mixId 1 ρ) ≤ Real.log C₁ := by
    refine Rqc.Drel_le_log_of_posSemidef hFσ.posSemidef hFσtr hμpd hC₁ ?_
    have h := hidx n σ (by omega) hσpd.posSemidef
    have e : C₁ • Rqc.mixId 1 ρ = (C₁ * σ.trace.re / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit)) •
        (1 : SecOp n q (r + 1) (r' + 1) Unit) := by
      rw [mixId_one_eq, smul_smul, hσtr, mul_one, mul_one_div]
    rw [e]
    exact h
  -- the pair weight on all sites
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ n := ⟨_, rfl⟩
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_pow₀ hq1'
  have hQ0 : 0 < Q := by linarith only [hQ1]
  have hcardU : (Finset.univ : Finset (Fin n)).card = n := by rw [Finset.card_univ, Fintype.card_fin]
  have hu : bellU q (Finset.univ : Finset (Fin n)) = (Q ^ 2)⁻¹ := by rw [bellU, hcardU, hQ]
  have hweight : (bellK Unit Finset.univ * σ).trace.re ≤ bellU q (Finset.univ : Finset (Fin n)) := by
    have hfix : haarCE (r + 1) (r' + 1) Unit (bellK (n := n) (q := q) (r := r) (r' := r') Unit Finset.univ) =
        bellK Unit Finset.univ := by
      rw [haarCE_eq_regionCE_univ]
      exact regionCE_bellK (q := q) (r := r) (r' := r') Unit hq1 Finset.univ
    have h1 : (bellK Unit Finset.univ * σ).trace = (bellK Unit Finset.univ * Rqc.mixId s ρ).trace := by
      rw [hσ]
      exact ((trace_mul_comm _ _).trans (hE.trace_mul_of_fixed hfix (Rqc.mixId s ρ))).trans (trace_mul_comm _ _)
    have h2 : (bellK Unit Finset.univ * ρ).trace.re ≤ 0 :=
      re_trace_bellK_le_of_latPair fun i j => by
        rw [SweepColour.latPair_univ]
        exact (globalPair_weight_eq_zero hρ.1 hharm i j).le
    have h3 : (bellK Unit Finset.univ * Rqc.mixId 1 ρ).trace.re = bellU q (Finset.univ : Finset (Fin n)) := by
      have h := re_trace_bellK_mul_latIndepCE (n := n) (q := q) (r := r) (r' := r') hq1 Finset.univ hμtr
      rwa [hμF] at h
    have e : Rqc.mixId s ρ = (1 - s) • ρ + s • Rqc.mixId 1 ρ := by
      rw [mixId_one_eq, smul_smul, mul_one_div]
      rfl
    rw [h1, e, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul, Complex.add_re,
      Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, h3]
    have hu0 := bellU_nonneg (q := q) (Finset.univ : Finset (Fin n))
    have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) h2
    have h5 := mul_le_mul_of_nonneg_right hs1 hu0
    linarith only [h4, h5]
  -- the first term of the chain rule
  have hdim : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (Finset.univ : Finset (Fin n)).card := by
    rw [hcardU]
    exact hn.trans (Nat.lt_pow_self (by omega : 1 < q)).le
  have hfirst := Drel_latIndepCE_le_regionCE_add_bellH (α := Unit) (r := r) (r' := r') hq1 hdim le_rfl hσpd hσtr
  have hbd := bellH_le_boundary (α := Unit) (r := r) (r' := r') hq1 zero_le_one Finset.univ hσpd hσtr
  rw [hσE, Rqc.Drel_self, zero_add] at hfirst
  have hlogc : Real.log (((q : ℝ) ^ (Finset.univ : Finset (Fin n)).card) ^ (2 * ((r + 1) + (r' + 1)))) =
      K * Real.log Q := by
    rw [hcardU, ← hQ, Real.log_pow, hK]
    push_cast
    ring
  have hlogcu : Real.log (((q : ℝ) ^ (Finset.univ : Finset (Fin n)).card) ^ (2 * ((r + 1) + (r' + 1))) /
      bellU q (Finset.univ : Finset (Fin n))) = (K + 2) * Real.log Q := by
    have hc0 : ((q : ℝ) ^ (Finset.univ : Finset (Fin n)).card) ^ (2 * ((r + 1) + (r' + 1))) ≠ 0 := by
      rw [hcardU, ← hQ]
      exact (pow_pos hQ0 _).ne'
    have hu0 : bellU q (Finset.univ : Finset (Fin n)) ≠ 0 := by
      rw [hu]
      exact (inv_pos.2 (pow_pos hQ0 2)).ne'
    rw [Real.log_div hc0 hu0, hlogc, hu, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hlogc] at hfirst
  rw [hlogc, hlogcu] at hbd
  have hL0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hbd' : bellH Unit 1 (Finset.univ : Finset (Fin n)) σ ≤ (2 + (2 * K + 2) * Real.log Q) * (Q ^ 2)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hweight (mul_nonneg (by linarith only [hK0] : 0 ≤ K + 2) hL0)
    rw [hu] at h1 hbd
    have e : (2 + (2 * K + 2) * Real.log Q) * (Q ^ 2)⁻¹ =
        (Q ^ 2)⁻¹ * ((K + 2) * Real.log Q) + 2 * (Q ^ 2)⁻¹ + 1 * (Q ^ 2)⁻¹ * (K * Real.log Q) := by ring
    rw [e]
    linarith only [h1, hbd]
  have hpre : 0 ≤ 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
  have hmid : 0 ≤ 10 + 52 / 5 * (K * Real.log Q) := by
    have h1 := mul_nonneg hK0 hL0
    linarith only [h1]
  have hfirst' : Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) Unit Finset.univ σ) ≤
      24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * ((10 + 52 / 5 * K) * (2 + (2 * K + 2))) := by
    have h1 := linear_mul_linear_mul_le (a := 52 / 5 * K) (b := 2 * K + 2) (Q := Q) (by linarith only [hK0])
      (by linarith only [hK0]) hQ1
    have h2 := mul_le_mul_of_nonneg_left hbd' hmid
    have e : 10 + 52 / 5 * (K * Real.log Q) = 10 + 52 / 5 * K * Real.log Q := by ring
    calc Rqc.Drel σ (latIndepCE (r + 1) (r' + 1) Unit Finset.univ σ)
        ≤ 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * (10 + 52 / 5 * (K * Real.log Q)) *
          bellH Unit 1 (Finset.univ : Finset (Fin n)) σ := hfirst
      _ = 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * ((10 + 52 / 5 * (K * Real.log Q)) *
          bellH Unit 1 (Finset.univ : Finset (Fin n)) σ) := mul_assoc _ _ _
      _ ≤ 24 * ((r : ℝ) + 1) * ((r' : ℝ) + 1) * ((10 + 52 / 5 * K) * (2 + (2 * K + 2))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hpre
          rw [e]
          exact h1
  have hchain := hF.Drel_chain' σ (Rqc.mixId 1 ρ)
  rw [hμF] at hchain
  rw [hchain]
  exact add_le_add hfirst' hsecond

end StrongKDesign.MatchAdd

end
