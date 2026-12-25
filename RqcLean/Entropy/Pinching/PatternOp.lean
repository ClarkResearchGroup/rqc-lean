import RqcLean.Entropy.Pinching.Family
import RqcLean.Entropy.Pinching.PatternFilter

/-!
# Functions of the pattern of a family of commuting projections

Let `P x` (`x : Fin n`) be a family of commuting orthogonal projections (`IsProjFamily P`) with pattern projectors
`patProj P S`. A function `g` of the pattern defines the matrix `patOp P g = Σ_S g(S) · patProj P S`.
`regProd P B` is the product of the projections `P x`, `x ∈ B`; it is defined as `patOp` of the indicator of
"`S x = true` for all `x ∈ B`", so no order of the factors has to be chosen, and `regProd_empty`,
`IsProjFamily.regProd_insert` identify it with the product.

## Main results

* `IsProjFamily.patOp_mul_patOp`: `patOp P f · patOp P g = patOp P (f g)`; `IsProjFamily.conjTranspose_patOp`;
  `IsProjFamily.patOp_mul_patProj`: `patOp P g · Π_S = g(S) Π_S`.
* `IsProjFamily.patOp_split`: `patOp P g = patOp P (g|_{x = false}) + P x · patOp P (Δ_x g)`.
* `IsProjFamily.commute_patOp_of_update`: a matrix that commutes with every `P y`, `y ≠ x`, commutes with
  `patOp P g` if `g` does not depend on the bit at `x`.
* `IsProjFamily.regProd_singleton`, `IsProjFamily.conjTranspose_regProd`, `IsProjFamily.regProd_mul_self`,
  `IsProjFamily.commute_regProd`.
-/

open Matrix

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "Mat" => Matrix ι ι ℂ

/-- The matrix `Σ_S g(S) · patProj P S` of a function `g` of the pattern. -/
def patOp (P : Fin n → Mat) (g : (Fin n → Bool) → ℝ) : Mat := ∑ S, (g S : ℂ) • patProj P S

/-- The product of the projections `P x`, `x ∈ B`, written as a function of the pattern. -/
def regProd (P : Fin n → Mat) (B : Finset (Fin n)) : Mat :=
  patOp P fun S => if ∀ x ∈ B, S x = true then 1 else 0

theorem patOp_add (P : Fin n → Mat) (f g : (Fin n → Bool) → ℝ) :
    patOp P (fun S => f S + g S) = patOp P f + patOp P g := by
  simp only [patOp, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem patOp_sum {κ : Type*} (P : Fin n → Mat) (t : Finset κ) (f : κ → (Fin n → Bool) → ℝ) :
    patOp P (fun S => ∑ e ∈ t, f e S) = ∑ e ∈ t, patOp P (f e) := by
  simp only [patOp, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem patOp_const_mul (P : Fin n → Mat) (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    patOp P (fun S => c * g S) = (c : ℂ) • patOp P g := by
  simp only [patOp, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

theorem patOp_one (P : Fin n → Mat) : patOp P (fun _ => 1) = 1 := by
  simp only [patOp, Complex.ofReal_one, one_smul, sum_patProj]

theorem regProd_empty (P : Fin n → Mat) : regProd P ∅ = 1 := by
  simp only [regProd, Finset.notMem_empty, false_imp_iff, implies_true, ite_true]
  exact patOp_one P

/-- A matrix that commutes with every `P x` commutes with every function of the pattern. -/
theorem commute_patOp {A : Mat} {P : Fin n → Mat} (h : ∀ x, Commute A (P x)) (g : (Fin n → Bool) → ℝ) :
    Commute A (patOp P g) :=
  Commute.sum_right _ _ _ fun S _ => (commute_patProj h S).smul_right _

theorem IsProjFamily.patOp_mul_patProj {P : Fin n → Mat} (hP : IsProjFamily P)
    (g : (Fin n → Bool) → ℝ) (S : Fin n → Bool) :
    patOp P g * patProj P S = (g S : ℂ) • patProj P S := by
  rw [patOp, Finset.sum_mul, Finset.sum_eq_single S]
  · rw [Matrix.smul_mul, hP.patProj_mul_self]
  · intro T _ hT
    rw [Matrix.smul_mul, hP.patProj_mul_of_ne hT, smul_zero]
  · exact fun h => absurd (Finset.mem_univ S) h

theorem IsProjFamily.patProj_mul_patOp {P : Fin n → Mat} (hP : IsProjFamily P)
    (g : (Fin n → Bool) → ℝ) (S : Fin n → Bool) :
    patProj P S * patOp P g = (g S : ℂ) • patProj P S := by
  rw [patOp, Finset.mul_sum, Finset.sum_eq_single S]
  · rw [Matrix.mul_smul, hP.patProj_mul_self]
  · intro T _ hT
    rw [Matrix.mul_smul, hP.patProj_mul_of_ne hT.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ S) h

/-- The functions of the pattern multiply pointwise. -/
theorem IsProjFamily.patOp_mul_patOp {P : Fin n → Mat} (hP : IsProjFamily P) (f g : (Fin n → Bool) → ℝ) :
    patOp P f * patOp P g = patOp P fun S => f S * g S := by
  rw [patOp, Finset.sum_mul,
    show patOp P (fun S => f S * g S) = ∑ S, ((f S * g S : ℝ) : ℂ) • patProj P S from rfl]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_mul, hP.patProj_mul_patOp, smul_smul, Complex.ofReal_mul]

theorem IsProjFamily.conjTranspose_patOp {P : Fin n → Mat} (hP : IsProjFamily P)
    (g : (Fin n → Bool) → ℝ) : (patOp P g)ᴴ = patOp P g := by
  rw [patOp, conjTranspose_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [conjTranspose_smul, hP.conjTranspose_patProj, Complex.star_def, Complex.conj_ofReal]

/-- One projection as a function of the pattern. -/
theorem IsProjFamily.eq_patOp {P : Fin n → Mat} (hP : IsProjFamily P)
    (x : Fin n) : P x = patOp P fun S => if S x = true then 1 else 0 := by
  calc P x = P x * ∑ S, patProj P S := by rw [sum_patProj, Matrix.mul_one]
    _ = _ := by
      rw [Finset.mul_sum, patOp]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hP.mul_patProj x S]
      by_cases h : S x = true <;> simp [h]

/-- The factor of site `x` as a function of the pattern. -/
theorem IsProjFamily.projSel_eq_patOp {P : Fin n → Mat} (hP : IsProjFamily P) (x : Fin n) (b : Bool) :
    projSel (P x) b = patOp P fun S => if S x = b then 1 else 0 := by
  cases b
  · rw [projSel_false, sub_eq_iff_eq_add]
    conv_rhs => rw [hP.eq_patOp x]
    rw [← patOp_add, ← patOp_one P]
    congr 1
    funext S
    cases S x <;> simp
  · rw [projSel_true]
    exact hP.eq_patOp x

theorem IsProjFamily.regProd_insert {P : Fin n → Mat} (hP : IsProjFamily P)
    (x : Fin n) (B : Finset (Fin n)) : regProd P (insert x B) = P x * regProd P B := by
  conv_rhs => rw [hP.eq_patOp x]
  rw [regProd, regProd, hP.patOp_mul_patOp]
  congr 1
  funext S
  by_cases h : S x = true <;> simp [h]

theorem IsProjFamily.regProd_singleton {P : Fin n → Mat} (hP : IsProjFamily P) (x : Fin n) : regProd P {x} = P x := by
  rw [← insert_empty_eq, hP.regProd_insert, regProd_empty, Matrix.mul_one]

theorem IsProjFamily.conjTranspose_regProd {P : Fin n → Mat} (hP : IsProjFamily P)
    (B : Finset (Fin n)) : (regProd P B)ᴴ = regProd P B := hP.conjTranspose_patOp _

theorem IsProjFamily.regProd_mul_self {P : Fin n → Mat} (hP : IsProjFamily P)
    (B : Finset (Fin n)) : regProd P B * regProd P B = regProd P B := by
  rw [regProd, hP.patOp_mul_patOp]
  congr 1
  funext S
  split_ifs <;> simp

/-- A matrix that commutes with `P x` for `x ∈ B` commutes with their product. -/
theorem IsProjFamily.commute_regProd {P : Fin n → Mat} (hP : IsProjFamily P)
    {A : Mat} {B : Finset (Fin n)} (h : ∀ x ∈ B, Commute A (P x)) :
    Commute A (regProd P B) := by
  induction B using Finset.induction_on with
  | empty =>
    rw [regProd_empty]
    exact Commute.one_right A
  | insert x B _ ih =>
    rw [hP.regProd_insert]
    exact (h x (Finset.mem_insert_self x B)).mul_right (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- Splitting off one site: `g = g|_{x = false} + 1_{x = true} · Δ_x g`. -/
theorem IsProjFamily.patOp_split {P : Fin n → Mat} (hP : IsProjFamily P) (x : Fin n) (g : (Fin n → Bool) → ℝ) :
    patOp P g = patOp P (fun S => g (Function.update S x false)) +
      P x * patOp P fun S => g (Function.update S x true) - g (Function.update S x false) := by
  conv_rhs => rw [hP.eq_patOp x]
  rw [hP.patOp_mul_patOp, ← patOp_add]
  congr 1
  funext S
  rcases hS : S x with _ | _
  · have h : Function.update S x false = S := by rw [← hS, Function.update_eq_self]
    simp [h]
  · have h : Function.update S x true = S := by rw [← hS, Function.update_eq_self]
    simp [h]

/-- A matrix that commutes with `P y` for `y ∈ B` commutes with the projector on the patterns that agree with `e`
on `B`. -/
theorem IsProjFamily.commute_patOp_agree {P : Fin n → Mat} (hP : IsProjFamily P)
    {A : Mat} (e : Fin n → Bool) {B : Finset (Fin n)} (h : ∀ y ∈ B, Commute A (P y)) :
    Commute A (patOp P fun S => if ∀ y ∈ B, S y = e y then 1 else 0) := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_imp_iff, implies_true, ite_true]
    rw [patOp_one]
    exact Commute.one_right A
  | insert x B _ ih =>
    have he : (patOp P fun S => if ∀ y ∈ insert x B, S y = e y then 1 else 0) =
        projSel (P x) (e x) * patOp P fun S => if ∀ y ∈ B, S y = e y then 1 else 0 := by
      rw [hP.projSel_eq_patOp, hP.patOp_mul_patOp]
      congr 1
      funext S
      by_cases hx : S x = e x <;> simp [hx]
    rw [he]
    exact (commute_projSel (h x (Finset.mem_insert_self x B)) (e x)).mul_right
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- A matrix that commutes with every `P y`, `y ≠ x`, commutes with the functions of the pattern that do not depend
on the bit at `x`. -/
theorem IsProjFamily.commute_patOp_of_update {P : Fin n → Mat} (hP : IsProjFamily P)
    {A : Mat} {x : Fin n} (h : ∀ y, y ≠ x → Commute A (P y))
    (g : (Fin n → Bool) → ℝ) (b : Bool) : Commute A (patOp P fun S => g (Function.update S x b)) := by
  have hg : (fun S : Fin n → Bool => g (Function.update S x b)) = fun S => ∑ e : Fin n → Bool,
      (if e x = b then g e else 0) * if ∀ y ∈ Finset.univ.erase x, S y = e y then (1 : ℝ) else 0 := by
    funext S
    rw [Finset.sum_eq_single (Function.update S x b)]
    · have h1 : ∀ y ∈ Finset.univ.erase x, S y = Function.update S x b y := fun y hy => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Function.update_self,
        ite_eq_left_of_eq_true _ _ (eq_self b), mul_one]
    · intro e _ he
      by_cases hx : e x = b
      · have h2 : ¬∀ y ∈ Finset.univ.erase x, S y = e y := fun hy => he (funext fun y => by
          by_cases hyx : y = x
          · subst hyx
            rw [Function.update_self, hx]
          · rw [Function.update_of_ne hyx, hy y (Finset.mem_erase.2 ⟨hyx, Finset.mem_univ y⟩)])
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), zero_mul]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  rw [hg, patOp_sum]
  refine Commute.sum_right _ _ _ fun e _ => ?_
  rw [patOp_const_mul]
  exact (hP.commute_patOp_agree e fun y hy => h y (Finset.ne_of_mem_erase hy)).smul_right _

end Rqc
