import Misc.Designs.ExactTwoDesigns.Basics

/-!
# Perfect tensors from permutations

A permutation `f` of the pairs `(c, d)`, written `(a, b) = f (c, d)`, gives the gate `|c, d⟩ ↦ |f (c, d)⟩`
(`permGate f`). It is a perfect tensor if each of the pairs `(a, d)`, `(b, d)`, `(b, c)`, `(a, c)` determines `(c, d)`
(`isPerfectTensor_permGate`): then both reshuffled matrices are permutation matrices.

* `perfectTensorOdd`: for odd `q` take `f (c, d) = (c + d, c - d)` in `ℤ/q`.
* `perfectTensorFour`: for `q = 4` write the values as pairs of bits (`fourBits`) and take a linear map over two bits
  (`fourPerm`).
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {q : ℕ}

/-- A matrix that is the identity matrix after a relabelling of its rows by `g` and of its columns by `h` is unitary. -/
theorem mem_unitaryGroup_of_bijective {X : Type*} [Fintype X] [DecidableEq X] {g h : X → X}
    (hg : Function.Bijective g) (hh : Function.Bijective h) {A : Matrix X X ℂ}
    (hA : ∀ u v, A (g u) (h v) = if u = v then 1 else 0) : A ∈ unitaryGroup X ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  ext x x'
  obtain ⟨u, rfl⟩ := hg.2 x
  obtain ⟨u', rfl⟩ := hg.2 x'
  have h1 : (A * Aᴴ) (g u) (g u') = ∑ v, A (g u) (h v) * star (A (g u') (h v)) := by
    rw [Matrix.mul_apply]
    exact ((Equiv.ofBijective h hh).sum_comp fun y => A (g u) y * star (A (g u') y)).symm
  rw [h1, Finset.sum_eq_single u]
  · rw [hA, hA, Matrix.one_apply]
    by_cases huu : u = u'
    · subst huu
      simp
    · rw [ite_eq_right fun h2 : u' = u => huu h2.symm, ite_eq_right fun h2 : g u = g u' => huu (hg.1 h2), star_zero,
        mul_zero]
  · intro v _ hv
    rw [hA, ite_eq_right fun h2 : u = v => hv h2.symm, zero_mul]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The gate `|x⟩ ↦ |f x⟩`. -/
def permGate (f : Equiv.Perm (Fin q × Fin q)) : UG (Fin q × Fin q) :=
  ⟨Matrix.of fun a b => if a = f b then 1 else 0,
    mem_unitaryGroup_of_bijective (g := f) (h := id) f.bijective Function.bijective_id fun u v => by
      show (if f u = f v then (1 : ℂ) else 0) = if u = v then 1 else 0
      exact if_congr f.injective.eq_iff rfl rfl⟩

theorem permGate_apply (f : Equiv.Perm (Fin q × Fin q)) (a b : Fin q × Fin q) :
    (permGate f : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) a b = if a = f b then 1 else 0 := rfl

/-- If `(a, b) = f (c, d)` is determined by each of `(a, d)`, `(b, d)`, `(b, c)`, `(a, c)`, the gate of `f` is a perfect
tensor. -/
theorem isPerfectTensor_permGate (f : Equiv.Perm (Fin q × Fin q))
    (h1 : Function.Bijective fun x : Fin q × Fin q => ((f x).1, x.2))
    (h2 : Function.Bijective fun x : Fin q × Fin q => ((f x).2, x.2))
    (h3 : Function.Bijective fun x : Fin q × Fin q => ((f x).2, x.1))
    (h4 : Function.Bijective fun x : Fin q × Fin q => ((f x).1, x.1)) : IsPerfectTensor (permGate f) := by
  refine ⟨mem_unitaryGroup_of_bijective h1 h3 fun u v => ?_, mem_unitaryGroup_of_bijective h2 h4 fun u v => ?_⟩
  · show (if ((f u).1, (f v).2) = f (v.1, u.2) then (1 : ℂ) else 0) = if u = v then 1 else 0
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have e1 : ((v.1, u.2) : Fin q × Fin q) = u := h1.1 (Prod.ext (Prod.ext_iff.1 h).1.symm rfl)
      have e2 : ((v.1, u.2) : Fin q × Fin q) = v := h3.1 (Prod.ext (Prod.ext_iff.1 h).2.symm rfl)
      exact e1.symm.trans e2
    · subst h
      rfl
  · show (if ((f v).1, (f u).2) = f (v.1, u.2) then (1 : ℂ) else 0) = if u = v then 1 else 0
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have e1 : ((v.1, u.2) : Fin q × Fin q) = u := h2.1 (Prod.ext (Prod.ext_iff.1 h).2.symm rfl)
      have e2 : ((v.1, u.2) : Fin q × Fin q) = v := h4.1 (Prod.ext (Prod.ext_iff.1 h).1.symm rfl)
      exact e1.symm.trans e2
    · subst h
      rfl

/-! ## Odd dimension -/

/-- For odd `q`, `x + x = 0` in `ℤ/q` only for `x = 0`. -/
private theorem eq_zero_of_add_self [NeZero q] (hq : Odd q) {x : Fin q} (h : x + x = 0) : x = 0 := by
  have h0 : (0 : Fin q).val = 0 := Nat.zero_mod q
  have h1 : (x.val + x.val) % q = (0 : Fin q).val := congrArg Fin.val h
  rw [h0] at h1
  have h2 : q ∣ 2 * x.val := by
    rw [two_mul]
    exact Nat.dvd_of_mod_eq_zero h1
  have h3 : q ∣ x.val := (Nat.coprime_two_right.2 hq).dvd_of_dvd_mul_left h2
  have h4 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h3 x.isLt
  exact Fin.ext (h4.trans h0.symm)

private theorem sumDiff_injective [NeZero q] (hq : Odd q) :
    Function.Injective fun x : Fin q × Fin q => (x.1 + x.2, x.1 - x.2) := by
  intro x y h
  have h1 : x.1 + x.2 = y.1 + y.2 := (Prod.ext_iff.1 h).1
  have h2 : x.1 - x.2 = y.1 - y.2 := (Prod.ext_iff.1 h).2
  have h3 : (x.1 - y.1) + (x.1 - y.1) = ((x.1 + x.2) - (y.1 + y.2)) + ((x.1 - x.2) - (y.1 - y.2)) := by abel
  rw [h1, h2, sub_self, sub_self, add_zero] at h3
  have h4 : x.1 = y.1 := sub_eq_zero.1 (eq_zero_of_add_self hq h3)
  rw [h4] at h1
  exact Prod.ext h4 (add_left_cancel h1)

theorem perfectTensorOdd : PerfectTensorOdd := by
  intro q hq
  have : NeZero q := ⟨fun h => by subst h; exact absurd hq (by decide)⟩
  let f : Equiv.Perm (Fin q × Fin q) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (sumDiff_injective hq))
  refine ⟨permGate f, isPerfectTensor_permGate f ?_ ?_ ?_ ?_⟩ <;> refine Finite.injective_iff_bijective.1 ?_ <;>
    intro x y h
  · have h1 : x.1 + x.2 = y.1 + y.2 := (Prod.ext_iff.1 h).1
    have h2 : x.2 = y.2 := (Prod.ext_iff.1 h).2
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  · have h1 : x.1 - x.2 = y.1 - y.2 := (Prod.ext_iff.1 h).1
    have h2 : x.2 = y.2 := (Prod.ext_iff.1 h).2
    rw [h2] at h1
    exact Prod.ext (sub_left_inj.1 h1) h2
  · have h1 : x.1 - x.2 = y.1 - y.2 := (Prod.ext_iff.1 h).1
    have h2 : x.1 = y.1 := (Prod.ext_iff.1 h).2
    rw [h2] at h1
    exact Prod.ext h2 (sub_right_inj.1 h1)
  · have h1 : x.1 + x.2 = y.1 + y.2 := (Prod.ext_iff.1 h).1
    have h2 : x.1 = y.1 := (Prod.ext_iff.1 h).2
    rw [h2] at h1
    exact Prod.ext h2 (add_left_cancel h1)

/-! ## Dimension four -/

/-- The value `2 a + b` as the pair of bits `(a, b)`. -/
def fourBits : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm

/-- Two values below `4`, each as a pair of bits. -/
private abbrev TwoBits := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- In bits, `((x₀, x₁), (y₀, y₁)) ↦ ((x₀ + y₀, x₁ + y₀ + y₁), (x₀ + x₁ + y₀ + y₁, x₁ + y₀))`. -/
def bitPerm : Equiv.Perm ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) where
  toFun x := ((x.1.1 + x.2.1, x.1.2 + x.2.1 + x.2.2), (x.1.1 + x.1.2 + x.2.1 + x.2.2, x.1.2 + x.2.1))
  invFun z := ((z.1.2 + z.2.1, z.1.1 + z.1.2 + z.2.1 + z.2.2), (z.1.1 + z.1.2 + z.2.1, z.1.2 + z.2.2))
  left_inv := by
    rintro ⟨⟨a, b⟩, c, d⟩
    revert a b c d
    decide +kernel
  right_inv := by
    rintro ⟨⟨a, b⟩, c, d⟩
    revert a b c d
    decide +kernel

/-- `bitPerm` on pairs of values below `4`. -/
def fourPerm : Equiv.Perm (Fin 4 × Fin 4) :=
  ((Equiv.prodCongr fourBits fourBits).trans bitPerm).trans (Equiv.prodCongr fourBits fourBits).symm

theorem fourPerm_apply (x : Fin 4 × Fin 4) : fourPerm x =
    (fourBits.symm (bitPerm (fourBits x.1, fourBits x.2)).1, fourBits.symm (bitPerm (fourBits x.1, fourBits x.2)).2) :=
  rfl

/-- A map on pairs of values below `4` is bijective if its form on pairs of bits is injective. -/
private theorem bijective_of_bits {F : Fin 4 × Fin 4 → Fin 4 × Fin 4}
    (G : TwoBits → TwoBits) (hG : Function.Injective G)
    (hF : ∀ x, (fourBits (F x).1, fourBits (F x).2) = G (fourBits x.1, fourBits x.2)) : Function.Bijective F := by
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  have h1 : G (fourBits x.1, fourBits x.2) = G (fourBits y.1, fourBits y.2) := by rw [← hF, ← hF, h]
  have h2 := hG h1
  exact Prod.ext (fourBits.injective (Prod.ext_iff.1 h2).1) (fourBits.injective (Prod.ext_iff.1 h2).2)

private theorem bits_injective₁ :
    Function.Injective fun x : TwoBits => ((bitPerm x).1, x.2) := by
  refine Function.LeftInverse.injective (g := fun z : TwoBits => ((z.1.1 + z.2.1, z.1.2 + z.2.1 + z.2.2), z.2)) ?_
  rintro ⟨⟨a, b⟩, c, d⟩
  revert a b c d
  decide +kernel

private theorem bits_injective₂ :
    Function.Injective fun x : TwoBits => ((bitPerm x).2, x.2) := by
  refine Function.LeftInverse.injective (g := fun z : TwoBits => ((z.1.1 + z.1.2 + z.2.2, z.1.2 + z.2.1), z.2)) ?_
  rintro ⟨⟨a, b⟩, c, d⟩
  revert a b c d
  decide +kernel

private theorem bits_injective₃ :
    Function.Injective fun x : TwoBits => ((bitPerm x).2, x.1) := by
  refine Function.LeftInverse.injective (g := fun z : TwoBits => (z.2, (z.1.2 + z.2.2, z.1.1 + z.2.1 + z.1.2))) ?_
  rintro ⟨⟨a, b⟩, c, d⟩
  revert a b c d
  decide +kernel

private theorem bits_injective₄ :
    Function.Injective fun x : TwoBits => ((bitPerm x).1, x.1) := by
  refine Function.LeftInverse.injective
    (g := fun z : TwoBits => (z.2, (z.1.1 + z.2.1, z.1.2 + z.2.2 + z.1.1 + z.2.1))) ?_
  rintro ⟨⟨a, b⟩, c, d⟩
  revert a b c d
  decide +kernel

/-- The gate of `fourPerm` is a perfect tensor. -/
theorem isPerfectTensor_fourPerm : IsPerfectTensor (permGate fourPerm) := by
  refine isPerfectTensor_permGate fourPerm (bijective_of_bits _ bits_injective₁ fun x => ?_)
    (bijective_of_bits _ bits_injective₂ fun x => ?_) (bijective_of_bits _ bits_injective₃ fun x => ?_)
    (bijective_of_bits _ bits_injective₄ fun x => ?_) <;>
  simp only [fourPerm_apply, Equiv.apply_symm_apply]

theorem perfectTensorFour : PerfectTensorFour := ⟨permGate fourPerm, isPerfectTensor_fourPerm⟩

end StrongKDesign

end
