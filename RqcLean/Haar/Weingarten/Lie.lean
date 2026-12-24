import RqcLean.Haar.Weingarten.Torus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Weingarten calculus: the infinitesimal action of `𝔲(d)` on `(ℂ^d)^{⊗k}` (step L)

For a matrix `E`, `lieAct k E = Σ_m 1 ⊗ ⋯ ⊗ E ⊗ ⋯ ⊗ 1` (`E` in slot `m`) is the derivative of `tpow k`
at the identity in direction `E`.  Differentiating `tpow k (γ t) * Z = Z * tpow k (γ t)` along curves of
unitaries through `1` shows that every `Z` in the commutant of `U^{⊗k}` also commutes with
`lieAct k E` for every `E : Matrix (Fin d) (Fin d) ℂ` (the curves: real rotations and
`[[cos t, i sin t], [i sin t, cos t]]` in a coordinate plane, and diagonal phases; then linearity).

## Main results

* `lieAct`, `lieAct_apply`, `lieAct_add`, `lieAct_smul`, `lieAct_sum`: the infinitesimal action and its
  linearity in `E`;
* `hasDerivAt_tpow_apply`: `d/dt (tpow k (γ t)) i j = lieAct k (γ' 0) i j` at `t = 0` for a curve with
  `γ 0 = 1`;
* `InCommutant.lieAct_comm_of_curve`: velocity of a curve of unitaries through `1`;
* `exists_unitary_curve_rot`, `hasDerivAt_diagU_apply`: the explicit curves of unitaries (rotation-type
  curves `1 + (cos t - 1) P + sin t X` and diagonal phases);
* `mem_of_unitary_curves`: a complex subspace of `Matrix (Fin d) (Fin d) ℂ` that contains the velocity at `1` of every
  curve of unitaries through `1` is the whole space;
* `InCommutant.lieAct_comm` (**step L**): `lieAct k E * Z = Z * lieAct k E` for `Z` in the commutant;
  `InCommutant.lieAct_comm_single_self`, `InCommutant.lieAct_comm_single_of_ne` are its cases of matrix units;
* `lieAct_comm_of_smul`: the commutation relation for `c • E`, `c ≠ 0`, gives the one for `E`;
* `lieAct_single_summand`, `lieAct_single_apply_row`, `lieAct_single_apply_col`: the entries of
  `lieAct k (single a b 1)`;
* `lieAct_single_mul_apply`, `mul_lieAct_single_apply`: the row and column formulas for a matrix unit
  `E = single a b 1`, used in the proof of the first fundamental theorem.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-- the infinitesimal action `Σ_m 1 ⊗ ⋯ ⊗ E ⊗ ⋯ ⊗ 1` (`E` in slot `m`) of `E` on `(ℂ^d)^{⊗k}`, i.e. the
derivative of `tpow k` at `1` in direction `E` -/
def lieAct (k : ℕ) (E : Matrix (Fin d) (Fin d) ℂ) : Matrix (Idx d k) (Idx d k) ℂ :=
  Matrix.of fun i j =>
    ∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Fin d) (Fin d) ℂ) (i m') (j m')) * E (i m) (j m)

theorem lieAct_apply (k : ℕ) (E : Matrix (Fin d) (Fin d) ℂ) (i j : Idx d k) :
    lieAct k E i j =
      ∑ m, (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Fin d) (Fin d) ℂ) (i m') (j m')) * E (i m) (j m) :=
  rfl

theorem lieAct_add (k : ℕ) (E F : Matrix (Fin d) (Fin d) ℂ) :
    lieAct k (E + F) = lieAct k E + lieAct k F := by
  ext i j
  simp only [lieAct_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem lieAct_smul (k : ℕ) (c : ℂ) (E : Matrix (Fin d) (Fin d) ℂ) :
    lieAct k (c • E) = c • lieAct k E := by
  ext i j
  simp only [lieAct_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem lieAct_sum (k : ℕ) {ι : Type*} (s : Finset ι) (E : ι → Matrix (Fin d) (Fin d) ℂ) :
    lieAct k (∑ x ∈ s, E x) = ∑ x ∈ s, lieAct k (E x) := by
  ext i j
  simp only [lieAct_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- the entries of `tpow k (γ t)` are differentiable at `t = 0` with derivative `lieAct k γ'(0)`, for a
curve of matrices with `γ 0 = 1` -/
theorem hasDerivAt_tpow_apply {γ : ℝ → Matrix (Fin d) (Fin d) ℂ} {G : Matrix (Fin d) (Fin d) ℂ}
    (hγ : ∀ a b, HasDerivAt (fun t => γ t a b) (G a b) 0) (h0 : γ 0 = 1) (i j : Idx d k) :
    HasDerivAt (fun t => tpow k (γ t) i j) (lieAct k G i j) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := (0 : ℝ))
    (f := fun m t => γ t (i m) (j m)) (f' := fun m => G (i m) (j m)) fun m _ => hγ (i m) (j m)
  simp only [tpow_apply, lieAct_apply, h0, smul_eq_mul] at h ⊢
  exact h

/-- if `Z` commutes with `tpow k U` for all unitaries, it commutes with `lieAct k G` for the velocity `G`
of any curve of unitaries through `1` -/
theorem InCommutant.lieAct_comm_of_curve {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z)
    {γ : ℝ → UG d} {G : Matrix (Fin d) (Fin d) ℂ}
    (hγ : ∀ a b, HasDerivAt (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ) a b) (G a b) 0)
    (h0 : γ 0 = 1) :
    lieAct k G * Z = Z * lieAct k G := by
  have h0' : (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ)) 0 = 1 := by
    show ((γ 0 : UG d) : Matrix (Fin d) (Fin d) ℂ) = 1
    rw [h0]; rfl
  ext i j
  have h1 : HasDerivAt (fun t => ∑ l, tpow k (γ t : Matrix (Fin d) (Fin d) ℂ) i l * Z l j)
      (∑ l, lieAct k G i l * Z l j) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_tpow_apply hγ h0' i l).mul_const (Z l j)
  have h2 : HasDerivAt (fun t => ∑ l, Z i l * tpow k (γ t : Matrix (Fin d) (Fin d) ℂ) l j)
      (∑ l, Z i l * lieAct k G l j) 0 :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_tpow_apply hγ h0' l j).const_mul (Z i l)
  have h3 : (fun t => ∑ l, tpow k (γ t : Matrix (Fin d) (Fin d) ℂ) i l * Z l j)
      = fun t => ∑ l, Z i l * tpow k (γ t : Matrix (Fin d) (Fin d) ℂ) l j := by
    funext t
    have := congrFun (congrFun (hZ (γ t)) i) j
    simpa only [Matrix.mul_apply] using this
  rw [h3] at h1
  simpa only [Matrix.mul_apply] using h1.unique h2

/-! ### Curves of unitaries through `1` -/

/-- a rotation-type curve of unitaries through `1` with velocity `X`: for matrices `P`, `X` with
`P` a self-adjoint idempotent, `X` skew-adjoint, `P X = X P = X` and `X² = -P`, the curve
`1 + (cos t - 1) P + sin t X` is unitary -/
theorem exists_unitary_curve_rot (P X : Matrix (Fin d) (Fin d) ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hX : Xᴴ = -X) (hPX : P * X = X) (hXP : X * P = X)
    (hXX : X * X = -P) :
    ∃ γ : ℝ → UG d, γ 0 = 1 ∧
      ∀ a b, HasDerivAt (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ) a b) (X a b) 0 := by
  have key : ∀ c s : ℂ, star c = c → star s = s → c ^ 2 + s ^ 2 = 1 →
      (1 + (c - 1) • P + s • X) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    intro c s hc hs hcs
    rw [mem_unitaryGroup_iff_mul_conjTranspose]
    have hstar : (1 + (c - 1) • P + s • X)ᴴ = 1 + (c - 1) • P - s • X := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_sub, star_one, hc, hs, hP, hX, smul_neg]
      abel
    rw [hstar]
    simp only [add_mul, mul_add, sub_eq_add_neg, mul_neg, neg_mul, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hPP, hPX, hXP, hXX, smul_neg]
    linear_combination (norm := module) hcs • P
  have hU : ∀ t : ℝ, (1 + ((Real.cos t : ℂ) - 1) • P + (Real.sin t : ℂ) • X)
      ∈ Matrix.unitaryGroup (Fin d) ℂ := fun t =>
    key _ _ (Complex.conj_ofReal _) (Complex.conj_ofReal _)
      (by exact_mod_cast Real.cos_sq_add_sin_sq t)
  refine ⟨fun t => ⟨_, hU t⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp
  · intro a b
    have hc : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 :=
      (Real.hasDerivAt_cos 0).ofReal_comp
    have hs : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
      (Real.hasDerivAt_sin 0).ofReal_comp
    have := (((hc.sub_const 1).mul_const (P a b)).const_add ((1 : Matrix (Fin d) (Fin d) ℂ) a b)).fun_add
      (hs.mul_const (X a b))
    simpa [Matrix.add_apply, Matrix.smul_apply] using this

/-- the entries of the diagonal unitary `diag (exp (i t) at a, 1 elsewhere)` have derivative
`i · single a a 1` at `t = 0` -/
theorem hasDerivAt_diagU_apply (a p q : Fin d) :
    HasDerivAt
      (fun t : ℝ => (diagU (fun x => if x = a then t else 0) : Matrix (Fin d) (Fin d) ℂ) p q)
      (Complex.I * Matrix.single a a (1 : ℂ) p q) 0 := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hpa : p = a
    · subst hpa
      simp only [diagU_coe, Matrix.diagonal_apply_eq, ite_true, Matrix.single_apply_same, mul_one]
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
      simpa using this
    · have h1 : ∀ t : ℝ, (diagU (fun x => if x = a then t else 0) :
          Matrix (Fin d) (Fin d) ℂ) p p = 1 := fun t => by
        simp [diagU_coe, hpa]
      have h2 : Matrix.single a a (1 : ℂ) p p = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hpa h.1.symm)
      simp only [h1, h2, mul_zero]
      exact hasDerivAt_const _ _
  · have h1 : ∀ t : ℝ, (diagU (fun x => if x = a then t else 0) :
        Matrix (Fin d) (Fin d) ℂ) p q = 0 := fun t => by
      simp [diagU_coe, Matrix.diagonal_apply_ne _ hpq]
    have h2 : Matrix.single a a (1 : ℂ) p q = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hpq (h.1.symm.trans h.2))
    simp only [h1, h2, mul_zero]
    exact hasDerivAt_const _ _

/-- the commutation `lieAct k E * Z = Z * lieAct k E` for `c • E` with `c ≠ 0` gives it for `E` -/
theorem lieAct_comm_of_smul {Z : Matrix (Idx d k) (Idx d k) ℂ} {c : ℂ} (hc : c ≠ 0)
    {E : Matrix (Fin d) (Fin d) ℂ} (h : lieAct k (c • E) * Z = Z * lieAct k (c • E)) :
    lieAct k E * Z = Z * lieAct k E := by
  rw [lieAct_smul, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ hc h

/-- **Curves of unitaries through `1` span.** A complex subspace that contains the velocity at `1` of every curve of
unitaries through `1` is the whole matrix space. The proof uses the curves of `exists_unitary_curve_rot` in the
coordinate planes and the diagonal phases of `hasDerivAt_diagU_apply`. -/
theorem mem_of_unitary_curves (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hL : ∀ (γ : ℝ → UG d) (G : Matrix (Fin d) (Fin d) ℂ), γ 0 = 1 →
      (∀ a b, HasDerivAt (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ) a b) (G a b) 0) → G ∈ L)
    (M : Matrix (Fin d) (Fin d) ℂ) : M ∈ L := by
  have hdiag : ∀ a, Matrix.single a a (1 : ℂ) ∈ L := by
    intro a
    refine (L.smul_mem_iff Complex.I_ne_zero).1 ?_
    refine hL (fun t => diagU (fun x => if x = a then t else 0)) _ ?_ fun p q => ?_
    · apply Subtype.ext
      simp [diagU_coe]
    · simpa using hasDerivAt_diagU_apply a p q
  have hoff : ∀ a b, a ≠ b → Matrix.single a b (1 : ℂ) ∈ L := by
    intro a b hab
    have hba : b ≠ a := hab.symm
    set P : Matrix (Fin d) (Fin d) ℂ := Matrix.single a a 1 + Matrix.single b b 1 with hPdef
    set J : Matrix (Fin d) (Fin d) ℂ := Matrix.single b a 1 - Matrix.single a b 1 with hJdef
    set K : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1 + Matrix.single b a 1 with hKdef
    have hP : Pᴴ = P := by
      simp [hPdef]
    have hPP : P * P = P := by
      simp [hPdef, add_mul, mul_add, hab, hba]
    have hJ : Jᴴ = -J := by
      simp [hJdef]
    have hPJ : P * J = J := by
      simp [hPdef, hJdef, add_mul, mul_sub, hab, hba]
    have hJP : J * P = J := by
      simp [hPdef, hJdef, mul_add, sub_mul, hab, hba]
      abel
    have hJJ : J * J = -P := by
      simp [hJdef, hPdef, sub_mul, mul_sub, hab, hba]
      abel
    have hK : (Complex.I • K)ᴴ = -(Complex.I • K) := by
      have hKs : Kᴴ = K := by
        simp [hKdef, add_comm]
      rw [Matrix.conjTranspose_smul, hKs]
      simp
    have hPK : P * (Complex.I • K) = Complex.I • K := by
      simp [hPdef, hKdef, add_mul, mul_add, hab, hba]
    have hKP : (Complex.I • K) * P = Complex.I • K := by
      simp [hPdef, hKdef, add_mul, mul_add, hab, hba]
      abel
    have hKK : (Complex.I • K) * (Complex.I • K) = -P := by
      simp [hKdef, hPdef, add_mul, mul_add, hab, hba, Matrix.single_neg]
    obtain ⟨γ₁, h₁0, h₁⟩ := exists_unitary_curve_rot P J hP hPP hJ hPJ hJP hJJ
    obtain ⟨γ₂, h₂0, h₂⟩ := exists_unitary_curve_rot P (Complex.I • K) hP hPP hK hPK hKP hKK
    have hcJ := hL γ₁ J h₁0 h₁
    have hcK := (L.smul_mem_iff Complex.I_ne_zero).1 (hL γ₂ _ h₂0 h₂)
    have hsplit : (Matrix.single a b (1 : ℂ)) = (1 / 2 : ℂ) • (K + (-1 : ℂ) • J) := by
      ext p q
      simp [hKdef, hJdef, Matrix.add_apply]
      ring
    rw [hsplit]
    exact L.smul_mem _ (L.add_mem hcK (L.smul_mem _ hcJ))
  have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  rw [hM]
  refine L.sum_mem fun a _ => L.sum_mem fun b _ => L.smul_mem _ ?_
  by_cases hab : a = b
  · subst hab
    exact hdiag a
  · exact hoff a b hab

/-- **Step (L).**  A matrix in the commutant of `U^{⊗k}` commutes with the infinitesimal action of every
`E : Matrix (Fin d) (Fin d) ℂ`. -/
theorem InCommutant.lieAct_comm {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z)
    (E : Matrix (Fin d) (Fin d) ℂ) :
    lieAct k E * Z = Z * lieAct k E := by
  let L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    { carrier := {M | lieAct k M * Z = Z * lieAct k M}
      add_mem' := fun {M N} hM hN => by
        simp only [Set.mem_ofPred_eq] at hM hN ⊢
        rw [lieAct_add, Matrix.add_mul, Matrix.mul_add, hM, hN]
      zero_mem' := by
        have h0 : lieAct k (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simpa using lieAct_smul k 0 (0 : Matrix _ _ ℂ)
        simp [h0]
      smul_mem' := fun c M hM => by
        simp only [Set.mem_ofPred_eq] at hM ⊢
        rw [lieAct_smul, Matrix.smul_mul, Matrix.mul_smul, hM] }
  exact mem_of_unitary_curves L (fun _ _ h0 hγ => hZ.lieAct_comm_of_curve hγ h0) E

/-- step (L) for the diagonal matrix units -/
theorem InCommutant.lieAct_comm_single_self {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) (a : Fin d) :
    lieAct k (Matrix.single a a (1 : ℂ)) * Z = Z * lieAct k (Matrix.single a a (1 : ℂ)) :=
  hZ.lieAct_comm _

/-- step (L) for the off-diagonal matrix units -/
theorem InCommutant.lieAct_comm_single_of_ne {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) {a b : Fin d} (_hab : a ≠ b) :
    lieAct k (Matrix.single a b (1 : ℂ)) * Z = Z * lieAct k (Matrix.single a b (1 : ℂ)) :=
  hZ.lieAct_comm _

/-- the single summand of `lieAct k (single a b 1) i j` -/
theorem lieAct_single_summand (a b : Fin d) (i j : Idx d k) (m : Fin k) :
    (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Fin d) (Fin d) ℂ) (i m') (j m')) *
        Matrix.single a b (1 : ℂ) (i m) (j m)
      = if i m = a ∧ j m = b ∧ ∀ m' ∈ Finset.univ.erase m, i m' = j m' then 1 else 0 := by
  have e : (a = i m ∧ b = j m) ↔ (i m = a ∧ j m = b) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [Matrix.one_apply, Finset.prod_boole, Matrix.single_apply, e]
  split_ifs <;> simp_all

/-- entries of the infinitesimal action of a matrix unit, indexed by the slot `m` and the row -/
theorem lieAct_single_apply_row (a b : Fin d) (i j : Idx d k) :
    lieAct k (Matrix.single a b (1 : ℂ)) i j
      = ∑ m, if i m = a ∧ j = Function.update i m b then 1 else 0 := by
  rw [lieAct_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lieAct_single_summand]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, funext fun m' => ?_⟩
    by_cases hm : m' = m
    · subst hm; simp [h2]
    · simp [Function.update_of_ne hm, (h3 m' (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)).symm]
  · rintro ⟨h1, rfl⟩
    refine ⟨h1, by simp, fun m' hm' => ?_⟩
    simp [Function.update_of_ne (Finset.mem_erase.mp hm').1]

/-- entries of the infinitesimal action of a matrix unit, indexed by the slot `m` and the column -/
theorem lieAct_single_apply_col (a b : Fin d) (i j : Idx d k) :
    lieAct k (Matrix.single a b (1 : ℂ)) i j
      = ∑ m, if j m = b ∧ i = Function.update j m a then 1 else 0 := by
  rw [lieAct_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lieAct_single_summand]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, funext fun m' => ?_⟩
    by_cases hm : m' = m
    · subst hm; simp [h1]
    · simp [Function.update_of_ne hm, h3 m' (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)]
  · rintro ⟨h1, rfl⟩
    refine ⟨by simp, h1, fun m' hm' => ?_⟩
    simp [Function.update_of_ne (Finset.mem_erase.mp hm').1]

/-- row formula: `(lieAct (E_ab) * Y) i l = Σ_{m : i m = a} Y (i[m ↦ b]) l` -/
theorem lieAct_single_mul_apply (a b : Fin d) (Y : Matrix (Idx d k) (Idx d k) ℂ) (i l : Idx d k) :
    (lieAct k (Matrix.single a b 1) * Y) i l
      = ∑ m ∈ Finset.univ.filter (fun m => i m = a), Y (Function.update i m b) l := by
  simp only [Matrix.mul_apply, lieAct_single_apply_row, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : i m = a
  · simp [hm]
  · simp [hm]

/-- column formula: `(Y * lieAct (E_ab)) i l = Σ_{m : l m = b} Y i (l[m ↦ a])` -/
theorem mul_lieAct_single_apply (a b : Fin d) (Y : Matrix (Idx d k) (Idx d k) ℂ) (i l : Idx d k) :
    (Y * lieAct k (Matrix.single a b 1)) i l
      = ∑ m ∈ Finset.univ.filter (fun m => l m = b), Y i (Function.update l m a) := by
  simp only [Matrix.mul_apply, lieAct_single_apply_col, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : l m = b
  · simp [hm]
  · simp [hm]

end Rqc.Weingarten
