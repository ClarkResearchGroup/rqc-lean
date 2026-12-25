import RqcLean.Haar.Weingarten.Basic
import RqcLean.Haar.Commutant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# General Weingarten calculus: the infinitesimal action of `𝔲(d)` on `(ℂ^d)^{⊗k}` (step L)

For a matrix `E`, `lieAct k E = Σ_m 1 ⊗ ⋯ ⊗ E ⊗ ⋯ ⊗ 1` (`E` in slot `m`) is the derivative of `tpow k`
at the identity in direction `E`.  Differentiating `tpow k (γ t) * Z = Z * tpow k (γ t)` along curves of
unitaries through `1` shows that every `Z` in the commutant of `U^{⊗k}` also commutes with
`lieAct k E` for every `E : Matrix (Fin d) (Fin d) ℂ` (the curves `V diag (exp (i t λ)) V†` have velocity
`i V diag λ V†`, which is `i H` for an arbitrary Hermitian `H`; then linearity).

## Main results

* `lieAct`, `lieAct_apply`, `lieAct_add`, `lieAct_smul`, `lieAct_sum`: the infinitesimal action and its
  linearity in `E`;
* `hasDerivAt_tpow_apply`: `d/dt (tpow k (γ t)) i j = lieAct k (γ' 0) i j` at `t = 0` for a curve with
  `γ 0 = 1`;
* `InCommutant.lieAct_comm_of_curve`: velocity of a curve of unitaries through `1`;
* `diagU θ`: the diagonal unitary `diag (exp (i θ_a))`;
* `mem_of_unitary_curves`: a complex subspace of `Matrix (Fin d) (Fin d) ℂ` that contains the velocity at `1` of every
  curve of unitaries through `1` is the whole space;
* `InCommutant.lieAct_comm` (**step L**): `lieAct k E * Z = Z * lieAct k E` for `Z` in the commutant;
* `lieAct_single_summand`, `lieAct_single_apply_row`: the entries of `lieAct k (single a b 1)`.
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

/-- the diagonal unitary `diag (exp (i θ_a))` -/
def diagU (θ : Fin d → ℝ) : UG d :=
  ⟨Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I), by
    rw [mem_unitaryGroup_iff_mul_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp
    · simp [hab]⟩

theorem diagU_coe (θ : Fin d → ℝ) :
    (diagU θ : Matrix (Fin d) (Fin d) ℂ)
      = Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I) := rfl

open ComplexStarModule in
/-- **Curves of unitaries through `1` span.** A complex subspace that contains the velocity at `1` of every curve of
unitaries through `1` is the whole matrix space. For a Hermitian `H = V diag λ V†` the curve `V diag (exp (i t λ)) V†`
has velocity `i H`, and every matrix is `H + i K` with `H`, `K` Hermitian. -/
theorem mem_of_unitary_curves (L : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hL : ∀ (γ : ℝ → UG d) (G : Matrix (Fin d) (Fin d) ℂ), γ 0 = 1 →
      (∀ a b, HasDerivAt (fun t => (γ t : Matrix (Fin d) (Fin d) ℂ) a b) (G a b) 0) → G ∈ L)
    (M : Matrix (Fin d) (Fin d) ℂ) : M ∈ L := by
  have hherm : ∀ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian → H ∈ L := by
    intro H hH
    obtain ⟨V, l, hVl⟩ : ∃ (V : UG d) (l : Fin d → ℝ),
        H = (V : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun x => (l x : ℂ))
          * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ :=
      ⟨hH.eigenvectorUnitary, hH.eigenvalues, by
        conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
        rfl⟩
    have hent : ∀ (f : Fin d → ℂ) (a b : Fin d),
        ((V : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal f * (V : Matrix (Fin d) (Fin d) ℂ)ᴴ) a b
          = ∑ x, (V : Matrix (Fin d) (Fin d) ℂ) a x * f x * star ((V : Matrix (Fin d) (Fin d) ℂ) b x) :=
      fun f a b => by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    refine (L.smul_mem_iff Complex.I_ne_zero).1 ?_
    refine hL (fun t => V * diagU (fun x => t * l x) * star V) _ ?_ fun a b => ?_
    · have h1 : diagU (fun x => (0 : ℝ) * l x) = 1 := Subtype.ext (by simp [diagU_coe])
      simp only [h1, mul_one]
      exact Unitary.mul_star_self V
    · have hγ : (fun t : ℝ => ((V * diagU (fun x => t * l x) * star V : UG d) : Matrix (Fin d) (Fin d) ℂ) a b)
          = fun t : ℝ => ∑ x, (V : Matrix (Fin d) (Fin d) ℂ) a x * Complex.exp (((t * l x : ℝ) : ℂ) * Complex.I)
              * star ((V : Matrix (Fin d) (Fin d) ℂ) b x) := funext fun t => hent _ a b
      have hG : (Complex.I • H) a b = ∑ x, (V : Matrix (Fin d) (Fin d) ℂ) a x * ((l x : ℂ) * Complex.I)
          * star ((V : Matrix (Fin d) (Fin d) ℂ) b x) := by
        rw [Matrix.smul_apply, hVl, hent, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hγ, hG]
      refine HasDerivAt.fun_sum fun x _ => ((HasDerivAt.const_mul _ ?_).mul_const _)
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (l x)).ofReal_comp.mul_const Complex.I).cexp
  rw [← realPart_add_I_smul_imaginaryPart M]
  exact L.add_mem (hherm _ (ℜ M).2) (L.smul_mem _ (hherm _ (ℑ M).2))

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

/-- the single summand of `lieAct k (single a b 1) i j` -/
theorem lieAct_single_summand (a b : Fin d) (i j : Idx d k) (m : Fin k) :
    (∏ m' ∈ Finset.univ.erase m, (1 : Matrix (Fin d) (Fin d) ℂ) (i m') (j m')) *
        Matrix.single a b (1 : ℂ) (i m) (j m)
      = if i m = a ∧ j m = b ∧ ∀ m' ∈ Finset.univ.erase m, i m' = j m' then 1 else 0 := by
  have e : (a = i m ∧ b = j m) ↔ (i m = a ∧ j m = b) :=
    ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [Matrix.one_apply, Finset.prod_boole, Matrix.single_apply, e]
  split_ifs <;> simp_all

/-- entries of the infinitesimal action of a matrix unit -/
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

end Rqc.Weingarten
