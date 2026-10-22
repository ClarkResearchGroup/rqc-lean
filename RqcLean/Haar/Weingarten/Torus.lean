import RqcLean.Haar.Weingarten.Basic
import RqcLean.Haar.Commutant
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Logic.Equiv.Fintype

/-!
# General Weingarten calculus: torus, symmetry and transitivity steps for the commutant

Three elementary constraints on a matrix `Z` in the commutant of `{U^{⊗k} : U ∈ U(d)}`
(`InCommutant d k Z`), used in the proof of the first fundamental theorem for `k ≤ d`:

* **(T) torus step.**  Commuting with `D_θ^{⊗k}` for the diagonal unitaries `D_θ = diag (exp (i θ_a))`
  forces `Z i j = 0` unless `i` and `j` take every value `a` equally often
  (`count_eq_of_inCommutant_apply_ne_zero`), equivalently unless `j = i ∘ π` for a permutation `π` of the
  `k` slots (`exists_perm_of_inCommutant_apply_ne_zero`).
* **(S) symmetry step.**  Commuting with `P_ρ^{⊗k}` for the permutation unitaries `P_ρ` of the basis
  gives `Z (ρ ∘ i) (ρ ∘ j) = Z i j` for every `ρ : Equiv.Perm (Fin d)`
  (`inCommutant_apply_perm_comp`).
* **Multiple transitivity.**  For `k ≤ d` every injective `i : Idx d k` is `ρ ∘ canonIdx h` for a
  permutation `ρ` of the basis, where `canonIdx h m = m` is the canonical injection
  (`exists_perm_comp_canonIdx`).

## Main results

* `diagU θ`: the diagonal unitary; `tpow_diagU`: its tensor power is the diagonal matrix with entries
  `exp (i ∑ m, θ (i m))`;
* `inCommutant_apply_mul_sub`: `Z i j * (exp (i ∑ θ (i m)) - exp (i ∑ θ (j m))) = 0` for `Z` in the commutant;
  `eq_of_exp_mul_pi_div_eq`: `exp (i n π / k)` detects `n ∈ {0, …, k}`;
* `count_eq_of_inCommutant_apply_ne_zero`: `Z i j ≠ 0 → ∀ a, #{m | i m = a} = #{m | j m = a}`, and its
  contrapositive `inCommutant_apply_eq_zero_of_counts_ne`;
* `exists_perm_of_counts_eq`: equal counts of every value gives `j = i ∘ π` for some
  `π : Equiv.Perm (Fin k)`; `exists_perm_of_inCommutant_apply_ne_zero` combines the two;
* `tpow_permU_apply`, `inCommutant_apply_perm_comp`: the symmetry step;
* `canonIdx`, `canonIdx_injective`, `exists_perm_comp_canonIdx`: multiple transitivity.
-/

open Matrix

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-! ## The diagonal unitaries and step (T) -/

/-- the diagonal unitary `diag (exp (i θ_a))` -/
def diagU (θ : Fin d → ℝ) : UG d :=
  ⟨Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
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

/-- the `k`-fold tensor power of `diagU θ` is diagonal, with entry `exp (i ∑ m, θ (i m))` at `(i, i)` -/
theorem tpow_diagU (θ : Fin d → ℝ) :
    tpow k (diagU θ : Matrix (Fin d) (Fin d) ℂ)
      = Matrix.diagonal fun i : Idx d k => Complex.exp (((∑ m, θ (i m) : ℝ) : ℂ) * Complex.I) := by
  ext i j
  rw [tpow_apply, diagU_coe]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (Matrix.diagonal_apply_ne _ hm)

/-- a matrix in the commutant satisfies `Z i j * (exp (i ∑ θ (i m)) - exp (i ∑ θ (j m))) = 0` -/
theorem inCommutant_apply_mul_sub {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z)
    (θ : Fin d → ℝ) (i j : Idx d k) :
    Z i j * (Complex.exp (((∑ m, θ (i m) : ℝ) : ℂ) * Complex.I)
      - Complex.exp (((∑ m, θ (j m) : ℝ) : ℂ) * Complex.I)) = 0 := by
  have h := congrFun (congrFun (hZ (diagU θ)) i) j
  rw [tpow_diagU, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  rw [mul_sub]
  linear_combination h

/-- the exponential of `i n π / k` detects `n` among the integers `0, …, k`: if `exp (i ni π / k) =
exp (i nj π / k)` with `ni, nj ≤ k` then `ni = nj` -/
theorem eq_of_exp_mul_pi_div_eq {k : ℕ} (hk : 0 < k) {ni nj : ℕ} (hi : ni ≤ k) (hj : nj ≤ k)
    (h : Complex.exp (((ni * (Real.pi / k) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((nj * (Real.pi / k) : ℝ) : ℂ) * Complex.I)) : ni = nj := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hI := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one, Complex.mul_re] at hI
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2 : (ni : ℝ) = nj + 2 * n * k := by
    field_simp at hI
    nlinarith [hI, Real.pi_pos]
  have h3 : (ni : ℤ) = nj + 2 * n * k := by exact_mod_cast h2
  have hi' : (ni : ℤ) ≤ k := by exact_mod_cast hi
  have hj' : (nj : ℤ) ≤ k := by exact_mod_cast hj
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hlt | heq | hgt
    · exfalso
      nlinarith [(show (n : ℤ) ≤ -1 by omega), (show (0 : ℤ) ≤ ni by positivity)]
    · exact heq
    · exfalso
      nlinarith [(show (1 : ℤ) ≤ n by omega), (show (0 : ℤ) ≤ nj by positivity)]
  subst hn0
  omega

/-- **Step (T).**  If `Z` is in the commutant and `Z i j ≠ 0`, then every value `a` occurs equally often in
`i` and `j`. -/
theorem count_eq_of_inCommutant_apply_ne_zero {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) {i j : Idx d k} (hij : Z i j ≠ 0) (a : Fin d) :
    (Finset.univ.filter fun m => i m = a).card = (Finset.univ.filter fun m => j m = a).card := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · have key := inCommutant_apply_mul_sub hZ (fun b => if b = a then Real.pi / k else 0) i j
    have hsum : ∀ l : Idx d k, (∑ m, (fun b : Fin d => if b = a then Real.pi / k else 0) (l m))
        = ((Finset.univ.filter fun m => l m = a).card : ℕ) * (Real.pi / k) := by
      intro l
      simp only
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum i, hsum j] at key
    have hne : (Complex.exp (((((Finset.univ.filter fun m => i m = a).card : ℕ) * (Real.pi / k) : ℝ)
        : ℂ) * Complex.I) - Complex.exp (((((Finset.univ.filter fun m => j m = a).card : ℕ)
        * (Real.pi / k) : ℝ) : ℂ) * Complex.I)) = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · exact absurd h hij
      · exact h
    have hle : ∀ l : Idx d k, (Finset.univ.filter fun m => l m = a).card ≤ k := fun l => by
      calc (Finset.univ.filter fun m => l m = a).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_filter_le _ _
        _ = k := by simp
    exact eq_of_exp_mul_pi_div_eq hk (hle i) (hle j) (sub_eq_zero.mp hne)

/-- two index tuples with the same counts of every value differ by a permutation of the slots -/
theorem exists_perm_of_counts_eq {i j : Idx d k}
    (h : ∀ a, (Finset.univ.filter fun m => i m = a).card = (Finset.univ.filter fun m => j m = a).card) :
    ∃ π : Equiv.Perm (Fin k), j = i ∘ π := by
  have hf : ∀ a : Fin d, Nonempty ({m // j m = a} ≃ {m // i m = a}) := fun a => by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (h a).symm
  let f : ∀ a : Fin d, {m // j m = a} ≃ {m // i m = a} := fun a => Classical.choice (hf a)
  refine ⟨(Equiv.sigmaFiberEquiv j).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv i)), ?_⟩
  funext m
  exact ((f (j m) ⟨m, rfl⟩).2).symm

/-- **Step (T), permutation form.**  If `Z i j ≠ 0` for `Z` in the commutant, then `j = i ∘ π` for some
permutation `π` of the `k` slots. -/
theorem exists_perm_of_inCommutant_apply_ne_zero {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) {i j : Idx d k} (hij : Z i j ≠ 0) :
    ∃ π : Equiv.Perm (Fin k), j = i ∘ π :=
  exists_perm_of_counts_eq (count_eq_of_inCommutant_apply_ne_zero hZ hij)

/-- contrapositive of step (T): `Z i j = 0` as soon as some value occurs a different number of times
in `i` and in `j` -/
theorem inCommutant_apply_eq_zero_of_counts_ne {Z : Matrix (Idx d k) (Idx d k) ℂ}
    (hZ : InCommutant d k Z) {i j : Idx d k} {a : Fin d}
    (h : (Finset.univ.filter fun m => i m = a).card ≠ (Finset.univ.filter fun m => j m = a).card) :
    Z i j = 0 := by
  by_contra hij
  exact h (count_eq_of_inCommutant_apply_ne_zero hZ hij a)

/-! ## Permutation unitaries and step (S) -/

/-- the entries of the `k`-fold tensor power of a permutation unitary: `P_ρ^{⊗k} i l = [l = ρ ∘ i]` -/
theorem tpow_permU_apply (ρ : Equiv.Perm (Fin d)) (i l : Idx d k) :
    tpow k (permU ρ : Matrix (Fin d) (Fin d) ℂ) i l = if l = ⇑ρ ∘ i then 1 else 0 := by
  have hp : ∀ a b : Fin d, (permU ρ : Matrix (Fin d) (Fin d) ℂ) a b = if b = ρ a then 1 else 0 := by
    intro a b
    simp [permU, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def, eq_comm]
  simp only [tpow_apply, hp]
  by_cases h : l = ⇑ρ ∘ i
  · subst h
    simp
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp h
    simp only [h, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simpa using hm)

/-- **Step (S).**  A matrix in the commutant is invariant under relabelling the basis by a permutation:
`Z (ρ ∘ i) (ρ ∘ j) = Z i j`. -/
theorem inCommutant_apply_perm_comp {Z : Matrix (Idx d k) (Idx d k) ℂ} (hZ : InCommutant d k Z)
    (ρ : Equiv.Perm (Fin d)) (i j : Idx d k) : Z (⇑ρ ∘ i) (⇑ρ ∘ j) = Z i j := by
  have h := congrFun (congrFun (hZ (permU ρ)) i) (⇑ρ ∘ j)
  have hinj : ∀ a b : Idx d k, (⇑ρ ∘ a = ⇑ρ ∘ b) ↔ a = b := fun a b => ρ.injective.comp_left.eq_iff
  simp only [Matrix.mul_apply, tpow_permU_apply, hinj, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-! ## Multiple transitivity -/

/-- the canonical injection `Fin k → Fin d` for `k ≤ d` -/
def canonIdx (h : k ≤ d) : Idx d k := fun m => Fin.castLE h m

theorem canonIdx_injective (h : k ≤ d) : Function.Injective (canonIdx h) :=
  fun _ _ hab => Fin.ext (by simpa [canonIdx] using congrArg Fin.val hab)

/-- for `k ≤ d` every injective `i : Idx d k` is `ρ ∘ canonIdx h` for a permutation `ρ` of the basis -/
theorem exists_perm_comp_canonIdx (h : k ≤ d) {i : Idx d k} (hi : Function.Injective i) :
    ∃ ρ : Equiv.Perm (Fin d), i = ⇑ρ ∘ canonIdx h := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (canonIdx h) i (canonIdx_injective h) hi
  exact ⟨ρ, funext fun m => (hρ m).symm⟩

end Rqc.Weingarten
