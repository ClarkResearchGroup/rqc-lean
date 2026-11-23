import RqcLean.Circuit.Local
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Field.GeomSum

/-!
# Weyl and Pauli operator bases on qudits

The clock-and-shift operators `X^a Z^b` on `Fin q` and their tensor products on the register `Reg n q`.

* `omega q = e^{2πi/q}`, a primitive `q`-th root of unity (`isPrimitiveRoot_omega`, `omega_pow_q`,
  `star_omega`);
* `weyl q (a, b)`, with entries `[x = y + a] ω^{b y}`, and `pauliStr s = ⊗ᵢ weyl q (s i)` on `Reg n q`;
* unitarity (`conjTranspose_weyl_mul_self`, `weyl_mul_conjTranspose_self`, `weyl_mem_unitary`,
  `conjTranspose_pauliStr_mul_self`, `pauliStr_mul_conjTranspose_self`, `pauliStr_mem_unitary`);
* entrywise completeness `sum_weyl_mul_star` and `sum_pauliStr_mul_star`;
* trace orthogonality `trace_conjTranspose_weyl_mul`, `trace_conjTranspose_pauliStr_mul`, `trace_weyl`,
  `trace_pauliStr`;
* for any family `P` with entrywise completeness constant `c`: `sum_mul_mul_conjTranspose`
  (`∑ P X Pᴴ = c tr X • 1`) and `eq_inv_smul_sum_trace_smul` (the expansion `M = c⁻¹ ∑ tr(Pᴴ M) P`), with
  the specializations `sum_pauliStr_mul_mul_conjTranspose` and `eq_pauliStr_expansion`.
-/

open Matrix

namespace Rqc

/-- `ω = e^{2πi/q}`. -/
noncomputable def omega (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

/-- The Weyl operator `X^a Z^b`: `(X^a Z^b)_{x y} = [x = y + a] ω^{b y}`. -/
noncomputable def weyl (q : ℕ) (l : Fin q × Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun x y => if x = y + l.1 then omega q ^ ((l.2 : ℕ) * (y : ℕ)) else 0

/-- The Pauli string operator `⊗ᵢ X^{aᵢ} Z^{bᵢ}` on the register. -/
noncomputable def pauliStr {n q : ℕ} (s : Fin n → Fin q × Fin q) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => ∏ i, weyl q (s i) (x i) (y i)

/-- The tensor product `⊗ᵢ A i` of single-site matrices, as a matrix on the register. -/
noncomputable def regKron {n q : ℕ} (A : Fin n → Matrix (Fin q) (Fin q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

section Omega

variable {q : ℕ} [NeZero q]

theorem isPrimitiveRoot_omega : IsPrimitiveRoot (omega q) q := by
  have h := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  unfold omega
  convert h using 2

theorem omega_pow_q : omega q ^ q = 1 := (isPrimitiveRoot_omega (q := q)).pow_eq_one

theorem norm_omega : ‖omega q‖ = 1 := (isPrimitiveRoot_omega (q := q)).norm'_eq_one (NeZero.ne q)

theorem omega_ne_zero : omega q ≠ 0 := by
  intro h
  have := norm_omega (q := q)
  rw [h] at this
  simp at this

theorem star_omega : star (omega q) = (omega q)⁻¹ := by
  have h : omega q * star (omega q) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    simp
  exact (eq_inv_of_mul_eq_one_right h)

theorem omega_pow_mul_star (k : ℕ) : omega q ^ k * star (omega q ^ k) = 1 := by
  rw [star_pow, star_omega, ← mul_pow, mul_inv_cancel₀ omega_ne_zero, one_pow]

/-- `∑_k ω^{k i} conj(ω^{k j}) = q [i = j]` over `k : Fin q`. -/
theorem sum_omega_pow_mul_star (i j : Fin q) :
    ∑ k : Fin q, omega q ^ ((k : ℕ) * (i : ℕ)) * star (omega q ^ ((k : ℕ) * (j : ℕ))) =
      if i = j then (q : ℂ) else 0 := by
  set z : ℂ := omega q ^ (i : ℕ) * star (omega q ^ (j : ℕ)) with hz
  have hterm : ∀ k : Fin q, omega q ^ ((k : ℕ) * (i : ℕ)) * star (omega q ^ ((k : ℕ) * (j : ℕ))) =
      z ^ (k : ℕ) := by
    intro k
    rw [hz, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (j : ℕ)]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) q]
  have hzq : z ^ q = 1 := by
    have hk : ∀ k : ℕ, omega q ^ (k * q) = 1 := fun k => by
      rw [mul_comm, pow_mul, omega_pow_q, one_pow]
    rw [hz, mul_pow, ← star_pow, ← pow_mul, ← pow_mul, hk, hk]
    simp
  by_cases hij : i = j
  · subst hij
    have : z = 1 := omega_pow_mul_star _
    simp [this]
  · have hz1 : z ≠ 1 := by
      intro h1
      apply hij
      have h2 : omega q ^ (i : ℕ) = omega q ^ (j : ℕ) := by
        have h3 : omega q ^ (i : ℕ) * star (omega q ^ (j : ℕ)) * omega q ^ (j : ℕ) = omega q ^ (j : ℕ) := by
          rw [← hz, h1, one_mul]
        have h4 : star (omega q ^ (j : ℕ)) * omega q ^ (j : ℕ) = 1 := by
          rw [mul_comm]; exact omega_pow_mul_star _
        rw [mul_assoc, h4, mul_one] at h3
        exact h3
      exact Fin.ext ((isPrimitiveRoot_omega (q := q)).pow_inj i.2 j.2 h2)
    rw [geom_sum_eq hz1, hzq]
    simp [hij]

end Omega

section WeylUnitary

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem weyl_apply (l : Fin q × Fin q) (x y : Fin q) :
    weyl q l x y = if x = y + l.1 then omega q ^ ((l.2 : ℕ) * (y : ℕ)) else 0 := rfl

theorem weyl_zero : weyl q 0 = 1 := by
  ext x y
  rw [weyl_apply, Matrix.one_apply]
  simp

theorem conjTranspose_weyl_mul_self (l : Fin q × Fin q) : (weyl q l)ᴴ * weyl q l = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.conjTranspose_apply, weyl_apply]
  rw [Finset.sum_eq_single (y + l.1)]
  · by_cases h : y = y'
    · subst h
      simp only [↓reduceIte]
      rw [mul_comm]
      exact omega_pow_mul_star _
    · have : ¬ (y + l.1 = y' + l.1) := fun h' => h (add_right_cancel h')
      simp [this, h]
  · intro x _ hx
    have : ¬ (x = y + l.1) := hx
    simp [this]
  · simp

theorem weyl_mul_conjTranspose_self (l : Fin q × Fin q) : weyl q l * (weyl q l)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_weyl_mul_self l)

theorem weyl_mem_unitary (l : Fin q × Fin q) : weyl q l ∈ Matrix.unitaryGroup (Fin q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose]
  exact weyl_mul_conjTranspose_self l

/-- Entrywise completeness of the Weyl operators. -/
theorem sum_weyl_mul_star (x y x' y' : Fin q) :
    ∑ l : Fin q × Fin q, weyl q l x y * star (weyl q l x' y') =
      if x = x' ∧ y = y' then (q : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Fin q, ∑ b : Fin q, weyl q (a, b) x y * star (weyl q (a, b) x' y') =
      if x = y + a ∧ x' = y' + a then (if y = y' then (q : ℂ) else 0) else 0 := by
    intro a
    by_cases hc : x = y + a ∧ x' = y' + a
    · simp only [hc, and_self, ↓reduceIte]
      rw [← sum_omega_pow_mul_star y y']
      apply Finset.sum_congr rfl
      intro b _
      simp [weyl_apply]
    · simp only [hc, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b _
      rw [weyl_apply, weyl_apply]
      by_cases h1 : x = y + a
      · have h2 : ¬ x' = y' + a := fun h => hc ⟨h1, h⟩
        simp [h2]
      · simp [h1]
  simp_rw [h1]
  by_cases hy : y = y'
  · subst hy
    simp only [ite_true]
    have : ∀ a : Fin q, (x = y + a ∧ x' = y + a) ↔ (a = x - y ∧ x = x') := by
      intro a
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1]; abel, h1.trans h2.symm⟩
      · rintro ⟨h1, h2⟩
        subst h1
        refine ⟨by abel, ?_⟩
        rw [← h2]; abel
    simp_rw [this, ite_and]
    simp
  · simp [hy]

end WeylUnitary

section WeylTrace

variable {q : ℕ} [NeZero q]

theorem trace_conjTranspose_weyl_mul (l m : Fin q × Fin q) :
    ((weyl q l)ᴴ * weyl q m).trace = if l = m then (q : ℂ) else 0 := by
  have h1 : ∀ x : Fin q, ((weyl q l)ᴴ * weyl q m) x x =
      if l.1 = m.1 then omega q ^ ((m.2 : ℕ) * (x : ℕ)) * star (omega q ^ ((l.2 : ℕ) * (x : ℕ))) else 0 := by
    intro x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, weyl_apply]
    rw [Finset.sum_eq_single (x + l.1)]
    · by_cases h : l.1 = m.1
      · simp [h, mul_comm]
      · have : ¬ (x + l.1 = x + m.1) := fun h' => h (add_left_cancel h')
        simp [this, h]
    · intro y _ hy
      have : ¬ (y = x + l.1) := hy
      simp [this]
    · simp
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [h1]
  by_cases ha : l.1 = m.1
  · simp only [ite_true, ha]
    have h2 : ∀ x : Fin q, omega q ^ ((m.2 : ℕ) * (x : ℕ)) * star (omega q ^ ((l.2 : ℕ) * (x : ℕ))) =
        omega q ^ ((x : ℕ) * (m.2 : ℕ)) * star (omega q ^ ((x : ℕ) * (l.2 : ℕ))) := by
      intro x; rw [mul_comm (m.2 : ℕ), mul_comm (l.2 : ℕ)]
    simp_rw [h2]
    rw [sum_omega_pow_mul_star]
    by_cases hb : m.2 = l.2
    · have : l = m := Prod.ext ha hb.symm
      simp [hb, this]
    · have : ¬ l = m := fun h => hb (by rw [h])
      simp [hb, this]
  · have : l ≠ m := fun h => ha (by rw [h])
    simp [ha, this]

theorem trace_weyl (l : Fin q × Fin q) : (weyl q l).trace = if l = 0 then (q : ℂ) else 0 := by
  have h := trace_conjTranspose_weyl_mul (q := q) 0 l
  rw [weyl_zero, Matrix.conjTranspose_one, Matrix.one_mul] at h
  rw [h]
  simp [eq_comm]

end WeylTrace

section Strings

variable {n q : ℕ} [NeZero q]

omit [NeZero q] in
theorem pauliStr_eq_regKron (s : Fin n → Fin q × Fin q) : pauliStr s = regKron (fun i => weyl q (s i)) :=
  rfl

omit [NeZero q] in
theorem regKron_mul (A B : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    regKron A * regKron B = regKron (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, regKron, Matrix.of_apply]
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))).symm

omit [NeZero q] in
theorem regKron_one : regKron (fun _ : Fin n => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext x y
  simp only [regKron, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

omit [NeZero q] in
theorem conjTranspose_regKron (A : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (regKron A)ᴴ = regKron (fun i => (A i)ᴴ) := by
  ext x y
  simp [regKron, Matrix.conjTranspose_apply, star_prod]

theorem conjTranspose_pauliStr_mul_self (s : Fin n → Fin q × Fin q) :
    (pauliStr s)ᴴ * pauliStr s = 1 := by
  rw [pauliStr_eq_regKron, conjTranspose_regKron, regKron_mul, ← regKron_one]
  congr 1
  funext i
  exact conjTranspose_weyl_mul_self _

theorem pauliStr_mul_conjTranspose_self (s : Fin n → Fin q × Fin q) :
    pauliStr s * (pauliStr s)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_pauliStr_mul_self s)

theorem pauliStr_mem_unitary (s : Fin n → Fin q × Fin q) :
    pauliStr s ∈ Matrix.unitaryGroup (Reg n q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact pauliStr_mul_conjTranspose_self s

theorem pauliStr_zero : pauliStr (0 : Fin n → Fin q × Fin q) = 1 := by
  rw [pauliStr_eq_regKron, ← regKron_one]
  congr 1
  funext i
  exact weyl_zero

/-- Entrywise completeness of the Pauli strings. -/
theorem sum_pauliStr_mul_star (x y x' y' : Reg n q) :
    ∑ s : Fin n → Fin q × Fin q, pauliStr s x y * star (pauliStr s x' y') =
      if x = x' ∧ y = y' then (q : ℂ) ^ n else 0 := by
  have h1 : ∀ s : Fin n → Fin q × Fin q, pauliStr s x y * star (pauliStr s x' y') =
      ∏ i, (weyl q (s i) (x i) (y i) * star (weyl q (s i) (x' i) (y' i))) := by
    intro s
    simp only [pauliStr, Matrix.of_apply]
    rw [star_prod, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i l => weyl q l (x i) (y i) * star (weyl q l (x' i) (y' i)))]
  simp_rw [sum_weyl_mul_star]
  rw [Fintype.prod_ite_zero]
  by_cases h : x = x' ∧ y = y'
  · have h' : ∀ i, x i = x' i ∧ y i = y' i := fun i => ⟨by rw [h.1], by rw [h.2]⟩
    simp only [h]
    simp
  · have h' : ¬ ∀ i, x i = x' i ∧ y i = y' i := by
      intro hh
      exact h ⟨funext fun i => (hh i).1, funext fun i => (hh i).2⟩
    simp only [h, h', ↓reduceIte]

theorem trace_conjTranspose_pauliStr_mul (s t : Fin n → Fin q × Fin q) :
    ((pauliStr s)ᴴ * pauliStr t).trace = if s = t then (q : ℂ) ^ n else 0 := by
  rw [pauliStr_eq_regKron, pauliStr_eq_regKron, conjTranspose_regKron, regKron_mul]
  have h1 : (regKron (fun i => (weyl q (s i))ᴴ * weyl q (t i))).trace =
      ∏ i, ((weyl q (s i))ᴴ * weyl q (t i)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, regKron, Matrix.of_apply]
    exact (Fintype.prod_sum (fun i x => ((weyl q (s i))ᴴ * weyl q (t i)) x x)).symm
  rw [h1]
  simp_rw [trace_conjTranspose_weyl_mul]
  rw [Fintype.prod_ite_zero]
  by_cases h : s = t
  · have h' : ∀ i, s i = t i := fun i => by rw [h]
    simp only [h]
    simp
  · have h' : ¬ ∀ i, s i = t i := fun hh => h (funext hh)
    simp only [h, h', ↓reduceIte]

theorem trace_pauliStr (s : Fin n → Fin q × Fin q) :
    (pauliStr s).trace = if s = 0 then (q : ℂ) ^ n else 0 := by
  have h := trace_conjTranspose_pauliStr_mul (n := n) (q := q) 0 s
  rw [pauliStr_zero, Matrix.conjTranspose_one, Matrix.one_mul] at h
  rw [h]
  simp [eq_comm]

end Strings

section Generic

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- If `P` is entrywise complete with constant `c`, then `∑_b P_b X P_bᴴ = c tr(X) 1`. -/
theorem sum_mul_mul_conjTranspose (P : β → Matrix ι ι ℂ) (c : ℂ)
    (hP : ∀ x y x' y', ∑ b, P b x y * star (P b x' y') = if x = x' ∧ y = y' then c else 0)
    (X : Matrix ι ι ℂ) :
    ∑ b, P b * X * (P b)ᴴ = (c * X.trace) • (1 : Matrix ι ι ℂ) := by
  ext x x'
  rw [Matrix.sum_apply]
  have h1 : ∀ b, (P b * X * (P b)ᴴ) x x' =
      ∑ y, ∑ y', P b x y * X y y' * star (P b x' y') := by
    intro b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y, ∑ b, ∑ y', P b x y * X y y' * star (P b x' y') =
      ∑ y', X y y' * (if x = x' ∧ y = y' then c else 0) := by
    intro y
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y' _
    rw [← hP, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [Finset.sum_congr rfl (fun y _ => h2 y)]
  by_cases hx : x = x'
  · subst hx
    simp [Matrix.trace, Finset.mul_sum, mul_comm]
  · simp [hx]

/-- `∑_b tr(P_bᴴ M) P_b = c M` for an entrywise complete family. -/
theorem sum_trace_smul (P : β → Matrix ι ι ℂ) (c : ℂ)
    (hP : ∀ x y x' y', ∑ b, P b x y * star (P b x' y') = if x = x' ∧ y = y' then c else 0)
    (M : Matrix ι ι ℂ) :
    ∑ b, ((P b)ᴴ * M).trace • P b = c • M := by
  ext x y
  rw [Matrix.sum_apply]
  have h1 : ∀ b, (((P b)ᴴ * M).trace • P b) x y =
      ∑ i, ∑ j, M j i * (P b x y * star (P b j i)) := by
    intro b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i, ∑ b, ∑ j, M j i * (P b x y * star (P b j i)) =
      ∑ j, M j i * (if x = j ∧ y = i then c else 0) := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hP, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  simp only [mul_ite, mul_zero, ite_and]
  simp [mul_comm]

/-- The expansion `M = c⁻¹ ∑_b tr(P_bᴴ M) P_b` in an entrywise complete family. -/
theorem eq_inv_smul_sum_trace_smul (P : β → Matrix ι ι ℂ) (c : ℂ) (hc : c ≠ 0)
    (hP : ∀ x y x' y', ∑ b, P b x y * star (P b x' y') = if x = x' ∧ y = y' then c else 0)
    (M : Matrix ι ι ℂ) :
    M = c⁻¹ • ∑ b, ((P b)ᴴ * M).trace • P b := by
  rw [sum_trace_smul P c hP M, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Generic

section PauliGeneric

variable {n q : ℕ} [NeZero q]

theorem sum_pauliStr_mul_mul_conjTranspose (X : Matrix (Reg n q) (Reg n q) ℂ) :
    ∑ s : Fin n → Fin q × Fin q, pauliStr s * X * (pauliStr s)ᴴ =
      (((q : ℂ) ^ n * X.trace) • (1 : Matrix (Reg n q) (Reg n q) ℂ)) :=
  sum_mul_mul_conjTranspose (fun s => pauliStr s) ((q : ℂ) ^ n) sum_pauliStr_mul_star X

theorem eq_pauliStr_expansion (M : Matrix (Reg n q) (Reg n q) ℂ) :
    M = ((q : ℂ) ^ n)⁻¹ • ∑ s : Fin n → Fin q × Fin q, ((pauliStr s)ᴴ * M).trace • pauliStr s :=
  eq_inv_smul_sum_trace_smul (fun s => pauliStr s) ((q : ℂ) ^ n)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))) sum_pauliStr_mul_star M

end PauliGeneric

end Rqc
