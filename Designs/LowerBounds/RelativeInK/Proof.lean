import Designs.LowerBounds.RelativeInK.Statement
import Designs.LowerBounds.RelativeInK.Haar
import Designs.Model.RandomSchedule
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.TwoCopies.VoterReduction.MixedUnitary
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Graphs.EdgeWeight

/-!
# Relative error from random edges: lower bounds linear in the order `k`, proofs

Statements in `Statement.lean`.

## Proof

Put `|0…0⟩` on each of the `k` copies and test the output with the projector onto the symmetric subspace of the `k`
copies of the sites in `A` (`test` is `k!` times its expectation). If no gate has exactly one end in `A`, the output of
the circuit is a product state across `A` (`Split`, `circuit_split`) and the test accepts with certainty
(`test_eq_of_split`). The probability of this event is `(1 − c)^T`. Under Haar the test accepts with probability
`cutAccept k q^|A| q^(n−|A|)` exactly (`test_haar`). The test is positive (`test_nonneg`), so the upper half of the
relative error compares the two (`mean_circTest_le`, for any random schedule).

## Main results

* `relIidCutBound`, `relIidCutGeom`, `relIidOrderLower`, `relIidDesignOrderLower`, `relRandomEdgeOrderLower`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.RelativeOrder

open StrongDesign

variable {n q k : ℕ}

/-! ## Exchanging the sites of `A` -/

/-- The configuration equal to `x` on the sites of `A` and to `y` elsewhere. -/
def mix (A : Finset (Fin n)) (x y : Reg n q) : Reg n q := fun i => if i ∈ A then x i else y i

theorem mix_mix (A : Finset (Fin n)) (x y : Reg n q) : mix A (mix A x y) (mix A y x) = x := by
  funext i
  by_cases h : i ∈ A <;> simp [mix, h]

/-- Exchange of the `A` parts of a pair of configurations. -/
def swapPair (A : Finset (Fin n)) : Reg n q × Reg n q ≃ Reg n q × Reg n q :=
  Function.Involutive.toPerm (fun p => (mix A p.1 p.2, mix A p.2 p.1)) fun p => by
    simp only [mix_mix]

/-- `M ⊗ M` commutes with the exchange of the sites of `A` between the two factors. -/
def Split (A : Finset (Fin n)) (M : Matrix (Reg n q) (Reg n q) ℂ) : Prop :=
  ∀ x y x' y', M (mix A x y) (mix A x' y') * M (mix A y x) (mix A y' x') = M x x' * M y y'

theorem split_one (A : Finset (Fin n)) : Split A (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  intro x y x' y'
  have h : (mix A x y = mix A x' y' ∧ mix A y x = mix A y' x') ↔ (x = x' ∧ y = y') := by
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← mix_mix A x y, ← mix_mix A x' y', h1, h2]
      · rw [← mix_mix A y x, ← mix_mix A y' x', h1, h2]
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  simp only [Matrix.one_apply, ite_zero_mul_ite_zero, mul_one, h]

theorem Split.mul {A : Finset (Fin n)} {M N : Matrix (Reg n q) (Reg n q) ℂ} (hM : Split A M) (hN : Split A N) :
    Split A (M * N) := by
  intro x y x' y'
  simp only [Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (swapPair A) _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  change M (mix A x y) (mix A p.1 p.2) * N (mix A p.1 p.2) (mix A x' y')
      * (M (mix A y x) (mix A p.2 p.1) * N (mix A p.2 p.1) (mix A y' x'))
    = M x p.1 * N p.1 x' * (M y p.2 * N p.2 y')
  rw [mul_mul_mul_comm, hM, hN, mul_mul_mul_comm]

/-- A gate with both ends in `A` or both outside `A` satisfies `Split`. -/
theorem split_embedGate {A : Finset (Fin n)} {e : Edge n} (he : e.1.1 ∈ A ↔ e.1.2 ∈ A)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Split A (embedGate e u) := by
  intro x y x' y'
  simp only [embedGate, Matrix.of_apply, ite_zero_mul_ite_zero]
  have hagree : ((∀ j, j ≠ e.1.1 → j ≠ e.1.2 → mix A x y j = mix A x' y' j) ∧
      (∀ j, j ≠ e.1.1 → j ≠ e.1.2 → mix A y x j = mix A y' x' j)) ↔
      ((∀ j, j ≠ e.1.1 → j ≠ e.1.2 → x j = x' j) ∧ (∀ j, j ≠ e.1.1 → j ≠ e.1.2 → y j = y' j)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j a b => ?_, fun j a b => ?_⟩ <;>
      · have c1 := h1 j a b
        have c2 := h2 j a b
        by_cases h : j ∈ A <;> simp only [mix, h, ite_true, ite_false] at c1 c2 <;> assumption
    · rintro ⟨h1, h2⟩
      refine ⟨fun j a b => ?_, fun j a b => ?_⟩ <;>
      · by_cases h : j ∈ A <;> simp only [mix, h, ite_true, ite_false, h1 j a b, h2 j a b]
  refine if_congr hagree ?_ rfl
  by_cases h1 : e.1.1 ∈ A
  · have h2 := he.mp h1
    simp only [mix, h1, h2, ite_true]
  · have h2 := mt he.mpr h1
    simp only [mix, h1, h2, ite_false]
    exact mul_comm _ _

/-- The circuit of a schedule that never crosses `A` satisfies `Split`. -/
theorem circuit_split {A : Finset (Fin n)} {T : ℕ} (S : Fin T → Edge n)
    (hS : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) (g : Fin T → UG (Fin q × Fin q)) : Split A (circuit S g) := by
  unfold circuit
  refine List.prod_induction (Split A) (fun _ _ => Split.mul) (split_one A) fun M hM => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨t, rfl⟩ := hM
  exact split_embedGate (hS t) _

/-! ## The test on `k` copies -/

/-- The `k` copies with the `A` parts permuted by `τ`. -/
def act (A : Finset (Fin n)) (τ : Equiv.Perm (Fin k)) (x : Fin k → Reg n q) : Fin k → Reg n q :=
  fun m => mix A (x (τ m)) (x m)

theorem act_act (A : Finset (Fin n)) (σ τ : Equiv.Perm (Fin k)) (x : Fin k → Reg n q) :
    act A τ (act A σ x) = act A (σ * τ) x := by
  funext m i
  by_cases h : i ∈ A <;> simp [act, mix, h]

theorem act_one (A : Finset (Fin n)) (x : Fin k → Reg n q) : act A 1 x = x := by
  funext m i
  simp [act, mix]

def actEquiv (A : Finset (Fin n)) (σ : Equiv.Perm (Fin k)) : (Fin k → Reg n q) ≃ (Fin k → Reg n q) where
  toFun := act A σ
  invFun := act A σ⁻¹
  left_inv x := by rw [act_act, mul_inv_cancel, act_one]
  right_inv x := by rw [act_act, inv_mul_cancel, act_one]

/-- `Σ_τ Σ_x M(x, act τ x)`: `k!` times the trace of `M` against the projector onto the symmetric subspace of the
`k` copies of the sites in `A`. -/
def test (A : Finset (Fin n)) (M : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ) : ℂ :=
  ∑ τ : Equiv.Perm (Fin k), ∑ x, M x (act A τ x)

theorem test_nonneg (A : Finset (Fin n)) {M : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ} (hM : M.PosSemidef) :
    0 ≤ test A M := by
  let E : Equiv.Perm (Fin k) → Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ :=
    fun σ => Matrix.of fun z x => if z = act A σ x then 1 else 0
  have h0 : 0 ≤ ((∑ σ, E σ)ᴴ * M * ∑ σ, E σ).trace := (hM.conjTranspose_mul_mul_same _).trace_nonneg
  have hterm : ∀ σ τ x, ((E σ)ᴴ * M * E τ) x x = M (act A σ x) (act A τ x) := by
    intro σ τ x
    simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite star]
  have hV : ((∑ σ, E σ)ᴴ * M * ∑ σ, E σ).trace
      = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), ∑ x, M (act A σ x) (act A τ x) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun x _ => hterm σ τ x
  have hre : ∀ σ : Equiv.Perm (Fin k), (∑ τ : Equiv.Perm (Fin k), ∑ x, M (act A σ x) (act A τ x)) = test A M := by
    intro σ
    have h2 : ∀ τ : Equiv.Perm (Fin k), ∑ x, M (act A σ x) (act A τ x) = ∑ x, M x (act A (σ⁻¹ * τ) x) := by
      intro τ
      refine Eq.trans ?_ (Equiv.sum_comp (actEquiv A σ) fun x => M x (act A (σ⁻¹ * τ) x))
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = M (act A σ x) (act A (σ⁻¹ * τ) (act A σ x))
      rw [act_act, mul_inv_cancel_left]
    simp only [h2]
    exact Equiv.sum_comp (Equiv.mulLeft σ⁻¹) fun ρ => ∑ x, M x (act A ρ x)
  rw [hV] at h0
  simp only [hre, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h0
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [← Complex.ofReal_natCast, Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h0
  rw [Complex.nonneg_iff]
  exact ⟨nonneg_of_mul_nonneg_right h0.1 hfac, ((mul_eq_zero.mp h0.2.symm).resolve_left hfac.ne').symm⟩

/-- A product state across `A` is invariant under permuting the `A` parts of its copies. -/
theorem prod_act {A : Finset (Fin n)} {ψ : Reg n q → ℂ}
    (hψ : ∀ x y, ψ x * ψ y = ψ (mix A x y) * ψ (mix A y x)) (τ : Equiv.Perm (Fin k)) (x : Fin k → Reg n q) :
    ∏ m, ψ (act A τ x m) = ∏ m, ψ (x m) := by
  by_cases h0 : ∀ z, ψ z = 0
  · simp only [h0]
  push Not at h0
  obtain ⟨z, hz⟩ := h0
  have hf : ∀ u v : Reg n q, ψ (mix A u v) = ψ (mix A u z) / ψ z * ψ (mix A z v) := by
    intro u v
    have h := hψ (mix A u v) z
    have h1 : mix A (mix A u v) z = mix A u z := by
      funext i
      by_cases hi : i ∈ A <;> simp [mix, hi]
    have h2 : mix A z (mix A u v) = mix A z v := by
      funext i
      by_cases hi : i ∈ A <;> simp [mix, hi]
    rw [h1, h2] at h
    rw [div_mul_eq_mul_div, eq_div_iff hz, h]
  have hself : ∀ u : Reg n q, mix A u u = u := fun u => by
    funext i
    simp [mix]
  have hx : ∏ m, ψ (x m) = (∏ m, ψ (mix A (x m) z) / ψ z) * ∏ m, ψ (mix A z (x m)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ => by rw [← hf, hself]
  have hy : ∏ m, ψ (act A τ x m) = (∏ m, ψ (mix A (x (τ m)) z) / ψ z) * ∏ m, ψ (mix A z (x m)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ => hf _ _
  rw [hx, hy, Equiv.prod_comp τ fun m => ψ (mix A (x m) z) / ψ z]

/-- The `k` copies of the column `z` of `U`: the entry `x, y` of `(|ψ⟩⟨ψ|)^{⊗k}`, `ψ = U e_z`. -/
def copies (z : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ :=
  Matrix.of fun x y => (∏ m, U (x m) z) * star (∏ m, U (y m) z)

theorem copies_posSemidef (z : Reg n q) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (copies (k := k) z U).PosSemidef :=
  posSemidef_vecMulVec_self_star fun x : Fin k → Reg n q => ∏ m, U (x m) z

/-- On a product output the test accepts with certainty. -/
theorem test_eq_of_split {A : Finset (Fin n)} {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ)
    (z : Reg n q) (hS : Split A U) : test A (copies (k := k) z U) = k.factorial := by
  have hψ : ∀ x y, U x z * U y z = U (mix A x y) z * U (mix A y x) z := by
    intro x y
    have h := hS x y z z
    have hz : mix A z z = z := by
      funext i
      simp [mix]
    rw [hz] at h
    exact h.symm
  have hcol : ∑ a, U a z * star (U a z) = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) z) z
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h1 : ∀ τ : Equiv.Perm (Fin k), ∑ x, copies z U x (act A τ x) = 1 := by
    intro τ
    have h2 : ∀ x : Fin k → Reg n q, ∏ m, U (act A τ x m) z = ∏ m, U (x m) z :=
      fun x => prod_act (ψ := fun a => U a z) hψ τ x
    have h3 : ∀ x : Fin k → Reg n q, copies z U x (act A τ x) = ∏ m, U (x m) z * star (U (x m) z) := fun x => by
      change (∏ m, U (x m) z) * star (∏ m, U (act A τ x m) z) = _
      rw [h2, star_prod, Finset.prod_mul_distrib]
    simp only [h3]
    rw [← Fintype.sum_pow (fun a => U a z * star (U a z)) k, hcol, one_pow]
  simp only [test, h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ## The Haar value of the test -/

/-- The number of `x` with `act A τ x = x ∘ σ` is `a^{#cycles(τσ⁻¹)} b^{#cycles(σ⁻¹)}`, `a = q^|A|`,
`b = q^(n−|A|)`. -/
theorem card_fixed (A : Finset (Fin n)) (σ τ : Equiv.Perm (Fin k)) :
    ∑ x : Fin k → Reg n q, (if act A τ x = x ∘ σ then (1 : ℂ) else 0)
      = ((q : ℂ) ^ A.card) ^ Rqc.Weingarten.numCycles (τ * σ⁻¹)
        * ((q : ℂ) ^ (n - A.card)) ^ Rqc.Weingarten.numCycles σ⁻¹ := by
  let π : Fin n → Equiv.Perm (Fin k) := fun i => if i ∈ A then τ * σ⁻¹ else σ⁻¹
  have hiff : ∀ x : Fin k → Reg n q, act A τ x = x ∘ σ ↔ ∀ i, (fun m => x m i) = (fun m => x m i) ∘ π i := by
    intro x
    rw [funext_iff]
    simp only [funext_iff (f := act A τ x _)]
    rw [forall_comm]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ A
    · simp only [act, mix, h, ite_true, π, funext_iff, Function.comp_apply, Equiv.Perm.mul_apply]
      constructor
      · intro H m
        have := H (σ⁻¹ m)
        simpa using this.symm
      · intro H m
        have := H (σ m)
        simpa using this.symm
    · simp only [act, mix, h, ite_false, π, funext_iff, Function.comp_apply]
      constructor
      · intro H m
        have := H (σ⁻¹ m)
        simpa using this.symm
      · intro H m
        have := H (σ m)
        simpa using this.symm
  have h1 : ∑ x : Fin k → Reg n q, (if act A τ x = x ∘ σ then (1 : ℂ) else 0)
      = ∑ f : Fin n → Fin k → Fin q, ∏ i, (if f i = f i ∘ π i then (1 : ℂ) else 0) := by
    refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin k) (_ : Fin n) => Fin q) _ _ fun x => ?_
    rw [Fintype.prod_boole]
    by_cases h : act A τ x = x ∘ σ
    · rw [ite_eq_left h, ite_eq_left]
      exact (hiff x).mp h
    · rw [ite_eq_right h, ite_eq_right]
      exact mt (hiff x).mpr h
  have h2 : ∀ i : Fin n, ∑ f : Fin k → Fin q, (if f = f ∘ π i then (1 : ℂ) else 0)
      = (q : ℂ) ^ Rqc.Weingarten.numCycles (π i) := by
    intro i
    rw [Finset.sum_boole, Rqc.Weingarten.card_filter_eq_comp]
    push_cast
    rfl
  rw [h1, ← Fintype.prod_sum (fun i (f : Fin k → Fin q) => if f = f ∘ π i then (1 : ℂ) else 0)]
  simp only [h2]
  have h3 : ∀ i, (q : ℂ) ^ Rqc.Weingarten.numCycles (π i)
      = if i ∈ A then (q : ℂ) ^ Rqc.Weingarten.numCycles (τ * σ⁻¹) else (q : ℂ) ^ Rqc.Weingarten.numCycles σ⁻¹ := by
    intro i
    by_cases h : i ∈ A <;> simp [π, h]
  simp only [h3]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ_sdiff, Fintype.card_fin,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm A.card, mul_comm (n - A.card)]

/-- The average over Haar of `copies z U`. -/
def haarCopies (n q k : ℕ) (z : Reg n q) : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ :=
  Matrix.of fun x y => ∫ U, copies z (U : Matrix (Reg n q) (Reg n q) ℂ) x y ∂haar (Reg n q)

/-- **The Haar value of the test.** -/
theorem test_haar (A : Finset (Fin n)) (z : Reg n q) :
    test A (haarCopies n q k z)
      = (∏ j ∈ Finset.range k, (((q : ℂ) ^ A.card + j) * ((q : ℂ) ^ (n - A.card) + j)))
          / ∏ j ∈ Finset.range k, ((q : ℂ) ^ n + j) := by
  have hD : Fintype.card (Reg n q) = q ^ n := by simp [Reg]
  have hentry : ∀ x y : Fin k → Reg n q, haarCopies n q k z x y
      = (∑ σ : Equiv.Perm (Fin k), if y = x ∘ σ then (1 : ℂ) else 0) / ∏ j ∈ Finset.range k, ((q : ℂ) ^ n + j) := by
    intro x y
    have h := Rqc.Weingarten.integral_col_pow (k := k) hD z x y
    rw [Nat.cast_pow] at h
    exact h
  simp only [test, hentry, ← Finset.sum_div]
  congr 1
  have h1 : ∑ τ : Equiv.Perm (Fin k), ∑ x : Fin k → Reg n q, ∑ σ : Equiv.Perm (Fin k),
        (if act A τ x = x ∘ σ then (1 : ℂ) else 0)
      = ∑ σ : Equiv.Perm (Fin k), ((q : ℂ) ^ (n - A.card)) ^ Rqc.Weingarten.numCycles σ⁻¹
          * ∑ τ : Equiv.Perm (Fin k), ((q : ℂ) ^ A.card) ^ Rqc.Weingarten.numCycles (τ * σ⁻¹) := by
    conv_lhs => enter [2, τ]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by rw [card_fixed, mul_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), ((q : ℂ) ^ A.card) ^ Rqc.Weingarten.numCycles (τ * σ⁻¹)
      = ∏ j ∈ Finset.range k, ((q : ℂ) ^ A.card + j) := by
    intro σ
    rw [← Rqc.Weingarten.sum_pow_numCycles]
    exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) fun ρ => ((q : ℂ) ^ A.card) ^ Rqc.Weingarten.numCycles ρ
  have h3 : ∑ σ : Equiv.Perm (Fin k), ((q : ℂ) ^ (n - A.card)) ^ Rqc.Weingarten.numCycles σ⁻¹
      = ∏ j ∈ Finset.range k, ((q : ℂ) ^ (n - A.card) + j) := by
    rw [← Rqc.Weingarten.sum_pow_numCycles]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
      fun ρ => ((q : ℂ) ^ (n - A.card)) ^ Rqc.Weingarten.numCycles ρ
  rw [h1]
  simp only [h2]
  rw [← Finset.sum_mul, h3, mul_comm, Finset.prod_mul_distrib]

/-! ## The cut bound -/

theorem integrable_copies_circuit {T : ℕ} (S : Fin T → Edge n) (z : Reg n q) (x y : Fin k → Reg n q) :
    Integrable (fun g => copies z (circuit S g) x y) (gateMeasure q T) := by
  have h : ∀ a b : Reg n q, Continuous fun g : Fin T → UG (Fin q × Fin q) => circuit S g a b :=
    fun a b => (continuous_circuit S).matrix_elem a b
  have hc : Continuous fun g : Fin T → UG (Fin q × Fin q) => copies z (circuit S g) x y := by
    simp only [copies, Matrix.of_apply]
    exact (continuous_finsetProd _ fun m _ => h _ _).mul (continuous_finsetProd _ fun m _ => h _ _).star
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_copies_haar (z : Reg n q) (x y : Fin k → Reg n q) :
    Integrable (fun U : UG (Reg n q) => copies z (U : Matrix (Reg n q) (Reg n q) ℂ) x y) (haar (Reg n q)) := by
  have h : ∀ a b : Reg n q, Continuous fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ) a b :=
    fun a b => continuous_subtype_val.matrix_elem a b
  have hc : Continuous fun U : UG (Reg n q) => copies z (U : Matrix (Reg n q) (Reg n q) ℂ) x y := by
    simp only [copies, Matrix.of_apply]
    exact (continuous_finsetProd _ fun m _ => h _ _).mul (continuous_finsetProd _ fun m _ => h _ _).star
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The test value of the circuit of a fixed schedule, averaged over the gates. -/
def circTest {T : ℕ} (A : Finset (Fin n)) (z : Reg n q) (S : Fin T → Edge n) : ℂ :=
  ∫ g, test A (copies (k := k) z (circuit S g)) ∂gateMeasure q T

theorem circTest_eq_test {T : ℕ} (A : Finset (Fin n)) (z : Reg n q) (S : Fin T → Edge n) :
    circTest (k := k) A z S
      = test A (Matrix.of fun x y => ∫ g, copies (k := k) z (circuit S g) x y ∂gateMeasure q T) := by
  unfold circTest test
  simp only [Matrix.of_apply]
  rw [integral_finsetSum _ fun τ _ => integrable_finsetSum _ fun x _ => integrable_copies_circuit S z _ _]
  exact Finset.sum_congr rfl fun τ _ => integral_finsetSum _ fun x _ => integrable_copies_circuit S z _ _

theorem circTest_nonneg {T : ℕ} (A : Finset (Fin n)) (z : Reg n q) (S : Fin T → Edge n) :
    0 ≤ circTest (k := k) A z S :=
  integral_nonneg fun _ => test_nonneg A (copies_posSemidef z _)

theorem circTest_uncrossed {T : ℕ} (A : Finset (Fin n)) (z : Reg n q) (S : Fin T → Edge n)
    (hS : ∀ t, (S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) : circTest (k := k) A z S = k.factorial := by
  have h : ∀ g : Fin T → UG (Fin q × Fin q), test A (copies (k := k) z (circuit S g)) = k.factorial := fun g =>
    test_eq_of_split (circuit_mem_unitary S g) z (circuit_split S hS g)
  simp only [circTest, h, integral_const, probReal_univ, one_smul]

/-- The total weight of the schedules of `T` pairs that never cross `A` is `(1 − cutW w A)^T`. -/
theorem sum_uncrossed (T : ℕ) (w : Edge n → ℝ) (hw : ∑ e, w e = 1) (A : Finset (Fin n)) :
    ∑ S : Fin T → Edge n, (if ∀ t, ((S t).1.1 ∈ A ↔ (S t).1.2 ∈ A) then schedWeight w S else 0)
      = (1 - cutW w A) ^ T := by
  have h1 : ∑ e : Edge n, (if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then w e else 0) = 1 - cutW w A := by
    rw [cutW, Finset.sum_filter, ← hw, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ha : e.1.1 ∈ A <;> by_cases hb : e.1.2 ∈ A <;> simp [IsConflict, ha, hb]
  rw [← h1, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold schedWeight
  split_ifs with h
  · exact Finset.prod_congr rfl fun t _ => (ite_eq_left (h t)).symm
  · obtain ⟨t, ht⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

/-- **The test for a random schedule.** If the channel of `k` copies of `U` of the circuit with random schedule `X` is
at most `C` times that of Haar, then its average test value is at most `C k! cutAccept k q^|A| q^(n−|A|)`. -/
theorem mean_circTest_le (A : Finset (Fin n)) (z : Reg n q) (X : RandomSchedule n) {C : ℝ}
    (hC : SecRelUpper (randLaw q X) k 0 C) :
    ∑ ω, ((X.prob ω : ℝ) : ℂ) * circTest (k := k) A z (X.sched ω).get
      ≤ ((C * cutAccept k (q ^ A.card) (q ^ (n - A.card)) * k.factorial : ℝ) : ℂ) := by
  rw [secRelUpper_zero_iff, choiT_randLaw] at hC
  set H := haarCopies n q k z with hH
  set N : Matrix (Fin k → Reg n q) (Fin k → Reg n q) ℂ :=
    ∑ ω, ((X.prob ω : ℝ) : ℂ)
      • Matrix.of fun x y => ∫ g, copies (k := k) z (circuit (X.sched ω).get g) x y ∂gateMeasure q _ with hN
  -- restrict the Choi matrices to the input `z` on every copy
  let ι : (Fin k → Reg n q) → TIdx n q k := fun x => (x, fun _ => z)
  have hHsub : (haarChoi (n := n) (q := q) k).submatrix ι ι = H := by
    ext x y
    rfl
  have hNsub : (∑ ω, (X.prob ω : ℂ) • lawChoi (q := q) k (X.sched ω).get).submatrix ι ι = N := by
    ext x y
    simp only [hN, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
    rfl
  have hpsd : (((C : ℝ) : ℂ) • H - N).PosSemidef := by
    have h := Matrix.PosSemidef.submatrix hC ι
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      hHsub, hNsub] at h
    exact h
  have hlin : test A (((C : ℝ) : ℂ) • H - N) = (C : ℂ) * test A H
      - ∑ ω, ((X.prob ω : ℝ) : ℂ) * circTest (k := k) A z (X.sched ω).get := by
    have h1 : test A (((C : ℝ) : ℂ) • H - N) = (C : ℂ) * test A H - test A N := by
      simp only [test, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : test A N = ∑ ω, ((X.prob ω : ℝ) : ℂ) * circTest (k := k) A z (X.sched ω).get := by
      simp only [circTest_eq_test, test, hN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
    rw [h1, h2]
  have hmain := test_nonneg A hpsd
  rw [hlin, sub_nonneg] at hmain
  refine hmain.trans_eq ?_
  have hval : test A H = (((∏ j ∈ Finset.range k, ((((q ^ A.card : ℕ) : ℝ) + j) * (((q ^ (n - A.card) : ℕ) : ℝ) + j)))
      / ∏ j ∈ Finset.range k, (((q ^ n : ℕ) : ℝ) + j) : ℝ) : ℂ) := by
    rw [hH, test_haar]
    push_cast
    rfl
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hacc : cutAccept k (q ^ A.card) (q ^ (n - A.card))
      = ((∏ j ∈ Finset.range k, ((((q ^ A.card : ℕ) : ℝ) + j) * (((q ^ (n - A.card) : ℕ) : ℝ) + j)))
          / ∏ j ∈ Finset.range k, (((q ^ n : ℕ) : ℝ) + j)) / k.factorial := by
    have hAn : A.card ≤ n := by simpa using A.card_le_univ
    have hab : ((q ^ A.card : ℕ) : ℝ) * ((q ^ (n - A.card) : ℕ) : ℝ) = ((q ^ n : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hAn]
    have hf : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, (1 + (j : ℝ)) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [cutAccept, Finset.prod_div_distrib, Finset.prod_mul_distrib (s := Finset.range k)
      (f := fun j => (1 + (j : ℝ))), hab, ← hf, div_div, mul_comm (k.factorial : ℝ)]
  rw [hval, ← Complex.ofReal_mul, hacc, mul_assoc C, div_mul_cancel₀ _ hfac]

/-- The exact inequality behind the statements for random edges. -/
theorem relIidCutBound : RelIidCutBound := by
  intro n q k T w A C hq hw0 hw hC
  have : NeZero q := ⟨by omega⟩
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [← randLaw_iidSchedule w hw0 hw T] at hC
  have hmain := mean_circTest_le A (fun _ => 0) _ hC
  have hlow : (((1 - cutW w A) ^ T * k.factorial : ℝ) : ℂ) ≤ ∑ S : Fin T → Edge n,
      ((schedWeight w S : ℝ) : ℂ) * circTest (q := q) (k := k) A (fun _ => 0) (List.ofFn S).get := by
    rw [← sum_uncrossed T w hw A, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    have hS0 : (0 : ℂ) ≤ ((schedWeight w S : ℝ) : ℂ) := by
      exact_mod_cast (Finset.prod_nonneg fun t _ => hw0 (S t) : 0 ≤ schedWeight w S)
    split_ifs with h
    · rw [circTest_uncrossed A _ (List.ofFn S).get fun t => by
        obtain ⟨i, hi⟩ := List.mem_ofFn.1 ((List.ofFn S).get_mem t)
        rw [← hi]
        exact h i]
      push_cast
      exact le_rfl
    · rw [zero_mul, Complex.ofReal_zero]
      exact mul_nonneg hS0 (circTest_nonneg A _ _)
  have h := hlow.trans hmain
  rw [Complex.real_le_real] at h
  exact le_of_mul_le_mul_right h hfac

/-! ## The uniform weight on the edges of a graph -/

/-- Exchange of the two sites of an ordered pair. -/
def flip : Edge n ≃ Edge n :=
  Function.Involutive.toPerm (fun e => ⟨(e.1.2, e.1.1), e.2.symm⟩) fun _ => rfl

/-- Summing `reW G` over a set of ordered pairs counts its adjacent pairs, each with weight `1/(2E)`. -/
theorem sum_filter_reW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Edge n → Prop) [DecidablePred P] :
    ∑ e ∈ Finset.univ.filter P, reW G e
      = ((Finset.univ.filter fun e : Edge n => P e ∧ G.Adj e.1.1 e.1.2).card : ℝ) * (1 / (2 * (reE G : ℝ))) := by
  unfold reW
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]

/-- There are `2E` ordered adjacent pairs. -/
theorem card_adj (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter fun e : Edge n => True ∧ G.Adj e.1.1 e.1.2).card = 2 * reE G := by
  have h1 : (Finset.univ.filter fun e : Edge n => True ∧ G.Adj e.1.1 e.1.2).filter (fun e => e.1.1 < e.1.2)
      = reEdges G := by
    rw [reEdges, Finset.filter_filter]
    exact Finset.filter_congr fun e _ => by rw [true_and, and_comm]
  have h2 : ((Finset.univ.filter fun e : Edge n => True ∧ G.Adj e.1.1 e.1.2).filter (fun e => ¬ e.1.1 < e.1.2)).card
      = (reEdges G).card := by
    refine Finset.card_equiv flip fun e => ?_
    have hlt : ¬ e.1.1 < e.1.2 ↔ e.1.2 < e.1.1 := by
      rw [not_lt, le_iff_lt_or_eq, or_iff_left e.2.symm]
    simp only [reEdges, Finset.mem_filter, Finset.mem_univ, true_and, hlt]
    change G.Adj e.1.1 e.1.2 ∧ e.1.2 < e.1.1 ↔ e.1.2 < e.1.1 ∧ G.Adj e.1.2 e.1.1
    rw [G.adj_comm, and_comm]
  rw [← Finset.card_filter_add_card_filter_not (fun e : Edge n => e.1.1 < e.1.2), h1, h2, reE, two_mul]

/-- There are `2m` ordered adjacent pairs with exactly one end in `A`. -/
theorem card_cross (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (Finset.univ.filter fun e : Edge n => IsConflict A e ∧ G.Adj e.1.1 e.1.2).card = 2 * cutEdges G A := by
  have h1 : (Finset.univ.filter fun e : Edge n => (IsConflict A e ∧ G.Adj e.1.1 e.1.2) ∧ e.1.1 ∈ A).card
      = cutEdges G A := by
    refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      unfold IsConflict at he
      tauto
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hx
      have hne : x.1 ≠ x.2 := fun h => hx.1.2 (h ▸ hx.1.1)
      refine ⟨⟨x, hne⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      unfold IsConflict
      exact ⟨Finset.mem_univ _, ⟨Or.inl hx.1, hx.2⟩, hx.1.1⟩
  have h2 : (Finset.univ.filter fun e : Edge n => (IsConflict A e ∧ G.Adj e.1.1 e.1.2) ∧ e.1.1 ∉ A).card
      = (Finset.univ.filter fun e : Edge n => (IsConflict A e ∧ G.Adj e.1.1 e.1.2) ∧ e.1.1 ∈ A).card := by
    refine Finset.card_equiv flip fun e => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    change _ ∧ ((IsConflict A e ∧ G.Adj e.1.1 e.1.2) ∧ e.1.1 ∉ A) ↔
      _ ∧ ((((e.1.2 ∈ A ∧ e.1.1 ∉ A) ∨ (e.1.2 ∉ A ∧ e.1.1 ∈ A)) ∧ G.Adj e.1.2 e.1.1) ∧ e.1.2 ∈ A)
    rw [G.adj_comm e.1.2 e.1.1]
    simp only [Finset.mem_univ, true_and, IsConflict]
    tauto
  rw [← Finset.card_filter_add_card_filter_not (fun e : Edge n => e.1.1 ∈ A), Finset.filter_filter,
    Finset.filter_filter, h2, h1, two_mul]

theorem sum_reW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hE : 1 ≤ reE G) : ∑ e, reW G e = 1 := by
  have hE' : (reE G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := sum_filter_reW G (fun _ => True)
  rw [Finset.filter_true, card_adj] at h
  rw [h]
  push_cast
  field_simp

theorem cutW_reW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    cutW (reW G) A = (cutEdges G A : ℝ) / (reE G : ℝ) := by
  rw [cutW, sum_filter_reW, card_cross]
  push_cast
  ring

/-! ## The consequences -/

/-- A factor of `cutAccept` with `j ≥ 1` is at most `15/16` when `a, b ≥ 2` and `j ≤ ab`. -/
theorem factor_le {a b j : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hj : 1 ≤ j) (hjab : j ≤ a * b) :
    ((a + j) * (b + j)) / ((1 + j) * (a * b + j)) ≤ 15 / 16 := by
  have hab : 0 < a * b := by positivity
  have h1 : a * b ≤ 4 * ((a - 1) * (b - 1)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), ha, hb]
  have h2 : (1 + j) * (a * b) ≤ (2 * j) * (4 * ((a - 1) * (b - 1))) :=
    mul_le_mul (by linarith only [hj]) h1 hab.le (by linarith only [hj])
  have h3 : (1 + j) * (a * b + j) ≤ (1 + j) * (2 * (a * b)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hjab]) (by linarith only [hj])
  rw [div_le_iff₀ (mul_pos (by linarith only [hj]) (by linarith only [hab, hj]))]
  linear_combination (1 / 16 : ℝ) * h3 + (1 / 8 : ℝ) * h2

theorem cutAccept_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 1 ≤ k) (hkab : k ≤ a * b) :
    cutAccept k a b ≤ (15 / 16 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h0 : (((a : ℝ) + ((0 : ℕ) : ℝ)) * ((b : ℝ) + ((0 : ℕ) : ℝ)))
      / ((1 + ((0 : ℕ) : ℝ)) * ((a : ℝ) * b + ((0 : ℕ) : ℝ))) = 1 := by
    rw [Nat.cast_zero, add_zero, add_zero, add_zero, add_zero, one_mul]
    exact div_self (by positivity)
  rw [cutAccept, Finset.prod_range_succ', h0, mul_one, Nat.add_sub_cancel]
  refine (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_range])
  have hjm : j + 1 ≤ a * b := by
    have := Finset.mem_range.mp hj
    omega
  exact factor_le haR hbR (by exact_mod_cast Nat.le_add_left 1 j) (by exact_mod_cast hjm)

theorem relIidCutGeom : RelIidCutGeom := by
  intro n q k T w A C hq hk hkn hA hAu hw0 hw hC
  have h := relIidCutBound n q k T w A C (by omega) hw0 hw hC
  have hAn : A.card < n := by
    have := (Finset.card_lt_iff_ne_univ A).mpr hAu
    simpa using this
  have ha : 2 ≤ q ^ A.card := hq.trans (Nat.le_self_pow (Finset.card_pos.mpr hA).ne' q)
  have hb : 2 ≤ q ^ (n - A.card) := hq.trans (Nat.le_self_pow (by omega) q)
  have hab : q ^ A.card * q ^ (n - A.card) = q ^ n := by rw [← pow_add, Nat.add_sub_cancel' hAn.le]
  have hle := cutAccept_le (k := k) ha hb hk (hab ▸ hkn)
  have hpos : 0 ≤ cutAccept k (q ^ A.card) (q ^ (n - A.card)) :=
    Finset.prod_nonneg fun j _ => by positivity
  have hc1 : 0 ≤ (1 - cutW w A) ^ T := by
    rw [← sum_uncrossed T w hw A]
    refine Finset.sum_nonneg fun S _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun t _ => hw0 (S t)
    · exact le_rfl
  have hC0 : 0 ≤ C := by
    have hpos' : 0 < cutAccept k (q ^ A.card) (q ^ (n - A.card)) := by
      refine Finset.prod_pos fun j _ => div_pos (mul_pos ?_ ?_) (mul_pos (by positivity) ?_) <;> positivity
    exact nonneg_of_mul_nonneg_left (hc1.trans h) hpos'
  exact h.trans (mul_le_mul_of_nonneg_left hle hC0)

theorem relIidOrderLower : RelIidOrderLower := by
  intro n q k T w A C hq hk hkn hA hAu hw0 hw hC
  have h := relIidCutGeom n q k T w A C hq hk hkn hA hAu hw0 hw hC
  have hc0 : 0 ≤ cutW w A := Finset.sum_nonneg fun e _ => hw0 e
  have hc1 : cutW w A ≤ 1 := hw ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun e _ _ => hw0 e
  rcases hc1.lt_or_eq with hlt | heq
  swap
  · rw [heq, sub_self, zero_mul, one_mul]
    exact Nat.cast_nonneg _
  have hpos : 0 < 1 - cutW w A := sub_pos.mpr hlt
  have hpow : 0 < (1 - cutW w A) ^ T := pow_pos hpos T
  have hCpos : 0 < C := pos_of_mul_pos_left (hpow.trans_le h) (by positivity)
  have hlog := Real.log_le_log hpow h
  rw [Real.log_pow, Real.log_mul hCpos.ne' (by positivity), Real.log_pow, Nat.cast_sub hk, Nat.cast_one] at hlog
  have hinv : Real.log (15 / 16 : ℝ) = -Real.log (16 / 15) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlog
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -cutW w A ≤ (1 - cutW w A) * Real.log (1 - cutW w A) := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne', sub_sub_cancel_left] at this
  have h3 := mul_le_mul_of_nonneg_left hlog hpos.le
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) T)
  linear_combination h3 + h4

theorem relIidDesignOrderLower : RelIidDesignOrderLower := by
  intro n q k T w A ε hq hk hkn hA hAu hw0 hw hD
  exact relIidOrderLower n q k T w A (1 + ε) hq hk hkn hA hAu hw0 hw
    ((isRelativeDesign_randomEdgeLaw_iff (by omega) hw0 hw T k ε).1 hD k le_rfl).2

/-- **The size of the set counts**: the proof of `RelRandomEdgeBoundaryLower`. -/
theorem relRandomEdgeBoundaryLower : RelRandomEdgeBoundaryLower := by
  sorry

theorem relRandomEdgeOrderLower : RelRandomEdgeOrderLower := by
  intro n q k T G _ A C hq hk hkn hA hAu hE hC
  have hw0 : ∀ e, 0 ≤ reW G e := fun e => by
    unfold reW
    split_ifs <;> positivity
  have h := relIidOrderLower n q k T (reW G) A C hq hk hkn hA hAu hw0 (sum_reW G hE) hC
  have hER : (0 : ℝ) < (reE G : ℝ) := by exact_mod_cast hE
  rw [cutW_reW] at h
  have h' := mul_le_mul_of_nonneg_left h hER.le
  have e1 : (reE G : ℝ) * (1 - (cutEdges G A : ℝ) / (reE G : ℝ)) = (reE G : ℝ) - cutEdges G A := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hER.ne']
  have e2 : (reE G : ℝ) * ((cutEdges G A : ℝ) / (reE G : ℝ)) = cutEdges G A := mul_div_cancel₀ _ hER.ne'
  rw [← mul_assoc, ← mul_assoc, e1, e2] at h'
  exact h'

end StrongKDesign.RelativeOrder

end
