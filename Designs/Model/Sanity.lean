import RqcLean.Haar.Index
import RqcLean.Matrix.Adjoint
import Designs.Model.TwoQueries.CircuitMeasure
import Designs.Model.TwoQueries.CircuitTwirl
import Designs.Model.ErrorStatement

/-!
# Strong `k`-designs: the error notions are not degenerate

Sanity checks for the definitions of `ErrorStatement.lean`: Haar has error `0` in every notion, and the empty
schedule (the identity circuit) has error at least `1 − q^{−n}` in the strong error (one query `U`) and in the
`(1,1)` sector of the parallel moments. So `SErrLe`, `AFwdLe` and `MErrLe` are neither trivially true nor
trivially false. The test in both cases prepares a basis state `|x₀⟩` of the register and checks whether it is
still `|x₀⟩` after the query: the identity passes with probability `1`, Haar with probability
`E|U_{x₀x₀}|² = q^{−n}` (`haar_entry_sq`, from the degree-one twirl `Rqc.twirlι_eq`).

## Main results

* `wordErr_haar`, `sErrLe_haar`, `parErr_haar`, `aFwdLe_haar`: Haar has error `0`.
* `wordErr_probe`: the one-query probe distinguishes the empty schedule from Haar with error `1 − q^{−n}`;
  `not_sErrLe_empty`: hence `¬ SErrLe (lawAvg S) 1 ε` for `S` empty and `ε < 1 − q^{−n}`.
* `parErr_probe11`, `not_mErrLe_empty`, `not_aFwdLe_empty`: the same for the `(1,1)` sector, hence for `m` and for
  `a→_k`, `k ≥ 2`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Haar has error zero -/

theorem tv_self {β : Type*} [Fintype β] (μ : β → ℝ) : tv μ μ = 0 := by
  simp [tv]

theorem wordErr_haar {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω] {r : ℕ} (w : Word r)
    (c : KComb n q r α κ Ω) : wordErr haarLaw w c = 0 :=
  tv_self _

theorem sErrLe_haar (k : ℕ) : SErrLe (haarLaw (n := n) (q := q)) k 0 :=
  fun _ _ w _ _ _ _ _ _ _ _ c => (wordErr_haar w c).le

theorem parErr_haar {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω] {p p' : ℕ}
    (t : ParTest n q p p' α Ω) : parErr haarLaw t = 0 :=
  tv_self _

theorem aFwdLe_haar (k : ℕ) : AFwdLe (haarLaw (n := n) (q := q)) k 0 :=
  fun _ _ _ _ _ _ _ _ t => (parErr_haar t).le

/-! ## The empty schedule -/

theorem lawAvg_empty (S : Fin 0 → Edge n) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) : lawAvg (q := q) S f = f 1 := by
  simp [lawAvg, circuit_zero]

theorem lawInvAvg_empty (S : Fin 0 → Edge n) (f : Matrix (Reg n q) (Reg n q) ℂ → ℝ) :
    lawInvAvg (q := q) S f = f 1 := by
  simp [lawInvAvg, circuit_zero]

/-! ## The Haar average of `|U_{xx}|²` -/

/-- `E_Haar |U_{xx}|² = 1 / dim`. -/
theorem haar_entry_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    ∫ U, ((U : Matrix ι ι ℂ) x x * star ((U : Matrix ι ι ℂ) x x)).re ∂haar ι = 1 / Fintype.card ι := by
  have h : ∀ U : UG ι, (U : Matrix ι ι ℂ) x x * star ((U : Matrix ι ι ℂ) x x) =
      Rqc.cjι U (Matrix.single x x 1) x x := by
    intro U
    simp [Rqc.cjι, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and, ite_mul]
  simp_rw [h]
  have hint : Integrable (fun U : UG ι => Rqc.cjι U (Matrix.single x x 1) x x) (haar ι) :=
    integrable_haar_of_continuous ((Rqc.continuous_cjι _).matrix_elem x x)
  rw [show (∫ U : UG ι, (Rqc.cjι U (Matrix.single x x 1) x x).re ∂haar ι) =
      (∫ U : UG ι, Rqc.cjι U (Matrix.single x x 1) x x ∂haar ι).re from integral_re hint]
  have h2 : ∫ U : UG ι, Rqc.cjι U (Matrix.single x x 1) x x ∂haar ι = Rqc.twirlι ι (Matrix.single x x 1) x x := rfl
  rw [h2, Rqc.twirlι_eq]
  simp

/-! ## Probes -/

/-- A column of a unitary has norm one. -/
theorem sum_col_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (b : ι) : ∑ a, U a b * star (U a b) = 1 := by
  have h := congrFun (congrFun (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hU) b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm]

/-- The diagonal indicator of `z₀`, the pure state `|z₀⟩⟨z₀|`. -/
def pure {γ : Type*} [DecidableEq γ] (z₀ : γ) : Matrix γ γ ℂ := diagonal fun z => if z = z₀ then 1 else 0

theorem posSemidef_pure {γ : Type*} [Fintype γ] [DecidableEq γ] (z₀ : γ) : (pure z₀).PosSemidef :=
  PosSemidef.diagonal fun z => by dsimp only; split_ifs <;> simp

theorem trace_pure {γ : Type*} [Fintype γ] [DecidableEq γ] (z₀ : γ) : (pure z₀).trace = 1 := by
  simp [pure, trace_diagonal]

/-- The two-outcome measurement `{P, 1 − P}` with `P` the diagonal projector onto `{z | s z}`. -/
def binMeas {γ : Type*} [DecidableEq γ] (s : γ → Prop) [DecidablePred s] (b : Bool) : Matrix γ γ ℂ :=
  diagonal fun z => if decide (s z) = b then 1 else 0

theorem posSemidef_binMeas {γ : Type*} [Fintype γ] [DecidableEq γ] (s : γ → Prop) [DecidablePred s] (b : Bool) :
    (binMeas s b).PosSemidef :=
  PosSemidef.diagonal fun z => by dsimp only; split_ifs <;> simp

theorem sum_binMeas {γ : Type*} [Fintype γ] [DecidableEq γ] (s : γ → Prop) [DecidablePred s] :
    ∑ b, binMeas s b = 1 := by
  rw [Fintype.sum_bool, binMeas, binMeas, diagonal_add, ← diagonal_one]
  congr 1
  funext z
  by_cases h : s z <;> simp [h]

/-- `tr(diag(d) Y |z₀⟩⟨z₀| Y†) = ∑_z d_z |Y_{z z₀}|²`. -/
theorem trace_diagonal_mul_pure {γ : Type*} [Fintype γ] [DecidableEq γ] (d : γ → ℂ) (Y : Matrix γ γ ℂ) (z₀ : γ) :
    (diagonal d * (Y * pure z₀ * Yᴴ)).trace = ∑ z, d z * (Y z z₀ * star (Y z z₀)) := by
  have h1 : ∀ z, (Y * pure z₀ * Yᴴ) z z = Y z z₀ * star (Y z z₀) := by
    intro z
    rw [Matrix.mul_apply]
    simp [pure, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, h1]

/-- Total variation distance of `(1, 0)` and `(h, 1 − h)`. -/
theorem tv_bool (h : ℝ) (h1 : h ≤ 1) :
    tv (fun b : Bool => if b then (1 : ℝ) else 0) (fun b : Bool => if b then h else 1 - h) = 1 - h := by
  simp only [tv, Fintype.sum_bool, ite_true]
  simp only [Bool.false_eq_true, ite_false]
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  ring

theorem card_reg : (Fintype.card (Reg n q) : ℝ) = (q : ℝ) ^ n := by
  simp [Reg]

section Probe

variable [NeZero q]

/-- The basis state `x₀ = (0, …, 0)` of the register. -/
def x0 : Reg n q := fun _ => 0

/-- The one-query probe: prepare `|x₀⟩`, query `U`, test whether the register is `|x₀⟩`. -/
def probe : KComb n q 1 Unit Unit Bool where
  ρ := pure ((x0 : Reg n q), ())
  ρ_psd := posSemidef_pure _
  ρ_trace := trace_pure _
  K := fun _ _ => 1
  K_tp := fun _ => by simp
  M := binMeas fun z : Reg n q × Unit => z.1 = x0
  M_psd := posSemidef_binMeas _
  M_sum := sum_binMeas _

theorem kProb_probe (U : Matrix (Reg n q) (Reg n q) ℂ) (b : Bool) :
    kProb (fun _ => Query.fwd) (probe (n := n) (q := q)) U b =
      (∑ a, (if decide (a = x0) = b then 1 else 0) * (U a x0 * star (U a x0))).re := by
  simp only [kProb, kOutput, Fin.foldl_succ, Fin.foldl_zero, queryStep, Query.apply, krausApply, probe,
    Finset.univ_unique, Finset.sum_singleton, Matrix.one_mul, Matrix.mul_one, conjTranspose_one, binMeas]
  rw [trace_diagonal_mul_pure, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply]

/-- `∑_a [a = x₀ ⇔ b] |U_{a x₀}|²` for a unitary `U`: `|U_{x₀x₀}|²` if `b`, else `1 − |U_{x₀x₀}|²`. -/
theorem sum_ind_col {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n q) ℂ) (b : Bool) :
    (∑ a, (if decide (a = x0) = b then (1 : ℂ) else 0) * (U a x0 * star (U a x0))).re =
      if b then (U x0 x0 * star (U x0 x0)).re else 1 - (U x0 x0 * star (U x0 x0)).re := by
  have hs := sum_col_unitary hU x0
  cases b
  · have : ∑ a, (if decide (a = (x0 : Reg n q)) = false then (1 : ℂ) else 0) * (U a x0 * star (U a x0)) =
        ∑ a, U a x0 * star (U a x0) - U x0 x0 * star (U x0 x0) := by
      rw [show U x0 x0 * star (U x0 x0) = ∑ a, (if a = x0 then U a x0 * star (U a x0) else 0) by simp,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = x0 <;> simp [h]
    rw [this, hs, Complex.sub_re, Complex.one_re]
    simp only [Bool.false_eq_true, ite_false]
  · simp [Finset.sum_ite_eq']

/-- A two-outcome test that accepts a unitary `U` with probability `|U_{x₀x₀}|²` distinguishes the identity from
Haar with error `1 − q^{−n}`. -/
theorem tv_probe (P : Matrix (Reg n q) (Reg n q) ℂ → Bool → ℝ)
    (hP : ∀ U ∈ Matrix.unitaryGroup (Reg n q) ℂ, ∀ b,
      P U b = if b then (U x0 x0 * star (U x0 x0)).re else 1 - (U x0 x0 * star (U x0 x0)).re) :
    tv (fun b => P 1 b) (fun b => haarLaw (n := n) (q := q) fun U => P U b) = 1 - 1 / (q : ℝ) ^ n := by
  have hS : (fun b => P 1 b) = fun b : Bool => if b then (1 : ℝ) else 0 := by
    funext b
    rw [hP 1 (one_mem _)]
    cases b <;> simp
  have hH : (fun b => haarLaw (n := n) (q := q) fun U => P U b) =
      fun b : Bool => if b then 1 / (q : ℝ) ^ n else 1 - 1 / (q : ℝ) ^ n := by
    funext b
    simp only [haarLaw]
    simp_rw [hP _ (SetLike.coe_mem _)]
    have hint : Integrable (fun U : UG (Reg n q) =>
        ((U : Matrix (Reg n q) (Reg n q) ℂ) x0 x0 * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x0 x0)).re)
        (haar (Reg n q)) :=
      have hc : Continuous fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ) x0 x0 :=
        continuous_subtype_val.matrix_elem x0 x0
      integrable_haar_of_continuous (Complex.continuous_re.comp (hc.mul hc.star))
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [integral_sub (integrable_const _) hint, integral_const, haar_entry_sq, card_reg]
      simp
    · simp only [ite_true]
      rw [haar_entry_sq, card_reg]
  rw [hS, hH, tv_bool]
  rw [div_le_one (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) n)]
  exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))

/-- The one-query probe distinguishes the empty schedule from Haar with error `1 − q^{−n}`. -/
theorem wordErr_probe (S : Fin 0 → Edge n) :
    wordErr (lawAvg (q := q) S) (fun _ => Query.fwd) (probe (n := n) (q := q)) = 1 - 1 / (q : ℝ) ^ n := by
  simp only [wordErr, lawAvg_empty]
  refine tv_probe _ fun U hU b => ?_
  rw [kProb_probe, sum_ind_col hU]

/-- The empty schedule is not a strong `ε`-approximate 1-design for `ε < 1 − q^{−n}`. -/
theorem not_sErrLe_empty (S : Fin 0 → Edge n) {ε : ℝ} (hε : ε < 1 - 1 / (q : ℝ) ^ n) :
    ¬ SErrLe (lawAvg (q := q) S) 1 ε := by
  intro h
  have := h 1 le_rfl (fun _ => Query.fwd) Unit Unit Bool probe
  rw [wordErr_probe] at this
  linarith

/-! ## The `(1,1)` parallel probe -/

/-- The `(1,1)` probe: prepare `|x₀⟩ ⊗ |x₀⟩` on `U ⊗ Ū`, test whether the first factor is `|x₀⟩`. -/
def probe11 : ParTest n q 1 1 Unit Bool where
  ρ := pure (((fun _ => x0, fun _ => x0) : PReg n q 1 1), ())
  ρ_psd := posSemidef_pure _
  ρ_trace := trace_pure _
  M := binMeas fun z : PReg n q 1 1 × Unit => z.1.1 0 = x0
  M_psd := posSemidef_binMeas _
  M_sum := sum_binMeas _

omit [NeZero q] in
theorem sum_preg11 (F : Reg n q → Reg n q → ℂ) :
    ∑ z : PReg n q 1 1 × Unit, F (z.1.1 0) (z.1.2 0) = ∑ a, ∑ a', F a a' := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (Reg n q)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Reg n q)).symm.sum_comp]
  simp

theorem parProb_probe11_of_unitary {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg n q) ℂ)
    (b : Bool) : parProb (probe11 (n := n) (q := q)) U b =
      if b then (U x0 x0 * star (U x0 x0)).re else 1 - (U x0 x0 * star (U x0 x0)).re := by
  simp only [parProb, probe11, binMeas]
  rw [trace_diagonal_mul_pure]
  have hY : ∀ z : PReg n q 1 1 × Unit,
      (parRep 1 1 U ⊗ₖ (1 : Matrix Unit Unit ℂ)) z (((fun _ => x0, fun _ => x0) : PReg n q 1 1), ()) =
        U (z.1.1 0) x0 * star (U (z.1.2 0) x0) := by
    intro z
    simp [parRep, Matrix.kroneckerMap_apply]
  simp_rw [hY]
  rw [sum_preg11 (fun a a' => (if decide (a = x0) = b then (1 : ℂ) else 0) *
    (U a x0 * star (U a' x0) * star (U a x0 * star (U a' x0))))]
  have h2 : ∀ a a', (if decide (a = x0) = b then (1 : ℂ) else 0) *
      (U a x0 * star (U a' x0) * star (U a x0 * star (U a' x0))) =
      ((if decide (a = x0) = b then (1 : ℂ) else 0) * (U a x0 * star (U a x0))) * (U a' x0 * star (U a' x0)) := by
    intro a a'
    rw [star_mul', star_star]
    ring
  simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_mul, sum_col_unitary hU x0, mul_one]
  exact sum_ind_col hU b

/-- The `(1,1)` probe distinguishes the empty schedule from Haar with error `1 − q^{−n}`. -/
theorem parErr_probe11 (S : Fin 0 → Edge n) :
    parErr (lawAvg (q := q) S) (probe11 (n := n) (q := q)) = 1 - 1 / (q : ℝ) ^ n := by
  simp only [parErr, lawAvg_empty]
  exact tv_probe _ fun U hU b => parProb_probe11_of_unitary hU b

/-- The empty schedule has `m > ε` for `ε < 1 − q^{−n}`. -/
theorem not_mErrLe_empty (S : Fin 0 → Edge n) {ε : ℝ} (hε : ε < 1 - 1 / (q : ℝ) ^ n) :
    ¬ MErrLe (q := q) S ε := by
  intro h
  have := h.1 Unit Bool probe11
  rw [parErr_probe11] at this
  linarith

/-- The empty schedule has `a→_k > ε` for `k ≥ 2` and `ε < 1 − q^{−n}`. -/
theorem not_aFwdLe_empty (S : Fin 0 → Edge n) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε < 1 - 1 / (q : ℝ) ^ n) :
    ¬ AFwdLe (lawAvg (q := q) S) k ε := by
  intro h
  have := h 1 1 hk Unit Bool probe11
  rw [parErr_probe11] at this
  linarith

end Probe

end StrongKDesign
