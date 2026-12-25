import RqcLean.Channel.Dilation
import RqcLean.Circuit.Chain
import Designs.Graphs.GridDBrick
import Designs.TwoCopies.VoterReduction.MixedCov
import Designs.Model.Compose
import Designs.Model.Sanity

/-!
# Strong `k`-designs: the case `k = 2` from the measurable error of `StrongDesign`

The strong-design results of `StrongDesign` bound the measurable error `MeasErrLe S ε` (every two-query comb, any
query types; `Designs/TwoCopies/MeasurableError/Statement.lean`). This file derives from it the error notions of
`ErrorStatement.lean` at `k = 2`: the strong error `s_2(ν_S) ≤ ε` (`SErrLe (lawAvg S) 2 ε`) and
`m(ν_S) ≤ ε` (`MErrLe S ε`). It also identifies the inverse law with the law of the reversed schedule.

## Method

* **Words of length 2** are combs: the channel before the first query is absorbed into the input state (`toComb`).
* **Shorter words** (`wordErrLe_of_snoc`): an experiment on the word `w` becomes one on `w` followed by any letter
  `Q`. The ancilla is enlarged by a copy of the register, prepared in a basis state `|x₀⟩`; before the extra query a
  swap moves the output into the ancilla and `|x₀⟩` into the register, and the measurement ignores the register
  (`padComb`). For unitary `U` the outcome probabilities are unchanged (`kProb_padComb`).
* **The `(1,1)` sector** (`parComb`): the test on `U ⊗ Ū` with reference `α` is the two-query comb with ancilla
  `Reg × α` (the second copy and the reference), queries `U` then `Ū`, and a swap of the two copies in between. For
  the inverse law the queries are `U†` then `Uᵀ`, and Haar measure is invariant under inversion.
* **Inverse law** (`lawInvAvg_eq_lawAvg_rev`): `(circuit S g)† = circuit (rev S) (adjGates g)`, and the gate measure
  is invariant under reversing the order of the gates and inverting each gate.

## Main results

* `wordErrLe_two_of_measErrLe`, `sErrLe_two_of_measErrLe`: `MeasErrLe S ε → SErrLe (lawAvg S) 2 ε`.
* `parErrLe11_of_measErrLe`, `parErrLe11_inv_of_measErrLe`, `mErrLe_of_measErrLe`: `MeasErrLe S ε → MErrLe S ε`.
* `K2wMeasErrLe μ ε`: the measurable error of any ensemble `μ`; `k2w_wordErrLe_two`, `k2w_sErrLe_two`, `k2w_parErrLe11`:
  the same bounds for `μ`.
* `lawInvAvg_eq_lawAvg_rev`: `lawInvAvg S = lawAvg (rev S)`.

The brickwork case `brickworkDepth_k2` (with `twoDesignBrickwork`) is in
`Designs/Strong/Additive/SecondMoments/Sweeps/BrickworkErrorForm.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Permutation matrices -/

section Perm

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The permutation matrix `|u⟩ ↦ |τ⁻¹ u⟩`: conjugation by it is `X ↦ X.submatrix τ τ`. -/
def permM (τ : β ≃ β) : Matrix β β ℂ := Matrix.of fun u v => if τ u = v then 1 else 0

theorem permM_conj (τ : β ≃ β) (Z : Matrix β β ℂ) : permM τ * Z * (permM τ)ᴴ = Z.submatrix τ τ := by
  ext u v
  simp [permM, mul_apply, conjTranspose_apply, apply_ite star]

theorem permM_mem (τ : β ≃ β) : permM τ ∈ unitaryGroup β ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  have h := permM_conj τ 1
  rwa [Matrix.mul_one, submatrix_one_equiv] at h

omit [Fintype β] [DecidableEq β] in
theorem sum_submatrix {ι γ : Type*} (s : Finset ι) (A : ι → Matrix β β ℂ) (e : γ → β) :
    (∑ i ∈ s, A i).submatrix e e = ∑ i ∈ s, (A i).submatrix e e := by
  ext u v
  simp [Matrix.sum_apply]

end Perm

/-! ## Unitary support -/

/-- The ensemble only sees the values of test functions on unitaries. -/
def UnitarySupp (μ : Avg n q) : Prop :=
  ∀ f g : Matrix (Reg n q) (Reg n q) ℂ → ℝ, (∀ U ∈ unitaryGroup (Reg n q) ℂ, f U = g U) → μ f = μ g

theorem unitarySupp_lawAvg {L : ℕ} (S : Fin L → Edge n) : UnitarySupp (lawAvg (q := q) S) :=
  fun _ _ h => integral_congr_ae (Filter.Eventually.of_forall fun g => h _ (circuit_mem_unitary S g))

theorem unitarySupp_lawInvAvg {L : ℕ} (S : Fin L → Edge n) : UnitarySupp (lawInvAvg (q := q) S) :=
  fun _ _ h => integral_congr_ae (Filter.Eventually.of_forall fun g =>
    h _ (Rqc.conjTranspose_mem_unitaryGroup (circuit_mem_unitary S g)))

theorem unitarySupp_haarLaw : UnitarySupp (haarLaw (n := n) (q := q)) :=
  fun _ _ h => integral_congr_ae (Filter.Eventually.of_forall fun U => h _ U.2)

theorem query_apply_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Query) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : Q.apply U ∈ unitaryGroup ι ℂ := by
  cases Q
  · exact hU
  · exact transpose_mem_unitaryGroup hU
  · exact Rqc.conjTranspose_mem_unitaryGroup hU
  · exact map_star_mem_unitaryGroup hU

/-! ## Words of length two are combs -/

section Two

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

theorem trace_krausApply {β : Type*} [Fintype β] [DecidableEq β] {K : κ → Matrix β β ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1)
    (X : Matrix β β ℂ) : (krausApply K X).trace = X.trace := by
  have h : ∀ i, (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace := fun i => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  unfold krausApply
  rw [Matrix.trace_sum]
  simp_rw [h]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem posSemidef_krausApply {β : Type*} [Fintype β] (K : κ → Matrix β β ℂ) {X : Matrix β β ℂ}
    (hX : X.PosSemidef) : (krausApply K X).PosSemidef :=
  posSemidef_sum _ fun _ _ => hX.mul_mul_conjTranspose_same _

/-- A two-query experiment as a comb: the channel before the first query goes into the input state. -/
def toComb (c : KComb n q 2 α κ Ω) : Comb n q α κ Ω where
  ρ := krausApply (c.K 0) c.ρ
  ρ_psd := posSemidef_krausApply _ c.ρ_psd
  ρ_trace := by rw [trace_krausApply (c.K_tp 0), c.ρ_trace]
  K := c.K 1
  K_tp := c.K_tp 1
  M := c.M
  M_psd := c.M_psd
  M_sum := c.M_sum

theorem combProb_toComb (w : Word 2) (c : KComb n q 2 α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    combProb (w 0) (w 1) (toComb c) U o = kProb w c U o := by
  unfold combProb combOutput kProb kOutput
  simp only [Fin.foldl_succ, Fin.foldl_zero, Fin.succ_zero_eq_one, toComb, queryStep, krausApply]
  simp only [conjTranspose_mul, Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]

end Two

/-- The error on every word of length two is bounded by the measurable error. -/
theorem wordErrLe_two_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : MeasErrLe (q := q) S ε)
    (w : Word 2) : WordErrLe (lawAvg (q := q) S) w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 := h (w 0) (w 1) α κ Ω (toComb c)
  unfold measErr at h1
  simp_rw [combProb_toComb] at h1
  exact h1

/-! ## Shorter words: padding with a query on a fresh register -/

section Pad

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [Fintype Ω]

/-- Reassociation `Reg × (α × Reg) ≃ (Reg × α) × Reg`. -/
def liftE (α : Type*) : Reg n q × (α × Reg n q) ≃ (Reg n q × α) × Reg n q := (Equiv.prodAssoc _ _ _).symm

/-- `X ⊗ Y` with `X` on the register and `α`, `Y` on the extra copy of the register. -/
def liftA (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Y : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Reg n q × (α × Reg n q)) (Reg n q × (α × Reg n q)) ℂ :=
  (X ⊗ₖ Y).submatrix (liftE α) (liftE α)

omit [DecidableEq α] in
theorem liftA_mul (X X' : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Y Y' : Matrix (Reg n q) (Reg n q) ℂ) :
    liftA X Y * liftA X' Y' = liftA (X * X') (Y * Y') := by
  rw [liftA, liftA, liftA, submatrix_mul_equiv, ← mul_kronecker_mul]

omit [Fintype α] [DecidableEq α] in
theorem conjTranspose_liftA (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Y : Matrix (Reg n q) (Reg n q) ℂ) :
    (liftA X Y)ᴴ = liftA Xᴴ Yᴴ := by
  rw [liftA, liftA, conjTranspose_submatrix, conjTranspose_kronecker]

omit [Fintype α] in
theorem liftA_one : liftA (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 := by
  rw [liftA, one_kronecker_one, submatrix_one_equiv]

omit [Fintype α] [DecidableEq α] in
theorem liftA_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (Y : Matrix (Reg n q) (Reg n q) ℂ) : liftA (∑ i ∈ s, X i) Y = ∑ i ∈ s, liftA (X i) Y := by
  ext u v
  simp [liftA, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq α] in
theorem trace_liftA (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Y : Matrix (Reg n q) (Reg n q) ℂ) :
    (liftA X Y).trace = X.trace * Y.trace := by
  rw [liftA, Rqc.trace_submatrix_equiv, trace_kronecker]

omit [DecidableEq α] in
theorem posSemidef_liftA {X : Matrix (Reg n q × α) (Reg n q × α) ℂ} {Y : Matrix (Reg n q) (Reg n q) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (liftA X Y).PosSemidef :=
  (hX.kronecker hY).submatrix _

omit [Fintype α] in
/-- `Q ⊗ 1_{α × Reg} = (Q ⊗ 1_α) ⊗ 1_{Reg}` (reassociated). -/
theorem kron_one_eq_liftA (A : Matrix (Reg n q) (Reg n q) ℂ) :
    A ⊗ₖ (1 : Matrix (α × Reg n q) (α × Reg n q) ℂ) = liftA (A ⊗ₖ (1 : Matrix α α ℂ)) 1 := by
  ext u v
  by_cases h1 : u.2.1 = v.2.1 <;> by_cases h2 : u.2.2 = v.2.2 <;>
    simp [liftA, liftE, one_apply, Prod.ext_iff, h1, h2]

/-- The swap of the register and the extra copy: `(x, (a, y)) ↦ (y, (a, x))`. -/
def swapE (α : Type*) : Reg n q × (α × Reg n q) ≃ Reg n q × (α × Reg n q) where
  toFun u := (u.2.2, (u.2.1, u.1))
  invFun u := (u.2.2, (u.2.1, u.1))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype α] in
/-- `Q ⊗ 1_{α × Reg}` is `1 ⊗ Q` (`Q` on the extra copy) conjugated by the swap. -/
theorem kron_one_eq_swap (A : Matrix (Reg n q) (Reg n q) ℂ) :
    A ⊗ₖ (1 : Matrix (α × Reg n q) (α × Reg n q) ℂ) =
      (liftA (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) A).submatrix (swapE α) (swapE α) := by
  ext u v
  simp only [liftA, liftE, swapE, one_apply, kroneckerMap_apply, submatrix_apply, Equiv.coe_fn_mk,
    Equiv.prodAssoc_symm_apply, Prod.ext_iff]
  by_cases h1 : u.2.1 = v.2.1 <;> by_cases h2 : u.2.2 = v.2.2 <;> simp [h1, h2, mul_comm]

/-- The channels of the padded experiment: `K_j ⊗ 1` for the rounds of `c` (the extra Kraus index `none` is `0`),
and the swap for the extra round. -/
def padK {r : ℕ} (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) :
    Fin (r + 1) → Option κ → Matrix (Reg n q × (α × Reg n q)) (Reg n q × (α × Reg n q)) ℂ :=
  Fin.lastCases (fun (o : Option κ) => o.elim (permM (swapE α)) fun _ => 0) (fun j (o : Option κ) => o.elim 0 fun i => liftA (K j i) 1)

/-- The experiment `c` followed by one more query, on a fresh copy of the register prepared in `|x₀⟩`. -/
def padComb {r : ℕ} (c : KComb n q r α κ Ω) (x₀ : Reg n q) : KComb n q (r + 1) (α × Reg n q) (Option κ) Ω where
  ρ := liftA c.ρ (pure x₀)
  ρ_psd := posSemidef_liftA c.ρ_psd (posSemidef_pure x₀)
  ρ_trace := by rw [trace_liftA, c.ρ_trace, trace_pure, one_mul]
  K := padK c.K
  K_tp := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [padK, Fintype.sum_option, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (permM_mem _)]
    · simp only [padK, Fin.lastCases_castSucc, Fintype.sum_option, Option.elim, conjTranspose_zero,
        Matrix.zero_mul, zero_add, conjTranspose_liftA, liftA_mul, conjTranspose_one, Matrix.one_mul]
      rw [← liftA_sum, c.K_tp j, liftA_one]
  M := fun o => (liftA (c.M o) 1).submatrix (swapE α) (swapE α)
  M_psd := fun o => (posSemidef_liftA (c.M_psd o) PosSemidef.one).submatrix _
  M_sum := by rw [← sum_submatrix, ← liftA_sum, c.M_sum, liftA_one, submatrix_one_equiv]

theorem queryStep_lift (Q : Query) (U : Matrix (Reg n q) (Reg n q) ℂ) (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
    (X : Matrix (Reg n q × α) (Reg n q × α) ℂ) (p : Matrix (Reg n q) (Reg n q) ℂ) :
    queryStep Q U (fun (o : Option κ) => o.elim 0 fun i => liftA (K i) 1) (liftA X p) = liftA (queryStep Q U K X) p := by
  simp only [queryStep, krausApply, Fintype.sum_option, Option.elim, Matrix.zero_mul, conjTranspose_zero,
    Matrix.mul_zero, zero_add, kron_one_eq_liftA (α := α), conjTranspose_liftA, liftA_mul, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  rw [← liftA_sum, liftA_mul, liftA_mul, Matrix.one_mul, Matrix.mul_one]

theorem foldl_lift (U : Matrix (Reg n q) (Reg n q) ℂ) (p : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ (r : ℕ) (w : Word r) (K : Fin r → κ → Matrix (Reg n q × α) (Reg n q × α) ℂ)
      (X0 : Matrix (Reg n q × α) (Reg n q × α) ℂ),
      Fin.foldl r (fun S j => queryStep (w j) U (fun (o : Option κ) => o.elim 0 fun i => liftA (K j i) 1) S) (liftA X0 p) =
        liftA (Fin.foldl r (fun S j => queryStep (w j) U (K j) S) X0) p
  | 0, w, K, X0 => by simp
  | r + 1, w, K, X0 => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      foldl_lift U p r (fun j => w j.castSucc) (fun j => K j.castSucc) X0, queryStep_lift]

theorem kProb_padComb {r : ℕ} (w : Word r) (Q : Query) (c : KComb n q r α κ Ω) (x₀ : Reg n q)
    {U : Matrix (Reg n q) (Reg n q) ℂ} (hU : U ∈ unitaryGroup (Reg n q) ℂ) (o : Ω) :
    kProb (Fin.snoc w Q : Word (r + 1)) (padComb c x₀) U o = kProb w c U o := by
  unfold kProb kOutput
  rw [Fin.foldl_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, padComb, padK, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [foldl_lift]
  set F := Fin.foldl r (fun S j => queryStep (w j) U (c.K j) S) c.ρ
  have hQ := query_apply_mem Q hU
  have hstep : queryStep Q U (fun (o : Option κ) => o.elim (permM (swapE α)) fun _ => 0) (liftA F (pure x₀)) =
      (liftA (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Q.apply U) * liftA F (pure x₀) *
        (liftA (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (Q.apply U))ᴴ).submatrix (swapE α) (swapE α) := by
    simp only [queryStep, krausApply, Fintype.sum_option, Option.elim, Matrix.zero_mul, conjTranspose_zero,
      Matrix.mul_zero, Finset.sum_const_zero, add_zero, permM_conj, kron_one_eq_swap (α := α)]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  have htr : (Q.apply U * pure x₀ * (Q.apply U)ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hQ,
      Matrix.one_mul, trace_pure]
  rw [hstep, submatrix_mul_equiv, Rqc.trace_submatrix_equiv, conjTranspose_liftA, liftA_mul, liftA_mul,
    liftA_mul, trace_liftA]
  simp only [conjTranspose_one, Matrix.one_mul, htr, mul_one]

end Pad

/-- Bounds on the words `w Q` give bounds on the word `w`. -/
theorem wordErrLe_of_snoc {μ : Avg n q} (hμ : UnitarySupp μ) (Q : Query) {r : ℕ} {w : Word r} {ε : ℝ}
    (h : WordErrLe μ (Fin.snoc w Q : Word (r + 1)) ε) : WordErrLe μ w ε := by
  intro α κ Ω _ _ _ _ _ c
  have hne : Nonempty (Reg n q) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h1 := c.ρ_trace
    simp [Matrix.trace] at h1
  obtain ⟨x₀⟩ := hne
  have h1 := h (α × Reg n q) (Option κ) Ω (padComb c x₀)
  unfold wordErr at h1 ⊢
  have e1 : (fun o => μ fun U => kProb (Fin.snoc w Q : Word (r + 1)) (padComb c x₀) U o) =
      fun o => μ fun U => kProb w c U o :=
    funext fun o => hμ _ _ fun U hU => kProb_padComb w Q c x₀ hU o
  have e2 : (fun o => haarLaw fun U => kProb (Fin.snoc w Q : Word (r + 1)) (padComb c x₀) U o) =
      fun o => haarLaw fun U => kProb w c U o :=
    funext fun o => unitarySupp_haarLaw _ _ fun U hU => kProb_padComb w Q c x₀ hU o
  rwa [e1, e2] at h1

/-- `s_2(ν_S) ≤ ε` from the measurable error of `StrongDesign`. -/
theorem sErrLe_two_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : MeasErrLe (q := q) S ε) :
    SErrLe (lawAvg (q := q) S) 2 ε := by
  intro r hr w
  have hμ := unitarySupp_lawAvg (q := q) S
  have h2 := wordErrLe_two_of_measErrLe h
  interval_cases r
  · exact wordErrLe_of_snoc hμ .fwd (wordErrLe_of_snoc hμ .fwd (h2 _))
  · exact wordErrLe_of_snoc hμ .fwd (h2 _)
  · exact h2 w

/-! ## The `(1,1)` sector is a two-query experiment -/

section Par

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]

/-- `Reg × (Reg × α) ≃ PReg 1 1 × α`: the first copy, the second copy, the reference. -/
def parE (α : Type*) : Reg n q × (Reg n q × α) ≃ PReg n q 1 1 × α where
  toFun u := ((fun _ => u.1, fun _ => u.2.1), u.2.2)
  invFun v := (v.1.1 0, (v.1.2 0, v.2))
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨⟨f, g⟩, a⟩ := v
    simp only [Prod.mk.injEq, and_true]
    constructor <;> funext i <;> rw [Subsingleton.elim i 0]

/-- The swap of the two copies of the register: `(x, (y, a)) ↦ (y, (x, a))`. -/
def swapT (α : Type*) : Reg n q × (Reg n q × α) ≃ Reg n q × (Reg n q × α) where
  toFun u := (u.2.1, (u.1, u.2.2))
  invFun u := (u.2.1, (u.1, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The parallel test `t` of the `(1,1)` sector as a two-query comb: queries `U` then `Ū` on the first copy, the
swap of the two copies in between. -/
def parComb (t : ParTest n q 1 1 α Ω) : Comb n q (Reg n q × α) Unit Ω where
  ρ := t.ρ.submatrix (parE α) (parE α)
  ρ_psd := t.ρ_psd.submatrix _
  ρ_trace := by rw [Rqc.trace_submatrix_equiv, t.ρ_trace]
  K := fun _ => permM (swapT α)
  K_tp := by simp [Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (permM_mem _)]
  M := fun o => (t.M o).submatrix ((swapT α).trans (parE α)) ((swapT α).trans (parE α))
  M_psd := fun o => (t.M_psd o).submatrix _
  M_sum := by rw [← sum_submatrix, t.M_sum, submatrix_one_equiv]

omit [Fintype α] in
theorem parRep11_submatrix (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (parRep 1 1 U ⊗ₖ (1 : Matrix α α ℂ)).submatrix (parE α) (parE α) =
      U ⊗ₖ (U.map star ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext u v
  simp [parRep, parE, mul_assoc]

omit [Fintype α] in
theorem conj_kron_one_eq_swap (U : Matrix (Reg n q) (Reg n q) ℂ) :
    U.map star ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) =
      ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U.map star ⊗ₖ (1 : Matrix α α ℂ))).submatrix (swapT α) (swapT α) := by
  ext u v
  simp only [swapT, one_apply, kroneckerMap_apply, submatrix_apply, Equiv.coe_fn_mk, Prod.ext_iff]
  by_cases h1 : u.2.1 = v.2.1 <;> by_cases h2 : u.2.2 = v.2.2 <;> simp [h1, h2]

theorem combOutput_parComb (t : ParTest n q 1 1 α Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    combOutput .fwd .conj (parComb t) U =
      ((parRep 1 1 U ⊗ₖ (1 : Matrix α α ℂ)) * t.ρ * (parRep 1 1 U ⊗ₖ (1 : Matrix α α ℂ))ᴴ).submatrix
        ((swapT α).trans (parE α)) ((swapT α).trans (parE α)) := by
  unfold combOutput
  simp only [Finset.univ_unique, Finset.sum_singleton, Query.apply, parComb]
  set D := (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U.map star ⊗ₖ (1 : Matrix α α ℂ))
  set E := U ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ)
  have hDE : D * E = U ⊗ₖ (U.map star ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc (U.map star ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) * permM (swapT α) * E) *
        t.ρ.submatrix (parE α) (parE α) *
        (U.map star ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) * permM (swapT α) * E)ᴴ
      = U.map star ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) *
          (permM (swapT α) * (E * t.ρ.submatrix (parE α) (parE α) * Eᴴ) * (permM (swapT α))ᴴ) *
          (U.map star ⊗ₖ (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ))ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (D * E * t.ρ.submatrix (parE α) (parE α) * (D * E)ᴴ).submatrix (swapT α) (swapT α) := by
        rw [permM_conj, conj_kron_one_eq_swap, conjTranspose_submatrix, submatrix_mul_equiv,
          submatrix_mul_equiv]
        simp only [conjTranspose_mul, Matrix.mul_assoc]
        rfl
    _ = _ := by
        rw [hDE, ← parRep11_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
          submatrix_submatrix]
        rfl

theorem combProb_parComb (t : ParTest n q 1 1 α Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    combProb .fwd .conj (parComb t) U o = parProb t U o := by
  unfold combProb parProb
  rw [combOutput_parComb]
  simp only [parComb]
  rw [submatrix_mul_equiv, Rqc.trace_submatrix_equiv]

theorem combProb_parComb_inv (t : ParTest n q 1 1 α Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    combProb .adj .trans (parComb t) U o = parProb t Uᴴ o := by
  rw [← combProb_parComb]
  have h : Uᵀ = (Uᴴ).map star := by ext i j; simp
  simp only [combProb, combOutput, Query.apply, h]

end Par

/-- The `(1,1)` sector of the law from the measurable error. -/
theorem parErrLe11_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : MeasErrLe (q := q) S ε) :
    ParErrLe (lawAvg (q := q) S) 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .fwd .conj (Reg n q × α) Unit Ω (parComb t)
  unfold measErr at h1
  simp_rw [combProb_parComb] at h1
  exact h1

/-- The `(1,1)` sector of the inverse law from the measurable error (queries `U†`, `Uᵀ`). -/
theorem parErrLe11_inv_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : MeasErrLe (q := q) S ε) :
    ParErrLe (lawInvAvg (q := q) S) 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .adj .trans (Reg n q × α) Unit Ω (parComb t)
  unfold measErr at h1
  simp_rw [combProb_parComb_inv] at h1
  have hinv : ∀ o, haarLaw (fun U => parProb t U o) =
      ∫ U : UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ)ᴴ o ∂haar (Reg n q) := fun o =>
    (integral_inv_eq_self (fun U : UG (Reg n q) => parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) o)
      (haar (Reg n q))).symm
  unfold parErr
  simp_rw [hinv]
  exact h1

/-- `m(ν_S) ≤ ε` from the measurable error of `StrongDesign`. -/
theorem mErrLe_of_measErrLe {L : ℕ} {S : Fin L → Edge n} {ε : ℝ} (h : MeasErrLe (q := q) S ε) :
    MErrLe (q := q) S ε :=
  ⟨parErrLe11_of_measErrLe h, parErrLe11_inv_of_measErrLe h⟩

/-! ## The same for any ensemble -/

/-- The measurable error of an ensemble: every two-query comb, of any query types, has error at most `ε`. -/
def K2wMeasErrLe (μ : Avg n q) (ε : ℝ) : Prop :=
  ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : Comb n q α κ Ω),
    tv (fun o => μ fun U => combProb Q₁ Q₂ c U o) (fun o => haarLaw fun U => combProb Q₁ Q₂ c U o) ≤ ε

theorem k2w_wordErrLe_two {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) (w : Word 2) :
    WordErrLe μ w ε := by
  intro α κ Ω _ _ _ _ _ c
  have h1 := h (w 0) (w 1) α κ Ω (toComb c)
  simp_rw [combProb_toComb] at h1
  exact h1

theorem k2w_sErrLe_two {μ : Avg n q} (hμ : UnitarySupp μ) {ε : ℝ} (h : K2wMeasErrLe μ ε) :
    SErrLe μ 2 ε := by
  intro r hr w
  have h2 := k2w_wordErrLe_two h
  interval_cases r
  · exact wordErrLe_of_snoc hμ .fwd (wordErrLe_of_snoc hμ .fwd (h2 _))
  · exact wordErrLe_of_snoc hμ .fwd (h2 _)
  · exact h2 w

theorem k2w_parErrLe11 {μ : Avg n q} {ε : ℝ} (h : K2wMeasErrLe μ ε) : ParErrLe μ 1 1 ε := by
  intro α Ω _ _ _ t
  have h1 := h .fwd .conj (Reg n q × α) Unit Ω (parComb t)
  simp_rw [combProb_parComb] at h1
  exact h1

/-! ## The inverse law is the law of the reversed schedule -/

/-- Inverting every gate preserves the gate measure. -/
theorem integral_gate_star {L : ℕ} (F : (Fin L → UG (Fin q × Fin q)) → ℝ) :
    ∫ g, F (fun i => star (g i)) ∂gateMeasure q L = ∫ g, F g ∂gateMeasure q L := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin L => MeasurableEquiv.inv (UG (Fin q × Fin q)))
      (gateMeasure q L) (gateMeasure q L) :=
    measurePreserving_pi _ _ fun _ => Measure.measurePreserving_inv _
  exact hmp.integral_comp' F

theorem lawInvAvg_eq_lawAvg_rev {L : ℕ} (S : Fin L → Edge n) : lawInvAvg (q := q) S = lawAvg (rev S) := by
  funext f
  unfold lawInvAvg lawAvg
  simp_rw [← circuit_rev_adjGates]
  have h1 := Rqc.Chain.integral_comp_rev (μ := haar (Fin q × Fin q)) L
    (fun g : Fin L → UG (Fin q × Fin q) => f (circuit (rev S) (fun i => star (g i))))
  rw [← integral_gate_star (fun g => f (circuit (rev S) g))]
  exact h1

end StrongKDesign
