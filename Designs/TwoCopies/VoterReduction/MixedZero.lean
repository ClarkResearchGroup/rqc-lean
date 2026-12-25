import Designs.TwoCopies.VoterReduction.SameTypes
import Designs.TwoCopies.VoterReduction.MixedUnitary

/-!
# Strong designs, mixed types: the case `n = 0`

For `n = 0` the register is a point, the unitary group is the circle, and for a mixed pair of queries the
phases cancel: the output state does not depend on the unitary (`output_eq_of_mixed_zero`). Hence the advantage is `0`
(`advantage_zero_of_zero`), which is `tauFor S Q₂ = 0` (`tauFor_zero`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongDesign

variable {q : ℕ} [NeZero q]

/-- The scalar by which the query `Q` multiplies the identity when `U = u • 1`. -/
def Query.coef (u : ℂ) : Query → ℂ
  | .fwd => u
  | .trans => u
  | .adj => star u
  | .conj => star u

/-- The unique point of the register of `0` sites. -/
def regZeroPt : Reg 0 q := fun i => i.elim0

instance instSubsingletonRegZero : Subsingleton (Reg 0 q) := inferInstanceAs (Subsingleton (Fin 0 → Fin q))

omit [NeZero q] in
theorem reg_zero_eq (i j : Reg 0 q) : i = j := Subsingleton.elim i j

omit [NeZero q] in
theorem apply_eq_smul_one (Q : Query) (U : Matrix (Reg 0 q) (Reg 0 q) ℂ) :
    Q.apply U = Q.coef (U regZeroPt regZeroPt) • (1 : Matrix (Reg 0 q) (Reg 0 q) ℂ) := by
  ext i j
  have hi : i = regZeroPt := reg_zero_eq _ _
  have hj : j = regZeroPt := reg_zero_eq _ _
  subst hi hj
  cases Q <;> simp [Query.apply, Query.coef]

omit [NeZero q] in
theorem star_mul_self_of_unitary {U : Matrix (Reg 0 q) (Reg 0 q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg 0 q) (Reg 0 q) ℂ)) :
    star (U regZeroPt regZeroPt) * U regZeroPt regZeroPt = 1 := by
  have h := (Unitary.mem_iff.mp hU).1
  rw [Matrix.star_eq_conjTranspose] at h
  have := congrFun (congrFun h regZeroPt) regZeroPt
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_subsingleton _ (regZeroPt (q := q)),
    Matrix.one_apply_eq] using this

omit [NeZero q] in
theorem output_eq_of_mixed_zero {α : Type*} [Fintype α] [DecidableEq α] (Q₁ Q₂ : Query)
    (hmix : Q₁.forward ≠ Q₂.forward) (x : Experiment 0 q α) {U : Matrix (Reg 0 q) (Reg 0 q) ℂ}
    (hU : U ∈ unitary (Matrix (Reg 0 q) (Reg 0 q) ℂ)) : output Q₁ Q₂ x U = x.V * x.ρ * x.Vᴴ := by
  have hc : Q₂.coef (U regZeroPt regZeroPt) * Q₁.coef (U regZeroPt regZeroPt) = 1 := by
    have h1 := star_mul_self_of_unitary hU
    set u := U regZeroPt regZeroPt
    rw [Complex.star_def] at h1
    cases Q₁ <;> cases Q₂ <;> simp [Query.forward] at hmix <;> simp [Query.coef] <;> linear_combination h1
  have hY : (Q₂.apply U ⊗ₖ (1 : Matrix α α ℂ)) * x.V * (Q₁.apply U ⊗ₖ (1 : Matrix α α ℂ)) = x.V := by
    rw [apply_eq_smul_one Q₁, apply_eq_smul_one Q₂, Matrix.smul_kronecker, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_comm, hc, one_smul]
  unfold output
  simp only
  rw [hY]

omit [NeZero q] in
theorem advantage_zero_of_zero {L : ℕ} (S : Fin L → Edge 0) (Q₁ Q₂ : Query) (hmix : Q₁.forward ≠ Q₂.forward)
    {α : Type*} [Fintype α] [DecidableEq α] (x : Experiment 0 q α) : advantage S Q₁ Q₂ x = 0 := by
  have h1 : ∀ g : Fin L → UG (Fin q × Fin q), accept Q₁ Q₂ x (circuit S g) = (x.E * (x.V * x.ρ * x.Vᴴ)).trace.re := by
    intro g
    unfold accept
    rw [output_eq_of_mixed_zero Q₁ Q₂ hmix x (circuit_mem_unitary S g)]
  have h2 : ∀ U : UG (Reg 0 q), accept Q₁ Q₂ x (U : Matrix (Reg 0 q) (Reg 0 q) ℂ) =
      (x.E * (x.V * x.ρ * x.Vᴴ)).trace.re := by
    intro U
    unfold accept
    rw [output_eq_of_mixed_zero Q₁ Q₂ hmix x U.2]
  unfold advantage
  simp only [h1, h2, integral_const, probReal_univ, one_smul, sub_self, abs_zero]

theorem tau_zero {L : ℕ} (S : Fin L → Edge 0) : tau (q := q) S = 0 := by
  unfold tau
  have : IsEmpty {s : PString 0 q // s ≠ 0} := ⟨fun ⟨s, hs⟩ => hs (Subsingleton.elim _ _)⟩
  exact Real.iSup_of_isEmpty _

theorem tauFor_zero {L : ℕ} (S : Fin L → Edge 0) (Q : Query) : tauFor (q := q) S Q = 0 := by
  cases Q <;> simp [tauFor, tau_zero]

end StrongDesign
