import Designs.Operational.Coherent.Hybrid
import RqcLean.Channel.Cascade.SecondOrder

/-!
# Coherent queries: the error of the two-block lift is of second order

`coherent_hybrid_tv_sq_le`: if both factors satisfy the overlap bound at order `2t`, then `t` coherent queries see an error at
most `3 ((2t + 1)(√(2η₁) + √(2η₂)))²`. This is three times the square of the bound of `coherent_hybrid_tv_le`, which needs
the overlap bound at order `t` only.

**Why the square.** If one of the two factors is exactly Haar, the product is exactly Haar (`avg_avg_eq_right`,
`avg_avg_eq_left`). So the error is the second difference of the outcome distributions with respect to the two factors
(`RqcLean/Channel/Cascade/SecondOrder.lean`).

**Why the order `2t`.** To bound the second difference, the calls are moved one after the other to the other side of an inner
product. The vector there has seen all `t` queries forward and some of them backward (`DualFamily`), so it has degree up
to `2t`.

**A query is three calls**, as in `coherent_hybrid_tv_le`: `opA` (with the channel before it) and `opC` to `g₁`, `opB` to `g₂`.

Source: the manuscript on strong designs (Dec 2026), Appendix I, Theorem I.3.
-/

open Matrix MeasureTheory Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment
open StrongKDesign

variable {n q t : ℕ}

/-! ## Degrees of adjoints -/

section Degree

theorem star_mem_degSpan {a b : ℕ} {f : UG (Reg n q) → ℂ} (hf : f ∈ degSpan n q a b) :
    (fun g => star (f g)) ∈ degSpan n q b a := by
  unfold degSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hf
    refine Submodule.subset_span ⟨((x.2, x.1), (y.2, y.1)), funext fun U => ?_⟩
    simp only [parRep, of_apply, star_mul', star_prod, star_star]
    exact mul_comm _ _
  | zero =>
    convert (degSpan n q b a).zero_mem using 1
    funext g
    simp
  | add f f' _ _ hf hf' =>
    convert (degSpan n q b a).add_mem hf hf' using 1
    funext g
    simp
  | smul c f _ hf =>
    convert (degSpan n q b a).smul_mem (star c) hf using 1
    funext g
    simp [star_mul']

/-- The functions whose complex conjugate lies in `S`. -/
def starComap (S : Submodule ℂ (UG (Reg n q) → ℂ)) : Submodule ℂ (UG (Reg n q) → ℂ) where
  carrier := {f | (fun g => star (f g)) ∈ S}
  add_mem' {a b} ha hb := by
    have e : (fun g => star ((a + b) g)) = (fun g => star (a g)) + fun g => star (b g) := by
      funext g
      simp
    show (fun g => star ((a + b) g)) ∈ S
    rw [e]
    exact S.add_mem ha hb
  zero_mem' := by
    have e : (fun g : UG (Reg n q) => star ((0 : UG (Reg n q) → ℂ) g)) = 0 := by
      funext g
      simp
    show (fun g : UG (Reg n q) => star ((0 : UG (Reg n q) → ℂ) g)) ∈ S
    rw [e]
    exact S.zero_mem
  smul_mem' c a ha := by
    have e : (fun g => star ((c • a) g)) = star c • fun g => star (a g) := by
      funext g
      simp [star_mul']
    show (fun g => star ((c • a) g)) ∈ S
    rw [e]
    exact S.smul_mem _ ha

theorem star_mem_degLe {d : ℕ} {f : UG (Reg n q) → ℂ} (hf : f ∈ degLe n q d) : (fun g => star (f g)) ∈ degLe n q d := by
  have hle : degLe n q d ≤ starComap (degLe n q d) := by
    refine degLe_le fun a b hab => ?_
    intro g hg
    exact degSpan_le_degLe (by omega : b + a ≤ d) (star_mem_degSpan hg)
  exact hle hf

/-- The adjoint of a matrix family has the same degree. -/
theorem linFam_adjoint {ι ι' : Type} {d : ℕ} {P : UG (Reg n q) → Matrix ι ι' ℂ} (hP : LinFam (degLe n q d) P) :
    LinFam (degLe n q d) fun g => (P g)ᴴ :=
  fun x y => star_mem_degLe (hP y x)

end Degree

/-! ## Symmetry of the backward calls -/

section Calls

theorem fstOp_one (Q : Query) : Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 := by
  have h1 : Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ) * Q.fstOp 1 = Q.fstOp 1 := by
    rw [← StrongKDesign.Query.fstOp_mul, Matrix.one_mul]
  have h2 : (Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * Q.fstOp 1 = 1 :=
    StrongKDesign.Query.fstOp_isometry Q (one_mem _)
  calc Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ)
      = ((Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * Q.fstOp 1) * Q.fstOp 1 := by rw [h2, Matrix.one_mul]
    _ = (Q.fstOp (1 : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * (Q.fstOp 1 * Q.fstOp 1) := Matrix.mul_assoc _ _ _
    _ = 1 := by rw [h1, h2]

theorem callA_one (o : Option Query) : callA o (1 : Matrix (Reg n q) (Reg n q) ℂ) = 1 := by
  cases o with
  | none => rfl
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · exact callA_of_true hQ 1
    · rw [callA_of_false hQ, fstOp_one]

theorem callB_mul_left (o : Option Query) (h g : UG (Reg n q)) :
    callB o ((h * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) * callA o (h : Matrix (Reg n q) (Reg n q) ℂ) =
      leftB o (h : Matrix (Reg n q) (Reg n q) ℂ) * callB o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  have e := callB_mul_callA o h 1 g
  rw [mul_one h, OneMemClass.coe_one, callA_one, Matrix.mul_one] at e
  exact e

theorem callC_mul_left (o : Option Query) (h g : UG (Reg n q)) :
    callC o ((h * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ) * leftB o (h : Matrix (Reg n q) (Reg n q) ℂ) =
      callC o (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases o with
  | none =>
    show (1 : Matrix (Reg n q) (Reg n q) ℂ) * 1 = 1
    rw [Matrix.one_mul]
  | some Q =>
    by_cases hQ : Q.fstTwo = true
    · have e₁ := StrongKDesign.Query.apply_split Q ((h * g : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
        ((h * 1 : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
      have e₂ := StrongKDesign.Query.apply_split Q (g : Matrix (Reg n q) (Reg n q) ℂ)
        ((1 : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)
      rw [ite_eq_left hQ, conjTranspose_mul_mul_cancel] at e₁
      rw [ite_eq_left hQ] at e₂
      have e₃ := e₁.symm.trans e₂
      rw [mul_one h, OneMemClass.coe_one, fstOp_one, Matrix.mul_one] at e₃
      rw [callC_of_true hQ, callC_of_true hQ, leftB_of_true hQ]
      exact e₃
    · rw [callC_of_false hQ, callC_of_false hQ, leftB_of_false hQ, Matrix.one_mul]

/-- A relation between calls gives one between their adjoints. -/
theorem adjoint_relation {C C' A L : Matrix (Reg n q) (Reg n q) ℂ} (h : C' * A = L * C) (hA : Aᴴ * A = 1)
    (hL : Lᴴ * L = 1) : C'ᴴ * L = A * Cᴴ := by
  have h1 : Aᴴ * C'ᴴ = Cᴴ * Lᴴ := by rw [← conjTranspose_mul, h, conjTranspose_mul]
  have hA' : A * Aᴴ = 1 := mul_eq_one_comm.1 hA
  calc C'ᴴ * L = A * Aᴴ * C'ᴴ * L := by rw [hA', Matrix.one_mul]
    _ = A * (Aᴴ * C'ᴴ) * L := by rw [Matrix.mul_assoc A Aᴴ]
    _ = A * Cᴴ * (Lᴴ * L) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = A * Cᴴ := by rw [hL, Matrix.mul_one]

end Calls

/-! ## The three calls as operators, and their adjoints -/

section Dual

variable (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus]

theorem conjTranspose_roundOp {j : ℕ} (hj : j < t) (G : Option Query → Matrix (Reg n q) (Reg n q) ℂ) :
    (roundOp x hj G)ᴴ = roundOp x hj fun o => (G o)ᴴ := by
  unfold roundOp
  rw [conjTranspose_kronecker, ctl_conjTranspose, conjTranspose_one]

/-- The channel before query `j + 1` and `callA`. -/
def opA {j : ℕ} (hj : j < t) (g : UG (Reg n q)) : Matrix (Sp n q x.Memory x.Kraus (j + 1)) (Sp n q x.Memory x.Kraus j) ℂ :=
  roundOp x hj (fun o => callA o (g : Matrix (Reg n q) (Reg n q) ℂ)) * dil (x.K ⟨j, hj⟩) j

/-- `callB` of query `j + 1`. -/
def opB {j : ℕ} (hj : j < t) (g : UG (Reg n q)) :
    Matrix (Sp n q x.Memory x.Kraus (j + 1)) (Sp n q x.Memory x.Kraus (j + 1)) ℂ :=
  roundOp x hj fun o => callB o (g : Matrix (Reg n q) (Reg n q) ℂ)

/-- `callC` of query `j + 1`. -/
def opC {j : ℕ} (hj : j < t) (g : UG (Reg n q)) :
    Matrix (Sp n q x.Memory x.Kraus (j + 1)) (Sp n q x.Memory x.Kraus (j + 1)) ℂ :=
  roundOp x hj fun o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ)

/-- The channel before query `j + 1` and the query, when the black box is `U`. -/
def opQ {j : ℕ} (hj : j < t) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (Sp n q x.Memory x.Kraus (j + 1)) (Sp n q x.Memory x.Kraus j) ℂ :=
  roundOp x hj (fun o => optApply o U) * dil (x.K ⟨j, hj⟩) j

theorem opC_mul_opB_mul_opA {j : ℕ} (hj : j < t) (g₁ g₂ : UG (Reg n q)) :
    opC x hj g₁ * (opB x hj g₂ * opA x hj g₁) = opQ x hj ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) := by
  have e : roundOp x hj (fun o => optApply o ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      roundOp x hj (fun o => callC o (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *
        (roundOp x hj (fun o => callB o (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *
          roundOp x hj (fun o => callA o (g₁ : Matrix (Reg n q) (Reg n q) ℂ))) := by
    rw [← roundOp_mul, ← roundOp_mul]
    exact congrArg (roundOp x hj) (funext fun o => optApply_split o _ _)
  unfold opC opB opA opQ
  rw [e]
  simp only [Matrix.mul_assoc]

theorem opA_isometry {j : ℕ} (hj : j < t) (g : UG (Reg n q)) : (opA x hj g)ᴴ * opA x hj g = 1 :=
  isometry_comp (roundOp_isometry x hj fun o => callA_isometry o g.2) (dil_isometry (x.K_sum ⟨j, hj⟩) j)

theorem opB_isometry {j : ℕ} (hj : j < t) (g : UG (Reg n q)) : (opB x hj g)ᴴ * opB x hj g = 1 :=
  roundOp_isometry x hj fun o => callB_isometry o g.2

theorem opC_isometry {j : ℕ} (hj : j < t) (g : UG (Reg n q)) : (opC x hj g)ᴴ * opC x hj g = 1 :=
  roundOp_isometry x hj fun o => callC_isometry o g.2

/-- `opB` commutes with the symmetry `(g₁, g₂) ↦ (h g₁, h g₂)`, seen backward. -/
theorem conjTranspose_opB_mul {j : ℕ} (hj : j < t) (h g : UG (Reg n q)) :
    (opB x hj (h * g))ᴴ * roundOp x hj (fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ)) =
      roundOp x hj (fun o => callA o (h : Matrix (Reg n q) (Reg n q) ℂ)) * (opB x hj g)ᴴ := by
  unfold opB
  rw [conjTranspose_roundOp, conjTranspose_roundOp, ← roundOp_mul, ← roundOp_mul]
  exact congrArg (roundOp x hj) (funext fun o =>
    adjoint_relation (callB_mul_left o h g) (callA_isometry o h.2) (leftB_isometry o h.2))

theorem conjTranspose_opC_mul {j : ℕ} (hj : j < t) (h g : UG (Reg n q)) :
    (opC x hj (h * g))ᴴ =
      roundOp x hj (fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ)) * (opC x hj g)ᴴ := by
  unfold opC
  rw [conjTranspose_roundOp, conjTranspose_roundOp, ← roundOp_mul]
  refine congrArg (roundOp x hj) (funext fun o => ?_)
  have e := adjoint_relation ((callC_mul_left o h g).trans (Matrix.one_mul _).symm) (leftB_isometry o h.2)
    (one_isometry (n := n) (q := q))
  rw [Matrix.mul_one] at e
  exact e

/-! ### Dual families -/

/-- A dual family: vectors of norm at most `1`, of degree at most `d` in each factor, that depend on the two factors only
through `g₁ᴴ g₂`. -/
structure DualFamily {X : Type} [Fintype X] (d : ℕ) (γ : UG (Reg n q) → UG (Reg n q) → X → ℂ) : Prop where
  inv : ∀ h g₁ g₂, γ (h * g₁) (h * g₂) = γ g₁ g₂
  deg₁ : ∀ g₂, DegLe d fun g₁ => γ g₁ g₂
  deg₂ : ∀ g₁, DegLe d fun g₂ => γ g₁ g₂
  norm : ∀ g₁ g₂, vecNormSq (γ g₁ g₂) ≤ 1

variable {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k d : ℕ}

theorem DualFamily.joint {X : Type} [Fintype X] [DecidableEq X] {γ : UG (Reg n q) → UG (Reg n q) → X → ℂ}
    (hγ : DualFamily d γ) (hτ : CarriesDeg τ k) (hd : d ≤ k) : Joint τ γ :=
  joint_of_degLe hτ hd hγ.deg₁ hγ.deg₂ fun h =>
    ⟨1, by rw [conjTranspose_one, Matrix.one_mul], fun g₁ g₂ => by rw [hγ.inv, one_mulVec]⟩

variable {j : ℕ} (hj : j < t) {γ : UG (Reg n q) → UG (Reg n q) → Sp n q x.Memory x.Kraus (j + 1) → ℂ}

theorem DualFamily.deg₁_opC (hγ : DualFamily d γ) (g₂ : UG (Reg n q)) :
    DegLe (d + 1) fun g₁ : UG (Reg n q) => (opC x hj g₁)ᴴ *ᵥ γ g₁ g₂ := by
  have hP : LinFam (degLe n q 1) fun g : UG (Reg n q) => (opC x hj g)ᴴ :=
    linFam_adjoint (linFam_roundOp x hj (P := fun g o => callC o (g : Matrix (Reg n q) (Reg n q) ℂ)) linFam_callC)
  exact (hγ.deg₁ g₂).mulVec_linFam hP (Nat.le_of_eq (Nat.add_comm 1 d))

/-- After `opC` has been moved: a joint family. -/
theorem DualFamily.joint_opC (hγ : DualFamily d γ) (hτ : CarriesDeg τ k) (hd : d + 1 ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => (opC x hj g₁)ᴴ *ᵥ γ g₁ g₂ :=
  joint_of_degLe hτ hd (hγ.deg₁_opC x hj) (fun g₁ => ((hγ.deg₂ g₁).mulVec_const _).mono (Nat.le_succ d)) fun h =>
    ⟨roundOp x hj fun o => leftB o (h : Matrix (Reg n q) (Reg n q) ℂ),
      roundOp_isometry x hj fun o => leftB_isometry o h.2, fun g₁ g₂ => by
        show (opC x hj (h * g₁))ᴴ *ᵥ γ (h * g₁) (h * g₂) = _
        rw [hγ.inv, conjTranspose_opC_mul, ← mulVec_mulVec]⟩

/-- After `opC` and `opB` have been moved: a joint family. -/
theorem DualFamily.joint_opB (hγ : DualFamily d γ) (hτ : CarriesDeg τ k) (hd : d + 1 ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => (opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂) := by
  have hP : LinFam (degLe n q 1) fun g : UG (Reg n q) => (opB x hj g)ᴴ :=
    linFam_adjoint (linFam_roundOp x hj (P := fun g o => callB o (g : Matrix (Reg n q) (Reg n q) ℂ)) linFam_callB)
  refine joint_of_degLe hτ hd (fun g₂ => (hγ.deg₁_opC x hj g₂).mulVec_const _) (fun g₁ => ?_) fun h =>
    ⟨roundOp x hj fun o => callA o (h : Matrix (Reg n q) (Reg n q) ℂ),
      roundOp_isometry x hj fun o => callA_isometry o h.2, fun g₁ g₂ => ?_⟩
  · exact ((hγ.deg₂ g₁).mulVec_const ((opC x hj g₁)ᴴ)).mulVec_linFam hP (Nat.le_of_eq (Nat.add_comm 1 d))
  · show (opB x hj (h * g₂))ᴴ *ᵥ ((opC x hj (h * g₁))ᴴ *ᵥ γ (h * g₁) (h * g₂)) = _
    rw [hγ.inv, conjTranspose_opC_mul, ← mulVec_mulVec, mulVec_mulVec, conjTranspose_opB_mul, ← mulVec_mulVec]

theorem conjTranspose_opA_mulVec (g₁ g₂ : UG (Reg n q)) (v : Sp n q x.Memory x.Kraus (j + 1) → ℂ) :
    (opA x hj g₁)ᴴ *ᵥ ((opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ v)) =
      (opQ x hj ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂))ᴴ *ᵥ v := by
  rw [← opC_mul_opB_mul_opA, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec]

theorem linFam_opQ {F : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ}
    (hF : ∀ o, LinFam (degLe n q 1) fun g => optApply o (F g)) :
    LinFam (degLe n q 1) fun g : UG (Reg n q) => (opQ x hj (F g))ᴴ :=
  linFam_adjoint ((linFam_roundOp x hj (P := fun g o => optApply o (F g)) hF).mul_right (dil (x.K ⟨j, hj⟩) j))

/-- After a whole query has been moved: again a dual family, with the degree one higher. -/
theorem DualFamily.pullback (hγ : DualFamily d γ) :
    DualFamily (d + 1) fun g₁ g₂ : UG (Reg n q) =>
      (opA x hj g₁)ᴴ *ᵥ ((opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)) where
  inv h g₁ g₂ := by
    simp only [conjTranspose_opA_mulVec, conjTranspose_mul_mul_cancel, hγ.inv]
  deg₁ g₂ := by
    simp only [conjTranspose_opA_mulVec]
    exact (hγ.deg₁ g₂).mulVec_linFam
      (linFam_opQ x hj (F := fun g => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (linFam_optApply_conjTranspose_mul _))
      (Nat.le_of_eq (Nat.add_comm 1 d))
  deg₂ g₁ := by
    simp only [conjTranspose_opA_mulVec]
    exact (hγ.deg₂ g₁).mulVec_linFam
      (linFam_opQ x hj (F := fun g => (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g) (linFam_optApply_mul_left _))
      (Nat.le_of_eq (Nat.add_comm 1 d))
  norm g₁ g₂ := (vecNormSq_conjTranspose_mulVec_le (opA_isometry x hj g₁) _).trans
    ((vecNormSq_conjTranspose_mulVec_le (opB_isometry x hj g₂) _).trans
      ((vecNormSq_conjTranspose_mulVec_le (opC_isometry x hj g₁) _).trans (hγ.norm g₁ g₂)))

theorem afterA_eq_opA (v₀ : Sp n q x.Memory x.Kraus 0 → ℂ) (g₁ g₂ : UG (Reg n q)) :
    afterA x v₀ hj g₁ g₂ = opA x hj g₁ *ᵥ cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j := by
  rw [afterA, opA, ← mulVec_mulVec]

end Dual

/-! ## Moving all queries -/

section Pair

variable {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k d : ℕ} {I₁ I₂ J L₁ L₂ : Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J] [Fintype L₁] [DecidableEq L₁]
  [Fintype L₂] [DecidableEq L₂] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂}
  {ν : FinLaw (UG (Reg n q)) J} {η₁ η₂ : ℝ} {R₁ : Matrix L₁ I₁ ℂ} {K₁ : Matrix L₁ J ℂ} {R₂ : Matrix L₂ I₂ ℂ}
  {K₂ : Matrix L₂ J ℂ}

omit [DecidableEq L₁] [DecidableEq L₂] in
/-- The distance between the two choices of the second factor, when the first has its own law. -/
theorem sqrt_vecNormSq_second_le {X : Type} [Fintype X] {u : UG (Reg n q) → UG (Reg n q) → X → ℂ} (hν : LeftInv τ ν)
    (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (hη₁ : 0 ≤ η₁) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hu : Joint τ u)
    (nu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1) {c : ℝ} (hc : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u ≤ c) :
    √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 μ₁ R₁ ν K₂ u)) ≤ c + (√(2 * η₁) + √(2 * η₂)) := by
  have h := sqrt_vecNormSq_sub_le (pur2 μ₁ R₁ μ₂ R₂ u) (pur2 ν K₁ ν K₂ u) (pur2 μ₁ R₁ ν K₂ u)
  have h' := sqrt_vecNormSq_oneSided₁_le hν h₁ hη₁ h₂.hK hu fun g₁ g₂ => (nu g₁ g₂).le
  rw [vecNormSq_sub_comm] at h'
  have hc' : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 ν K₁ ν K₂ u)) ≤ c := hc
  linarith only [h, h', hc', Real.sqrt_nonneg (2 * η₂)]

omit [DecidableEq L₁] [DecidableEq L₂] in
/-- The distance between the two choices of the first factor, when the second has its own law. -/
theorem sqrt_vecNormSq_first_le {X : Type} [Fintype X] {u : UG (Reg n q) → UG (Reg n q) → X → ℂ} (hν : LeftInv τ ν)
    (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁) (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hη₂ : 0 ≤ η₂) (hu : Joint τ u)
    (nu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) = 1) {c : ℝ} (hc : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ u ≤ c) :
    √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 ν K₁ μ₂ R₂ u)) ≤ c + (√(2 * η₁) + √(2 * η₂)) := by
  have h := sqrt_vecNormSq_sub_le (pur2 μ₁ R₁ μ₂ R₂ u) (pur2 ν K₁ ν K₂ u) (pur2 ν K₁ μ₂ R₂ u)
  have h' := sqrt_vecNormSq_oneSided₂_le hν h₂ hη₂ h₁.hK hu fun g₁ g₂ => (nu g₁ g₂).le
  rw [vecNormSq_sub_comm] at h'
  have hc' : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ u - pur2 ν K₁ ν K₂ u)) ≤ c := hc
  linarith only [h, h', hc', Real.sqrt_nonneg (2 * η₁)]

variable (x : CoherentExperiment (Reg n q) t) [DecidableEq x.Kraus] {v₀ : Sp n q x.Memory x.Kraus 0 → ℂ}

/-- **One query is moved to the dual side.** `c` bounds the hybrid distance of the four states involved. -/
theorem norm_pairCorr_succ_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hv₀ : vecNormSq v₀ = 1) {j : ℕ} (hj : j < t)
    (hjk : j + 1 ≤ k) {γ : UG (Reg n q) → UG (Reg n q) → Sp n q x.Memory x.Kraus (j + 1) → ℂ}
    (hγ : DualFamily d γ) (hd : d + 1 ≤ k) {c : ℝ}
    (c₀ : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
      cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) ≤ c)
    (cA : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) ≤ c)
    (cB : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂) ≤ c)
    (c₁ : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
      cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) ≤ c) :
    ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ γ fun g₁ g₂ : UG (Reg n q) =>
        cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂
          (fun g₁ g₂ : UG (Reg n q) => (opA x hj g₁)ᴴ *ᵥ ((opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)))
          fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j‖ +
        (4 * √(2 * η₁) + 2 * √(2 * η₂)) * (c + (√(2 * η₁) + √(2 * η₂))) := by
  -- the states are joint families of unit vectors
  have J₀ := joint_cpsi x v₀ hτ (j := j) (Nat.le_of_succ_le hjk)
  have JA := joint_afterA x v₀ hτ hj hjk
  have JB := joint_afterB x v₀ hτ hj hjk
  have J₁ := joint_cpsi x v₀ hτ (j := j + 1) hjk
  have n₀ := fun g₁ g₂ : UG (Reg n q) => vecNormSq_cpsi_pair x hv₀ (Nat.le_of_lt hj) g₁ g₂
  have nA := fun g₁ g₂ : UG (Reg n q) => vecNormSq_afterA x hv₀ hj g₁ g₂
  have nB := fun g₁ g₂ : UG (Reg n q) => vecNormSq_afterB x hv₀ hj g₁ g₂
  have n₁ := fun g₁ g₂ : UG (Reg n q) => vecNormSq_cpsi_pair x hv₀ (Nat.succ_le_of_lt hj) g₁ g₂
  -- their distances
  have d₀ := sqrt_vecNormSq_second_le hν h₁ hη₁ h₂ J₀ n₀ c₀
  have dA : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) -
      pur2 μ₁ R₁ ν K₂ fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂)) ≤ c + (√(2 * η₁) + √(2 * η₂)) :=
    sqrt_vecNormSq_second_le hν h₁ hη₁ h₂ JA nA cA
  have dA' := sqrt_vecNormSq_first_le hν h₁ h₂ hη₂ JA nA cA
  have dB := sqrt_vecNormSq_second_le hν h₁ hη₁ h₂ JB nB cB
  have dB' := sqrt_vecNormSq_first_le hν h₁ h₂ hη₂ JB nB cB
  have d₁ : √(vecNormSq (pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ : UG (Reg n q) =>
      cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) - pur2 μ₁ R₁ ν K₂ fun g₁ g₂ : UG (Reg n q) =>
        cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1))) ≤ c + (√(2 * η₁) + √(2 * η₂)) :=
    sqrt_vecNormSq_second_le hν h₁ hη₁ h₂ J₁ n₁ c₁
  -- each state is a call applied to the one before
  have e₁ : (fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) =
      fun g₁ g₂ : UG (Reg n q) => opC x hj g₁ *ᵥ afterB x v₀ hj g₁ g₂ :=
    funext fun g₁ => funext fun g₂ => cpsi_succ_eq x v₀ hj g₁ g₂
  have eA : (fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂) =
      fun g₁ g₂ : UG (Reg n q) => opA x hj g₁ *ᵥ cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
    funext fun g₁ => funext fun g₂ => afterA_eq_opA x hj v₀ g₁ g₂
  -- the dual families
  have G₁ := hγ.joint hτ (Nat.le_of_succ_le hd)
  have GB := hγ.joint_opC x hj hτ hd
  have GA := hγ.joint_opB x hj hτ hd
  have G₀ := (hγ.pullback x hj).joint hτ hd
  have mB (g₁ g₂ : UG (Reg n q)) : vecNormSq ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂) ≤ 1 :=
    (vecNormSq_conjTranspose_mulVec_le (opC_isometry x hj g₁) _).trans (hγ.norm g₁ g₂)
  have mA (g₁ g₂ : UG (Reg n q)) : vecNormSq ((opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)) ≤ 1 :=
    (vecNormSq_conjTranspose_mulVec_le (opB_isometry x hj g₂) _).trans (mB g₁ g₂)
  -- the three moves
  have s₁ : ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ γ fun g₁ g₂ : UG (Reg n q) =>
        cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => (opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)
        fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂‖ +
          2 * √(2 * η₁) * (c + (√(2 * η₁) + √(2 * η₂))) := by
    rw [e₁] at d₁ ⊢
    exact pairCorr_call₁_le hν h₁ hη₁ μ₂ R₂ h₂.hK (fun g => opC x hj g) G₁ hγ.norm GB mB dB d₁
  have s₂ : ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => (opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)
        fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => (opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂))
        fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂‖ +
          2 * √(2 * η₂) * (c + (√(2 * η₁) + √(2 * η₂))) := by
    exact pairCorr_call₂_le hν h₂ hη₂ μ₁ R₁ h₁.hK (fun g => opB x hj g) GB mB GA mA dA' dB'
  have s₃ : ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂
        (fun g₁ g₂ : UG (Reg n q) => (opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂))
        fun g₁ g₂ : UG (Reg n q) => afterA x v₀ hj g₁ g₂‖ ≤
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂
          (fun g₁ g₂ : UG (Reg n q) => (opA x hj g₁)ᴴ *ᵥ ((opB x hj g₂)ᴴ *ᵥ ((opC x hj g₁)ᴴ *ᵥ γ g₁ g₂)))
          fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j‖ +
        2 * √(2 * η₁) * (c + (√(2 * η₁) + √(2 * η₂))) := by
    rw [eA] at dA ⊢
    exact pairCorr_call₁_le hν h₁ hη₁ μ₂ R₂ h₂.hK (fun g => opA x hj g) GA mA G₀ (hγ.pullback x hj).norm d₀ dA
  linarith only [s₁, s₂, s₃]

/-- **All queries are moved to the dual side.** -/
theorem norm_pairCorr_cpsi_le (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ) (ht : t ≤ k) (hv₀ : vecNormSq v₀ = 1) (j : ℕ) :
    ∀ (_ : j ≤ t) (d : ℕ) (γ : UG (Reg n q) → UG (Reg n q) → Sp n q x.Memory x.Kraus j → ℂ),
      DualFamily d γ → d + j ≤ k →
      ‖pairCorr μ₁ R₁ μ₂ R₂ ν K₁ K₂ γ fun g₁ g₂ : UG (Reg n q) =>
          cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j‖ ≤
        √(2 * η₁) * √(2 * η₂) + j * ((4 * √(2 * η₁) + 2 * √(2 * η₂)) *
          ((2 * t + 1) * (√(2 * η₁) + √(2 * η₂)) + (√(2 * η₁) + √(2 * η₂)))) := by
  have a0 : 0 ≤ √(2 * η₁) := Real.sqrt_nonneg _
  have b0 : 0 ≤ √(2 * η₂) := Real.sqrt_nonneg _
  have hσ : 0 ≤ √(2 * η₁) + √(2 * η₂) := add_nonneg a0 b0
  -- the bound `(2 i + 1) σ` for a state is at most `(2 t + 1) σ`
  have up {i : ℕ} (hi : i ≤ t) :
      (2 * (i : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) ≤ (2 * (t : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) := by
    have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith only [hi']) hσ
  induction j with
  | zero =>
    intro _ d γ hγ _
    have e₀ : (fun g₁ g₂ : UG (Reg n q) => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) 0) =
        fun _ _ => v₀ := funext fun g₁ => funext fun g₂ => cpsi_zero x v₀ _
    rw [e₀, Nat.cast_zero, zero_mul, add_zero]
    exact pairCorr_const_le hconst h₁ hη₁ h₂ hv₀ hγ.norm
  | succ j ih =>
    intro hjt d γ hγ hdk
    have hj : j < t := Nat.lt_of_succ_le hjt
    have hjk : j + 1 ≤ k := hjt.trans ht
    have cA := (hdist_afterA_le x hτ hν h₁ h₂ hconst ht hv₀ j hj).trans (up (Nat.le_of_lt hj))
    have cB : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) => afterB x v₀ hj g₁ g₂) ≤
        (2 * (t : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) := by
      have h := hdist_afterB_le x hτ hν h₁ h₂ hv₀ hj hjk
      have h' := hdist_afterA_le x hτ hν h₁ h₂ hconst ht hv₀ j hj
      have h'' := up hjt
      have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) =
          (2 * (j : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
        push_cast
        ring
      rw [e] at h''
      linarith only [h, h', h'', a0]
    have c₀ := (hdist_cpsi_le x hτ hν h₁ h₂ hconst ht hv₀ j (Nat.le_of_lt hj)).trans (up (Nat.le_of_lt hj))
    have c₁ := (hdist_cpsi_le x hτ hν h₁ h₂ hconst ht hv₀ (j + 1) hjt).trans (up hjt)
    have s := norm_pairCorr_succ_le x hτ hν h₁ h₂ hη₁ hη₂ hv₀ hj hjk hγ (by omega) c₀ cA cB c₁
    have r := ih (Nat.le_of_lt hj) (d + 1) _ (hγ.pullback x hj) (by omega)
    refine s.trans ((add_le_add r le_rfl).trans (le_of_eq ?_))
    push_cast
    ring

end Pair

/-! ## One Haar factor is enough -/

section Averages

variable {T : Type} [Fintype T] [DecidableEq T] {τ : UG (Reg n q) →* unitaryGroup T ℂ} {I J : Type} [Fintype I] [Fintype J]
  {ν : FinLaw (UG (Reg n q)) J} {P : Matrix (Reg n q) (Reg n q) ℂ → ℝ}

/-- If the second factor is Haar on the moments, the first does not matter. -/
theorem avg_avg_eq_right (hν : LeftInv τ ν)
    (hR : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P (C * (g : Matrix (Reg n q) (Reg n q) ℂ)) : ℂ)) ∈ moments τ)
    (μ : FinLaw (UG (Reg n q)) I) :
    (μ.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ν.avg fun g : UG (Reg n q) => P (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  have h (g₁ : UG (Reg n q)) :
      (ν.avg fun g₂ : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
        ν.avg fun g : UG (Reg n q) => P (g : Matrix (Reg n q) (Reg n q) ℂ) := by
    have e := hν.avg_real (f := fun g : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g)) (hR _) g₁
    refine e.symm.trans (congrArg (fun f : UG (Reg n q) → ℝ => ν.avg f) (funext fun g => congrArg P ?_))
    have hg : (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₁ = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup g₁.2
    rw [coe_mul_UG, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  simp only [h, FinLaw.avg_const]

/-- If the first factor is Haar on the moments, the second does not matter. -/
theorem avg_avg_eq_left (hν : LeftInv τ ν)
    (hL : ∀ C : Matrix (Reg n q) (Reg n q) ℂ,
      (fun g : UG (Reg n q) => (P ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * C) : ℂ)) ∈ moments τ)
    (μ : FinLaw (UG (Reg n q)) I) :
    (ν.avg fun g₁ : UG (Reg n q) => μ.avg fun g₂ : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      ν.avg fun g : UG (Reg n q) => P (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ := by
  have swap : (ν.avg fun g₁ : UG (Reg n q) => μ.avg fun g₂ : UG (Reg n q) =>
      P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
      μ.avg fun g₂ : UG (Reg n q) => ν.avg fun g₁ : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) := by
    simp only [FinLaw.avg, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have h (g₂ : UG (Reg n q)) :
      (ν.avg fun g₁ : UG (Reg n q) => P ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) =
        ν.avg fun g : UG (Reg n q) => P (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ := by
    have e := hν.avg_real (f := fun g : UG (Reg n q) => P ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)) (hL _) g₂
    refine e.symm.trans (congrArg (fun f : UG (Reg n q) → ℝ => ν.avg f) (funext fun g => congrArg P ?_))
    have hg : (g₂ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂ = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup g₂.2
    rw [coe_mul_UG, conjTranspose_mul, Matrix.mul_assoc, hg, Matrix.mul_one]
  rw [swap]
  simp only [h, FinLaw.avg_const]

end Averages

/-! ## The bound -/

/-- The arithmetic of `coherent_hybrid_tv_sq_le`. -/
theorem second_order_arith {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    a * b + m * ((4 * a + 2 * b) * ((2 * m + 1) * (a + b) + (a + b))) +
        1 / 2 * (((2 * m + 1) * (a + b)) ^ 2 + a ^ 2 + b ^ 2) ≤ 3 * ((2 * m + 1) * (a + b)) ^ 2 := by
  have p₁ : 0 ≤ m * (2 * b) * ((2 * m + 2) * (a + b)) := by positivity
  have p₂ : 0 ≤ (2 * m ^ 2 + 2 * m + 2) * (a + b) ^ 2 := by positivity
  nlinarith only [p₁, p₂]

/-- **The error of the two-block lift is of second order.** Let `τ` carry the degrees up to `k`, let `ν` be left invariant on
the moments of `τ`, and let `μᵢ` and `ν` satisfy the overlap bound with `ηᵢ`. Then an experiment with `t` coherent queries to
`g₁ᴴ g₂`, `2t ≤ k`, has outcome distributions under `(μ₁, μ₂)` and under `(ν, ν)` at total variation distance at most
`3 ((2t + 1)(√(2η₁) + √(2η₂)))²`. -/
theorem coherent_hybrid_tv_sq_le {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    (hν : LeftInv τ ν) {η₁ η₂ : ℝ} (h₁ : OverlapBound τ μ₁ ν η₁) (h₂ : OverlapBound τ μ₂ ν η₂) (ht : 2 * t ≤ k)
    (x : CoherentExperiment (Reg n q) t) :
    tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re)
      (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) ≤
      3 * ((2 * t + 1) * (√(2 * η₁) + √(2 * η₂))) ^ 2 := by
  have : DecidableEq x.Kraus := Classical.decEq x.Kraus
  have htk : t ≤ k := by omega
  obtain ⟨R₁, K₁, c₁⟩ := h₁.exists_closeReg
  obtain ⟨R₂, K₂, c₂⟩ := h₂.exists_closeReg
  have hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ := hτ 0 0 (Nat.zero_le _) (const_mem_degSpan 1)
  have hη₁ := c₁.nonneg hconst
  have hη₂ := c₂.nonneg hconst
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self x.ρ_psd
  have hB : B * Bᴴ = x.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨S, hS, hSsum⟩ := exists_povm_factor x.M x.M_psd x.M_sum
  -- the final state and the measurement
  let v₀ : Sp n q x.Memory x.Kraus 0 → ℂ := vin (κ := x.Kraus) B
  have hv₀ : vecNormSq v₀ = 1 := x.vecNormSq_vin hB
  let u : UG (Reg n q) → UG (Reg n q) → Sp n q x.Memory x.Kraus t → ℂ :=
    fun g₁ g₂ => cpsi x v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) t
  let S' : x.Outcome → Matrix (Sp n q x.Memory x.Kraus t) (Sp n q x.Memory x.Kraus t) ℂ :=
    fun o => S o ⊗ₖ (1 : Matrix (Env n q x.Memory x.Kraus t) (Env n q x.Memory x.Kraus t) ℂ)
  have hS' : ∀ v, ∑ o, vecNormSq (S' o *ᵥ v) = vecNormSq v :=
    sum_vecNormSq_kronecker (E := Env n q x.Memory x.Kraus t) S hSsum
  let F : x.Outcome → Matrix ((Sp n q x.Memory x.Kraus t × (I₂ ⊕ J)) × (I₁ ⊕ J))
      ((Sp n q x.Memory x.Kraus t × (I₂ ⊕ J)) × (I₁ ⊕ J)) ℂ :=
    fun o => (S' o ⊗ₖ (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)
  have hF : ∀ v, ∑ o, vecNormSq (F o *ᵥ v) = vecNormSq v :=
    sum_vecNormSq_kronecker (E := I₁ ⊕ J) _ (sum_vecNormSq_kronecker (E := I₂ ⊕ J) _ hS')
  have hk (g₁ g₂ : UG (Reg n q)) (o : x.Outcome) :
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re = vecNormSq (S' o *ᵥ u g₁ g₂) :=
    x.outcome_eq_vecNormSq hB hS ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o
  -- the outcome distributions of the four experiments
  have p₁₁ (o : x.Outcome) : (μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq (F o *ᵥ pur2 μ₁ R₁ μ₂ R₂ u) := by
    simp only [hk]
    exact (vecNormSq_kronecker_mulVec_pur2 μ₁ c₁.hR μ₂ c₂.hR (S' o) u).symm
  have p₁₀ (o : x.Outcome) : (μ₁.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq (F o *ᵥ pur2 μ₁ R₁ ν K₂ u) := by
    simp only [hk]
    exact (vecNormSq_kronecker_mulVec_pur2 μ₁ c₁.hR ν c₂.hK (S' o) u).symm
  have p₀₁ (o : x.Outcome) : (ν.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq (F o *ᵥ pur2 ν K₁ μ₂ R₂ u) := by
    simp only [hk]
    exact (vecNormSq_kronecker_mulVec_pur2 ν c₁.hK μ₂ c₂.hR (S' o) u).symm
  have p₀₀ (o : x.Outcome) : (ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
      (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u) := by
    simp only [hk]
    exact (vecNormSq_kronecker_mulVec_pur2 ν c₁.hK ν c₂.hK (S' o) u).symm
  -- three of them agree
  have q₁₀ (o : x.Outcome) : vecNormSq (F o *ᵥ pur2 μ₁ R₁ ν K₂ u) = vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u) := by
    have hR := fun C : Matrix (Reg n q) (Reg n q) ℂ => outcome_mem_moments_right hτ htk x o C
    rw [← p₁₀ o, ← p₀₀ o]
    exact (avg_avg_eq_right (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re) hν hR μ₁).trans
      (avg_avg_eq_right (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re) hν hR ν).symm
  have q₀₁ (o : x.Outcome) : vecNormSq (F o *ᵥ pur2 ν K₁ μ₂ R₂ u) = vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u) := by
    have hL := fun C : Matrix (Reg n q) (Reg n q) ℂ => outcome_mem_moments_left hτ htk x o C
    rw [← p₀₁ o, ← p₀₀ o]
    exact (avg_avg_eq_left (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re) hν hL μ₂).trans
      (avg_avg_eq_left (P := fun U : Matrix (Reg n q) (Reg n q) ℂ => (x.M o * x.run U).trace.re) hν hL ν).symm
  have hdiff (o : x.Outcome) : vecNormSq (F o *ᵥ pur2 μ₁ R₁ μ₂ R₂ u) - vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u) =
      vecNormSq (F o *ᵥ pur2 μ₁ R₁ μ₂ R₂ u) - vecNormSq (F o *ᵥ pur2 μ₁ R₁ ν K₂ u) -
        (vecNormSq (F o *ᵥ pur2 ν K₁ μ₂ R₂ u) - vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u)) := by
    rw [q₁₀, q₀₁, sub_self, sub_zero]
  obtain ⟨e, he, hb⟩ := half_sum_abs_secondDiff_le F hF (pur2 μ₁ R₁ μ₂ R₂ u) (pur2 μ₁ R₁ ν K₂ u) (pur2 ν K₁ μ₂ R₂ u)
    (pur2 ν K₁ ν K₂ u)
  -- the dual family of the measurement
  let γ : UG (Reg n q) → UG (Reg n q) → Sp n q x.Memory x.Kraus t → ℂ := fun g₁ g₂ => signedSum e S' *ᵥ u g₁ g₂
  have hγ : DualFamily t γ :=
    { inv := fun h g₁ g₂ => by
        show signedSum e S' *ᵥ cpsi x v₀ (((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
          ((h * g₂ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) t = _
        rw [conjTranspose_mul_mul_cancel]
      deg₁ := fun g₂ => (degLe_cpsi_left x v₀ g₂ t).mulVec_const (signedSum e S')
      deg₂ := fun g₁ => (degLe_cpsi_right x v₀ g₁ t).mulVec_const (signedSum e S')
      norm := fun g₁ g₂ => (vecNormSq_signedSum_mulVec_le he hS' (u g₁ g₂)).trans
        (vecNormSq_cpsi_pair x hv₀ le_rfl g₁ g₂).le }
  have hsF : signedSum e F =
      (signedSum e S' ⊗ₖ (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ) :=
    (signedSum_kronecker_one (E := I₁ ⊕ J) e fun o => S' o ⊗ₖ (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)).trans
      (congrArg (fun M => M ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)) (signedSum_kronecker_one (E := I₂ ⊕ J) e S'))
  have hγF : signedSum e F *ᵥ pur2 ν K₁ ν K₂ u = pur2 ν K₁ ν K₂ γ := by
    rw [hsF]
    exact (pur2_mulVec ν K₁ ν K₂ (signedSum e S') u).symm
  rw [hγF, ← pairCorr_eq μ₁ R₁ μ₂ R₂ ν K₁ K₂ γ u] at hb
  have hpair := norm_pairCorr_cpsi_le x hτ hν c₁ c₂ hη₁ hη₂ hconst htk hv₀ t le_rfl t γ hγ (by omega)
  -- the terms of second order
  have hJ : Joint τ u := joint_cpsi x v₀ hτ htk
  have hu : ∀ g₁ g₂, vecNormSq (u g₁ g₂) ≤ 1 := fun g₁ g₂ => (vecNormSq_cpsi_pair x hv₀ le_rfl g₁ g₂).le
  have b₁₁ := (Real.sqrt_le_iff.1 (hdist_cpsi_le x hτ hν c₁ c₂ hconst htk hv₀ t le_rfl)).2
  have b₁₀ := (Real.sqrt_le_iff.1 (sqrt_vecNormSq_oneSided₁_le hν c₁ hη₁ c₂.hK hJ hu)).2
  have b₀₁ := (Real.sqrt_le_iff.1 (sqrt_vecNormSq_oneSided₂_le hν c₂ hη₂ c₁.hK hJ hu)).2
  have htv : tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re)
      (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
          (x.M o * x.run ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)).trace.re) =
      (1 / 2) * ∑ o, |vecNormSq (F o *ᵥ pur2 μ₁ R₁ μ₂ R₂ u) - vecNormSq (F o *ᵥ pur2 μ₁ R₁ ν K₂ u) -
        (vecNormSq (F o *ᵥ pur2 ν K₁ μ₂ R₂ u) - vecNormSq (F o *ᵥ pur2 ν K₁ ν K₂ u))| := by
    unfold tv
    exact congrArg (fun r : ℝ => (1 / 2) * r) (Finset.sum_congr rfl fun o _ =>
      congrArg (fun r : ℝ => |r|) ((congrArg₂ (fun r s : ℝ => r - s) (p₁₁ o) (p₀₀ o)).trans (hdiff o)))
  have hhalf := mul_le_mul_of_nonneg_left (add_le_add (add_le_add b₁₁ b₁₀) b₀₁) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [htv]
  exact (hb.trans (add_le_add hpair hhalf)).trans
    (second_order_arith (Real.sqrt_nonneg (2 * η₁)) (Real.sqrt_nonneg (2 * η₂)) (Nat.cast_nonneg t))

end ApproxDesign

end
