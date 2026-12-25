import Designs.KCopies.Averages.RandomEdge

/-!
# Two sites

* `exists_embedGate_two`, `gateCE_two`: on `n = 2` sites every unitary is a gate, so the twirl over one gate is the
  global twirl.
-/

noncomputable section

namespace StrongKDesign
open StrongDesign

/-! ## Two sites -/

section Two
variable {q : ℕ}
open Matrix

/-- On two sites every operator is a gate. -/
theorem exists_embedGate_two (e : Edge 2) (U : UG (Reg 2 q)) :
    ∃ u : UG (Fin q × Fin q), embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = U := by
  have hcov : ∀ k : Fin 2, k = e.1.1 ∨ k = e.1.2 := by
    have h := e.2
    intro k
    omega
  let φ : (Fin q × Fin q) ≃ Reg 2 q :=
    { toFun := fun p i => if i = e.1.1 then p.1 else p.2
      invFun := fun x => (x e.1.1, x e.1.2)
      left_inv := fun p => by simp [e.2.symm]
      right_inv := fun x => by
        funext i
        rcases hcov i with h | h
        · simp [h]
        · simp [h, e.2.symm] }
  refine ⟨⟨(U : Matrix (Reg 2 q) (Reg 2 q) ℂ).submatrix φ φ, ?_⟩, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
      Matrix.submatrix_one_equiv]
  · ext x y
    have h1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k := fun k a b => absurd (hcov k) (by tauto)
    have hx : φ (x e.1.1, x e.1.2) = x := φ.right_inv x
    have hy : φ (y e.1.1, y e.1.2) = y := φ.right_inv y
    simp only [embedGate, Matrix.of_apply, Matrix.submatrix_apply, hx, hy]
    exact ite_eq_left h1

/-- On two sites the twirl over one gate is the global twirl. -/
theorem gateCE_two (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (e : Edge 2)
    (X : Matrix (PReg 2 q p p' × α) (PReg 2 q p p' × α) ℂ) : gateCE p p' α e X = haarCE p p' α X := by
  rw [← haarCE_gateCE p p' α e X]
  symm
  refine Rqc.groupTwirl_of_inRepCommutant _ fun U => ?_
  obtain ⟨u, hu⟩ := exists_embedGate_two e U
  have h := Rqc.inRepCommutant_groupTwirl (haar (Fin q × Fin q)) ((parRepA p p' α).comp (gateRep e)) X u
  have hU : gateRep e u = U := Subtype.ext hu
  have h' : ((parRepA p p' α).comp (gateRep e)) u = parRepA p p' α U := by
    rw [← hU]; rfl
  rw [h'] at h
  exact h

end Two

end StrongKDesign

end
